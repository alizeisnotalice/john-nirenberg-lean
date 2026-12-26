#!/usr/bin/env python3
"""Build all local Lean sources in a new independent output directory, serially.

Only exact pinned external package artifacts are imported. Local proof oleans
from the author's earlier build are never on LEAN_PATH. Python orchestrates
the kernel's builds and checks but does not certify any mathematical step.
"""
from pathlib import Path
import os,sys,json,re,subprocess,time,hashlib
ROOT=Path(__file__).resolve().parent.parent
os.chdir(ROOT)
LOCK=json.loads((ROOT/'lake-manifest.json').read_text())
TOOLCHAIN=(ROOT/'lean-toolchain').read_text().strip()
assert TOOLCHAIN=='leanprover/lean4:v4.36.0',TOOLCHAIN
out=Path(sys.argv[1] if len(sys.argv)>1 else ROOT/'.replay-v2').resolve()
assert not out.exists() or not any(out.iterdir()), "Replay output must be new and empty"
out.mkdir(parents=True,exist_ok=True)
packages=[]
for p in LOCK['packages']:
 q=ROOT/'.lake/packages'/p['name']
 head=subprocess.check_output(['git','-C',str(q),'rev-parse','HEAD'],text=True).strip()
 assert head==p['rev'],(q,head,p['rev'])
 dirty=subprocess.check_output(['git','-C',str(q),'status','--porcelain','--untracked-files=no'],text=True).strip()
 assert not dirty,q
 lib=q/'.lake/build/lib/lean'
 if lib.exists(): packages.append(lib.resolve())
 print('PIN',p['name'],head,flush=True)
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(map(str,[out]+packages))
env['LEAN_NUM_THREADS']='1'
v=subprocess.check_output(['lean','--version'],text=True,env=env)
assert 'version 4.36.0' in v,v
print(v.strip(),flush=True)
sources=[ROOT/'JohnNirenberg.lean', ROOT/'PaperV2.lean']
for d in ['JohnNirenberg','JohnNirenbergStatement','Checks','PaperV2']:
 sources.extend(sorted((ROOT/d).rglob('*.lean')))
sources=sorted(set(sources))
modules={str(p.relative_to(ROOT).with_suffix('')).replace('/','.'):p for p in sources}
rx=re.compile(r'^\s*(?:public\s+)?import\s+([\w.]+)',re.M)
danger=re.compile(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|sorryAx|native_decide|unsafeCast|ofReduceBool|implemented_by)\b')
for p in sources:
 for i,line in enumerate(p.read_text().splitlines(),1):
  if danger.search(line): raise RuntimeError(f'{p}:{i}: proof bypass rejected')
order=[]
seen=set()
active=set()
def visit(m):
 if m in seen: return
 assert m not in active,m
 active.add(m)
 for n in rx.findall(modules[m].read_text()):
  if n in modules: visit(n)
 active.remove(m)
 seen.add(m);order.append(m)
for m in modules: visit(m)
for i,m in enumerate(order,1):
 p=modules[m]
 artifact=out/p.relative_to(ROOT).with_suffix('.olean')
 artifact.parent.mkdir(parents=True,exist_ok=True)
 started=time.monotonic()
 subprocess.run(['lean','-j1','--root='+str(ROOT),'-o',str(artifact),str(p)],env=env,check=True)
 print(f'[{i}/{len(order)}] PASS {m} {time.monotonic()-started:.2f}s SHA256_SOURCE={hashlib.sha256(p.read_bytes()).hexdigest()}',flush=True)
# Fresh query, not simply a pass string provided by an earlier run.
audit=subprocess.run(['lean','-j1','--root='+str(ROOT),str(ROOT/'PaperV2.lean')],env=env,check=True,text=True,capture_output=True)
print(audit.stdout,flush=True)
if audit.stderr: print(audit.stderr,flush=True)
allowed={'propext','Classical.choice','Quot.sound'}
reported=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",audit.stdout)
required=set(re.findall(r'^#print axioms (\S+)',(ROOT/'PaperV2.lean').read_text(),re.M))
assert required and len(required)>=18
assert set(n for n,_ in reported)==required,(required,reported)
for n,a in reported:
 assert set(x.strip() for x in a.split(',') if x.strip())<=allowed,(n,a)
print(f'PASS all {len(order)} local source modules, {len(reported)} theorem-level standard-axiom checks; 15 manuscript-numbered environments (14 theorem/proposition/lemma plus one remark).',flush=True)
