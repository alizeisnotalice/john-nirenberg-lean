#!/usr/bin/env python3
"""Independent source-only, serial replay of the exact JN cubes paper bundle.

Use either the bundle's own .lake/packages (after fetching exact pinned caches)
or an explicitly supplied directory holding the SAME pinned dependency checkouts
and artifacts. Local proof build artifacts from the author are never imported.

--plan is strictly a static preflight: it verifies the source inventory,
import graph, required audit roster, package pins, and external import
availability without starting Lean or creating any output directory.
"""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parent.parent
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LOCAL_ROOTS = ("JohnNirenberg", "JohnNirenbergStatement", "Checks", "PaperV2")
REQUIRED_BASE = {
    "JohnNirenbergStatement.explicit_bound",
    "JohnNirenbergStatement.answer",
    "JohnNirenberg.PaperV2.arbitrary_packing",
    "JohnNirenberg.Three.mass",
    "JohnNirenberg.Three.parent_energy",
    "JohnNirenberg.PaperV2.weighted_error_strict",
    "JohnNirenberg.PaperV2.arbitrary_tensor",
    "JohnNirenberg.PaperV2.pairing_literal",
    "JohnNirenberg.PaperV2.grid_remark",
    "JohnNirenberg.PaperV2.mask_literal",
    "JohnNirenberg.Masks.boolean_moment",
    "JohnNirenberg.PaperV2.tangent_literal",
    "JohnNirenberg.PaperV2.flow_literal",
    "JohnNirenberg.PaperV2.triple_literal",
    "JohnNirenberg.PaperV2.scalar_literal",
    "JohnNirenberg.PaperV2.Product.weighted_product_variance_literal",
    "JohnNirenberg.PaperV2.cut_literal",
    "JohnNirenberg.PaperV2.cut_outside",
}
# These are supplementary literal-representation endpoints, not additional
# paper-number counts: 14 theorem/proposition/lemma statements + one remark.
REQUIRED_LITERAL = {
    "JohnNirenberg.PaperV2.arbitrary_packing_unions",
    "JohnNirenberg.PaperV2.jump_energy_literal",
    "JohnNirenberg.PaperV2.hold_erasePath",
    "JohnNirenberg.PaperV2.horizon_literal",
    "JohnNirenberg.PaperV2.cut_stays_outside",
}

def require(test, msg):
    if not test:
        raise RuntimeError(str(msg))

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def say(*args):
    print(*args, flush=True)

def strip_comments(src):
    """Remove nested Lean block comments and line comments, preserving lines.
    Do not remove string literals, so a bypass name in a string fails closed."""
    out = []
    i = depth = 0
    quoted = False
    while i < len(src):
        c = src[i]
        pair = src[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1; out.extend("  "); i += 2
            elif pair == "-/":
                depth -= 1; out.extend("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif quoted:
            out.append(c); i += 1
            if c == "\\" and i < len(src):
                out.append(src[i]); i += 1
            elif c == '"':
                quoted = False
        elif pair == "/-":
            depth = 1; out.extend("  "); i += 2
        elif pair == "--":
            while i < len(src) and src[i] != "\n":
                out.append(" "); i += 1
        else:
            out.append(c); i += 1
            if c == '"':
                quoted = True
    require(depth == 0 and not quoted, "unterminated Lean comment/string")
    return "".join(out)

def git(q, *args):
    e = dict(os.environ)
    e["GIT_OPTIONAL_LOCKS"] = "0"  # read-only preflight
    return subprocess.check_output(["git", "-C", str(q), *args],
                                   text=True, env=e).strip()

def resolve_lean(name):
    p = Path(name).expanduser()
    if p.is_absolute() or "/" in str(name):
        require(p.is_file() and os.access(p, os.X_OK), f"no Lean executable: {p}")
        return p.resolve()
    x = shutil.which(str(name))
    require(x is not None, f"no Lean executable: {name}")
    return Path(x).resolve()

def source_plan(lean, libs):
    sources = [ROOT/"JohnNirenberg.lean", ROOT/"PaperV2.lean"]
    for d in LOCAL_ROOTS:
        require((ROOT/d).is_dir(), f"missing local source root {d}")
        sources.extend(sorted((ROOT/d).rglob("*.lean")))
    sources = sorted(set(sources))
    require(all(p.is_file() and not p.is_symlink() for p in sources),
            "missing/symlinked proof source")
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace("/", "."): p
               for p in sources}
    require(len(modules) == len(sources), "ambiguous local module names")
    parsed = {m: strip_comments(p.read_text()) for m, p in modules.items()}
    bypass = re.compile(
        r"(?m)^\s*(?:(?:private|protected|noncomputable|public|unsafe|partial)\s+)*"
        r"(?:axiom|opaque)\s|\b(?:sorry|admit|sorryAx|native_decide|unsafeCast|"
        r"unsafe|ofReduceBool|implemented_by|trustCompiler|run_tac)\b"
    )
    import_re = re.compile(r"(?m)^\s*(?:(?:public|meta)\s+)?import\s+([^\n]+)")
    local_graph = {}
    external = set()
    for m, src in parsed.items():
        hit = bypass.search(src)
        require(hit is None, f"{modules[m]}:{src.count(chr(10),0,hit.start())+1 if hit else 0}: forbidden proof construct")
        imports = []
        for tail in import_re.findall(src):
            names = tail.split()
            require(names and all(re.fullmatch(r"[A-Za-z_][\w.]*", n) for n in names),
                    f"unrecognized import syntax in {m}: {tail}")
            imports.extend(names)
        local_graph[m] = []
        for n in imports:
            if n in modules:
                local_graph[m].append(n)
            else:
                require(n.split(".")[0] not in LOCAL_ROOTS,
                        f"{m} imports missing local source {n}")
                external.add(n)
    # A core artifact can be checked preflight only if lean is a direct
    # toolchain binary, not the elan shim. External package imports always
    # must be found in the pinned dependency caches.
    core = lean.parent.parent/"lib/lean"
    for n in sorted(external):
        rel = Path(*n.split(".")).with_suffix(".olean")
        require(any((lib/rel).is_file() for lib in libs) or
                (core/rel).is_file(),
                f"external import artifact missing: {n}")
    order = []
    seen, active = set(), set()
    def visit(m):
        if m in seen:
            return
        require(m not in active, f"import cycle at {m}")
        active.add(m)
        for n in local_graph[m]:
            visit(n)
        active.remove(m); seen.add(m); order.append(m)
    for m in modules:
        visit(m)
    names = re.findall(r"(?m)^\s*#print\s+axioms\s+(\S+)\s*$",
                       parsed["PaperV2"])
    required = set(names)
    require(REQUIRED_BASE <= required,
            f"missing original audit declarations: {REQUIRED_BASE-required}")
    if "PaperV2.AuditTargets" in modules:
        require(REQUIRED_LITERAL <= required,
                f"missing supplementary literal audit declarations: {REQUIRED_LITERAL-required}")
        require("PaperV2.AuditTargets" in local_graph["PaperV2"],
                "AuditTargets not imported by umbrella")
    require(required, "empty axiom audit roster")
    say("SOURCE PLAN", len(order), "local modules;", len(external),
        "direct external imports;", len(required), "unique axiom targets")
    return modules, order, required

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", nargs="?", type=Path,
                    help="a new empty proof artifact directory")
    ap.add_argument("--out", type=Path, help="same as positional output")
    ap.add_argument("--packages-root", type=Path, default=ROOT/".lake/packages")
    ap.add_argument("--lean", default="lean",
                    help="prefer direct Lean v4.36.0 executable")
    ap.add_argument("--plan", action="store_true")
    args = ap.parse_args()
    require(not (args.output and args.out), "choose one output location")
    out = (args.out or args.output or ROOT/".replay-v2-checked").resolve()
    packages_root = args.packages_root.expanduser().resolve()
    require(out != ROOT and out != packages_root, "output must be isolated")
    require((ROOT/"lean-toolchain").read_text().strip() == EXPECTED_TOOLCHAIN,
            "wrong toolchain lock")
    lock = json.loads((ROOT/"lake-manifest.json").read_text())
    pins = {p["name"]:p["rev"] for p in lock["packages"]}
    require(len(pins) == len(lock["packages"]) == 9, "unexpected package count")
    require(pins.get("mathlib") == EXPECTED_MATHLIB, "wrong Mathlib lock")
    lean = resolve_lean(args.lean)
    libs = []
    for name, rev in pins.items():
        q = packages_root/name
        require(q.is_dir(), f"missing pinned checkout {q}")
        require(git(q,"rev-parse","HEAD") == rev, f"pin mismatch {name}")
        require(not git(q,"status","--porcelain","--untracked-files=no"),
                f"tracked dependency source modified: {name}")
        lib = q/".lake/build/lib/lean"
        # Cli is a Lake tooling dependency, not required by paper-source
        # imports. Other proof dependencies must have their built libraries.
        if lib.is_dir():
            libs.append(lib.resolve())
        else:
            require(name == "Cli", f"missing cache library {name}")
        say("PIN", name, rev)
    require(not out.exists() or (out.is_dir() and not any(out.iterdir())),
            "replay output must be new and empty")
    require(not any(out == lib or lib in out.parents or out in lib.parents
                    for lib in libs), "output overlaps pinned cache")
    require(not any((ROOT/d) in out.parents or out == ROOT/d for d in LOCAL_ROOTS),
            "output overlaps proof source")
    modules, order, required = source_plan(lean, libs)
    prehash = {m:digest(p) for m,p in modules.items()}
    config = {f:digest(ROOT/f) for f in ("lean-toolchain","lake-manifest.json")}
    if args.plan:
        say("STATIC PREFLIGHT ONLY: no Lean process, no build certificate.")
        return
    out.mkdir(parents=True, exist_ok=True)
    # Isolate all local proof artifact paths. No author project .lake/build
    # or inherited LEAN_PATH is used.
    env = dict(os.environ)
    for k in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN4_SYSROOT"):
        env.pop(k, None)
    env["LEAN_PATH"] = os.pathsep.join(map(str,[out]+libs))
    env["LEAN_NUM_THREADS"] = "1"
    version = subprocess.check_output([str(lean),"--version"],text=True,env=env)
    require("version 4.36.0" in version, f"wrong executable: {version}")
    say(version.strip())
    for i,m in enumerate(order,1):
        p = modules[m]
        artifact = out/p.relative_to(ROOT).with_suffix(".olean")
        artifact.parent.mkdir(parents=True,exist_ok=True)
        started = time.monotonic()
        log = subprocess.run([str(lean),"-j1","--root="+str(ROOT),"-o",
                              str(artifact),str(p)],env=env,cwd=out,
                              text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if log.stdout:
            say(log.stdout.rstrip())
        require(log.returncode == 0, f"Lean failed in {m}: {log.returncode}")
        require(artifact.is_file(), f"missing emitted artifact {m}")
        require(not re.search(r"uses? 'sorry'|declaration uses sorry",log.stdout,re.I),
                f"sorry warning in {m}")
        say(f"[{i}/{len(order)}] PASS {m} {time.monotonic()-started:.2f}s SHA256_SOURCE={prehash[m]}")
    # Fresh audit query outside source tree, using only the just-built
    # artifacts and pinned dependencies. One direct query per declaration.
    audit_src = out/"ReplayAudit.lean"
    audit_src.write_text("import PaperV2\n" +
                         "\n".join("#print axioms "+n for n in sorted(required))+"\n")
    audit = subprocess.run([str(lean),"-j1","--root="+str(out),str(audit_src)],
                           env=env,cwd=out,text=True,capture_output=True)
    say(audit.stdout.rstrip())
    if audit.stderr: say(audit.stderr.rstrip())
    require(audit.returncode == 0,"direct axiom query failed")
    rx = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
    reports = rx.findall(audit.stdout)
    require(Counter(n for n,_ in reports) == Counter(required),
            f"missing, extra or repeated audit report: {reports}")
    for n,a in reports:
        used = {x.strip() for x in a.split(",") if x.strip()}
        require(used <= ALLOWED_AXIOMS,f"nonstandard axiom in {n}: {used}")
    require(all(digest(p)==prehash[m] for m,p in modules.items()),
            "source changed during replay")
    require(all(digest(ROOT/f)==h for f,h in config.items()),
            "dependency lock changed during replay")
    for name,rev in pins.items():
        q=packages_root/name
        require(git(q,"rev-parse","HEAD")==rev and
                not git(q,"status","--porcelain","--untracked-files=no"),
                f"dependency pin/source changed in replay: {name}")
    say(f"PASS all {len(order)} local source modules, {len(reports)} uniquely named direct standard-axiom checks; 15 manuscript-numbered environments.")

if __name__ == "__main__":
    main()
