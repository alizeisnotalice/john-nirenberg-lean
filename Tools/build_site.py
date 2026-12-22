"""Build the Pages site from the Lean index and the compiled proof blueprint."""

import json
import os
import re
import shutil
import subprocess
from html import escape
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "_build"
REPO = "https://github.com/alizeisnotalice/john-nirenberg-lean"
REF = os.environ.get("GITHUB_SHA", "main")
BLUEPRINT = ROOT / "blueprint"


def declarations():
    """Read source-line ranges emitted by Lean for this exact build."""
    names = {}
    modules = [ROOT / "JohnNirenberg.lean"]
    for folder in ("JohnNirenberg", "JohnNirenbergStatement"):
        modules.extend(sorted((ROOT / folder).rglob("*.lean")))
    for source in modules:
        path = source.relative_to(ROOT)
        index = ROOT / ".lake/build/lib/lean" / path.with_suffix(".ilean")
        data = json.loads(index.read_text(encoding="utf-8"))
        for name, loc in data["decls"].items():
            if not name.startswith(("JohnNirenberg.", "JohnNirenbergStatement.")):
                continue
            if name in names:
                raise ValueError(f"Ambiguous name {name}")
            names[name] = (path.as_posix(), loc[4] + 1, loc[2] + 1)
    return names


def check_blueprint(names):
    refs = (BLUEPRINT / "lean_decls").read_text(encoding="utf-8").splitlines()
    if not refs or set(refs) - names.keys():
        raise ValueError(f"Missing blueprint references: {set(refs) - names.keys()}")
    program = "import JohnNirenbergStatement.Solution\n"
    program += "".join(f"#check @{name}\n" for name in refs)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=program,
                            text=True, cwd=ROOT, stdout=subprocess.PIPE)
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    print(f"Lean checked {len(refs)} blueprint references.")


def render(template, target, **values):
    contents = (ROOT / "website" / template).read_text(encoding="utf-8")
    for key, value in dict(REPO=REPO, REF=REF, **values).items():
        contents = contents.replace(f"@{key}@", value)
    path = SITE / target
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(contents, encoding="utf-8")


def render_index(names):
    rows = []
    for name, (source, start, end) in sorted(names.items()):
        url = f"{REPO}/blob/{REF}/{source}#L{start}-L{end}"
        label = f"{Path(source).name}:{start}"
        rows.append(f'<a id="decl-{escape(name)}" href="{escape(url)}">'
                    f'<span>{escape(name)}</span> <small>{escape(label)}</small></a>')
    for target, home in [("docs/index.html", "../"), ("docs/find/index.html", "../../")]:
        render("declarations.html", target, HOME=home, ROWS="\n".join(rows))
    print(f"Indexed {len(names)} Lean declarations.")


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.targets = []
        self.ids = set()

    def handle_starttag(self, tag, attrs):
        props = dict(attrs)
        if props.get("id"):
            self.ids.add(props["id"])
        for key in ("href", "src"):
            if props.get(key):
                self.targets.append(props[key])


def check_links():
    pages = {}
    for file in SITE.rglob("*.html"):
        parser = Links()
        parser.feed(file.read_text(encoding="utf-8"))
        pages[file] = parser
    for file, links in pages.items():
        for url in links.targets:
            link = urlsplit(url)
            if link.netloc or link.scheme:
                continue
            target = file.parent / unquote(link.path) if link.path else file
            target = Path(os.path.normpath(target))
            if target.is_dir():
                target /= "index.html"
            if not target.is_file() or not target.is_relative_to(SITE):
                raise ValueError(f"Broken local link in {file.name}: {url}")
            if link.fragment and target in pages and unquote(link.fragment) not in pages[target].ids:
                raise ValueError(f"Broken fragment in {file.name}: {url}")
    print(f"Checked links in {len(pages)} pages.")


def main():
    if not re.fullmatch(r"main|[a-f0-9]{40}", REF):
        raise ValueError("Invalid revision")
    names = declarations()
    check_blueprint(names)
    SITE.mkdir(exist_ok=True)
    shutil.copytree(BLUEPRINT / "web", SITE / "blueprint", dirs_exist_ok=True)
    shutil.copyfile(BLUEPRINT / "print/print.pdf", SITE / "blueprint.pdf")
    shutil.copyfile(ROOT / "website/style.css", SITE / "style.css")
    render("index.html", "index.html")
    render_index(names)
    check_links()


if __name__ == "__main__":
    main()
