"""Cross-check paper sources, release archives and theorem links using only Python."""

from pathlib import Path
import json
import re
import zipfile

from build_paper import ROOT, WORK, NAMES, PAPERS, bibliography, expanded

REPO = ROOT.parent
REF = "https://github.com/wingsyuyi-satori/math-research/blob/v1.0.0/"


def require(condition, error):
    if not condition:
        raise SystemExit(error)


def check_article(name, base):
    bibliography(name)
    expected = expanded(name, include_bib=True).rstrip() + "\n"
    require(not re.search(r"\\(?:input|include|includegraphics|write18|openin|openout)\b",
                          expected), f"Unresolved TeX input in {base}")
    path = ROOT / "output" / "hexagon" / f"{base}-v1.0.0.zip"
    with zipfile.ZipFile(path) as z:
        require(z.namelist() == ["main.tex"], f"Unexpected upload content in {base}")
        require(z.read("main.tex") == expected.encode("utf-8"), f"Source mismatch in {base}")
    print(f"Verified standalone source for {base}.")


def check_links(md):
    count = 0
    for url in re.findall(r"\]\(([^)]+)\)", md.read_text(encoding="utf-8")):
        parent = md.parent
        if url.startswith(REF):
            parent = REPO
            url = url[len(REF):]
        elif url.startswith(("https://", "#")):
            continue
        filename, _, anchor = url.partition("#")
        file = (parent / filename).resolve()
        require(file.is_relative_to(REPO) and file.exists(),
                f"Missing local link {url!r} in {md.relative_to(REPO)}")
        if anchor.startswith("L"):
            match = re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor)
            require(match is not None, f"Invalid line anchor {anchor}")
            end = len(file.read_text(encoding="utf-8").splitlines())
            require(1 <= int(match[1]) <= int(match[2] or match[1]) <= end,
                    f"Out-of-range lines in {url}")
        count += 1
    return count


def check_imports():
    """Check the simple single-module import syntax used in this release."""
    from check_archive import parse
    manifest = parse((REPO / "SHA256SUMS").read_text(encoding="utf-8"))
    prefix = ROOT.name + "/"
    modules = {key[len(prefix):-5].replace("/", "."): REPO / key
               for key in manifest if key.startswith(prefix) and key.endswith(".lean")}
    require(len(modules) == len({m.casefold() for m in modules}), "Module name case collision")
    questions = {f"Palomar.{t}.Challenge" for t in ("Freeness", "Laws", "Relators", "Arithmeticity")}
    solutions = {q.removesuffix("Challenge") + "Solution" for q in questions}
    require(questions | solutions | {"Statement", "Audit"} <= modules.keys(),
            "The manifest omits a formal interface")
    graph = {}
    for name, path in modules.items():
        source = path.read_text(encoding="utf-8")
        local = []
        for row in source.splitlines():
            if not re.match(r"^\s*(?:public\s+)?import\s+", row):
                continue
            match = re.fullmatch(r"\s*(?:public\s+)?import\s+(?:all\s+)?(\S+)\s*(?:--.*)?", row)
            require(match is not None, f"Check import syntax in {name}: {row}")
            target = match[1]
            if target.startswith("Mathlib."):
                continue
            require(target in modules, f"Unknown project import {target} in {name}")
            local.append(target)
        graph[name] = local
    for name in questions | {"Statement"}:
        require(not graph[name], f"Project dependency in {name}")
    seen = set()
    todo = ["Audit"]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        todo.extend(graph[name])
    require(not (seen & questions), "A Challenge entered the Audit import graph")
    require(solutions | {"Statement"} <= seen, "An audited interface is unreachable")
    print(f"Checked {sum(map(len, graph.values()))} project imports in {len(modules)} modules. "
          f"Audit reaches {len(seen)} modules and no Challenge.")


def check_index():
    lines = (ROOT / "Statement.lean").read_text(encoding="utf-8").splitlines()
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    index = (ROOT / "verification/THEOREMS.md").read_text(encoding="utf-8")
    n = 0
    for path in sorted((ROOT / "Palomar").glob("*/comparator.json")):
        sol = path.with_name("Solution.lean")
        code = sol.read_text(encoding="utf-8").splitlines()
        for name in json.loads(path.read_bytes())["theorem_names"]:
            short = name.removeprefix("Audit.")
            require(f"`{short}`" in readme, f"Missing README name for {name}")
            source = next(i for i, line in enumerate(lines, 1)
                          if line.startswith((f"def {short} : Prop :=", f"def Statement.{short} : Prop :=")))
            proof = next(i for i, line in enumerate(code, 1)
                         if line.startswith(f"theorem {short} : Statement.{short} :="))
            row = [line for line in index.splitlines()
                   if f"[\x60{name}\x60]" in line]
            require(len(row) == 1 and f"Statement.lean#L{source}-" in row[0]
                    and f"{sol.relative_to(ROOT).as_posix()}#L{proof})" in row[0],
                    f"Theorem index needs an update for {name}")
            n += 1
    require(n == 26, f"Expected exactly 26 target links, found {n}")
    print(f"Matched the {n} definition and proof links to their source lines.")


def main():
    WORK.mkdir(exist_ok=True, parents=True)
    for name, base in PAPERS.items():
        check_article(name, base)
    for pdf in [*NAMES.values(), "lu-extensions-zh"]:
        data = (ROOT / "output" / "pdf" / f"{pdf}.pdf").read_bytes()
        require(data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF"),
                f"Missing PDF header or trailer in {pdf}")
    check_index()
    check_imports()
    docs = [REPO / "README.md", *ROOT.glob("*.md"), *ROOT.glob("*/README.md"),
            *(ROOT / "verification").glob("*.md")]
    print(f"Checked {sum(check_links(path) for path in docs)} local document and source links.")


if __name__ == "__main__":
    main()
