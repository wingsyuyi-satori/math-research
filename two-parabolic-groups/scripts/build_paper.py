"""Build the monograph, the four articles and the focused note with pdfLaTeX."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "tmp" / "pdfs"
OUT = ROOT / "output" / "pdf"
PAPERS = {
    "freeness": "01-freeness",
    "laws": "02-uniform-relations",
    "relators": "03-short-relations",
    "arithmeticity": "04-arithmeticity",
}
NAMES = {"main": "lu-extensions", "note": "smilga-arithmeticity", **PAPERS}


def expanded(stem, *, include_bib=False):
    def expand(match):
        name = match[1]
        if name.startswith("tmp/pdfs/refs-"):
            if not include_bib:
                return ""
            return (ROOT / (name + ".tex")).read_text(encoding="utf-8").rstrip()
        return expanded(name, include_bib=include_bib).rstrip()

    text = (ROOT / "paper" / f"{stem}.tex").read_text(encoding="utf-8")
    return re.sub(r"\\input\{([\w/-]+)\}", expand, text)


def bibliography(stem):
    keys = set()
    for names in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", expanded(stem)):
        keys.update(key.strip() for key in names.split(","))
    src = expanded("references")
    if stem == "laws":
        # The three references fit directly after the verification paragraph.
        src = src.replace(r"\clearpage", r"\par\bigskip", 1).replace(r"\markboth{References}{}", "")
    if stem == "relators":
        end = r"\end{thebibliography}"
        src = src.replace(end, expanded("boundary-bib") + "\n" + end)
    first, last = src.index(r"\bibitem"), src.index(r"\end{thebibliography}")
    entries = re.split(r"(?=\\bibitem\{)", src[first:last])
    body = []
    for entry in entries:
        if not entry.strip():
            continue
        key = re.match(r"\\bibitem\{([^}]+)\}", entry)[1]
        if key in keys:
            body.append(entry.rstrip() + "\n\n")
            keys.remove(key)
    if keys or not body:
        raise ValueError(f"Missing references in {stem}: {keys}")
    refs = src[:first] + "".join(body) + src[last:]
    (WORK / f"refs-{stem}.tex").write_text(refs, encoding="utf-8", newline="\n")


def build(stem):
    WORK.mkdir(parents=True, exist_ok=True)
    OUT.mkdir(parents=True, exist_ok=True)
    source = ROOT / "paper" / f"{stem}.tex"
    if stem in PAPERS:
        bibliography(stem)
        # Build the exact single-file source distributed in the Hexagon ZIP.
        source = WORK / f"{stem}.tex"
        source.write_text(expanded(stem, include_bib=True).rstrip() + "\n",
                          encoding="utf-8", newline="\n")
    env = os.environ.copy()
    env["TEXINPUTS"] = "./paper" + os.pathsep + env.get("TEXINPUTS", "")
    env["SOURCE_DATE_EPOCH"] = "1797120000"
    command = [
        "pdflatex", "-no-shell-escape", "-file-line-error", "-interaction=nonstopmode",
        "-halt-on-error", "-output-directory=tmp/pdfs", source.relative_to(ROOT).as_posix(),
    ]
    for number in range(1, 4):
        print(f"{stem} pass {number}", flush=True)
        proc = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if proc.returncode:
            print(proc.stdout.decode(errors="replace")[-2800:])
            raise SystemExit(f"pdfLaTeX failed for {stem}")
    log = (WORK / f"{stem}.log").read_text(encoding="utf-8", errors="replace")
    problems = re.findall(
        r"^.*(?:Overfull \\[hv]box|LaTeX Warning:|Package \w+ Warning:|"
        r"Missing character:|undefined references|multiply defined).*$", log, re.M)
    if problems:
        raise SystemExit("\n".join(problems))
    dst = OUT / (NAMES[stem] + ".pdf")
    shutil.copyfile(WORK / f"{stem}.pdf", dst)
    print(f"{dst.relative_to(ROOT).as_posix()}  {dst.stat().st_size:,} bytes")
    print(f"SHA256 {hashlib.sha256(dst.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("document", nargs="?", choices=[*NAMES, "all"], default="all")
    arg = parser.parse_args().document
    for name in NAMES if arg == "all" else [arg]:
        build(name)
