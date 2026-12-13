"""Build self-contained pdfLaTeX submissions. Test each ZIP outside the source tree."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import zipfile

from build_paper import PAPERS, ROOT, WORK, OUT, bibliography, expanded


def run(cmd, cwd, env):
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          cwd=cwd, env=env)
    if proc.returncode:
        raise SystemExit(proc.stdout.decode(errors="replace")[-2800:])
    return proc.stdout


def package(paper):
    stem = PAPERS[paper]
    WORK.mkdir(parents=True, exist_ok=True)
    bibliography(paper)
    text = expanded(paper, include_bib=True).rstrip() + "\n"
    if re.search(r"\\(?:input|include|includegraphics|write18|openin|openout)\b", text):
        raise SystemExit(f"Unresolved input or external operation in {stem}")
    if text.count(r"\begin{document}") != 1 or text.count(r"\end{document}") != 1:
        raise SystemExit(f"Expected a single standalone document in {stem}")
    outputs = ROOT / "output" / "hexagon"
    outputs.mkdir(exist_ok=True, parents=True)
    dst = outputs / f"{stem}-v1.0.0.zip"
    entry = zipfile.ZipInfo("main.tex", date_time=(2026, 12, 13, 0, 0, 0))
    entry.compress_type = zipfile.ZIP_DEFLATED
    entry.create_system = 3
    entry.external_attr = 0o100644 << 16
    with zipfile.ZipFile(dst, "w") as z:
        z.writestr(entry, text.encode("utf-8"))
    env = os.environ.copy()
    for key in ("TEXINPUTS", "TEXMFOUTPUT", "TEXMFHOME", "BIBINPUTS"):
        env.pop(key, None)
    env["SOURCE_DATE_EPOCH"] = "1797120000"
    with TemporaryDirectory(prefix="hexagon-") as temp:
        path = Path(temp)
        with zipfile.ZipFile(dst) as z:
            if z.namelist() != ["main.tex"] or z.testzip() is not None:
                raise SystemExit("Archive must contain only main.tex")
            z.extract("main.tex", path)
        for _ in range(3):
            run(["pdflatex", "-no-shell-escape", "-halt-on-error", "-file-line-error",
                 "-interaction=nonstopmode", "main.tex"], path, env)
        log = (path / "main.log").read_text(encoding="utf-8", errors="replace")
        problems = re.findall(
            r"^.*(?:Overfull \\[hv]box|LaTeX Warning:|Package \w+ Warning:|"
            r"Missing character:|undefined references|multiply defined).*$", log, re.M)
        if problems:
            raise SystemExit("\n".join(problems))

        def rendered(pdf):
            return run(["pdftotext", "-layout", "-enc", "UTF-8", str(pdf), "-"], path, env)

        actual = rendered(path / "main.pdf")
        expected = rendered(OUT / f"{stem}.pdf")
        if not expected or actual != expected:
            a, b = actual.split(b"\f"), expected.split(b"\f")
            mismatch = [i for i, (x, y) in enumerate(zip(a, b), 1) if x != y]
            raise SystemExit(f"{stem}: text mismatch pages {mismatch}, lengths {len(a)} and {len(b)}")
        pages = actual.count(b"\f")
    print(f"{dst.relative_to(ROOT).as_posix()}  main.tex  {pages} pages  matching PDF text")
    print(f"SHA256 {hashlib.sha256(dst.read_bytes()).hexdigest()}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=[*PAPERS, "all"], nargs="?", default="all")
    chosen = parser.parse_args().paper
    for name in PAPERS if chosen == "all" else [chosen]:
        package(name)
