"""Check the correspondence of the distributed statements, manuscript and proof record."""
from hashlib import sha256
import json
from pathlib import Path
import re

TOP = Path(__file__).resolve().parents[1]
LEAN = TOP / "lean"
TEX = TOP / "paper/main.tex"
PDF = TOP / "paper/04-arithmeticity.pdf"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    return path.read_text(encoding="utf-8")


def check():
    manuscript = read(TEX)
    start = read(LEAN / "review/manuscript-statements.tex").strip()
    require(manuscript.count(start) == 1, "The complete opening statements must match")
    require(manuscript.count(r"\def\IVAuthor{wingsyuyi-satori}") == 1,
            "Check the manuscript byline")
    require(r"\input{" not in manuscript and r"\include{" not in manuscript,
            "The manuscript should remain a single file")
    names = re.findall(r"\\label\{([^{}]+)\}", manuscript)
    refs = set(re.findall(r"\\(?:ref|eqref|pageref)\{([^{}]+)\}", manuscript))
    require(len(names) == len(set(names)) and not (refs - set(names)),
            "Duplicate label or unresolved cross-reference")
    bib = re.findall(r"\\bibitem\{([^{}]+)\}", manuscript)
    used = {key.strip() for group in re.findall(
        r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", manuscript) for key in group.split(",")}
    require(len(bib) == len(set(bib)) and set(bib) == used,
            "Duplicate, missing or unused citation")
    require({"thm:main", "thm:dense", "growth:slab", "growth:real", "flat:lie",
             "growth:joint", "mom:bounds", "sc:density", "ret:return", "sm:conclusion",
             "den:canonical", "sec:scope"} <= set(names), "Review the proof map")
    pdf = PDF.read_bytes()
    require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"),
            "Invalid PDF wrapper")
    sums = {name: digest for digest, name in
            (line.split("  ", 1) for line in read(TOP.parent / "SHA256SUMS").splitlines())}
    for path in (TEX, PDF):
        data = path.read_bytes()
        if path == TEX:
            data = data.replace(b"\r\n", b"\n")
        key = path.relative_to(TOP.parent).as_posix()
        require(sums.get(key) == sha256(data).hexdigest(), f"Manifest mismatch: {key}")
    cfg = json.loads(read(LEAN / "comparator.json"))
    roots = cfg["theorem_names"]
    proof = json.loads(read(LEAN / "audit/exports.json"))
    require(set(roots) == set(proof["Solution"]["compared_theorems"])
            == set(proof["Challenge"]["compared_theorems"]) and len(roots) == 4,
            "Distribution and recorded comparison disagree")
    require(set(cfg["permitted_axioms"]) == set(proof["Solution"]["all_axioms"])
            == {"Classical.choice", "propext", "Quot.sound"},
            "Review the permitted axioms")
    for name in roots:
        code = name.rsplit(".", 1)[1].replace("_", r"\_")
        require(r"\code{" + code + "}" in manuscript,
                f"Missing comparison declaration in the paper: {name}")
    for path in [TOP / "README.md", LEAN / "README.md", LEAN / "PROOF.md",
                 LEAN / "audit/README.md", LEAN / "provenance/README.md"]:
        for url in re.findall(r"\]\(([^)]+)\)", read(path)):
            if url.startswith(("https://", "#")):
                continue
            filename, _, anchor = url.partition("#")
            target = (path.parent / filename).resolve()
            require(target.is_relative_to(TOP.parent) and target.exists(),
                    f"Broken link in {path.name}: {url}")
            if anchor.startswith("L"):
                m = re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor)
                require(m and 1 <= int(m[1]) <= int(m[2] or m[1]) <= len(read(target).splitlines()),
                        f"Invalid line link: {url}")
    print("Both theorem statements match the paper verbatim.")
    print(f"Checked {len(names)} labels, {len(used)} references, four targets and both file hashes.")


if __name__ == "__main__":
    check()
