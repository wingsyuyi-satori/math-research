"""Check the Paper II pins, statement links, and local verification records."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
sys.path.insert(0, str(LEAN))
import verify


def read(path):
    return path.read_text(encoding="utf-8")


def check_pins():
    require = verify.require
    require(read(LEAN / "lean-toolchain").strip() == "leanprover/lean4:v4.35.0", "Lean pin changed")
    config = read(LEAN / "lakefile.toml")
    require('defaultTargets = ["CheckVolumeTwo"]' in config, "Unexpected default target")
    require('rev = "v4.35.0"' in config, "Unexpected mathlib version")
    packages = json.loads(read(LEAN / "lake-manifest.json"))["packages"]
    lib, = [p for p in packages if p["name"] == "mathlib"]
    require(lib["rev"] == "56a005855ea17e0b0958f73ec801ae140b0a1679", "Unexpected mathlib revision")
    require(all(p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"]) for p in packages),
            "Dependency without a pinned Git revision")


def check_records():
    require = verify.require
    review = read(LEAN / "CheckVolumeTwo.lean")
    require(len(set(verify.TARGETS)) == len(verify.TARGETS) == 241, "Unexpected target count")
    for command in ["#check", "#print axioms"]:
        names = re.findall(r"^" + command + r" ([\w.]+)$", review, re.M)
        require(names == verify.TARGETS, f"Unexpected targets for {command}")
    log = read(ROOT / "verification/local-audit.txt")
    reports = re.findall(r"'([\w.]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", log)
    require([r[0] for r in reports] == verify.TARGETS, "Local audit targets changed")
    require(verify.ALLOWED == {"propext", "Classical.choice", "Quot.sound"}, "Axiom policy changed")
    for name, data in reports:
        used = {x.strip() for x in data.split(",")} if data else set()
        require(used <= verify.ALLOWED, f"Unexpected axioms for {name}")
    record = json.loads(read(ROOT / "verification/local-replay.json"))
    require(record["entry"] == "CheckVolumeTwo" and record["targets"] == verify.TARGETS,
            "Wrong export targets")
    require(set(record["axioms"]) == verify.ALLOWED, "Unexpected axioms in local record")
    names = ["leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda_bin", "con-ron", "con-leche"]
    require(record["checks"] == dict.fromkeys(names, "passed"), "Incomplete replay record")


def check_links():
    require = verify.require
    tex = read(ROOT / "paper/main.tex").splitlines()
    audit = read(LEAN / "CheckVolumeTwo.lean").splitlines()
    log = read(ROOT / "verification/local-audit.txt").splitlines()
    pattern = r"\\begin\{(theorem|lemma|proposition|corollary|remark)\}"
    expected = [(i, match[1]) for i, line in enumerate(tex, 1)
                if (match := re.search(pattern, line))]
    require(len(expected) == 24 and sum(k == "remark" for _, k in expected) == 2,
            "Review manuscript coverage")
    rows = [row for row in read(ROOT / "THEOREMS.md").splitlines() if row.startswith("| [")]
    require(len(rows) == len(expected), "Missing index rows")
    targets = set()
    for row, (i, kind) in zip(rows, expected):
        link = re.match(r"\| \[(\w+) ([0-9.]+)\]\(paper/main.tex#L(\d+)-L(\d+)\)", row)
        require(link and link[1].lower() == kind and int(link[3]) == i, f"Stale statement at {i}")
        require(f"\\end{{{kind}}}" in tex[int(link[4])-1], f"Stale end for {link[2]}")
        links = re.findall(
            r"\[`([\w.]+)`\]\(lean/CheckVolumeTwo\.lean#L(\d+)-L(\d+)\) "
            r"\(\[type\]\(verification/local-audit\.txt#L(\d+)-L(\d+)\)\)", row)
        require(links and len(links) == row.count("([type]"), f"Check the links for {link[2]}")
        for title, a, b, c, d in links:
            name = audit[int(a)-1].removeprefix("#check ")
            require(name in verify.TARGETS and name.removeprefix("PaperII.") == title, title)
            require(audit[int(b)-1] == "#print axioms " + name, f"Wrong axiom line for {name}")
            require(log[int(c)-1].startswith((name + " ", name + ".{")), f"Wrong type for {name}")
            require(log[int(d)-1].startswith("'" + name + "' "), f"Wrong audit record for {name}")
            targets.add(name)
    print(f"Checked 22 results and 2 remarks referencing {len(targets)} distinct audit entries.")


if __name__ == "__main__":
    check_pins()
    check_records()
    check_links()
    print("Project pins and records agree for 241 declarations.")
