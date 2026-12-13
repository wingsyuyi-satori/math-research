"""Audit the built library. Run with lake env python verify.py [--kernels]."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tempfile
from collections import Counter

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".lake" / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "Audit.kimKoberda",
    "Audit.rational",
    "Audit.kernel",
    "Audit.continuants",
    "Audit.splitLaw",
    "Audit.polynomialLaw",
    "Audit.oneParabolic",
    "Audit.yaari",
    "Audit.lengthWindow",
    "Audit.discreteFree",
    "Audit.discreteVirtuallyFree",
    "Audit.cuspGap",
    "Audit.atlas22",
    "Audit.squareTranslation",
    "Audit.integralTarget",
    "Audit.fractional22",
    "Audit.denominatorLifting",
    "Audit.allShifts",
    "Audit.prescribedTarget",
    "Audit.denominator22",
    "Audit.innerSpectrum",
    "Audit.exactEven",
    "Audit.shortestShift",
    "Audit.shortestZero",
    "Audit.shortestDegree",
    "Audit.parabolicReduction",
    "LU.Arithmetic.shift_normalizes",
    "LU.Arithmetic.exchange_mem",
    "LU.Arithmetic.conjugate_reciprocal",
    "LU.Bridge.target_value",
    "LU.Bridge.group_multiple",
    "LU.Bridge.entry_shift",
    "LU.Bridge.pull",
    "LU.Bridge.common",
    "LU.Bridge.finite_test",
    "LU.Bridge.cover",
    "LU.Bridge.small_input",
    "LU.Bridge.terminal",
    "LU.Bridge.near",
    "LU.Bridge.in_band",
    "LU.Bridge.whole_interval",
    "LU.Bridge.reduction",
    "LU.Bridge.presentation",
    "LU.Bridge.lower_normalizes",
    "LU.Bridge.target_iff",
    "LU.Squares.root_iff",
    "LU.Squares.degrees_eq",
    "LU.Squares.minimum_degree",
    "LU.Squares.Sieve.certified",
    "LU.Squares.Sieve.small_abs",
    "LU.Squares.Prefix.no_prefix",
    "LU.Squares.zeroFive.prod",
    "LU.Squares.five_finite",
    "LU.Squares.reduceFive",
    "LU.Squares.excludeSum",
    "LU.Squares.excludeAsym",
    "LU.Squares.five_large",
    "LU.Squares.excludeFive",
    "LU.Squares.excludeThree",
    "LU.Squares.exclude_even",
    "LU.Squares.clear_three",
    "LU.Squares.clear_five",
    "LU.Squares.zeroLengths_neg",
    "LU.Squares.upper_bound",
    "LU.Squares.lower_bound",
    "LU.Squares.minimum",
    "LU.Arithmetic.shiftLengths_neg",
    "LU.Arithmetic.squareCost_mem",
    "LU.Arithmetic.trim_length",
    "LU.Arithmetic.five_fraction",
    "LU.Arithmetic.shiftLength_lower",
    "LU.Arithmetic.no_unit_fraction",
    "LU.Arithmetic.no_large_fraction",
    "LU.Arithmetic.no_small_fraction",
    "LU.Arithmetic.five_excluded",
    "LU.Arithmetic.square_minimum",
    "LU.Arithmetic.exchange_shift",
    "LU.Arithmetic.reciprocal_shift",
    "LU.Arithmetic.divide_shift",
    "LU.Arithmetic.powered_shift",
    "LU.Arithmetic.choose_powers",
    "LU.Arithmetic.bezout_shift",
    "LU.Arithmetic.divisor_shift",
    "LU.Arithmetic.change_prime",
    "LU.Arithmetic.transport",
    "LU.Arithmetic.solve_target",
    "LU.Arithmetic.prime_of_fractional",
    "LU.Arithmetic.fractional_of_reciprocal",
    "LU.Arithmetic.lifting",
    "LU.Arithmetic.signed_lifting",
    "LU.Arithmetic.prescribed_target",
    "LU.Arithmetic.local_shifts",
    "LU.Arithmetic.fixed_entry",
    "LU.Arithmetic.denominator22",
    "LU.Arithmetic.as_alt",
    "LU.Arithmetic.normalized_shift",
    "LU.Arithmetic.even_entry",
    "LU.Arithmetic.normalized_values",
    "LU.Arithmetic.inner_spectrum",
    "LU.Arithmetic.inner_spectrum_long",
    "LU.Arithmetic.exact_even",
    "LU.Arithmetic.even_identity",
    "LU.Arithmetic.odd_identity",
    "LU.Arithmetic.square_translation",
    "LU.Arithmetic.change_prime_identity",
    "LU.Arithmetic.integral_target",
    "LU.Continuant.useful_strong",
    "LU.Arithmetic.alt_mem",
    "LU.Arithmetic.fractional_of_triangular",
    "LU.Arithmetic.fractional_of_zero",
    "LU.Arithmetic.fractional22",
    "LU.Parabolic.marked_of_free",
    "LU.Parabolic.free_gap",
    "LU.Parabolic.free_gap_at_upper",
    "LU.Parabolic.centralizer_cyclic",
    "LU.Parabolic.centralizer_powers",
    "LU.Parabolic.unipotent_separation",
    "LU.Parabolic.discrete_of_free",
    "LU.Parabolic.commutator_trace",
    "LU.Parabolic.commutator_gap",
    "LU.Parabolic.discrete_of_virtually_free",
    "LU.Continuant.integralPair_eq",
    "LU.Continuant.zeroCheck_spec",
    "LU.Continuant.zeroCheck_root",
    "LU.Continuant.matrixCheck_spec",
    "LU.Continuant.useful_spec",
    "LU.Continuant.full_range22",
    "LU.Continuant.verified22",
    "LU.Continuant.sample_check_spec",
    "LU.Continuant.atlas22",
    "LU.Parabolic.two_shears",
    "LU.Parabolic.conjugate_test",
    "LU.Parabolic.marked_conjugate",
    "LU.Parabolic.small_return",
    "LU.Parabolic.elliptic",
    "LU.Parabolic.standard_iff",
    "LU.Parabolic.free_strip",
    "LU.Parabolic.criterion",
    "LU.Parabolic.finite_test",
    "LU.Parabolic.test_iff",
    "LU.Parabolic.yaari",
    "LU.Continuant.full_range13",
    "LU.Continuant.verified13",
    "LU.Continuant.roots13",
    "LU.Continuant.printed33",
    "LU.Uniform.coeff_det",
    "LU.Uniform.pair_iff_universal",
    "LU.Uniform.universal_iff_coeffs",
    "LU.Uniform.lift_linear",
    "LU.Uniform.polynomial_linear",
    "LU.Uniform.coeff_gap_square",
    "LU.Uniform.polynomial_syllables",
    "LU.Uniform.polynomial_lower",
    "LU.Uniform.sharp_at_X",
    "LU.Uniform.endpoint_lower",
    "LU.Uniform.length_lower",
    "LU.Uniform.length_window",
    "LU.Relative.seed_table",
    "LU.Relative.zero_table",
    "LU.Relative.table_step",
    "LU.Relative.superexponential_tables",
    "LU.Relative.superexponential_words",
    "LU.Relative.superexponential",
    "LU.Relative.rational_relation",
    "LU.Relative.rational_kernel",
    "LU.Relative.rational_matrices",
    "LU.Relative.kim_koberda",
    "LU.Relative.explicit_kernel",
    "LU.Relative.eventual_growth",
    "LU.Relative.commensurated_growth",
    "LU.Relative.infinite_slice",
    "LU.Continuant.eval_pair",
    "LU.Continuant.extract_valid",
    "LU.Continuant.K_degree",
    "LU.Continuant.rational_root_iff",
    "LU.Continuant.rational_test_iff",
    "LU.Continuant.root_bound",
    "LU.Continuant.syllable_bound",
    "LU.Continuant.syllable_gap",
    "LU.Continuant.syllables_four_sub_inv_sq",
    "LU.Continuant.exists_long_relation",
    "LU.Continuant.sharp_at_three",
    "LU.Continuant.witness_spec",
    "LU.Continuant.witness_minimal",
    "LU.Continuant.witness_root",
    "LU.Continuant.check5",
    "LU.Continuant.check11",
    "LU.Continuant.degree_eleven",
    "LU.Continuant.check15",
    "LU.Simultaneous.simultaneous_relation",
    "LU.Simultaneous.fold_identity",
    "LU.Simultaneous.boost_dvd",
    "LU.Simultaneous.boost_prev_dvd",
    "LU.Simultaneous.simultaneous_multiplicity",
    "LU.Simultaneous.simultaneous_matrix_product",
    "LU.Simultaneous.certificate_multiple",
    "LU.Simultaneous.certificate_orders",
    "LU.Simultaneous.joint_certificate",
    "LU.Simultaneous.symbolic_tower_step",
    "LU.Simultaneous.double_order",
    "LU.Simultaneous.linear_multiplicity",
    "LU.Uniform.normal_form",
    "LU.Uniform.linear_dvd",
    "LU.Uniform.square_zero_law",
    "LU.Uniform.square_zero_iff",
    "LU.Uniform.int_irred_dvd",
    "LU.Uniform.polynomial_congruence",
    "LU.Uniform.polynomial_law",
    "LU.Uniform.polynomial_law_iff",
    "LU.Trace.gap_even_word",
    "LU.Trace.gap_square",
    "LU.Trace.degree_bound",
    "LU.Trace.simultaneous_lower",
    "LU.Trace.linear_window",
    "LU.Trace.algebraic",
    "LU.Trace.algebraic_degree_bound",
    "LU.Trace.conjugate_relation",
    "LU.Trace.complex_certificate",
    "LU.Trace.disk",
    "LU.Trace.all_conjugates",
}
LEAN_REV = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_source():
    files = []
    for folder, dirs, names in os.walk(ROOT):
        # Exclude dependencies and build products, including the proof exports.
        dirs[:] = [d for d in dirs if d not in {".lake", ".git", "tmp"}]
        files.extend(Path(folder) / name for name in names if name.endswith(".lean"))
    require(ROOT / "Statement.lean" in files, "Missing independent Statement.lean")
    banned = re.compile(
        r"\b(?:sorry|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|"
        r"implemented_by|extern|initialize|run_tac|run_cmd|sorryAx)\b"
        r"|^[ \t]*(?:(?:private|public|protected|noncomputable)[ \t]+)*constants?\b", re.M
    )
    # Only the four Comparator specifications declare questions. Every such
    # line must match one configured question, exactly once. These modules
    # import mathlib alone and are not in the proof dependency graph.
    specs = {}
    for topic in ("Freeness", "Laws", "Relators", "Arithmeticity"):
        directory = ROOT / "Palomar" / topic
        config = json.loads((directory / "comparator.json").read_text(encoding="utf-8"))
        mod = "Palomar." + topic
        require(set(config) == {"challenge_module", "solution_module",
                                "theorem_names", "permitted_axioms"}, f"Bad keys in {mod}")
        require(config["challenge_module"] == mod + ".Challenge"
                and config["solution_module"] == mod + ".Solution", f"Wrong module in {mod}")
        names = config["theorem_names"]
        require(names and len(set(names)) == len(names) and set(names) <= TARGETS,
                f"Unknown or duplicate names in {mod}")
        require(set(config["permitted_axioms"]) == ALLOWED, f"Bad axiom list in {mod}")
        specs[directory / "Challenge.lean"] = names
    require(Counter(n for ns in specs.values() for n in ns) ==
            Counter(n for n in TARGETS if n.startswith("Audit.")), "Incomplete Challenge set")
    require(set(specs) <= set(files), "Missing Challenge file")
    for path in sorted(files):
        source = path.read_text(encoding="utf-8")
        report = str(path.relative_to(ROOT))
        require(not path.is_symlink() and source.startswith("module\n"), f"Bad module {report}")
        require(len(source.splitlines()) <= 10000, f"Oversized source {report}")
        if path in specs:
            require(len(source.splitlines()) <= 300 and path.stat().st_size <= 32768,
                    f"Challenge exceeds the warning threshold in {report}")
            imports = re.findall(r"^(?:public\s+)?import\s+(\S+)", source, re.M)
            require(imports and all(i.startswith("Mathlib.") for i in imports),
                    f"Additional Challenge import in {report}")
            for name in specs[path]:
                suffix = name.removeprefix("Audit.")
                hole = f"theorem Audit.{suffix} : Statement.{suffix} := by sorry\n"
                require(source.count(hole) == 1, f"Unexpected specification of {name}")
                source = source.replace(hole, "\n")
        else:
            require(not re.search(r"\bPalomar\.\w+\.Challenge\b", source),
                    f"Specification reference in proof source {report}")
        found = banned.search(source)
        if found:
            line = source.count("\n", 0, found.start()) + 1
            raise SystemExit(f"{path.relative_to(ROOT)}:{line}: flagged {found.group()!r}")
    print(f"Source screen passed for {len(files) - len(specs)} proof and audit files.", flush=True)
    print(f"Separately checked {len(specs)} Challenges with "
          f"{sum(map(len, specs.values()))} statement placeholders.", flush=True)


def check_output(lean, env):
    text = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    expected = set(re.findall(r"^#print axioms ([\w.]+)$", text, re.M))
    require(expected == TARGETS, f"Target list mismatch: {expected ^ TARGETS}")
    run = subprocess.run(
        [lean, "-t", "0", "Audit.lean"], cwd=ROOT, env=env,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    log = run.stdout.decode("utf-8")
    print(log, end="")
    require(run.returncode == 0, "Audit.lean failed")
    found = {}
    for name, axioms in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", log):
        require(name not in found, f"Duplicate axiom report for {name}")
        found[name] = set(x.strip() for x in axioms.split(",") if x.strip())
    for name in re.findall(r"'([\w.]+)' does not depend on any axioms", log):
        require(name not in found, f"Duplicate axiom report for {name}")
        found[name] = set()
    require(set(found) == expected, f"Unexpected audit output for {set(found) ^ expected}")
    for name, axioms in found.items():
        require(axioms <= ALLOWED, f"Unexpected axioms for {name}: {sorted(axioms)}")
    print(f"Axiom audit passed for {len(found)} declarations.", flush=True)


def inspect_export(path):
    """Identify the theorem records and axiom declarations in lean4export 3.1."""
    names = {0: ""}
    digest = hashlib.sha256()
    seen, axioms = set(), set()
    meta = None
    kinds = {"thm", "def", "inductive", "opaque", "quot", "axiom"}
    counts = Counter()
    with path.open("rb") as stream:
        for raw in stream:
            digest.update(raw)
            obj = json.loads(raw)
            for kind in obj.keys() & kinds:
                counts[kind] += 1
            if "in" in obj:
                part = obj.get("str", obj.get("num"))
                pre = names[part["pre"]]
                last = part["str"] if "str" in part else str(part["i"])
                names[obj["in"]] = (pre + "." if pre else "") + last
            elif "thm" in obj:
                seen.add(names[obj["thm"]["name"]])
            elif "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
            elif "meta" in obj:
                meta = obj["meta"]
    require(meta and meta["lean"]["githash"] == LEAN_REV, "Wrong Lean revision")
    require(meta["format"]["version"] == "3.1.0", "Unexpected export format")
    require(TARGETS <= seen, f"Missing theorems in export: {TARGETS - seen}")
    require(axioms == ALLOWED, f"Unexpected export axioms: {sorted(axioms)}")
    count = sum(counts.values())
    require(counts["quot"] == 4 and counts["axiom"] == 3, "Unexpected foundational records")
    require(counts["thm"] >= len(TARGETS), "Too few theorem declarations")
    print(f"Export contains {count} declarations. Counts: {dict(sorted(counts.items()))}")
    print(f"Export includes all {len(TARGETS)} targets and {sorted(axioms)}.")
    print(f"Export size is {path.stat().st_size} bytes. SHA256 {digest.hexdigest()}", flush=True)
    return digest.digest(), count


def check_digest(path, expected):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    require(digest.digest() == expected, "The export changed during replay")


CHECKERS = ("leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda_bin", "con-ron", "con-leche")


def replay(tool, env, *, export_only=False, existing=None, kernel=None, expected_hash=None):
    BUILD.mkdir(exist_ok=True, parents=True)
    # Each run owns its export and config, even when two audits run concurrently.
    folder = Path(tempfile.mkdtemp(prefix="run-", dir=BUILD))
    print(f"Audit directory: {folder.relative_to(ROOT).as_posix()}", flush=True)
    export = existing.resolve(strict=True) if existing else folder / "main.ndjson"
    cfg = folder / "nanoda.json"
    if not existing:
        with export.open("xb") as stream:
            subprocess.run([tool("leanexport"), "Audit", "--", *sorted(TARGETS)],
                           cwd=ROOT, env=env, stdout=stream, check=True)
    fingerprint, count = inspect_export(export)
    if export_only:
        print(f"Proof file {export.relative_to(ROOT).as_posix()}", flush=True)
        return
    if existing:
        require(expected_hash == fingerprint.hex(), "Export does not match the build job's SHA256")
    cfg.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(export),
        "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
        "num_threads": 1, "nat_extension": True, "string_extension": True,
    }), encoding="utf-8")
    errors, checked = [], []
    for name, args in [
        ("leanchecker", ["--from-export", export]),
        ("leanchecker-paranoid", ["--from-export", export]),
        ("lean4lean", ["--import", export]),
        ("nanoda_bin", [cfg]),
        ("con-ron", [export]),
        ("con-leche", [export]),
    ]:
        if kernel and kernel != name:
            continue
        checked.append(name)
        print(f"Running {name} ...", flush=True)
        start = time.monotonic()
        check_digest(export, fingerprint)
        run = subprocess.run([tool(name), *args], cwd=ROOT, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check_digest(export, fingerprint)
        output = run.stdout.decode("utf-8", errors="replace")
        print(output, end="")
        if name in {"lean4lean", "con-ron", "con-leche"}:
            # lean4lean counts the four primitive quotient records as one.
            expected = count - 3 if name == "lean4lean" else count
            reported = re.findall(r"(?:checked|accepted)\s+(\d+)\s+declarations", output)
            require(reported == [str(expected)], f"Unexpected declaration count from {name}")
        print(f"{name} exit {run.returncode} after {time.monotonic()-start:.1f} s", flush=True)
        if run.returncode:
            errors.append(name)
    require(not errors, f"Failed replays: {errors}")
    require(checked == ([kernel] if kernel else list(CHECKERS)), "Missing replay result")
    if kernel:
        print(f"Replay passed for {kernel} on {fingerprint.hex()}.")
    else:
        print("All six replays passed on the same export.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--export-only", action="store_true", help="create the audited export for CI")
    mode.add_argument("--replay", type=Path, help="replay an audited export, without rebuilding")
    parser.add_argument("--checker", choices=CHECKERS, help="checker for --replay")
    parser.add_argument("--sha256", help="expected export digest for --replay")
    mode.add_argument("--kernels", action="store_true", help="also export and replay all targets")
    parser.add_argument("--packages", type=Path,
                        help="optional Lake package overrides for local dependency mirrors")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env)
    folder = Path(prefix.decode("utf-8").strip()) / "bin"

    def tool(name):
        file = folder / (name + (".exe" if os.name == "nt" else ""))
        require(file.is_file(), f"Missing Lean tool {file}")
        return file

    version = subprocess.check_output([tool("lean"), "--version"], cwd=ROOT, env=env).decode()
    print(version, end="")
    require(LEAN_REV in version, "Use the toolchain pinned in lean-toolchain")
    check_source()
    if args.replay:
        require(args.checker and args.sha256, "--replay requires --checker and --sha256")
        replay(tool, env, existing=args.replay, kernel=args.checker, expected_hash=args.sha256)
        return
    require(not args.checker and not args.sha256, "--checker and --sha256 need --replay")
    # Ask Lake to rebuild any stale project modules before reading their declarations.
    lake = [tool("lake")]
    if args.packages:
        lake += [f"--packages={args.packages}", "--no-cache"]
    subprocess.run([*lake, "build"], cwd=ROOT, check=True, env=env)
    check_output(tool("lean"), env)
    if args.kernels or args.export_only:
        replay(tool, env, export_only=args.export_only)


if __name__ == "__main__":
    main()
