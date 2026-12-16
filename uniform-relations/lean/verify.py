"""Read all formal targets and check their Lean-generated axiom reports."""
from pathlib import Path
import os, re, subprocess, sys
ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = """Audit.splitLaw
Audit.polynomialLaw
Audit.lengthWindow
PaperII.powerTest
PaperII.linearGrowth
PaperII.singleTest
PaperII.degreeBound
PaperII.endpointBound
PaperII.shortestLength
PaperII.constantMinimum
PaperII.Trace.rational
PaperII.Trace.combine
PaperII.Trace.full_degree
PaperII.Trace.denominator
PaperII.Trace.cyclic_product
PaperII.Trace.combined_product
PaperII.Trace.rational_product
LU.Trace.gap_square
LU.Trace.degree_bound
LU.Trace.algebraic_degree_bound
LU.Trace.all_conjugates
LU.Trace.simultaneous_lower
LU.Simultaneous.frame
LU.Simultaneous.comm_frame
LU.Simultaneous.joint_certificate
PaperII.Joint.descend
PaperII.Joint.same_word
PaperII.Joint.sharp_window
LU.Uniform.universal_iff_coeffs
LU.Uniform.pair_iff_universal
PaperII.Columns.ordinary
PaperII.Columns.exceptional
PaperII.Columns.unfinished
PaperII.Columns.residue
PaperII.Columns.layer_weight
PaperII.Columns.tail_weight
PaperII.Columns.corresponds
PaperII.Columns.local_identity
PaperII.Columns.prob_crt
PaperII.Columns.exact_gain
PaperII.Columns.local_period
PaperII.Columns.completion_period
PaperII.Columns.mass_initial
PaperII.Columns.mass_uniform
PaperII.Paths.prime_rate
PaperII.Paths.upper_return
PaperII.Paths.growth
PaperII.Residues.residue_bound
PaperII.Residues.tail_bound
PaperII.Residues.block_bound
PaperII.Blocks.F_pair
PaperII.Blocks.integral_iff
PaperII.Blocks.probability_eq
PaperII.Blocks.exact_return
PaperII.Blocks.block_mass
PaperII.Blocks.family_size
PaperII.Blocks.ordered_small
PaperII.Blocks.suffix_injective
PaperII.Runs.σ_subadd
PaperII.Runs.visit
PaperII.Cost.subadd
PaperII.Cost.inverted
PaperII.Cost.length_bound
PaperII.Cost.denominator
PaperII.Cost.cut
PaperII.Cost.free_chain
PaperII.Stop.prefix_free
PaperII.Stop.leaf_cost
PaperII.Stop.leaf_number
PaperII.Suffix.second
PaperII.Budgets.impossible
PaperII.Quota.finite
PaperII.Quota.tune
PaperII.Quota.seed_least
PaperII.Quota.bits_iff
PaperII.Quota.tuned_gain
PaperII.Quota.height_bounds
PaperII.Quota.radius_iff
PaperII.Quota.rounds_iff
PaperII.Quota.gain_lower
PaperII.Quota.gain_le
PaperII.Quota.product_le
PaperII.Quota.log_Z
PaperII.Quota.energy
PaperII.Quota.off_count
PaperII.Quota.integral_choices
PaperII.Quota.recovered
PaperII.Quota.raw_gain
PaperII.Quota.trade
PaperII.Quota.first_step
PaperII.Quota.second_step
PaperII.Quota.Data.Tuned.round_bounds
PaperII.Quota.Data.Tuned.explicit_logs
PaperII.Quota.Data.Tuned.certificate
PaperII.Quota.Data.Basic.branch₁
PaperII.Quota.Data.Basic.branch₂
PaperII.Quota.Data.Basic.bounded_loss
PaperII.Quota.Data.Basic.global
PaperII.Start.near
PaperII.Start.elliptic
PaperII.Start.starting
PaperII.Grid.grid
PaperII.RealBoxes.boxes
PaperII.RealBoxes.boxes_right
PaperII.Levels.first
PaperII.Quota.uniform
PaperII.Quota.worst_case
PaperII.Quota.choice_four_sevenths
PaperII.Quota.odd_list
PaperII.Quota.signed_finite
PaperII.Quota.Stable.word
PaperII.Quota.Stable.budget
PaperII.Quota.Stable.volume
PaperII.Quota.tau_cap
PaperII.Quota.relative_le
PaperII.Quota.level_upper
PaperII.Quota.window_upper
PaperII.Quota.radius_upper
PaperII.Quota.small_ratio
PaperII.Quota.close_seed
PaperII.Quota.lower_seed
PaperII.Quota.dilated
PaperII.Quota.gain_product
PaperII.Quota.local_error
PaperII.Quota.exponent_limit
PaperII.Quota.prime_limit
PaperII.Quota.divisor_split
PaperII.Quota.divisor_log
PaperII.Quota.little_tau
PaperII.Quota.level_error
PaperII.Quota.dilation_limit
PaperII.Quota.levelRate_limit
PaperII.Quota.cap_limit
PaperII.Quota.moving_limit
PaperII.Quota.letters_limit
PaperII.Quota.runs_limit
PaperII.Quota.gain_liminf
PaperII.Quota.X_upper
PaperII.Quota.small_log
PaperII.Quota.compress
PaperII.Digits.least
PaperII.Digits.coefficient
PaperII.Digits.mandatory_ne
PaperII.Digits.formula
PaperII.Digits.remainder
PaperII.Digits.ranked_of_clear
PaperII.Digits.ranked_bound
PaperII.Quota.uniform_minima
PaperII.Quota.measure_min
PaperII.Quota.Data.full_grid
PaperII.Quota.Data.full_branch
PaperII.Quota.Data.family_iff
PaperII.Quota.Data.enlarge
PaperII.Quota.Data.Basic.pool
PaperII.Levels.explicit_pairs
PaperII.Levels.pair_bounds
PaperII.Levels.cost_word
PaperII.Packed.first_example
PaperII.Packed.second_example
PaperII.Packed.first_word
PaperII.Packed.second_word
PaperII.Packed.first_lengths
PaperII.Packed.second_lengths
PaperII.Packed.first_setup
PaperII.Packed.second_setup
PaperII.Packed.assemble
PaperII.Packed.seed_first
PaperII.Packed.seed_second
PaperII.Packed.gain_first
PaperII.Packed.gain_second
PaperII.Packed.level_first
PaperII.Packed.level_second
PaperII.Packed.seed_exact
PaperII.Packed.exact_ten
PaperII.Packed.primes_ten
PaperII.Packed.exponents
PaperII.Packed.tau_ten
PaperII.Packed.exact_bits
PaperII.Packed.exact_rounds
PaperII.Packed.exact_radius
PaperII.Packed.exact_height
PaperII.Packed.exact_root
PaperII.Packed.sample28
PaperII.Packed.sample58
PaperII.Packed.sample29
PaperII.Packed.sample59
PaperII.Packed.local_eq
PaperII.Packed.profile_eq
PaperII.Packed.profile_recurrence
PaperII.Packed.unreachable
PaperII.Packed.value_profile
PaperII.Packed.simulate
PaperII.Packed.profile_bound
PaperII.Packed.digit_step
PaperII.Packed.action_le
PaperII.Packed.digit_long
PaperII.Packed.digit_term
PaperII.Packed.correct
PaperII.Packed.digit_sum
PaperII.Packed.digit_add
PaperII.Packed.digit_mul
PaperII.Columns.product_formula
PaperII.Paths.recurrence
PaperII.Choices.interval
PaperII.Choices.available
PaperII.Choices.min_order
PaperII.Choices.order_log
PaperII.Choices.square_le
PaperII.Choices.factor_limit
PaperII.Choices.overhead_bound
PaperII.Choices.product
PaperII.Choices.estimate
PaperII.Choices.close_seed
PaperII.Choices.small_ratio
PaperII.Choices.level_upper
PaperII.Choices.window_upper
PaperII.Choices.Ready.volume
PaperII.Choices.Ready.budget
PaperII.Choices.Ready.word
PaperII.Choices.letters_limit
PaperII.Choices.runs_limit
PaperII.Choices.constant_deriv
PaperII.Choices.increasing
PaperII.Choices.sign_rule
PaperII.Choices.log_error
PaperII.Choices.sharp_log
PaperII.Choices.log_two_bounds
PaperII.Choices.log_ratio_bounds
PaperII.Choices.decimal
PaperII.CatalanLimit.fixed_order
PaperII.CatalanLimit.arbitrarily_large
PaperII.CatalanLimit.at_primes
PaperII.CatalanLimit.sequence
PaperII.CatalanLimit.walk_continuous
PaperII.CatalanLimit.continuous
PaperII.CatalanLimit.ballot
PaperII.CatalanLimit.above
PaperII.CatalanLimit.closed
PaperII.CatalanLimit.count
PaperII.CatalanLimit.power_lt
PaperII.CatalanLimit.below""".split()
def require(cond, msg):
    if not cond:
        raise SystemExit(msg)
def main():
    src = (ROOT / "CheckVolumeTwo.lean").read_text("utf-8")
    require(re.findall(r"^#print axioms ([\w.]+)$", src, re.M) == TARGETS,
            "Audit list has changed.")
    count = 0
    for folder in (ROOT, *[ROOT / p for p in ["Next", "LyndonUllman", "LUPlus", "Palomar"]]):
        for path in folder.glob("*.lean" if folder == ROOT else "**/*.lean"):
            code = path.read_text("utf-8")
            found = re.search(r"(?m)\b(?:sorry|admit|native_decide|sorryAx|axiom)\b|^\s*(?:unsafe|opaque|postulate)\s+", code)
            require(not found, f"Inspect {path.relative_to(ROOT)} at {found}")
            count += 1
    print(f"Scanned {count} local Lean source files.", flush=True)
    proc = subprocess.run(["lean", "-DwarningAsError=true", "CheckVolumeTwo.lean"], cwd=ROOT,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env=dict(os.environ, LEAN_ABORT_ON_PANIC="1"))
    out = proc.stdout.decode("utf-8", errors="strict")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    print(out, flush=True)
    require(proc.returncode == 0, "Checking the top-level statements failed.")
    reports = re.findall(r"'([\w.]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", out)
    require([t for t, _ in reports] == TARGETS, "Missing, reordered or unexpected declaration.")
    for name, values in reports:
        uses = {x.strip() for x in values.split(",")} if values else set()
        require(uses <= ALLOWED, f"Unexpected axioms in {name}: {uses - ALLOWED}")
    print(f"Axiom checks passed for {len(reports)} declarations.")
if __name__ == "__main__":
    main()
