module

public import PaperII
public import PaperIICyclic
public import PaperIISimultaneous
public import PaperIISecond
public import PaperIIBudgets
public import PaperIIExplicit
public import PaperIIWorstCase
public import PaperIIDegree
public import PaperIIExactPairs
public import PaperIIFull
public import PaperIIMinimumRate
public import PaperIIPackedExamples
public import PaperIIChoicesInterval
public import PaperIIChoicesDerivative
public import PaperIIChoicesNumber
public import PaperIICatalanLimitFixed

/-! Combined statement and dependency audit for Paper II. -/

#print Statement.product
#print Statement.isLaw
#print Statement.splitLaw
#print Statement.polynomialLaw
#print Statement.lengthWindow
#print PaperII.RootTest
#print PaperII.runs
#print LU.Reduced
#print LU.eval
#print LU.Simultaneous.Admissible
#print LU.Simultaneous.Framed
#print LU.Simultaneous.Multiple
#print LU.Simultaneous.parameterPolynomial
#print LU.Continuant.powers
#print LU.Continuant.syllableCount
#print PaperII.Trace.Combined
#print PaperII.Joint.admissibleWord
#print PaperII.Joint.lengths
#print PaperII.Joint.substitute
#print PaperII.Joint.certificates
#print LU.Uniform.DividesCoeffs
#print LU.Uniform.pairLaw
#print LU.Uniform.testX
#print LU.Uniform.testY
#print LU.Den
#print PaperII.Paths.step
#print PaperII.Paths.actual
#print PaperII.Paths.W
#print PaperII.Paths.rate
#print PaperII.Columns.Block
#print PaperII.Columns.Block.push
#print PaperII.Columns.Exact
#print PaperII.Columns.Good
#print PaperII.Columns.Hit
#print PaperII.Columns.prob
#print PaperII.Columns.gain
#print PaperII.Columns.localW
#print PaperII.Columns.Dval
#print PaperII.Columns.Budget
#print PaperII.Columns.finish
#print PaperII.Columns.mass
#print PaperII.Blocks.wordA
#print PaperII.Blocks.wordB
#print PaperII.Blocks.word
#print PaperII.Blocks.ordered
#print PaperII.Blocks.tuples
#print PaperII.Blocks.integral
#print PaperII.Blocks.count
#print PaperII.Blocks.probability
#print PaperII.Blocks.family
#print PaperII.Blocks.size
#print PaperII.Blocks.Small
#print PaperII.Runs.σ
#print PaperII.Runs.Separate
#print PaperII.Cost.Raw
#print PaperII.Cost.Paid
#print PaperII.Cost.cost
#print PaperII.Suffix.Shape
#print PaperII.Suffix.Decode
#print PaperII.Suffix.Parameters
#print PaperII.Suffix.chains
#print PaperII.Suffix.tails
#print PaperII.Suffix.Second
#print PaperII.Budgets.Branch
#print LU.Bound
#print PaperII.Runs.diff
#print PaperII.Quota.bits
#print PaperII.Quota.tau₀
#print PaperII.Quota.Δ
#print PaperII.Quota.seed
#print PaperII.Quota.ScaleOK
#print PaperII.Quota.gain
#print PaperII.Quota.height
#print PaperII.Quota.level
#print PaperII.Quota.window
#print PaperII.Quota.radius
#print PaperII.Quota.stretch
#print PaperII.Quota.rounds
#print PaperII.Quota.setup
#print PaperII.Quota.Short
#print PaperII.Quota.Pool
#print PaperII.Quota.Tails
#print PaperII.Quota.State
#print PaperII.Quota.Cert
#print PaperII.Quota.Data.E
#print PaperII.Quota.Data.C
#print PaperII.Quota.Data.V
#print PaperII.Quota.Data.B
#print PaperII.Quota.Data.r
#print PaperII.Quota.Data.n₀
#print PaperII.Quota.Data.η
#print PaperII.Quota.Data.N
#print PaperII.Quota.Data.χ
#print PaperII.Quota.Data.budget
#print PaperII.Quota.Data.d
#print PaperII.Quota.Data.f
#print PaperII.Quota.Data.β
#print PaperII.Quota.Data.α
#print PaperII.Quota.Data.τ
#print PaperII.Quota.Data.q
#print PaperII.Quota.Data.loss
#print PaperII.Quota.Relation
#print PaperII.Quota.Inputs
#print PaperII.Quota.scaleX
#print PaperII.Quota.order
#print PaperII.Quota.U
#print PaperII.Quota.overhead
#print PaperII.Quota.dilation
#print PaperII.Quota.levelRate
#print PaperII.Quota.relative
#print PaperII.Quota.cap
#print PaperII.Quota.moving
#print PaperII.Quota.constant
#print PaperII.Quota.lettersRate
#print PaperII.Quota.runsRate
#print PaperII.Quota.cStar
#print PaperII.Digits.Zero
#print PaperII.Digits.Minimal
#print PaperII.Digits.degrees
#print PaperII.Digits.H
#print PaperII.Digits.recur
#print PaperII.Digits.small
#print PaperII.Digits.cleared
#print PaperII.Quota.Member
#print PaperII.Quota.costsOf
#print PaperII.Quota.minimumOf
#print PaperII.Levels.First
#print PaperII.Quota.Data.family
#print PaperII.Quota.Data.k
#print PaperII.Quota.Data.state
#print PaperII.Quota.Data.found
#print PaperII.Quota.Data.factor
#print PaperII.Packed.profile
#print PaperII.Packed.weight
#print PaperII.Packed.action
#print PaperII.Packed.atHeight
#print PaperII.Packed.size
#print PaperII.Packed.terms
#print PaperII.Packed.step
#print PaperII.Packed.run
#print PaperII.Packed.value
#print PaperII.Packed.firstData
#print PaperII.Packed.secondData
#print PaperII.Packed.report
#print PaperII.Choices.shortOrder
#print PaperII.Choices.omegaCount
#print PaperII.Choices.plan
#print PaperII.Choices.Range
#print PaperII.Choices.factor
#print PaperII.Choices.lettersRate
#print PaperII.Choices.runsRate
#print PaperII.Choices.signTerm
#print PaperII.Choices.partialSum
#print PaperII.CatalanLimit.walks

/- Core -/

#check Audit.splitLaw
#print axioms Audit.splitLaw
#check Audit.polynomialLaw
#print axioms Audit.polynomialLaw
#check Audit.lengthWindow
#print axioms Audit.lengthWindow
#check PaperII.powerTest
#print axioms PaperII.powerTest
#check PaperII.linearGrowth
#print axioms PaperII.linearGrowth
#check PaperII.singleTest
#print axioms PaperII.singleTest
#check PaperII.degreeBound
#print axioms PaperII.degreeBound
#check PaperII.endpointBound
#print axioms PaperII.endpointBound
#check PaperII.shortestLength
#print axioms PaperII.shortestLength
#check PaperII.constantMinimum
#print axioms PaperII.constantMinimum

/- Laws -/

#check PaperII.Trace.rational
#print axioms PaperII.Trace.rational
#check PaperII.Trace.combine
#print axioms PaperII.Trace.combine
#check PaperII.Trace.full_degree
#print axioms PaperII.Trace.full_degree
#check PaperII.Trace.denominator
#print axioms PaperII.Trace.denominator
#check PaperII.Trace.cyclic_product
#print axioms PaperII.Trace.cyclic_product
#check PaperII.Trace.combined_product
#print axioms PaperII.Trace.combined_product
#check PaperII.Trace.rational_product
#print axioms PaperII.Trace.rational_product
#check LU.Trace.gap_square
#print axioms LU.Trace.gap_square
#check LU.Trace.degree_bound
#print axioms LU.Trace.degree_bound
#check LU.Trace.algebraic_degree_bound
#print axioms LU.Trace.algebraic_degree_bound
#check LU.Trace.all_conjugates
#print axioms LU.Trace.all_conjugates
#check LU.Trace.simultaneous_lower
#print axioms LU.Trace.simultaneous_lower
#check LU.Simultaneous.frame
#print axioms LU.Simultaneous.frame
#check LU.Simultaneous.comm_frame
#print axioms LU.Simultaneous.comm_frame
#check LU.Simultaneous.joint_certificate
#print axioms LU.Simultaneous.joint_certificate
#check PaperII.Joint.descend
#print axioms PaperII.Joint.descend
#check PaperII.Joint.same_word
#print axioms PaperII.Joint.same_word
#check PaperII.Joint.sharp_window
#print axioms PaperII.Joint.sharp_window
#check LU.Uniform.universal_iff_coeffs
#print axioms LU.Uniform.universal_iff_coeffs
#check LU.Uniform.pair_iff_universal
#print axioms LU.Uniform.pair_iff_universal

/- Quantitative -/

#check PaperII.Columns.ordinary
#print axioms PaperII.Columns.ordinary
#check PaperII.Columns.exceptional
#print axioms PaperII.Columns.exceptional
#check PaperII.Columns.unfinished
#print axioms PaperII.Columns.unfinished
#check PaperII.Columns.residue
#print axioms PaperII.Columns.residue
#check PaperII.Columns.layer_weight
#print axioms PaperII.Columns.layer_weight
#check PaperII.Columns.tail_weight
#print axioms PaperII.Columns.tail_weight
#check PaperII.Columns.corresponds
#print axioms PaperII.Columns.corresponds
#check PaperII.Columns.local_identity
#print axioms PaperII.Columns.local_identity
#check PaperII.Columns.prob_crt
#print axioms PaperII.Columns.prob_crt
#check PaperII.Columns.exact_gain
#print axioms PaperII.Columns.exact_gain
#check PaperII.Columns.local_period
#print axioms PaperII.Columns.local_period
#check PaperII.Columns.completion_period
#print axioms PaperII.Columns.completion_period
#check PaperII.Columns.mass_initial
#print axioms PaperII.Columns.mass_initial
#check PaperII.Columns.mass_uniform
#print axioms PaperII.Columns.mass_uniform
#check PaperII.Paths.prime_rate
#print axioms PaperII.Paths.prime_rate
#check PaperII.Paths.upper_return
#print axioms PaperII.Paths.upper_return
#check PaperII.Paths.growth
#print axioms PaperII.Paths.growth
#check PaperII.Residues.residue_bound
#print axioms PaperII.Residues.residue_bound
#check PaperII.Residues.tail_bound
#print axioms PaperII.Residues.tail_bound
#check PaperII.Residues.block_bound
#print axioms PaperII.Residues.block_bound
#check PaperII.Blocks.F_pair
#print axioms PaperII.Blocks.F_pair
#check PaperII.Blocks.integral_iff
#print axioms PaperII.Blocks.integral_iff
#check PaperII.Blocks.probability_eq
#print axioms PaperII.Blocks.probability_eq
#check PaperII.Blocks.exact_return
#print axioms PaperII.Blocks.exact_return
#check PaperII.Blocks.block_mass
#print axioms PaperII.Blocks.block_mass
#check PaperII.Blocks.family_size
#print axioms PaperII.Blocks.family_size
#check PaperII.Blocks.ordered_small
#print axioms PaperII.Blocks.ordered_small
#check PaperII.Blocks.suffix_injective
#print axioms PaperII.Blocks.suffix_injective
#check PaperII.Runs.σ_subadd
#print axioms PaperII.Runs.σ_subadd
#check PaperII.Runs.visit
#print axioms PaperII.Runs.visit
#check PaperII.Cost.subadd
#print axioms PaperII.Cost.subadd
#check PaperII.Cost.inverted
#print axioms PaperII.Cost.inverted
#check PaperII.Cost.length_bound
#print axioms PaperII.Cost.length_bound
#check PaperII.Cost.denominator
#print axioms PaperII.Cost.denominator
#check PaperII.Cost.cut
#print axioms PaperII.Cost.cut
#check PaperII.Cost.free_chain
#print axioms PaperII.Cost.free_chain
#check PaperII.Stop.prefix_free
#print axioms PaperII.Stop.prefix_free
#check PaperII.Stop.leaf_cost
#print axioms PaperII.Stop.leaf_cost
#check PaperII.Stop.leaf_number
#print axioms PaperII.Stop.leaf_number
#check PaperII.Suffix.second
#print axioms PaperII.Suffix.second
#check PaperII.Budgets.impossible
#print axioms PaperII.Budgets.impossible

/- Search -/

#check PaperII.Quota.finite
#print axioms PaperII.Quota.finite
#check PaperII.Quota.tune
#print axioms PaperII.Quota.tune
#check PaperII.Quota.seed_least
#print axioms PaperII.Quota.seed_least
#check PaperII.Quota.bits_iff
#print axioms PaperII.Quota.bits_iff
#check PaperII.Quota.tuned_gain
#print axioms PaperII.Quota.tuned_gain
#check PaperII.Quota.height_bounds
#print axioms PaperII.Quota.height_bounds
#check PaperII.Quota.radius_iff
#print axioms PaperII.Quota.radius_iff
#check PaperII.Quota.rounds_iff
#print axioms PaperII.Quota.rounds_iff
#check PaperII.Quota.gain_lower
#print axioms PaperII.Quota.gain_lower
#check PaperII.Quota.gain_le
#print axioms PaperII.Quota.gain_le
#check PaperII.Quota.product_le
#print axioms PaperII.Quota.product_le
#check PaperII.Quota.log_Z
#print axioms PaperII.Quota.log_Z
#check PaperII.Quota.energy
#print axioms PaperII.Quota.energy
#check PaperII.Quota.off_count
#print axioms PaperII.Quota.off_count
#check PaperII.Quota.integral_choices
#print axioms PaperII.Quota.integral_choices
#check PaperII.Quota.recovered
#print axioms PaperII.Quota.recovered
#check PaperII.Quota.raw_gain
#print axioms PaperII.Quota.raw_gain
#check PaperII.Quota.trade
#print axioms PaperII.Quota.trade
#check PaperII.Quota.first_step
#print axioms PaperII.Quota.first_step
#check PaperII.Quota.second_step
#print axioms PaperII.Quota.second_step
#check PaperII.Quota.Data.Tuned.round_bounds
#print axioms PaperII.Quota.Data.Tuned.round_bounds
#check PaperII.Quota.Data.Tuned.explicit_logs
#print axioms PaperII.Quota.Data.Tuned.explicit_logs
#check PaperII.Quota.Data.Tuned.certificate
#print axioms PaperII.Quota.Data.Tuned.certificate
#check PaperII.Quota.Data.Basic.branch₁
#print axioms PaperII.Quota.Data.Basic.branch₁
#check PaperII.Quota.Data.Basic.branch₂
#print axioms PaperII.Quota.Data.Basic.branch₂
#check PaperII.Quota.Data.Basic.bounded_loss
#print axioms PaperII.Quota.Data.Basic.bounded_loss
#check PaperII.Quota.Data.Basic.global
#print axioms PaperII.Quota.Data.Basic.global
#check PaperII.Start.near
#print axioms PaperII.Start.near
#check PaperII.Start.elliptic
#print axioms PaperII.Start.elliptic
#check PaperII.Start.starting
#print axioms PaperII.Start.starting
#check PaperII.Grid.grid
#print axioms PaperII.Grid.grid
#check PaperII.RealBoxes.boxes
#print axioms PaperII.RealBoxes.boxes
#check PaperII.RealBoxes.boxes_right
#print axioms PaperII.RealBoxes.boxes_right
#check PaperII.Levels.first
#print axioms PaperII.Levels.first

/- Estimates -/

#check PaperII.Quota.uniform
#print axioms PaperII.Quota.uniform
#check PaperII.Quota.worst_case
#print axioms PaperII.Quota.worst_case
#check PaperII.Quota.choice_four_sevenths
#print axioms PaperII.Quota.choice_four_sevenths
#check PaperII.Quota.odd_list
#print axioms PaperII.Quota.odd_list
#check PaperII.Quota.signed_finite
#print axioms PaperII.Quota.signed_finite
#check PaperII.Quota.Stable.word
#print axioms PaperII.Quota.Stable.word
#check PaperII.Quota.Stable.budget
#print axioms PaperII.Quota.Stable.budget
#check PaperII.Quota.Stable.volume
#print axioms PaperII.Quota.Stable.volume
#check PaperII.Quota.tau_cap
#print axioms PaperII.Quota.tau_cap
#check PaperII.Quota.relative_le
#print axioms PaperII.Quota.relative_le
#check PaperII.Quota.level_upper
#print axioms PaperII.Quota.level_upper
#check PaperII.Quota.window_upper
#print axioms PaperII.Quota.window_upper
#check PaperII.Quota.radius_upper
#print axioms PaperII.Quota.radius_upper
#check PaperII.Quota.small_ratio
#print axioms PaperII.Quota.small_ratio
#check PaperII.Quota.close_seed
#print axioms PaperII.Quota.close_seed
#check PaperII.Quota.lower_seed
#print axioms PaperII.Quota.lower_seed
#check PaperII.Quota.dilated
#print axioms PaperII.Quota.dilated
#check PaperII.Quota.gain_product
#print axioms PaperII.Quota.gain_product
#check PaperII.Quota.local_error
#print axioms PaperII.Quota.local_error
#check PaperII.Quota.exponent_limit
#print axioms PaperII.Quota.exponent_limit
#check PaperII.Quota.prime_limit
#print axioms PaperII.Quota.prime_limit
#check PaperII.Quota.divisor_split
#print axioms PaperII.Quota.divisor_split
#check PaperII.Quota.divisor_log
#print axioms PaperII.Quota.divisor_log
#check PaperII.Quota.little_tau
#print axioms PaperII.Quota.little_tau
#check PaperII.Quota.level_error
#print axioms PaperII.Quota.level_error
#check PaperII.Quota.dilation_limit
#print axioms PaperII.Quota.dilation_limit
#check PaperII.Quota.levelRate_limit
#print axioms PaperII.Quota.levelRate_limit
#check PaperII.Quota.cap_limit
#print axioms PaperII.Quota.cap_limit
#check PaperII.Quota.moving_limit
#print axioms PaperII.Quota.moving_limit
#check PaperII.Quota.letters_limit
#print axioms PaperII.Quota.letters_limit
#check PaperII.Quota.runs_limit
#print axioms PaperII.Quota.runs_limit
#check PaperII.Quota.gain_liminf
#print axioms PaperII.Quota.gain_liminf
#check PaperII.Quota.X_upper
#print axioms PaperII.Quota.X_upper
#check PaperII.Quota.small_log
#print axioms PaperII.Quota.small_log
#check PaperII.Quota.compress
#print axioms PaperII.Quota.compress
#check PaperII.Digits.least
#print axioms PaperII.Digits.least
#check PaperII.Digits.coefficient
#print axioms PaperII.Digits.coefficient
#check PaperII.Digits.mandatory_ne
#print axioms PaperII.Digits.mandatory_ne
#check PaperII.Digits.formula
#print axioms PaperII.Digits.formula
#check PaperII.Digits.remainder
#print axioms PaperII.Digits.remainder
#check PaperII.Digits.ranked_of_clear
#print axioms PaperII.Digits.ranked_of_clear
#check PaperII.Digits.ranked_bound
#print axioms PaperII.Digits.ranked_bound

/- Families -/

#check PaperII.Quota.uniform_minima
#print axioms PaperII.Quota.uniform_minima
#check PaperII.Quota.measure_min
#print axioms PaperII.Quota.measure_min
#check PaperII.Quota.Data.full_grid
#print axioms PaperII.Quota.Data.full_grid
#check PaperII.Quota.Data.full_branch
#print axioms PaperII.Quota.Data.full_branch
#check PaperII.Quota.Data.family_iff
#print axioms PaperII.Quota.Data.family_iff
#check PaperII.Quota.Data.enlarge
#print axioms PaperII.Quota.Data.enlarge
#check PaperII.Quota.Data.Basic.pool
#print axioms PaperII.Quota.Data.Basic.pool
#check PaperII.Levels.explicit_pairs
#print axioms PaperII.Levels.explicit_pairs
#check PaperII.Levels.pair_bounds
#print axioms PaperII.Levels.pair_bounds
#check PaperII.Levels.cost_word
#print axioms PaperII.Levels.cost_word

/- Examples -/

#check PaperII.Packed.first_example
#print axioms PaperII.Packed.first_example
#check PaperII.Packed.second_example
#print axioms PaperII.Packed.second_example
#check PaperII.Packed.first_word
#print axioms PaperII.Packed.first_word
#check PaperII.Packed.second_word
#print axioms PaperII.Packed.second_word
#check PaperII.Packed.first_lengths
#print axioms PaperII.Packed.first_lengths
#check PaperII.Packed.second_lengths
#print axioms PaperII.Packed.second_lengths
#check PaperII.Packed.first_setup
#print axioms PaperII.Packed.first_setup
#check PaperII.Packed.second_setup
#print axioms PaperII.Packed.second_setup
#check PaperII.Packed.assemble
#print axioms PaperII.Packed.assemble
#check PaperII.Packed.seed_first
#print axioms PaperII.Packed.seed_first
#check PaperII.Packed.seed_second
#print axioms PaperII.Packed.seed_second
#check PaperII.Packed.gain_first
#print axioms PaperII.Packed.gain_first
#check PaperII.Packed.gain_second
#print axioms PaperII.Packed.gain_second
#check PaperII.Packed.level_first
#print axioms PaperII.Packed.level_first
#check PaperII.Packed.level_second
#print axioms PaperII.Packed.level_second
#check PaperII.Packed.seed_exact
#print axioms PaperII.Packed.seed_exact
#check PaperII.Packed.exact_ten
#print axioms PaperII.Packed.exact_ten
#check PaperII.Packed.primes_ten
#print axioms PaperII.Packed.primes_ten
#check PaperII.Packed.exponents
#print axioms PaperII.Packed.exponents
#check PaperII.Packed.tau_ten
#print axioms PaperII.Packed.tau_ten
#check PaperII.Packed.exact_bits
#print axioms PaperII.Packed.exact_bits
#check PaperII.Packed.exact_rounds
#print axioms PaperII.Packed.exact_rounds
#check PaperII.Packed.exact_radius
#print axioms PaperII.Packed.exact_radius
#check PaperII.Packed.exact_height
#print axioms PaperII.Packed.exact_height
#check PaperII.Packed.exact_root
#print axioms PaperII.Packed.exact_root
#check PaperII.Packed.sample28
#print axioms PaperII.Packed.sample28
#check PaperII.Packed.sample58
#print axioms PaperII.Packed.sample58
#check PaperII.Packed.sample29
#print axioms PaperII.Packed.sample29
#check PaperII.Packed.sample59
#print axioms PaperII.Packed.sample59
#check PaperII.Packed.local_eq
#print axioms PaperII.Packed.local_eq
#check PaperII.Packed.profile_eq
#print axioms PaperII.Packed.profile_eq
#check PaperII.Packed.profile_recurrence
#print axioms PaperII.Packed.profile_recurrence
#check PaperII.Packed.unreachable
#print axioms PaperII.Packed.unreachable
#check PaperII.Packed.value_profile
#print axioms PaperII.Packed.value_profile
#check PaperII.Packed.simulate
#print axioms PaperII.Packed.simulate
#check PaperII.Packed.profile_bound
#print axioms PaperII.Packed.profile_bound
#check PaperII.Packed.digit_step
#print axioms PaperII.Packed.digit_step
#check PaperII.Packed.action_le
#print axioms PaperII.Packed.action_le
#check PaperII.Packed.digit_long
#print axioms PaperII.Packed.digit_long
#check PaperII.Packed.digit_term
#print axioms PaperII.Packed.digit_term
#check PaperII.Packed.correct
#print axioms PaperII.Packed.correct
#check PaperII.Packed.digit_sum
#print axioms PaperII.Packed.digit_sum
#check PaperII.Packed.digit_add
#print axioms PaperII.Packed.digit_add
#check PaperII.Packed.digit_mul
#print axioms PaperII.Packed.digit_mul
#check PaperII.Columns.product_formula
#print axioms PaperII.Columns.product_formula
#check PaperII.Paths.recurrence
#print axioms PaperII.Paths.recurrence

/- Choices -/

#check PaperII.Choices.interval
#print axioms PaperII.Choices.interval
#check PaperII.Choices.available
#print axioms PaperII.Choices.available
#check PaperII.Choices.min_order
#print axioms PaperII.Choices.min_order
#check PaperII.Choices.order_log
#print axioms PaperII.Choices.order_log
#check PaperII.Choices.square_le
#print axioms PaperII.Choices.square_le
#check PaperII.Choices.factor_limit
#print axioms PaperII.Choices.factor_limit
#check PaperII.Choices.overhead_bound
#print axioms PaperII.Choices.overhead_bound
#check PaperII.Choices.product
#print axioms PaperII.Choices.product
#check PaperII.Choices.estimate
#print axioms PaperII.Choices.estimate
#check PaperII.Choices.close_seed
#print axioms PaperII.Choices.close_seed
#check PaperII.Choices.small_ratio
#print axioms PaperII.Choices.small_ratio
#check PaperII.Choices.level_upper
#print axioms PaperII.Choices.level_upper
#check PaperII.Choices.window_upper
#print axioms PaperII.Choices.window_upper
#check PaperII.Choices.Ready.volume
#print axioms PaperII.Choices.Ready.volume
#check PaperII.Choices.Ready.budget
#print axioms PaperII.Choices.Ready.budget
#check PaperII.Choices.Ready.word
#print axioms PaperII.Choices.Ready.word
#check PaperII.Choices.letters_limit
#print axioms PaperII.Choices.letters_limit
#check PaperII.Choices.runs_limit
#print axioms PaperII.Choices.runs_limit
#check PaperII.Choices.constant_deriv
#print axioms PaperII.Choices.constant_deriv
#check PaperII.Choices.increasing
#print axioms PaperII.Choices.increasing
#check PaperII.Choices.sign_rule
#print axioms PaperII.Choices.sign_rule
#check PaperII.Choices.log_error
#print axioms PaperII.Choices.log_error
#check PaperII.Choices.sharp_log
#print axioms PaperII.Choices.sharp_log
#check PaperII.Choices.log_two_bounds
#print axioms PaperII.Choices.log_two_bounds
#check PaperII.Choices.log_ratio_bounds
#print axioms PaperII.Choices.log_ratio_bounds
#check PaperII.Choices.decimal
#print axioms PaperII.Choices.decimal
#check PaperII.CatalanLimit.fixed_order
#print axioms PaperII.CatalanLimit.fixed_order
#check PaperII.CatalanLimit.arbitrarily_large
#print axioms PaperII.CatalanLimit.arbitrarily_large
#check PaperII.CatalanLimit.at_primes
#print axioms PaperII.CatalanLimit.at_primes
#check PaperII.CatalanLimit.sequence
#print axioms PaperII.CatalanLimit.sequence
#check PaperII.CatalanLimit.walk_continuous
#print axioms PaperII.CatalanLimit.walk_continuous
#check PaperII.CatalanLimit.continuous
#print axioms PaperII.CatalanLimit.continuous
#check PaperII.CatalanLimit.ballot
#print axioms PaperII.CatalanLimit.ballot
#check PaperII.CatalanLimit.above
#print axioms PaperII.CatalanLimit.above
#check PaperII.CatalanLimit.closed
#print axioms PaperII.CatalanLimit.closed
#check PaperII.CatalanLimit.count
#print axioms PaperII.CatalanLimit.count
#check PaperII.CatalanLimit.power_lt
#print axioms PaperII.CatalanLimit.power_lt
#check PaperII.CatalanLimit.below
#print axioms PaperII.CatalanLimit.below
