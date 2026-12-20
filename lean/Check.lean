import Conventions

/-! Public definitions, signatures and dependencies of all named proofs. -/

#print Twist.prefixSum
#print Twist.Cut
#print Twist.middle
#print Twist.bump
#print Twist.mirror
#print Twist.Test
#print Twist.weighted
#print Twist.core
#print Twist.smoothed
#print Twist.SmoothBound
#print Twist.InWindow
#print Twist.logCount
#print Twist.strip
#print Twist.Cell
#print Twist.Cell.density
#print Twist.Cell.cost
#print Twist.clean
#print Twist.Cell.sample
#print Twist.Regular
#print Twist.SmoothR
#print Twist.error
#print Twist.PrefixCounts
#print Twist.Size
#print Twist.avg
#print Twist.fibre
#print Twist.Step
#print Twist.Lift
#print Twist.Params
#print Twist.Params.sigma
#print Twist.Params.d
#print Twist.Params.level
#print Twist.Params.scale
#print Twist.Params.extra
#print Twist.Params.budget
#print Twist.Params.fee
#print Twist.Params.width
#print Twist.Params.bias
#print Twist.Params.pivotCap
#print Twist.Window
#print Twist.Window.sample
#print Twist.Window.Admissible
#print Twist.Window.Chebotarev
#print Twist.loss
#print Twist.Binary
#print Twist.avoid
#print Twist.word
#print Twist.score
#print Twist.Signed
#print Twist.Mixed
#print Twist.star
#print Twist.symbol
#print Twist.signAt
#print Twist.Window.Splits
#print Twist.tent
#print Twist.taper
#print Twist.primes
#print Twist.good
#print Twist.bad
#print Twist.Curve
#print Twist.Local
#print Twist.edgeWeight
#print Twist.coeff
#print Twist.sqWeight
#print Twist.U
#print Twist.squares
#print Twist.Explicit
#print Twist.allGood
#print Twist.symSum
#print Twist.Symmetric
#print Twist.RootLaw
#print Twist.Force
#print Twist.WeakBSD
#print Twist.GZK
#print Twist.splitAt
#print Twist.early
#print Twist.late
#print Twist.Params.symCost
#print Twist.rad
#print Twist.mixedMoment
#print Twist.walk
#print Twist.mass
#print Twist.variance
#print Twist.pairings
#print Twist.number
#print Twist.HasRoot
#print Twist.relations
#print Twist.Signs
#print Twist.RadicalAction
#print Twist.action
#print Twist.bits
#print Twist.Binary.space
#print Twist.QuadraticLifts
#print Twist.Selected
#print Twist.Common
#print Twist.BadCost
#print Twist.Params.localCost
#print Twist.Params.rough
#print Twist.retained
#print Twist.linearScore
#print Twist.Params.fine
#print Twist.rankMean
#print Twist.Core
#print Twist.smallPrimes
#print Twist.Band.indices
#print Twist.Band.index
#print Twist.Band.part
#print Twist.Band.top
#print Twist.Params.exponent
#print Twist.Choice
#print Twist.Choice.gap
#print Twist.Choice.moment
#print Twist.Choice.length
#print Twist.Choice.majorant
#print Twist.Band.width
#print Twist.Band.order
#print Twist.Band.base
#print Twist.Band.ratio
#print Twist.Band.Regime
#print Twist.Band.expense
#print Twist.flag
#print Twist.prob
#print Twist.Band.piece
#print Twist.Band.threshold
#print Twist.tail
#print Twist.Band.bound
#print Twist.Band.charge
#print Twist.Band.edge
#print Twist.lengthAt
#print Twist.decay
#print Twist.delta
#print Twist.rankWeight
#print Twist.exponentialMean
#print Twist.Band.weight
#print Twist.Band.Saving
#print Twist.Turan.Positive
#print Twist.Turan.TestFunction
#print Twist.Turan.triangle
#print Twist.Turan.segment
#print Twist.Params.share
#print Twist.densityWeight
#print Twist.removeLog
#print Twist.affine
#print Twist.increment
#print Twist.primeStep
#print Twist.primeStairs
#print Twist.Precise.length
#print Twist.Precise.coordinates
#print Twist.Precise.noise
#print Twist.Precise.fixedCost
#print Twist.Precise.constant
#print Twist.Precise.smallFactor
#print Twist.clSet
#print Twist.Represents
#print Twist.RelativeDisc
#print Twist.Composita
#print Twist.rootSample
#print Twist.Restriction
#print Twist.transition
#print Twist.SmoothEstimate
#print Twist.testCost
#print Twist.CorollaryR
#print Twist.Request
#print Twist.Data

#check Twist.abel
#check Twist.abel_constant
#check Twist.logTwoLower
#check Twist.logTwoUpper
#check Twist.primeLeLog
#check Twist.chebyshev
#check Twist.logPrime
#check Twist.halfRange
#check Twist.initial_sum
#check Twist.halve_sum
#check Twist.SmoothBound.telescope
#check Twist.dyadic_index
#check Twist.InWindow.sub
#check Twist.InWindow.logs
#check Twist.one_integer
#check Twist.InWindow.edge
#check Twist.InWindow.tiny
#check Twist.strip_nonneg
#check Twist.Cut.residual
#check Twist.InWindow.strip_sum
#check Twist.InWindow.trim
#check Twist.smooth_to_sharp
#check Twist.Regular.sample
#check Twist.Regular.density_pos
#check Twist.Regular.density_le
#check Twist.Regular.thin
#check Twist.Regular.log_disc
#check Twist.Regular.degree_le
#check Twist.Regular.time_le
#check Twist.Regular.scaled
#check Twist.logCount_clean
#check Twist.base_two
#check Twist.exp_root
#check Twist.log_ratio
#check Twist.SmoothR.control
#check Twist.Regular.absorb
#check Twist.class_counts
#check Twist.InWindow.total
#check Twist.PrefixCounts.size
#check Twist.Size.ratio
#check Twist.avg_congr
#check Twist.avg_mono
#check Twist.avg_const
#check Twist.avg_add
#check Twist.avg_sub
#check Twist.avg_scale
#check Twist.avg_mul
#check Twist.avg_sum
#check Twist.abs_avg
#check Twist.avg_nonneg
#check Twist.signed_log
#check Twist.signed_cancel
#check Twist.signed_count
#check Twist.signed_average
#check Twist.Step.logarithm
#check Twist.Step.cost
#check Twist.Lift.half
#check Twist.Lift.counts
#check Twist.Params.sigma_pos
#check Twist.Params.sigma_half
#check Twist.Params.d_two
#check Twist.Params.d_pos
#check Twist.Params.K_pos
#check Twist.Params.level_one
#check Twist.Params.level_pos
#check Twist.Params.extra_one
#check Twist.Params.pivot_one
#check Twist.Params.fee_pos
#check Twist.Params.bias_pos
#check Twist.Params.budget_pos
#check Twist.Params.width_pos
#check Twist.Params.bias_identity
#check Twist.primeSums
#check Twist.divisorSum
#check Twist.above_root
#check Twist.deletion
#check Twist.pivots_log
#check Twist.Window.Admissible.t_pos
#check Twist.Window.Admissible.h_pos
#check Twist.Window.Admissible.log_level
#check Twist.Window.Admissible.log_bad
#check Twist.Window.Admissible.enlarged
#check Twist.Window.Admissible.chosen_cost
#check Twist.Window.Admissible.degree
#check Twist.Window.Admissible.good_window
#check Twist.Window.Admissible.count
#check Twist.one_le_loss
#check Twist.log_le_loss
#check Twist.root_le_loss
#check Twist.loss_mul
#check Twist.level_loss
#check Twist.bad_loss
#check Twist.delete_loss
#check Twist.log_small
#check Twist.loss_small
#check Twist.scaled_loss_small
#check Twist.Params.shift_small
#check Twist.Params.bias_small
#check Twist.twice
#check Twist.Binary.restrict
#check Twist.Binary.halve
#check Twist.Binary.pivots
#check Twist.word_sign
#check Twist.flip_in
#check Twist.flip_out
#check Twist.flip_card
#check Twist.flip_subset
#check Twist.word_flip
#check Twist.at_prime
#check Twist.legendre_sign
#check Twist.star_formula
#check Twist.star_mod_four
#check Twist.reciprocity
#check Twist.root_symbol
#check Twist.sign_product
#check Twist.Window.Admissible.relative
#check Twist.Window.Admissible.size
#check Twist.Window.Admissible.character
#check Twist.factor_log
#check Twist.first_power
#check Twist.floor_term
#check Twist.prime_over
#check Twist.ordered_pair
#check Twist.prime_tri_step
#check Twist.abel_difference
#check Twist.abel_sqrt
#check Twist.tent_range
#check Twist.taper_bounds
#check Twist.taper_order
#check Twist.triangle
#check Twist.split_primes
#check Twist.mem_primes
#check Twist.in_primes
#check Twist.log_primes
#check Twist.in_good
#check Twist.log_good
#check Twist.primes_mono
#check Twist.good_mono
#check Twist.support_size
#check Twist.all_good
#check Twist.all_good_subset
#check Twist.split_sufficient
#check Twist.late_indices
#check Twist.late_difference
#check Twist.Params.sym_nonneg
#check Twist.Symmetric.control
#check Twist.centered_prefix
#check Twist.centered_tail
#check Twist.Window.Admissible.prime_info
#check Twist.Window.Admissible.before
#check Twist.Local.bound
#check Twist.Local.sq_bound
#check Twist.Local.linear
#check Twist.Local.quadratic
#check Twist.odd_at
#check Twist.cube_signs
#check Twist.cube_pos
#check Twist.rad_flip
#check Twist.rad_keep
#check Twist.word_neg
#check Twist.cube_cancel
#check Twist.empty_word
#check Twist.mixed_zero
#check Twist.mixed_empty
#check Twist.expand
#check Twist.mixed_comparison
#check Twist.walk_zero
#check Twist.walk_step
#check Twist.cube_majorant
#check Twist.walk_nonneg
#check Twist.pair_flip
#check Twist.walk_erase
#check Twist.pairing_step
#check Twist.even_induction
#check Twist.pairing_bound
#check Twist.even_moment
#check Twist.power_moment
#check Twist.edge_control
#check Twist.sq_control
#check Twist.Local.coeff_bound
#check Twist.Local.mass
#check Twist.Local.coeff_sq
#check Twist.Local.variance
#check Twist.Local.log_conductor
#check Twist.linear_split
#check Twist.square_split
#check Twist.separate
#check Twist.number_add
#check Twist.mem_relations
#check Twist.number_pos
#check Twist.root_quotient
#check Twist.binary_relations
#check Twist.Signs.orthogonal
#check Twist.Signs.row
#check Twist.Signs.energy
#check Twist.Signs.card
#check Twist.RadicalAction.pivots
#check Twist.action_rule
#check Twist.radical_nonzero
#check Twist.action_comp
#check Twist.action_product
#check Twist.action_moves
#check Twist.bits_add
#check Twist.bits_unique
#check Twist.Binary.dimension
#check Twist.RadicalAction.dimension
#check Twist.kummer
#check Twist.field_pivots
#check Twist.Window.Admissible.legendre
#check Twist.Window.Admissible.signed
#check Twist.select_all
#check Twist.select_primes
#check Twist.weight_charge
#check Twist.Local.bad_linear
#check Twist.Local.bad_square
#check Twist.Local.omit
#check Twist.Local.square_abs
#check Twist.Params.local_pos
#check Twist.Params.rough_pos
#check Twist.rank_cost
#check Twist.rank_reduced
#check Twist.rank_inequality
#check Twist.rough_rank
#check Twist.retained_good
#check Twist.trivial_score
#check Twist.centered_head_log
#check Twist.centered_head
#check Twist.square_half
#check Twist.Params.fine_pos
#check Twist.fine_rank
#check Twist.singleton_estimate
#check Twist.average_detector
#check Twist.mean_detector
#check Twist.mean_bound
#check Twist.first_moment
#check Twist.optimized_mean
#check Twist.common_selection
#check Twist.factorial_lower
#check Twist.reciprocal_charge
#check Twist.higher_factor
#check Twist.mem_smallPrimes
#check Twist.primary_weight
#check Twist.mertens
#check Twist.Band.mem_indices
#check Twist.Band.active
#check Twist.Band.location
#check Twist.Band.shorter
#check Twist.Band.top_nonneg
#check Twist.Params.exponent_pos
#check Twist.choose_order
#check Twist.Choice.gap_pos
#check Twist.Choice.A_pos
#check Twist.Choice.A_one
#check Twist.Choice.slope_pos
#check Twist.Choice.slope_one
#check Twist.Choice.majorant_pos
#check Twist.Choice.order_parameters
#check Twist.Band.exponent_ceiling
#check Twist.Band.base_one
#check Twist.Band.Regime.l_one
#check Twist.Band.Regime.l_pos
#check Twist.Band.Regime.l_le
#check Twist.Band.Regime.r_pos
#check Twist.Band.Regime.t_pos
#check Twist.Band.Regime.support_eq
#check Twist.Band.Regime.support_upper
#check Twist.Band.Regime.enough
#check Twist.Band.Regime.small
#check Twist.Band.Regime.before
#check Twist.Band.cube_small
#check Twist.Band.small_cost
#check Twist.Band.expense_pos
#check Twist.Band.small_bias
#check Twist.Band.short_sum
#check Twist.Band.band_sum
#check Twist.Band.band_coeff
#check Twist.Band.band_variance
#check Twist.Band.band_mass
#check Twist.flag_yes
#check Twist.flag_no
#check Twist.prob_eq
#check Twist.prob_mono
#check Twist.prob_congr
#check Twist.prob_unit
#check Twist.prob_none
#check Twist.even_markov
#check Twist.detector_moment
#check Twist.Band.local_moment
#check Twist.Band.support_slack
#check Twist.Band.base_slack
#check Twist.Band.Regime.order_bound
#check Twist.Band.Regime.twice_order
#check Twist.Band.Regime.order_le
#check Twist.Band.Regime.budget
#check Twist.Band.Regime.limit
#check Twist.Band.Regime.absorbs
#check Twist.Band.threshold_pos
#check Twist.Band.reciprocal_squares
#check Twist.Band.small_thresholds
#check Twist.Band.split_sum
#check Twist.Band.large_part
#check Twist.Band.probability_cover
#check Twist.Band.Regime.scale_id
#check Twist.Band.Regime.control_mass
#check Twist.Band.Regime.control_variance
#check Twist.Choice.length_eq
#check Twist.Choice.moment_bound
#check Twist.Choice.moment_le
#check Twist.Choice.length_lower
#check Twist.Choice.length_upper
#check Twist.Choice.length_gap
#check Twist.Choice.budget
#check Twist.Choice.product_limit
#check Twist.Choice.absorption
#check Twist.Choice.growing_order
#check Twist.Choice.scale_id
#check Twist.Choice.control_variance
#check Twist.Choice.control_mass
#check Twist.Choice.absorb_both
#check Twist.Choice.force_score
#check Twist.Choice.markov_step
#check Twist.Choice.large_rank
#check Twist.Band.Regime.detects
#check Twist.Band.Regime.price
#check Twist.Band.Regime.cover
#check Twist.Band.log_index
#check Twist.Band.Regime.order_floor
#check Twist.Band.Regime.log_floor
#check Twist.Band.Regime.log_cost
#check Twist.Band.Regime.power_price
#check Twist.Band.Regime.summed
#check Twist.Band.edge_mono
#check Twist.Band.edge_one
#check Twist.individual
#check Twist.length_bounds
#check Twist.mestre
#check Twist.rank_cutoff
#check Twist.Band.rank_scales
#check Twist.Band.time_scales
#check Twist.Band.endpoint_tail
#check Twist.Choice.power_estimate
#check Twist.bounded_decay
#check Twist.decay_mono
#check Twist.geometricBound
#check Twist.deltaSum
#check Twist.deltaBound
#check Twist.truncateDelta
#check Twist.finite_summation
#check Twist.logShift
#check Twist.logGrowth
#check Twist.momentDecay
#check Twist.Choice.uniform
#check Twist.uniform_tail
#check Twist.sumFromTail
#check Twist.tail_card
#check Twist.moment_from_tail
#check Twist.uniform_moment
#check Twist.Band.first_shift
#check Twist.Band.second_shift
#check Twist.Band.below
#check Twist.Band.at_edge
#check Twist.Band.paid
#check Twist.Band.geometric_majorant
#check Twist.Band.integrate
#check Twist.Band.endpoint_moment
#check Twist.Band.first_critical
#check Twist.Band.both_critical
#check Twist.Band.algebraic_edge
#check Twist.Band.algebraic_weight
#check Twist.Turan.off_diagonal
#check Twist.Turan.cross
#check Twist.Turan.same_row
#check Twist.Turan.finite_rows
#check Twist.Turan.reflection
#check Twist.Turan.paired_integral
#check Twist.Turan.upper
#check Twist.Turan.product
#check Twist.Turan.product_integrable
#check Twist.Turan.overlap
#check Twist.Turan.triangle_positive
#check Twist.Turan.triangle_test
#check Twist.Turan.attains
#check Twist.Turan.extremal
#check Twist.Turan.conductor_term
#check Twist.parity_floor
#check Twist.odd_floor
#check Twist.share_positive
#check Twist.fixed_share
#check Twist.theorem2
#check Twist.theorem2_gzk
#check Twist.cyclotomic_budget
#check Twist.modulus_smaller
#check Twist.density_deriv
#check Twist.density_continuous
#check Twist.affine_integrable
#check Twist.affine_value
#check Twist.remove_mono
#check Twist.integrable_increment
#check Twist.integrate_increment
#check Twist.log_steps
#check Twist.integration_count
#check Twist.stair_value
#check Twist.step_integrable
#check Twist.step_value
#check Twist.stairs_integral
#check Twist.triangle_lower
#check Twist.tiny_primes
#check Twist.triangle_primes
#check Twist.good_triangle
#check Twist.square_value
#check Twist.Precise.available
#check Twist.Precise.coordinates_one
#check Twist.Precise.noise_log
#check Twist.Precise.noise_one
#check Twist.Precise.exact_losses
#check Twist.Precise.cost_mean
#check Twist.Precise.constant_pos
#check Twist.Precise.divide
#check Twist.Precise.mean_rate
#check Twist.Precise.odd_rate
#check Twist.Precise.loss_mono
#check Twist.Precise.loss_le
#check Twist.Precise.general_size
#check Twist.Precise.small_degree
#check Twist.Precise.smallFactor_pos
#check Twist.Precise.small_size
#check Twist.Precise.time_rate
#check Twist.Precise.rate_from
#check Twist.Precise.general_rate
#check Twist.Precise.low_growth
#check Twist.PrefixCounts.integral
#check Twist.equal_weights
#check Twist.Params.bias_vanishes
#check Twist.upper_logs
#check Twist.size_ratio
#check Twist.sample_asymptotic
#check Twist.theorem1
#check Twist.theorem1_moment
#check Twist.algebraic_tail
#check Twist.algebraic_moment
#check Twist.character_class
#check Twist.product_class
#check Twist.product_card
#check Twist.unit_degree
#check Twist.product_degree
#check Twist.RelativeDisc.unramified
#check Twist.Represents.regular
#check Twist.Represents.sample
#check Twist.Represents.above
#check Twist.Represents.tagged
#check Twist.Represents.toLift
#check Twist.Composita.lifts
#check Twist.make_core
#check Twist.Restriction.force
#check Twist.sign_in_base
#check Twist.sign_incompatible
#check Twist.sign_compatible
#check Twist.sign_adjoined
#check Twist.transition_symmetry
#check Twist.transition_cut
#check Twist.transition_smooth
#check Twist.transition_antitone
#check Twist.tests_smooth
#check Twist.Cut.support
#check Twist.cut_integral
#check Twist.test_integral
#check Twist.cost_bound
#check Twist.CorollaryR.specialize
#check Twist.Data.step
#check Twist.Data.regular
#check Twist.Data.admissible
#check Twist.Data.core
#check Twist.Data.odd
#check Twist.Article.sample
#check Twist.Article.counting
#check Twist.Article.time_bound
#check Twist.sum_of_average
#check Twist.union_average
#check Twist.union_interval
#check Twist.Article.rank_tails
#check Twist.Article.moments
#check Twist.Article.refined_tail
#check Twist.Article.critical_moments
#check Twist.Article.double_endpoint
#check Twist.Article.odd_classes
#check Twist.Article.quantified_odd
#check Twist.Article.dyadic_odd
#check Twist.Article.odd_joint
#check Twist.Article.joint_identity
#check Twist.Article.joint_rate
#check Twist.Article.joint_dyadic
#check Twist.Article.algebraic_identity
#check Twist.Article.fixed_bounds
#check Twist.Article.normalization
#check Twist.Article.character_normalization
#check Twist.Article.conditional_rank_transfer

#print axioms Twist.abel
#print axioms Twist.abel_constant
#print axioms Twist.logTwoLower
#print axioms Twist.logTwoUpper
#print axioms Twist.primeLeLog
#print axioms Twist.chebyshev
#print axioms Twist.logPrime
#print axioms Twist.halfRange
#print axioms Twist.initial_sum
#print axioms Twist.halve_sum
#print axioms Twist.SmoothBound.telescope
#print axioms Twist.dyadic_index
#print axioms Twist.InWindow.sub
#print axioms Twist.InWindow.logs
#print axioms Twist.one_integer
#print axioms Twist.InWindow.edge
#print axioms Twist.InWindow.tiny
#print axioms Twist.strip_nonneg
#print axioms Twist.Cut.residual
#print axioms Twist.InWindow.strip_sum
#print axioms Twist.InWindow.trim
#print axioms Twist.smooth_to_sharp
#print axioms Twist.Regular.sample
#print axioms Twist.Regular.density_pos
#print axioms Twist.Regular.density_le
#print axioms Twist.Regular.thin
#print axioms Twist.Regular.log_disc
#print axioms Twist.Regular.degree_le
#print axioms Twist.Regular.time_le
#print axioms Twist.Regular.scaled
#print axioms Twist.logCount_clean
#print axioms Twist.base_two
#print axioms Twist.exp_root
#print axioms Twist.log_ratio
#print axioms Twist.SmoothR.control
#print axioms Twist.Regular.absorb
#print axioms Twist.class_counts
#print axioms Twist.InWindow.total
#print axioms Twist.PrefixCounts.size
#print axioms Twist.Size.ratio
#print axioms Twist.avg_congr
#print axioms Twist.avg_mono
#print axioms Twist.avg_const
#print axioms Twist.avg_add
#print axioms Twist.avg_sub
#print axioms Twist.avg_scale
#print axioms Twist.avg_mul
#print axioms Twist.avg_sum
#print axioms Twist.abs_avg
#print axioms Twist.avg_nonneg
#print axioms Twist.signed_log
#print axioms Twist.signed_cancel
#print axioms Twist.signed_count
#print axioms Twist.signed_average
#print axioms Twist.Step.logarithm
#print axioms Twist.Step.cost
#print axioms Twist.Lift.half
#print axioms Twist.Lift.counts
#print axioms Twist.Params.sigma_pos
#print axioms Twist.Params.sigma_half
#print axioms Twist.Params.d_two
#print axioms Twist.Params.d_pos
#print axioms Twist.Params.K_pos
#print axioms Twist.Params.level_one
#print axioms Twist.Params.level_pos
#print axioms Twist.Params.extra_one
#print axioms Twist.Params.pivot_one
#print axioms Twist.Params.fee_pos
#print axioms Twist.Params.bias_pos
#print axioms Twist.Params.budget_pos
#print axioms Twist.Params.width_pos
#print axioms Twist.Params.bias_identity
#print axioms Twist.primeSums
#print axioms Twist.divisorSum
#print axioms Twist.above_root
#print axioms Twist.deletion
#print axioms Twist.pivots_log
#print axioms Twist.Window.Admissible.t_pos
#print axioms Twist.Window.Admissible.h_pos
#print axioms Twist.Window.Admissible.log_level
#print axioms Twist.Window.Admissible.log_bad
#print axioms Twist.Window.Admissible.enlarged
#print axioms Twist.Window.Admissible.chosen_cost
#print axioms Twist.Window.Admissible.degree
#print axioms Twist.Window.Admissible.good_window
#print axioms Twist.Window.Admissible.count
#print axioms Twist.one_le_loss
#print axioms Twist.log_le_loss
#print axioms Twist.root_le_loss
#print axioms Twist.loss_mul
#print axioms Twist.level_loss
#print axioms Twist.bad_loss
#print axioms Twist.delete_loss
#print axioms Twist.log_small
#print axioms Twist.loss_small
#print axioms Twist.scaled_loss_small
#print axioms Twist.Params.shift_small
#print axioms Twist.Params.bias_small
#print axioms Twist.twice
#print axioms Twist.Binary.restrict
#print axioms Twist.Binary.halve
#print axioms Twist.Binary.pivots
#print axioms Twist.word_sign
#print axioms Twist.flip_in
#print axioms Twist.flip_out
#print axioms Twist.flip_card
#print axioms Twist.flip_subset
#print axioms Twist.word_flip
#print axioms Twist.at_prime
#print axioms Twist.legendre_sign
#print axioms Twist.star_formula
#print axioms Twist.star_mod_four
#print axioms Twist.reciprocity
#print axioms Twist.root_symbol
#print axioms Twist.sign_product
#print axioms Twist.Window.Admissible.relative
#print axioms Twist.Window.Admissible.size
#print axioms Twist.Window.Admissible.character
#print axioms Twist.factor_log
#print axioms Twist.first_power
#print axioms Twist.floor_term
#print axioms Twist.prime_over
#print axioms Twist.ordered_pair
#print axioms Twist.prime_tri_step
#print axioms Twist.abel_difference
#print axioms Twist.abel_sqrt
#print axioms Twist.tent_range
#print axioms Twist.taper_bounds
#print axioms Twist.taper_order
#print axioms Twist.triangle
#print axioms Twist.split_primes
#print axioms Twist.mem_primes
#print axioms Twist.in_primes
#print axioms Twist.log_primes
#print axioms Twist.in_good
#print axioms Twist.log_good
#print axioms Twist.primes_mono
#print axioms Twist.good_mono
#print axioms Twist.support_size
#print axioms Twist.all_good
#print axioms Twist.all_good_subset
#print axioms Twist.split_sufficient
#print axioms Twist.late_indices
#print axioms Twist.late_difference
#print axioms Twist.Params.sym_nonneg
#print axioms Twist.Symmetric.control
#print axioms Twist.centered_prefix
#print axioms Twist.centered_tail
#print axioms Twist.Window.Admissible.prime_info
#print axioms Twist.Window.Admissible.before
#print axioms Twist.Local.bound
#print axioms Twist.Local.sq_bound
#print axioms Twist.Local.linear
#print axioms Twist.Local.quadratic
#print axioms Twist.odd_at
#print axioms Twist.cube_signs
#print axioms Twist.cube_pos
#print axioms Twist.rad_flip
#print axioms Twist.rad_keep
#print axioms Twist.word_neg
#print axioms Twist.cube_cancel
#print axioms Twist.empty_word
#print axioms Twist.mixed_zero
#print axioms Twist.mixed_empty
#print axioms Twist.expand
#print axioms Twist.mixed_comparison
#print axioms Twist.walk_zero
#print axioms Twist.walk_step
#print axioms Twist.cube_majorant
#print axioms Twist.walk_nonneg
#print axioms Twist.pair_flip
#print axioms Twist.walk_erase
#print axioms Twist.pairing_step
#print axioms Twist.even_induction
#print axioms Twist.pairing_bound
#print axioms Twist.even_moment
#print axioms Twist.power_moment
#print axioms Twist.edge_control
#print axioms Twist.sq_control
#print axioms Twist.Local.coeff_bound
#print axioms Twist.Local.mass
#print axioms Twist.Local.coeff_sq
#print axioms Twist.Local.variance
#print axioms Twist.Local.log_conductor
#print axioms Twist.linear_split
#print axioms Twist.square_split
#print axioms Twist.separate
#print axioms Twist.number_add
#print axioms Twist.mem_relations
#print axioms Twist.number_pos
#print axioms Twist.root_quotient
#print axioms Twist.binary_relations
#print axioms Twist.Signs.orthogonal
#print axioms Twist.Signs.row
#print axioms Twist.Signs.energy
#print axioms Twist.Signs.card
#print axioms Twist.RadicalAction.pivots
#print axioms Twist.action_rule
#print axioms Twist.radical_nonzero
#print axioms Twist.action_comp
#print axioms Twist.action_product
#print axioms Twist.action_moves
#print axioms Twist.bits_add
#print axioms Twist.bits_unique
#print axioms Twist.Binary.dimension
#print axioms Twist.RadicalAction.dimension
#print axioms Twist.kummer
#print axioms Twist.field_pivots
#print axioms Twist.Window.Admissible.legendre
#print axioms Twist.Window.Admissible.signed
#print axioms Twist.select_all
#print axioms Twist.select_primes
#print axioms Twist.weight_charge
#print axioms Twist.Local.bad_linear
#print axioms Twist.Local.bad_square
#print axioms Twist.Local.omit
#print axioms Twist.Local.square_abs
#print axioms Twist.Params.local_pos
#print axioms Twist.Params.rough_pos
#print axioms Twist.rank_cost
#print axioms Twist.rank_reduced
#print axioms Twist.rank_inequality
#print axioms Twist.rough_rank
#print axioms Twist.retained_good
#print axioms Twist.trivial_score
#print axioms Twist.centered_head_log
#print axioms Twist.centered_head
#print axioms Twist.square_half
#print axioms Twist.Params.fine_pos
#print axioms Twist.fine_rank
#print axioms Twist.singleton_estimate
#print axioms Twist.average_detector
#print axioms Twist.mean_detector
#print axioms Twist.mean_bound
#print axioms Twist.first_moment
#print axioms Twist.optimized_mean
#print axioms Twist.common_selection
#print axioms Twist.factorial_lower
#print axioms Twist.reciprocal_charge
#print axioms Twist.higher_factor
#print axioms Twist.mem_smallPrimes
#print axioms Twist.primary_weight
#print axioms Twist.mertens
#print axioms Twist.Band.mem_indices
#print axioms Twist.Band.active
#print axioms Twist.Band.location
#print axioms Twist.Band.shorter
#print axioms Twist.Band.top_nonneg
#print axioms Twist.Params.exponent_pos
#print axioms Twist.choose_order
#print axioms Twist.Choice.gap_pos
#print axioms Twist.Choice.A_pos
#print axioms Twist.Choice.A_one
#print axioms Twist.Choice.slope_pos
#print axioms Twist.Choice.slope_one
#print axioms Twist.Choice.majorant_pos
#print axioms Twist.Choice.order_parameters
#print axioms Twist.Band.exponent_ceiling
#print axioms Twist.Band.base_one
#print axioms Twist.Band.Regime.l_one
#print axioms Twist.Band.Regime.l_pos
#print axioms Twist.Band.Regime.l_le
#print axioms Twist.Band.Regime.r_pos
#print axioms Twist.Band.Regime.t_pos
#print axioms Twist.Band.Regime.support_eq
#print axioms Twist.Band.Regime.support_upper
#print axioms Twist.Band.Regime.enough
#print axioms Twist.Band.Regime.small
#print axioms Twist.Band.Regime.before
#print axioms Twist.Band.cube_small
#print axioms Twist.Band.small_cost
#print axioms Twist.Band.expense_pos
#print axioms Twist.Band.small_bias
#print axioms Twist.Band.short_sum
#print axioms Twist.Band.band_sum
#print axioms Twist.Band.band_coeff
#print axioms Twist.Band.band_variance
#print axioms Twist.Band.band_mass
#print axioms Twist.flag_yes
#print axioms Twist.flag_no
#print axioms Twist.prob_eq
#print axioms Twist.prob_mono
#print axioms Twist.prob_congr
#print axioms Twist.prob_unit
#print axioms Twist.prob_none
#print axioms Twist.even_markov
#print axioms Twist.detector_moment
#print axioms Twist.Band.local_moment
#print axioms Twist.Band.support_slack
#print axioms Twist.Band.base_slack
#print axioms Twist.Band.Regime.order_bound
#print axioms Twist.Band.Regime.twice_order
#print axioms Twist.Band.Regime.order_le
#print axioms Twist.Band.Regime.budget
#print axioms Twist.Band.Regime.limit
#print axioms Twist.Band.Regime.absorbs
#print axioms Twist.Band.threshold_pos
#print axioms Twist.Band.reciprocal_squares
#print axioms Twist.Band.small_thresholds
#print axioms Twist.Band.split_sum
#print axioms Twist.Band.large_part
#print axioms Twist.Band.probability_cover
#print axioms Twist.Band.Regime.scale_id
#print axioms Twist.Band.Regime.control_mass
#print axioms Twist.Band.Regime.control_variance
#print axioms Twist.Choice.length_eq
#print axioms Twist.Choice.moment_bound
#print axioms Twist.Choice.moment_le
#print axioms Twist.Choice.length_lower
#print axioms Twist.Choice.length_upper
#print axioms Twist.Choice.length_gap
#print axioms Twist.Choice.budget
#print axioms Twist.Choice.product_limit
#print axioms Twist.Choice.absorption
#print axioms Twist.Choice.growing_order
#print axioms Twist.Choice.scale_id
#print axioms Twist.Choice.control_variance
#print axioms Twist.Choice.control_mass
#print axioms Twist.Choice.absorb_both
#print axioms Twist.Choice.force_score
#print axioms Twist.Choice.markov_step
#print axioms Twist.Choice.large_rank
#print axioms Twist.Band.Regime.detects
#print axioms Twist.Band.Regime.price
#print axioms Twist.Band.Regime.cover
#print axioms Twist.Band.log_index
#print axioms Twist.Band.Regime.order_floor
#print axioms Twist.Band.Regime.log_floor
#print axioms Twist.Band.Regime.log_cost
#print axioms Twist.Band.Regime.power_price
#print axioms Twist.Band.Regime.summed
#print axioms Twist.Band.edge_mono
#print axioms Twist.Band.edge_one
#print axioms Twist.individual
#print axioms Twist.length_bounds
#print axioms Twist.mestre
#print axioms Twist.rank_cutoff
#print axioms Twist.Band.rank_scales
#print axioms Twist.Band.time_scales
#print axioms Twist.Band.endpoint_tail
#print axioms Twist.Choice.power_estimate
#print axioms Twist.bounded_decay
#print axioms Twist.decay_mono
#print axioms Twist.geometricBound
#print axioms Twist.deltaSum
#print axioms Twist.deltaBound
#print axioms Twist.truncateDelta
#print axioms Twist.finite_summation
#print axioms Twist.logShift
#print axioms Twist.logGrowth
#print axioms Twist.momentDecay
#print axioms Twist.Choice.uniform
#print axioms Twist.uniform_tail
#print axioms Twist.sumFromTail
#print axioms Twist.tail_card
#print axioms Twist.moment_from_tail
#print axioms Twist.uniform_moment
#print axioms Twist.Band.first_shift
#print axioms Twist.Band.second_shift
#print axioms Twist.Band.below
#print axioms Twist.Band.at_edge
#print axioms Twist.Band.paid
#print axioms Twist.Band.geometric_majorant
#print axioms Twist.Band.integrate
#print axioms Twist.Band.endpoint_moment
#print axioms Twist.Band.first_critical
#print axioms Twist.Band.both_critical
#print axioms Twist.Band.algebraic_edge
#print axioms Twist.Band.algebraic_weight
#print axioms Twist.Turan.off_diagonal
#print axioms Twist.Turan.cross
#print axioms Twist.Turan.same_row
#print axioms Twist.Turan.finite_rows
#print axioms Twist.Turan.reflection
#print axioms Twist.Turan.paired_integral
#print axioms Twist.Turan.upper
#print axioms Twist.Turan.product
#print axioms Twist.Turan.product_integrable
#print axioms Twist.Turan.overlap
#print axioms Twist.Turan.triangle_positive
#print axioms Twist.Turan.triangle_test
#print axioms Twist.Turan.attains
#print axioms Twist.Turan.extremal
#print axioms Twist.Turan.conductor_term
#print axioms Twist.parity_floor
#print axioms Twist.odd_floor
#print axioms Twist.share_positive
#print axioms Twist.fixed_share
#print axioms Twist.theorem2
#print axioms Twist.theorem2_gzk
#print axioms Twist.cyclotomic_budget
#print axioms Twist.modulus_smaller
#print axioms Twist.density_deriv
#print axioms Twist.density_continuous
#print axioms Twist.affine_integrable
#print axioms Twist.affine_value
#print axioms Twist.remove_mono
#print axioms Twist.integrable_increment
#print axioms Twist.integrate_increment
#print axioms Twist.log_steps
#print axioms Twist.integration_count
#print axioms Twist.stair_value
#print axioms Twist.step_integrable
#print axioms Twist.step_value
#print axioms Twist.stairs_integral
#print axioms Twist.triangle_lower
#print axioms Twist.tiny_primes
#print axioms Twist.triangle_primes
#print axioms Twist.good_triangle
#print axioms Twist.square_value
#print axioms Twist.Precise.available
#print axioms Twist.Precise.coordinates_one
#print axioms Twist.Precise.noise_log
#print axioms Twist.Precise.noise_one
#print axioms Twist.Precise.exact_losses
#print axioms Twist.Precise.cost_mean
#print axioms Twist.Precise.constant_pos
#print axioms Twist.Precise.divide
#print axioms Twist.Precise.mean_rate
#print axioms Twist.Precise.odd_rate
#print axioms Twist.Precise.loss_mono
#print axioms Twist.Precise.loss_le
#print axioms Twist.Precise.general_size
#print axioms Twist.Precise.small_degree
#print axioms Twist.Precise.smallFactor_pos
#print axioms Twist.Precise.small_size
#print axioms Twist.Precise.time_rate
#print axioms Twist.Precise.rate_from
#print axioms Twist.Precise.general_rate
#print axioms Twist.Precise.low_growth
#print axioms Twist.PrefixCounts.integral
#print axioms Twist.equal_weights
#print axioms Twist.Params.bias_vanishes
#print axioms Twist.upper_logs
#print axioms Twist.size_ratio
#print axioms Twist.sample_asymptotic
#print axioms Twist.theorem1
#print axioms Twist.theorem1_moment
#print axioms Twist.algebraic_tail
#print axioms Twist.algebraic_moment
#print axioms Twist.character_class
#print axioms Twist.product_class
#print axioms Twist.product_card
#print axioms Twist.unit_degree
#print axioms Twist.product_degree
#print axioms Twist.RelativeDisc.unramified
#print axioms Twist.Represents.regular
#print axioms Twist.Represents.sample
#print axioms Twist.Represents.above
#print axioms Twist.Represents.tagged
#print axioms Twist.Represents.toLift
#print axioms Twist.Composita.lifts
#print axioms Twist.make_core
#print axioms Twist.Restriction.force
#print axioms Twist.sign_in_base
#print axioms Twist.sign_incompatible
#print axioms Twist.sign_compatible
#print axioms Twist.sign_adjoined
#print axioms Twist.transition_symmetry
#print axioms Twist.transition_cut
#print axioms Twist.transition_smooth
#print axioms Twist.transition_antitone
#print axioms Twist.tests_smooth
#print axioms Twist.Cut.support
#print axioms Twist.cut_integral
#print axioms Twist.test_integral
#print axioms Twist.cost_bound
#print axioms Twist.CorollaryR.specialize
#print axioms Twist.Data.step
#print axioms Twist.Data.regular
#print axioms Twist.Data.admissible
#print axioms Twist.Data.core
#print axioms Twist.Data.odd
#print axioms Twist.Article.sample
#print axioms Twist.Article.counting
#print axioms Twist.Article.time_bound
#print axioms Twist.sum_of_average
#print axioms Twist.union_average
#print axioms Twist.union_interval
#print axioms Twist.Article.rank_tails
#print axioms Twist.Article.moments
#print axioms Twist.Article.refined_tail
#print axioms Twist.Article.critical_moments
#print axioms Twist.Article.double_endpoint
#print axioms Twist.Article.odd_classes
#print axioms Twist.Article.quantified_odd
#print axioms Twist.Article.dyadic_odd
#print axioms Twist.Article.odd_joint
#print axioms Twist.Article.joint_identity
#print axioms Twist.Article.joint_rate
#print axioms Twist.Article.joint_dyadic
#print axioms Twist.Article.algebraic_identity
#print axioms Twist.Article.fixed_bounds
#print axioms Twist.Article.normalization
#print axioms Twist.Article.character_normalization
#print axioms Twist.Article.conditional_rank_transfer
