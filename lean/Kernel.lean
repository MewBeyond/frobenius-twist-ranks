import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Twists).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Twists").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Twists." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  for key in [`Twist.prefixSum, `Twist.Cut, `Twist.middle,
      `Twist.bump, `Twist.mirror, `Twist.Test,
      `Twist.weighted, `Twist.core, `Twist.smoothed,
      `Twist.SmoothBound, `Twist.InWindow, `Twist.logCount,
      `Twist.strip, `Twist.Cell, `Twist.Cell.density,
      `Twist.Cell.cost, `Twist.clean, `Twist.Cell.sample,
      `Twist.Regular, `Twist.SmoothR, `Twist.error,
      `Twist.PrefixCounts, `Twist.Size, `Twist.avg,
      `Twist.fibre, `Twist.Step, `Twist.Lift,
      `Twist.Params, `Twist.Params.sigma, `Twist.Params.d,
      `Twist.Params.level, `Twist.Params.scale, `Twist.Params.extra,
      `Twist.Params.budget, `Twist.Params.fee, `Twist.Params.width,
      `Twist.Params.bias, `Twist.Params.pivotCap, `Twist.Window,
      `Twist.Window.sample, `Twist.Window.Admissible, `Twist.Window.Chebotarev,
      `Twist.loss, `Twist.Binary, `Twist.avoid,
      `Twist.word, `Twist.score, `Twist.Signed,
      `Twist.Mixed, `Twist.star, `Twist.symbol,
      `Twist.signAt, `Twist.Window.Splits, `Twist.tent,
      `Twist.taper, `Twist.primes, `Twist.good,
      `Twist.bad, `Twist.Curve, `Twist.Local,
      `Twist.edgeWeight, `Twist.coeff, `Twist.sqWeight,
      `Twist.U, `Twist.squares, `Twist.Explicit,
      `Twist.allGood, `Twist.symSum, `Twist.Symmetric,
      `Twist.RootLaw, `Twist.Force, `Twist.WeakBSD,
      `Twist.GZK, `Twist.splitAt, `Twist.early] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  for key in [`Twist.late, `Twist.Params.symCost, `Twist.rad,
      `Twist.mixedMoment, `Twist.walk, `Twist.mass,
      `Twist.variance, `Twist.pairings, `Twist.number,
      `Twist.HasRoot, `Twist.relations, `Twist.Signs,
      `Twist.RadicalAction, `Twist.action, `Twist.bits,
      `Twist.Binary.space, `Twist.QuadraticLifts, `Twist.Selected,
      `Twist.Common, `Twist.BadCost, `Twist.Params.localCost,
      `Twist.Params.rough, `Twist.retained, `Twist.linearScore,
      `Twist.Params.fine, `Twist.rankMean, `Twist.Core,
      `Twist.smallPrimes, `Twist.Band.indices, `Twist.Band.index,
      `Twist.Band.part, `Twist.Band.top, `Twist.Params.exponent,
      `Twist.Choice, `Twist.Choice.gap, `Twist.Choice.moment,
      `Twist.Choice.length, `Twist.Choice.majorant, `Twist.Band.width,
      `Twist.Band.order, `Twist.Band.base, `Twist.Band.ratio,
      `Twist.Band.Regime, `Twist.Band.expense, `Twist.flag,
      `Twist.prob, `Twist.Band.piece, `Twist.Band.threshold,
      `Twist.tail, `Twist.Band.bound, `Twist.Band.charge,
      `Twist.Band.edge, `Twist.lengthAt, `Twist.decay,
      `Twist.delta, `Twist.rankWeight, `Twist.exponentialMean,
      `Twist.Band.weight, `Twist.Band.Saving, `Twist.Turan.Positive,
      `Twist.Turan.TestFunction, `Twist.Turan.triangle, `Twist.Turan.segment,
      `Twist.Params.share, `Twist.densityWeight, `Twist.removeLog,
      `Twist.affine, `Twist.increment, `Twist.primeStep,
      `Twist.primeStairs, `Twist.Precise.length, `Twist.Precise.coordinates,
      `Twist.Precise.noise, `Twist.Precise.fixedCost, `Twist.Precise.constant] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  for key in [`Twist.Precise.smallFactor, `Twist.clSet, `Twist.Represents,
      `Twist.RelativeDisc, `Twist.Composita, `Twist.rootSample,
      `Twist.Restriction, `Twist.transition, `Twist.SmoothEstimate,
      `Twist.testCost, `Twist.CorollaryR, `Twist.Request,
      `Twist.Data, `Twist.abel, `Twist.abel_constant,
      `Twist.logTwoLower, `Twist.logTwoUpper, `Twist.primeLeLog,
      `Twist.chebyshev, `Twist.logPrime, `Twist.halfRange,
      `Twist.initial_sum, `Twist.halve_sum, `Twist.SmoothBound.telescope,
      `Twist.dyadic_index, `Twist.InWindow.sub, `Twist.InWindow.logs,
      `Twist.one_integer, `Twist.InWindow.edge, `Twist.InWindow.tiny,
      `Twist.strip_nonneg, `Twist.Cut.residual, `Twist.InWindow.strip_sum,
      `Twist.InWindow.trim, `Twist.smooth_to_sharp, `Twist.Regular.sample,
      `Twist.Regular.density_pos, `Twist.Regular.density_le, `Twist.Regular.thin,
      `Twist.Regular.log_disc, `Twist.Regular.degree_le, `Twist.Regular.time_le,
      `Twist.Regular.scaled, `Twist.logCount_clean, `Twist.base_two,
      `Twist.exp_root, `Twist.log_ratio, `Twist.SmoothR.control,
      `Twist.Regular.absorb, `Twist.class_counts, `Twist.InWindow.total,
      `Twist.PrefixCounts.size, `Twist.Size.ratio, `Twist.avg_congr,
      `Twist.avg_mono, `Twist.avg_const, `Twist.avg_add,
      `Twist.avg_sub, `Twist.avg_scale, `Twist.avg_mul,
      `Twist.avg_sum, `Twist.abs_avg, `Twist.avg_nonneg,
      `Twist.signed_log, `Twist.signed_cancel, `Twist.signed_count,
      `Twist.signed_average, `Twist.Step.logarithm, `Twist.Step.cost,
      `Twist.Lift.half, `Twist.Lift.counts, `Twist.Params.sigma_pos,
      `Twist.Params.sigma_half, `Twist.Params.d_two, `Twist.Params.d_pos] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  for key in [`Twist.Params.K_pos, `Twist.Params.level_one, `Twist.Params.level_pos,
      `Twist.Params.extra_one, `Twist.Params.pivot_one, `Twist.Params.fee_pos,
      `Twist.Params.bias_pos, `Twist.Params.budget_pos, `Twist.Params.width_pos,
      `Twist.Params.bias_identity, `Twist.primeSums, `Twist.divisorSum,
      `Twist.above_root, `Twist.deletion, `Twist.pivots_log,
      `Twist.Window.Admissible.t_pos, `Twist.Window.Admissible.h_pos, `Twist.Window.Admissible.log_level,
      `Twist.Window.Admissible.log_bad, `Twist.Window.Admissible.enlarged, `Twist.Window.Admissible.chosen_cost,
      `Twist.Window.Admissible.degree, `Twist.Window.Admissible.good_window, `Twist.Window.Admissible.count,
      `Twist.one_le_loss, `Twist.log_le_loss, `Twist.root_le_loss,
      `Twist.loss_mul, `Twist.level_loss, `Twist.bad_loss,
      `Twist.delete_loss, `Twist.log_small, `Twist.loss_small,
      `Twist.scaled_loss_small, `Twist.Params.shift_small, `Twist.Params.bias_small,
      `Twist.twice, `Twist.Binary.restrict, `Twist.Binary.halve,
      `Twist.Binary.pivots, `Twist.word_sign, `Twist.flip_in,
      `Twist.flip_out, `Twist.flip_card, `Twist.flip_subset,
      `Twist.word_flip, `Twist.at_prime, `Twist.legendre_sign,
      `Twist.star_formula, `Twist.star_mod_four, `Twist.reciprocity,
      `Twist.root_symbol, `Twist.sign_product, `Twist.Window.Admissible.relative,
      `Twist.Window.Admissible.size, `Twist.Window.Admissible.character, `Twist.factor_log,
      `Twist.first_power, `Twist.floor_term, `Twist.prime_over,
      `Twist.ordered_pair, `Twist.prime_tri_step, `Twist.abel_difference,
      `Twist.abel_sqrt, `Twist.tent_range, `Twist.taper_bounds,
      `Twist.taper_order, `Twist.triangle, `Twist.split_primes,
      `Twist.mem_primes, `Twist.in_primes, `Twist.log_primes,
      `Twist.in_good, `Twist.log_good, `Twist.primes_mono] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  for key in [`Twist.good_mono, `Twist.support_size, `Twist.all_good,
      `Twist.all_good_subset, `Twist.split_sufficient, `Twist.late_indices,
      `Twist.late_difference, `Twist.Params.sym_nonneg, `Twist.Symmetric.control,
      `Twist.centered_prefix, `Twist.centered_tail, `Twist.Window.Admissible.prime_info,
      `Twist.Window.Admissible.before, `Twist.Local.bound, `Twist.Local.sq_bound,
      `Twist.Local.linear, `Twist.Local.quadratic, `Twist.odd_at,
      `Twist.cube_signs, `Twist.cube_pos, `Twist.rad_flip,
      `Twist.rad_keep, `Twist.word_neg, `Twist.cube_cancel,
      `Twist.empty_word, `Twist.mixed_zero, `Twist.mixed_empty,
      `Twist.expand, `Twist.mixed_comparison, `Twist.walk_zero,
      `Twist.walk_step, `Twist.cube_majorant, `Twist.walk_nonneg,
      `Twist.pair_flip, `Twist.walk_erase, `Twist.pairing_step,
      `Twist.even_induction, `Twist.pairing_bound, `Twist.even_moment,
      `Twist.power_moment, `Twist.edge_control, `Twist.sq_control,
      `Twist.Local.coeff_bound, `Twist.Local.mass, `Twist.Local.coeff_sq,
      `Twist.Local.variance, `Twist.Local.log_conductor, `Twist.linear_split,
      `Twist.square_split, `Twist.separate, `Twist.number_add,
      `Twist.mem_relations, `Twist.number_pos, `Twist.root_quotient,
      `Twist.binary_relations, `Twist.Signs.orthogonal, `Twist.Signs.row,
      `Twist.Signs.energy, `Twist.Signs.card, `Twist.RadicalAction.pivots,
      `Twist.action_rule, `Twist.radical_nonzero, `Twist.action_comp,
      `Twist.action_product, `Twist.action_moves, `Twist.bits_add,
      `Twist.bits_unique, `Twist.Binary.dimension, `Twist.RadicalAction.dimension,
      `Twist.kummer, `Twist.field_pivots, `Twist.Window.Admissible.legendre,
      `Twist.Window.Admissible.signed, `Twist.select_all, `Twist.select_primes] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  for key in [`Twist.weight_charge, `Twist.Local.bad_linear, `Twist.Local.bad_square,
      `Twist.Local.omit, `Twist.Local.square_abs, `Twist.Params.local_pos,
      `Twist.Params.rough_pos, `Twist.rank_cost, `Twist.rank_reduced,
      `Twist.rank_inequality, `Twist.rough_rank, `Twist.retained_good,
      `Twist.trivial_score, `Twist.centered_head_log, `Twist.centered_head,
      `Twist.square_half, `Twist.Params.fine_pos, `Twist.fine_rank,
      `Twist.singleton_estimate, `Twist.average_detector, `Twist.mean_detector,
      `Twist.mean_bound, `Twist.first_moment, `Twist.optimized_mean,
      `Twist.common_selection, `Twist.factorial_lower, `Twist.reciprocal_charge,
      `Twist.higher_factor, `Twist.mem_smallPrimes, `Twist.primary_weight,
      `Twist.mertens, `Twist.Band.mem_indices, `Twist.Band.active,
      `Twist.Band.location, `Twist.Band.shorter, `Twist.Band.top_nonneg,
      `Twist.Params.exponent_pos, `Twist.choose_order, `Twist.Choice.gap_pos,
      `Twist.Choice.A_pos, `Twist.Choice.A_one, `Twist.Choice.slope_pos,
      `Twist.Choice.slope_one, `Twist.Choice.majorant_pos, `Twist.Choice.order_parameters,
      `Twist.Band.exponent_ceiling, `Twist.Band.base_one, `Twist.Band.Regime.l_one,
      `Twist.Band.Regime.l_pos, `Twist.Band.Regime.l_le, `Twist.Band.Regime.r_pos,
      `Twist.Band.Regime.t_pos, `Twist.Band.Regime.support_eq, `Twist.Band.Regime.support_upper,
      `Twist.Band.Regime.enough, `Twist.Band.Regime.small, `Twist.Band.Regime.before,
      `Twist.Band.cube_small, `Twist.Band.small_cost, `Twist.Band.expense_pos,
      `Twist.Band.small_bias, `Twist.Band.short_sum, `Twist.Band.band_sum,
      `Twist.Band.band_coeff, `Twist.Band.band_variance, `Twist.Band.band_mass,
      `Twist.flag_yes, `Twist.flag_no, `Twist.prob_eq,
      `Twist.prob_mono, `Twist.prob_congr, `Twist.prob_unit,
      `Twist.prob_none, `Twist.even_markov, `Twist.detector_moment] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  for key in [`Twist.Band.local_moment, `Twist.Band.support_slack, `Twist.Band.base_slack,
      `Twist.Band.Regime.order_bound, `Twist.Band.Regime.twice_order, `Twist.Band.Regime.order_le,
      `Twist.Band.Regime.budget, `Twist.Band.Regime.limit, `Twist.Band.Regime.absorbs,
      `Twist.Band.threshold_pos, `Twist.Band.reciprocal_squares, `Twist.Band.small_thresholds,
      `Twist.Band.split_sum, `Twist.Band.large_part, `Twist.Band.probability_cover,
      `Twist.Band.Regime.scale_id, `Twist.Band.Regime.control_mass, `Twist.Band.Regime.control_variance,
      `Twist.Choice.length_eq, `Twist.Choice.moment_bound, `Twist.Choice.moment_le,
      `Twist.Choice.length_lower, `Twist.Choice.length_upper, `Twist.Choice.length_gap,
      `Twist.Choice.budget, `Twist.Choice.product_limit, `Twist.Choice.absorption,
      `Twist.Choice.growing_order, `Twist.Choice.scale_id, `Twist.Choice.control_variance,
      `Twist.Choice.control_mass, `Twist.Choice.absorb_both, `Twist.Choice.force_score,
      `Twist.Choice.markov_step, `Twist.Choice.large_rank, `Twist.Band.Regime.detects,
      `Twist.Band.Regime.price, `Twist.Band.Regime.cover, `Twist.Band.log_index,
      `Twist.Band.Regime.order_floor, `Twist.Band.Regime.log_floor, `Twist.Band.Regime.log_cost,
      `Twist.Band.Regime.power_price, `Twist.Band.Regime.summed, `Twist.Band.edge_mono,
      `Twist.Band.edge_one, `Twist.individual, `Twist.length_bounds,
      `Twist.mestre, `Twist.rank_cutoff, `Twist.Band.rank_scales,
      `Twist.Band.time_scales, `Twist.Band.endpoint_tail, `Twist.Choice.power_estimate,
      `Twist.bounded_decay, `Twist.decay_mono, `Twist.geometricBound,
      `Twist.deltaSum, `Twist.deltaBound, `Twist.truncateDelta,
      `Twist.finite_summation, `Twist.logShift, `Twist.logGrowth,
      `Twist.momentDecay, `Twist.Choice.uniform, `Twist.uniform_tail,
      `Twist.sumFromTail, `Twist.tail_card, `Twist.moment_from_tail,
      `Twist.uniform_moment, `Twist.Band.first_shift, `Twist.Band.second_shift,
      `Twist.Band.below, `Twist.Band.at_edge, `Twist.Band.paid] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  for key in [`Twist.Band.geometric_majorant, `Twist.Band.integrate, `Twist.Band.endpoint_moment,
      `Twist.Band.first_critical, `Twist.Band.both_critical, `Twist.Band.algebraic_edge,
      `Twist.Band.algebraic_weight, `Twist.Turan.off_diagonal, `Twist.Turan.cross,
      `Twist.Turan.same_row, `Twist.Turan.finite_rows, `Twist.Turan.reflection,
      `Twist.Turan.paired_integral, `Twist.Turan.upper, `Twist.Turan.product,
      `Twist.Turan.product_integrable, `Twist.Turan.overlap, `Twist.Turan.triangle_positive,
      `Twist.Turan.triangle_test, `Twist.Turan.attains, `Twist.Turan.extremal,
      `Twist.Turan.conductor_term, `Twist.parity_floor, `Twist.odd_floor,
      `Twist.share_positive, `Twist.fixed_share, `Twist.theorem2,
      `Twist.theorem2_gzk, `Twist.cyclotomic_budget, `Twist.modulus_smaller,
      `Twist.density_deriv, `Twist.density_continuous, `Twist.affine_integrable,
      `Twist.affine_value, `Twist.remove_mono, `Twist.integrable_increment,
      `Twist.integrate_increment, `Twist.log_steps, `Twist.integration_count,
      `Twist.stair_value, `Twist.step_integrable, `Twist.step_value,
      `Twist.stairs_integral, `Twist.triangle_lower, `Twist.tiny_primes,
      `Twist.triangle_primes, `Twist.good_triangle, `Twist.square_value,
      `Twist.Precise.available, `Twist.Precise.coordinates_one, `Twist.Precise.noise_log,
      `Twist.Precise.noise_one, `Twist.Precise.exact_losses, `Twist.Precise.cost_mean,
      `Twist.Precise.constant_pos, `Twist.Precise.divide, `Twist.Precise.mean_rate,
      `Twist.Precise.odd_rate, `Twist.Precise.loss_mono, `Twist.Precise.loss_le,
      `Twist.Precise.general_size, `Twist.Precise.small_degree, `Twist.Precise.smallFactor_pos,
      `Twist.Precise.small_size, `Twist.Precise.time_rate, `Twist.Precise.rate_from,
      `Twist.Precise.general_rate, `Twist.Precise.low_growth, `Twist.PrefixCounts.integral,
      `Twist.equal_weights, `Twist.Params.bias_vanishes, `Twist.upper_logs,
      `Twist.size_ratio, `Twist.sample_asymptotic, `Twist.theorem1] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  for key in [`Twist.theorem1_moment, `Twist.algebraic_tail, `Twist.algebraic_moment,
      `Twist.character_class, `Twist.product_class, `Twist.product_card,
      `Twist.unit_degree, `Twist.product_degree, `Twist.RelativeDisc.unramified,
      `Twist.Represents.regular, `Twist.Represents.sample, `Twist.Represents.above,
      `Twist.Represents.tagged, `Twist.Represents.toLift, `Twist.Composita.lifts,
      `Twist.make_core, `Twist.Restriction.force, `Twist.sign_in_base,
      `Twist.sign_incompatible, `Twist.sign_compatible, `Twist.sign_adjoined,
      `Twist.transition_symmetry, `Twist.transition_cut, `Twist.transition_smooth,
      `Twist.transition_antitone, `Twist.tests_smooth, `Twist.Cut.support,
      `Twist.cut_integral, `Twist.test_integral, `Twist.cost_bound,
      `Twist.CorollaryR.specialize, `Twist.Data.step, `Twist.Data.regular,
      `Twist.Data.admissible, `Twist.Data.core, `Twist.Data.odd,
      `Twist.Article.sample, `Twist.Article.counting, `Twist.Article.time_bound,
      `Twist.sum_of_average, `Twist.union_average, `Twist.union_interval,
      `Twist.Article.rank_tails, `Twist.Article.moments, `Twist.Article.refined_tail,
      `Twist.Article.critical_moments, `Twist.Article.double_endpoint, `Twist.Article.odd_classes,
      `Twist.Article.quantified_odd, `Twist.Article.dyadic_odd, `Twist.Article.odd_joint,
      `Twist.Article.joint_identity, `Twist.Article.joint_rate, `Twist.Article.joint_dyadic,
      `Twist.Article.algebraic_identity, `Twist.Article.fixed_bounds, `Twist.Article.normalization,
      `Twist.Article.character_normalization, `Twist.Article.conditional_rank_transfer] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
