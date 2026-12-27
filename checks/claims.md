# Theorems, hypotheses and proof files

由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成

The [abstract](../paper/primorial-steps.pdf#page=1) groups the results by topic. The letters in the [README](../README.md#results-and-hypotheses) follow the paper. Each entry links to the theorem, its scope and the Lean sources.

Unconditional here allows published mathematical theorems. The Lean library takes the explicitly listed external estimates as premises. The large computations in H are separate from the [kernel replay](lean.txt).

The [reviewed digests](scope.json) detect changes to the comparison. They do not establish the meaning of an English statement.

## A · Initial range

[Paper p. 3](../paper/primorial-steps.pdf#page=3) · [Statement](../paper/primorial-steps.tex#L252) · [README](../README.md?plain=1#L47)

Quadratic height is unconditional. `Long` removes the height bound using (S) or (I). The cutoff uses the base length and the height uses the actual length.

[`Steps.low_runs`](../lean/Steps/Runs.lean#L73) · [`Steps.runs`](../lean/Steps/Runs.lean#L80) · [`Steps.normal_iff`](../lean/Steps/Runs.lean#L51)

## B · Extremal steps and runs

[Paper p. 4](../paper/primorial-steps.pdf#page=4) · [Statement](../paper/primorial-steps.tex#L287) · [README](../README.md?plain=1#L55)

Feasibility has the same two regimes as A. Both minima, the starts and the longest run refer to that choice of regime.

[`Steps.low_minimum`](../lean/Steps/Main.lean#L50) · [`Steps.minimum`](../lean/Steps/Main.lean#L59) · [`Steps.low_steps_iff`](../lean/Steps/Main.lean#L34) · [`Steps.steps_iff`](../lean/Steps/Main.lean#L44) · [`Steps.low_minimizing_starts`](../lean/Steps/Starts.lean#L45) · [`Steps.minimizing_starts`](../lean/Steps/Starts.lean#L52) · [`Steps.low_longest`](../lean/Steps/Runs.lean#L86) · [`Steps.longest`](../lean/Steps/Runs.lean#L110)

## C · Change of the starting range

[Paper p. 4](../paper/primorial-steps.pdf#page=4) · [Statement](../paper/primorial-steps.tex#L304) · [README](../README.md?plain=1#L57)

Assume `Long`. The change at the next prime power is included. No conclusion about an arbitrary multiplier beyond it is used.

[`Steps.initial_steps`](../lean/Steps/Starts.lean#L97) · [`Steps.initial_starts`](../lean/Steps/Starts.lean#L103) · [`Steps.first_change`](../lean/Steps/Starts.lean#L131)

## D · Larger heights

[Paper p. 4](../paper/primorial-steps.pdf#page=4) · [Statement](../paper/primorial-steps.tex#L313) · [README](../README.md?plain=1#L59)

All five extensions are unconditional. The first theorem gives (i)–(iii), the next gives (iv), and the last applies with the given height for (v).

[`Steps.extended_runs`](../lean/Steps/Statements.lean#L13) · [`Steps.height_power_runs`](../lean/Steps/Powered.lean#L100) · [`Steps.saturated_runs`](../lean/Steps/Uniform.lean#L23)

## E · Second window

[Paper p. 5](../paper/primorial-steps.pdf#page=5) · [Statement](../paper/primorial-steps.tex#L366) · [README](../README.md?plain=1#L67)

Here (Q) is `PrimeTest`. The real estimate `ThirdEstimate` is external. `Wide` is needed only for unrestricted height within this theorem. The baseline length is retained.

[`Steps.prime_test`](../lean/Steps/PrimeInput.lean#L59) · [`Steps.second_low`](../lean/Steps/Second.lean#L68) · [`Steps.second_band`](../lean/Steps/Second.lean#L35) · [`Steps.height_power_other`](../lean/Steps/Powered.lean#L114) · [`Steps.second_all`](../lean/Steps/Second.lean#L74) · [`Steps.second_minimum_low`](../lean/Steps/SecondMinimum.lean#L27) · [`Steps.second_minimum`](../lean/Steps/SecondMinimum.lean#L35) · [`Steps.second_starts`](../lean/Steps/SecondStarts.lean#L48)

## F · Uniformity in length and order

[Paper p. 5](../paper/primorial-steps.pdf#page=5) · [Statement](../paper/primorial-steps.tex#L406) · [README](../README.md?plain=1#L75)

Assume (I). Keep the baseline of E including (Q) in its window. The order test, explicit rectangle and actual finiteness of pairs are distinct conclusions.

[`Steps.integer_of_real`](../lean/Steps/Upstream.lean#L16) · [`Steps.high_runs`](../lean/Steps/Uniform.lean#L38) · [`Steps.high_other`](../lean/Steps/Uniform.lean#L47) · [`Steps.uniform_runs`](../lean/Steps/Uniform.lean#L97) · [`Steps.uniform_other`](../lean/Steps/Uniform.lean#L106) · [`Steps.uniform_minimum`](../lean/Steps/Uniform.lean#L116) · [`Steps.uniform_second`](../lean/Steps/Uniform.lean#L128) · [`Steps.finite_exceptions`](../lean/Steps/Uniform.lean#L149)

## G · Finite criteria

[Paper p. 6](../paper/primorial-steps.pdf#page=6) · [Statement](../paper/primorial-steps.tex#L443) · [README](../README.md?plain=1#L77)

Assume (I). Both tests are equivalences with finite domains. Neither general test has been evaluated.

[`Steps.box_bounds`](../lean/Steps/Finite.lean#L19) · [`Steps.finite_squarefull`](../lean/Steps/Finite.lean#L51) · [`Steps.finite_all`](../lean/Steps/Finite.lean#L64)

## H · Step 36

[Paper p. 7](../paper/primorial-steps.pdf#page=7) · [Statement](../paper/primorial-steps.tex#L487) · [README](../README.md?plain=1#L79)

Assume the external triple estimate (P), `SupportReal`. The equivalence with `PairVisits` and `TailChecks` is a theorem. Both predicates are inputs to the minimum. Their evaluations and the alternative enumeration are external computations.

[`Steps.Quartet.case_count`](../lean/Steps/Ranges.lean#L41) · [`Steps.Quartet.support_of_real`](../lean/Steps/Ranges.lean#L115) · [`Steps.Quartet.convergent_required`](../lean/Steps/Convergents.lean#L41) · [`Steps.Quartet.four_iff`](../lean/Steps/Convergents.lean#L73) · [`Steps.Quartet.four_minimum`](../lean/Steps/Convergents.lean#L76)

## I · Selection of reduced steps

[Paper p. 37](../paper/primorial-steps.pdf#page=37) · [Statement](../paper/primorial-steps.tex#L2604) · [README](../README.md?plain=1#L89)

Rate injectivity and existence of a unique best modulus are unconditional. The selection theorem includes a proof of the fixed-modulus prime number theorem (42). Add `Input` for the unrestricted height version.

[`Steps.Slope.rate_injective`](../lean/Steps/DistinctRates.lean#L42) · [`Steps.Slope.one_best`](../lean/Steps/UniversalWinner.lean#L19) · [`Steps.Slope.any_set`](../lean/Steps/Choice.lean#L80) · [`Steps.Slope.global_leaders`](../lean/Steps/GlobalRates.lean#L32) · [`Steps.Slope.Race.universal_winner`](../lean/Steps/UniversalWinner.lean#L44) · [`Steps.PrimeLaw.tends`](../lean/Steps/LawBoundary.lean#L51) · [`Steps.PrimeLaw.unblur`](../lean/Steps/LawSandwich.lean#L35) · [`Steps.PrimeLaw.mean_value`](../lean/Steps/LawMean.lean#L12) · [`Steps.PrimeLaw.fixed_classes`](../lean/Steps/LawResidue.lean#L55) · [`Steps.PrimeLaw.fixed`](../lean/Steps/LawProved.lean#L21) · [`Steps.PrimeLaw.classified`](../lean/Steps/LawWinners.lean#L16) · [`Steps.PrimeLaw.reversal_pair`](../lean/Steps/LawWinners.lean#L35)

## J · Threshold rule

[Paper p. 41](../paper/primorial-steps.pdf#page=41) · [Statement](../paper/primorial-steps.tex#L2955) · [README](../README.md?plain=1#L97)

Local prime gap where required. The finite range uses (50). The global comparison uses (50) and (51). The prime estimate for the link back to progressions is proved.

[`Steps.Slope.local_first`](../lean/Steps/FirstPrime.lean#L81) · [`Steps.Slope.first_to_limit`](../lean/Steps/FirstPrime.lean#L88) · [`Steps.Slope.unique_step`](../lean/Steps/FirstChoice.lean#L75) · [`Steps.Slope.selected`](../lean/Steps/FirstChoice.lean#L95) · [`Steps.PrimeLaw.threshold`](../lean/Steps/LawWinners.lean#L30)

## K · Every entry takes both extremes

[Paper p. 49](../paper/primorial-steps.pdf#page=49) · [Statement](../paper/primorial-steps.tex#L3448) · [README](../README.md?plain=1#L99)

Assume `Signals`. Lean proves the frequency conclusions with both signs. The article obtains the profile conditions from Dirichlet GRH using the cited analytic theorem. The first comparison uses a single modulus, the centered conclusions permit a finite collection.

[`Steps.Slope.Race.all_orders`](../lean/Steps/StepMargin.lean#L58) · [`Steps.Slope.Race.both_coordinates`](../lean/Steps/LcmRace.lean#L66) · [`Steps.Slope.Race.linear_both`](../lean/Steps/LinearRace.lean#L29)

## L · Two reduced classes

[Paper p. 49](../paper/primorial-steps.pdf#page=49) · [Statement](../paper/primorial-steps.tex#L3482) · [README](../README.md?plain=1#L101)

The classical oscillation (68) is `PrimeRace` in the required order. It is independent of GRH. Either order follows by interchanging the reduced residues. No density is asserted here.

[`Steps.Slope.Race.three`](../lean/Steps/TwoClass.lean#L21) · [`Steps.Slope.Race.four`](../lean/Steps/TwoClass.lean#L22) · [`Steps.Slope.Race.six`](../lean/Steps/TwoClass.lean#L23) · [`Steps.Slope.Race.two_lead`](../lean/Steps/TwoClass.lean#L58)

## M · Three lower bounds

[Paper p. 57](../paper/primorial-steps.pdf#page=57) · [Statement](../paper/primorial-steps.tex#L4051) · [README](../README.md?plain=1#L107)

Use the family (F), `Pack.IntegerFamily`. Both the strict power bounds and the real lower limits are formal.

[`Steps.Pack.RealFamily.integer`](../lean/Steps/FamilyInput.lean#L16) · [`Steps.Spacing.three_lower`](../lean/Steps/ThreeLower.lean#L30) · [`Steps.Spacing.lower_indices`](../lean/Steps/Liminf.lean#L25)

## N · Power divisors of neighbors

[Paper p. 58](../paper/primorial-steps.pdf#page=58) · [Statement](../paper/primorial-steps.tex#L4082) · [README](../README.md?plain=1#L115)

The neighbor powers, logarithmic factors and both lower estimates are unconditional. The upper estimate uses (F). The formal inequalities clear denominators in the powers.

[`Steps.Spacing.endpoint_log`](../lean/Steps/EndpointLog.lean#L20) · [`Steps.Spacing.parts_log`](../lean/Steps/EndpointLog.lean#L31) · [`Steps.Spacing.unbounded_parts`](../lean/Steps/FullParts.lean#L53) · [`Steps.Spacing.bound_parts`](../lean/Steps/PartsEndpoint.lean#L27)

## O · Differences and first terms

[Paper p. 58](../paper/primorial-steps.pdf#page=58) · [Statement](../paper/primorial-steps.tex#L4123) · [README](../README.md?plain=1#L127)

Unconditional upper sequences for difference and start. Vanishing constants apply in the narrower ranges of O. Add (F) only for equality with the lower indices.

[`Steps.Spacing.difference_attained`](../lean/Steps/TwoSpacing.lean#L40) · [`Steps.Spacing.start_attained`](../lean/Steps/ThreeIndices.lean#L12) · [`Steps.Spacing.fast_matched`](../lean/Steps/CubicBuild.lean#L84) · [`Steps.Spacing.start_matched`](../lean/Steps/SmallStarts.lean#L19) · [`Steps.Spacing.square_difference`](../lean/Steps/SquareSpacing.lean#L46) · [`Steps.Spacing.square_start_gain`](../lean/Steps/SquareStart.lean#L49) · [`Steps.Spacing.upper_par`](../lean/Steps/Liminf.lean#L33) · [`Steps.Spacing.real_indices`](../lean/Steps/Liminf.lean#L43)

## P · Common divisors

[Paper p. 58](../paper/primorial-steps.pdf#page=58) · [Statement](../paper/primorial-steps.tex#L4138) · [README](../README.md?plain=1#L129)

Unconditional upper sequences for the gcd. Fixed multipliers for two terms and orders two and three. Higher-order iteration gives the stated approaching exponents. Add (F) to obtain equality.

[`Steps.Spacing.two_fixed`](../lean/Steps/SmallStarts.lean#L32) · [`Steps.Spacing.square_gcd`](../lean/Steps/LowGcd.lean#L30) · [`Steps.Spacing.cube_gcd`](../lean/Steps/LowGcd.lean#L49) · [`Steps.Spacing.gcd_exponents`](../lean/Steps/CloseGcd.lean#L35) · [`Steps.Spacing.Mark.exponents`](../lean/Steps/OddGcd.lean#L45) · [`Steps.Spacing.Mark.conic_exponents`](../lean/Steps/TwistGcd.lean#L45) · [`Steps.Spacing.upper_common`](../lean/Steps/Liminf.lean#L39) · [`Steps.Spacing.real_indices`](../lean/Steps/Liminf.lean#L43)

## Q · A prescribed progression

[Paper p. 76](../paper/primorial-steps.pdf#page=76) · [Statement](../paper/primorial-steps.tex#L5338) · [README](../README.md?plain=1#L133)

No external estimates. The polynomial is separable over the rationals and has degree at least two. The progression and depth are fixed in advance. `iterated` gives the height version.

[`Steps.Lifting.iterated`](../lean/Steps/IteratedGain.lean#L22) · [`Steps.Lifting.divisors`](../lean/Steps/IteratedGain.lean#L33)

## R · Neighbor and spacing bounds

[Paper p. 76](../paper/primorial-steps.pdf#page=76) · [Statement](../paper/primorial-steps.tex#L5389) · [README](../README.md?plain=1#L141)

No external estimates. Two terms suffice for the block inequality. The joint statement including two separate spacing constructions uses length at least three. The exponents are stored as integer pairs.

[`Steps.Tree.pair_stream`](../lean/Steps/TreeMove.lean#L28) · [`Steps.Tree.higher`](../lean/Steps/HigherParts.lean#L37) · [`Steps.Tree.improved`](../lean/Steps/NeighborExponents.lean#L16) · [`Steps.Tree.upper_pair`](../lean/Steps/SavingsIndex.lean#L31)

## S · A shorter first substitution

[Paper p. 87](../paper/primorial-steps.pdf#page=87) · [Statement](../paper/primorial-steps.tex#L6131) · [README](../README.md?plain=1#L143)

No external estimates. Both integer sample certificates and all polynomial identities are kernel inputs proved within the library. The depth comparison is for the indicated choices of r.

[`Steps.Coeffs.Seven.data`](../lean/Steps/TestSeven.lean#L38) · [`Steps.Coeffs.Nine.data`](../lean/Steps/TestNine.lean#L43) · [`Steps.Tree.short_stream`](../lean/Steps/ShortMove.lean#L39) · [`Steps.Tree.seven_short`](../lean/Steps/ShortWins.lean#L28) · [`Steps.Tree.nine_short`](../lean/Steps/ShortWins.lean#L38) · [`Steps.Tree.comparison`](../lean/Steps/ShortWins.lean#L52) · [`Steps.Tree.all_depths`](../lean/Steps/ShortWins.lean#L79)

## T · Sparse powers

[Paper p. 89](../paper/primorial-steps.pdf#page=89) · [Statement](../paper/primorial-steps.tex#L6298) · [README](../README.md?plain=1#L154)

For arbitrary integer orders at least two. The two equivalences and absolute-value upgrade are unconditional. The zero statement is the other side of the equivalence. Neither a prime estimate nor the zero statement is an extra premise.

[`Steps.Inverse.minimum_le_cost`](../lean/Steps/MinimumLog.lean#L50) · [`Steps.Inverse.envelope_moment`](../lean/Steps/AverageMoment.lean#L42) · [`Steps.Inverse.projected_moment`](../lean/Steps/CharacterTest.lean#L59) · [`Steps.Inverse.detects_zero`](../lean/Steps/ZeroCriterion.lean#L45) · [`Steps.Inverse.periods_distinct`](../lean/Steps/IndependentPeriods.lean#L42) · [`Steps.Contour.contour_estimate`](../lean/Steps/DifferenceIntegral.lean#L72) · [`Steps.Contour.right_prime_estimate`](../lean/Steps/RootTransfer.lean#L28) · [`Steps.Inverse.forward`](../lean/Steps/Forward.lean#L25) · [`Steps.Inverse.sparse_equivalence`](../lean/Steps/Forward.lean#L61) · [`Steps.Inverse.tower_equivalence`](../lean/Steps/PowerTower.lean#L45) · [`Steps.Inverse.tower_rigidity`](../lean/Steps/PowerTower.lean#L51) · [`Steps.Inverse.family_criterion`](../lean/Steps/Reflected.lean#L89)

## U · Changing prime divisors

[Paper p. 97](../paper/primorial-steps.pdf#page=97) · [Statement](../paper/primorial-steps.tex#L6895) · [README](../README.md?plain=1#L176)

Unconditional equivalences with the same primitive statement. The general sequence condition assumes eventual divisibility and growth of the totient expression. The powerful multiples need only cover by divisibility.

[`Steps.Inverse.prepare_level`](../lean/Steps/CutChoice.lean#L40) · [`Steps.Inverse.prepared_expansion`](../lean/Steps/CutChoice.lean#L33) · [`Steps.Inverse.masked_bound`](../lean/Steps/CutSieve.lean#L35) · [`Steps.Inverse.price_bound`](../lean/Steps/CutPrice.lean#L49) · [`Steps.Inverse.varied`](../lean/Steps/CutCofinal.lean#L19) · [`Steps.Inverse.chain_test`](../lean/Steps/CutCofinal.lean#L63) · [`Steps.Inverse.factorial_adequate`](../lean/Steps/CutFactorial.lean#L22) · [`Steps.Inverse.factorial_test`](../lean/Steps/CutFactorial.lean#L70) · [`Steps.Inverse.powerful_test`](../lean/Steps/CutFactorial.lean#L63) · [`Steps.Inverse.cover_test`](../lean/Steps/CutFactorial.lean#L73)

## V · Critical exponents

[Paper p. 101](../paper/primorial-steps.pdf#page=101) · [Statement](../paper/primorial-steps.tex#L7174) · [README](../README.md?plain=1#L184)

Both critical exponents converge to the right edge without a zero hypothesis. The uniform statement quantifies over all tests satisfying the comparison conditions. The diagonal criterion approaches the proposed line strictly from above.

[`Steps.Inverse.points_fit`](../lean/Steps/LineScale.lean#L47) · [`Steps.Inverse.powers_fit`](../lean/Steps/LinePower.lean#L42) · [`Steps.Inverse.Fits.above`](../lean/Steps/LineBounds.lean#L21) · [`Steps.Inverse.Fits.visible`](../lean/Steps/LineBounds.lean#L40) · [`Steps.Inverse.uniform_edges`](../lean/Steps/LineLimit.lean#L14) · [`Steps.Inverse.critical_limit`](../lean/Steps/LineLimit.lean#L25) · [`Steps.Inverse.diagonal`](../lean/Steps/LineLimit.lean#L34) · [`Steps.Inverse.Adequate.exhausts`](../lean/Steps/LineChains.lean#L15) · [`Steps.Inverse.powers_exhaust`](../lean/Steps/LineChains.lean#L31) · [`Steps.Inverse.global_edge`](../lean/Steps/LineChains.lean#L24) · [`Steps.Inverse.powers_edge`](../lean/Steps/LineChains.lean#L47) · [`Steps.Inverse.factorial_diagonal`](../lean/Steps/LineDiagonal.lean#L34) · [`Steps.Inverse.factorial_power_limit`](../lean/Steps/LineDiagonal.lean#L39) · [`Steps.Inverse.factorial_point_limit`](../lean/Steps/LineDiagonal.lean#L47)

## W · Displaced lengths and power intervals

[Paper p. 103](../paper/primorial-steps.pdf#page=103) · [Statement](../paper/primorial-steps.tex#L7370) · [README](../README.md?plain=1#L198)

Both tests and both diagonal conclusions extend to maps with a fixed positive power saving in the displacement. The constants may vary. At a fixed positive integer power one observation per interval suffices. The equivalence requires no external prime estimates.

[`Steps.Sampling.relative_weight`](../lean/Steps/MeshDilation.lean#L57) · [`Steps.Sampling.Mesh.energy`](../lean/Steps/MeshTotal.lean#L42) · [`Steps.Sampling.Grid.blend_bound`](../lean/Steps/MeshPacket.lean#L52) · [`Steps.Sampling.edge_window`](../lean/Steps/MeshWindow.lean#L33) · [`Steps.Sampling.window_mean`](../lean/Steps/MeshMean.lean#L19) · [`Steps.Sampling.transport`](../lean/Steps/MeshSaving.lean#L55) · [`Steps.Sampling.minimum_motion`](../lean/Steps/MeshMinimum.lean#L37) · [`Steps.Inverse.point_gauge`](../lean/Steps/MeshMeasure.lean#L23) · [`Steps.Inverse.power_gauge`](../lean/Steps/MeshMeasure.lean#L32) · [`Steps.Inverse.sample_uniform`](../lean/Steps/MeshLimit.lean#L17) · [`Steps.Inverse.sample_limit`](../lean/Steps/MeshLimit.lean#L33) · [`Steps.Inverse.sample_diagonal`](../lean/Steps/MeshDiagonal.lean#L16) · [`Steps.Inverse.Gauge.rescale`](../lean/Steps/MeshSparse.lean#L20) · [`Steps.Inverse.block_power_limit`](../lean/Steps/MeshBlocks.lean#L18) · [`Steps.Inverse.block_point_limit`](../lean/Steps/MeshBlocks.lean#L25) · [`Steps.Inverse.block_moments`](../lean/Steps/MeshCriterion.lean#L18) · [`Steps.Inverse.factorial_blocks`](../lean/Steps/MeshCriterion.lean#L29) · [`Steps.Inverse.factorial_powers`](../lean/Steps/MeshCriterion.lean#L35)

## X · Intervals of simultaneous excursions

[Paper p. 107](../paper/primorial-steps.pdf#page=107) · [Statement](../paper/primorial-steps.tex#L7719) · [README](../README.md?plain=1#L216)

Use the signals of K and right-half-strip nonvanishing at every modulus in the finite family. The derivation of the signals under Dirichlet GRH is external to Lean. At a fixed positive power saving, a frequent set of centers gives the two excursions at all nearby lengths and the gap for a single modulus. Power blocks are frequent in the index.

[`Steps.Sampling.window_transport`](../lean/Steps/MeshSaving.lean#L41) · [`Steps.Slope.Race.remove_large`](../lean/Steps/RunDensity.lean#L57) · [`Steps.Slope.Race.control_half`](../lean/Steps/RunControl.lean#L23) · [`Steps.Slope.Race.half_rep`](../lean/Steps/RunRep.lean#L37) · [`Steps.Slope.Race.worst_case`](../lean/Steps/RunSelect.lean#L20) · [`Steps.Slope.Race.all_variations`](../lean/Steps/RunUniform.lean#L21) · [`Steps.Slope.Race.joint_changes`](../lean/Steps/RunJoint.lean#L19) · [`Steps.Slope.Race.long_excursions`](../lean/Steps/RunExtremes.lean#L17) · [`Steps.Slope.Race.whole_intervals`](../lean/Steps/RunTheorem.lean#L17) · [`Steps.Slope.Race.count_blocks`](../lean/Steps/RunBlocks.lean#L45) · [`Steps.Slope.Race.power_intervals`](../lean/Steps/RunPowers.lean#L35)

## Y · Two unconditional windows

[Paper p. 110](../paper/primorial-steps.pdf#page=110) · [Statement](../paper/primorial-steps.tex#L7864) · [README](../README.md?plain=1#L224)

For every fixed exponent below 913/234 the logarithmic gap saves a power, uniformly in the order. From exponent 2 up to this open endpoint both windows and their classifications hold eventually, without a radical or prime input. The explicitly effective statement in E has its own hypothesis.

[`Steps.Box.arbitrary_start`](../lean/Steps/BoxAbove.lean#L18) · [`Steps.Box.residue_count`](../lean/Steps/BoxCluster.lean#L43) · [`Steps.Box.count_divisors`](../lean/Steps/BoxCertificate.lean#L48) · [`Steps.Box.count10`](../lean/Steps/BoxMain.lean#L41) · [`Steps.Box.Grid.tangent`](../lean/Steps/BoxLinear.lean#L55) · [`Steps.Box.tangent_count`](../lean/Steps/BoxTangent.lean#L15) · [`Steps.Box.below_count`](../lean/Steps/BoxBelow.lean#L48) · [`Steps.Curve.centered_drop`](../lean/Steps/CurveCenter.lean#L60) · [`Steps.Curve.centered_grid`](../lean/Steps/CurveTranslated.lean#L30) · [`Steps.Curve.translated_count`](../lean/Steps/CurveAmbient.lean#L19) · [`Steps.Curve.top_labels`](../lean/Steps/CurveLeading.lean#L79) · [`Steps.Curve.quad_index`](../lean/Steps/CurveLeadBudget.lean#L51) · [`Steps.Curve.sharp_slice`](../lean/Steps/CurveSharpSix.lean#L64) · [`Steps.Curve.angled_shape`](../lean/Steps/CurveSlots.lean#L92) · [`Steps.Curve.skew_drop`](../lean/Steps/CurveSkewVolume.lean#L91) · [`Steps.Curve.eight_grid`](../lean/Steps/CurveShiftEight.lean#L89) · [`Steps.Curve.steep_grid`](../lean/Steps/CurveSteepGrid.lean#L25) · [`Steps.Curve.broad_count`](../lean/Steps/CurveBroadCount.lean#L43) · [`Steps.Curve.balanced_shape`](../lean/Steps/CurveBalanced.lean#L13) · [`Steps.Curve.exact_size`](../lean/Steps/CurveExactSize.lean#L42) · [`Steps.Curve.Aperture.coarse`](../lean/Steps/CurveExactCost.lean#L18) · [`Steps.Curve.Aperture.fine`](../lean/Steps/CurveExactCost.lean#L39) · [`Steps.Curve.adaptive_ends`](../lean/Steps/CurveAdaptive.lean#L45) · [`Steps.Curve.adaptive_slope`](../lean/Steps/CurveAdaptiveWindow.lean#L26) · [`Steps.Curve.adaptive_layer`](../lean/Steps/CurveAdaptiveLayer.lean#L35) · [`Steps.Curve.exact_grid`](../lean/Steps/CurveExactGrid.lean#L19) · [`Steps.Curve.wide_window`](../lean/Steps/CurveWideWindow.lean#L25) · [`Steps.Curve.wide_count`](../lean/Steps/CurveWideCount.lean#L40) · [`Steps.Sieve.priced`](../lean/Steps/SieveCarrier.lean#L21) · [`Steps.Sieve.logarithmic_saving`](../lean/Steps/SieveLcm.lean#L51) · [`Steps.Sieve.collapse`](../lean/Steps/SieveCollapse.lean#L36) · [`Steps.Sieve.height_reduction`](../lean/Steps/SieveHeight.lean#L25) · [`Steps.Sieve.extended_runs`](../lean/Steps/SieveFirst.lean#L31) · [`Steps.Sieve.extended_minimum`](../lean/Steps/SieveFirst.lean#L40) · [`Steps.Sieve.eventual_test`](../lean/Steps/SieveThird.lean#L41) · [`Steps.Sieve.extended_second`](../lean/Steps/SieveSecond.lean#L27) · [`Steps.Sieve.extended_second_minimum`](../lean/Steps/SieveSecond.lean#L38)

## Z · Arbitrary starting point

[Paper p. 110](../paper/primorial-steps.pdf#page=110) · [Statement](../paper/primorial-steps.tex#L7911) · [README](../README.md?plain=1#L232)

Below exponent 913/234 the count has a power saving even after multiplication by the divisor count of the squarefree common factor of polynomial size. The height formulation with exponent strictly above 234/913 also controls that factor.

[`Steps.Sieve.density_exact`](../lean/Steps/SieveZeta.lean#L43) · [`Steps.Sieve.common_exact`](../lean/Steps/SieveExact.lean#L16) · [`Steps.Sieve.common_from_roots`](../lean/Steps/SieveCommonCost.lean#L44) · [`Steps.Sieve.distribution`](../lean/Steps/SieveTheorem.lean#L22) · [`Steps.Sieve.common_distribution`](../lean/Steps/SieveCommon.lean#L21) · [`Steps.Sieve.common_floor`](../lean/Steps/SieveCommon.lean#L49) · [`Steps.Sieve.long_common`](../lean/Steps/SieveExact.lean#L28) · [`Steps.Sieve.whole_fraction`](../lean/Steps/SieveWhole.lean#L15)

## AA · All moduli

[Paper p. 111](../paper/primorial-steps.pdf#page=111) · [Statement](../paper/primorial-steps.tex#L7938) · [README](../README.md?plain=1#L250)

Every fixed exponent less than 679/913 is covered, in particular 29/39. The fixed saving for exponents below 145003/195004 applies to all admissible classes and to centering on the reduced classes. The bound on the least positive representative is strict.

[`Steps.Curve.rank_drop`](../lean/Steps/CurveFlat.lean#L45) · [`Steps.Curve.certify`](../lean/Steps/CurveRelation.lean#L38) · [`Steps.Curve.supply`](../lean/Steps/CurvePrimes.lean#L69) · [`Steps.Curve.flat_on_class`](../lean/Steps/CurveGain.lean#L54) · [`Steps.Curve.grid_count`](../lean/Steps/CurveGrid.lean#L24) · [`Steps.Curve.count_window`](../lean/Steps/CurveCount.lean#L58) · [`Steps.Curve.initial_count`](../lean/Steps/CurveShelf.lean#L52) · [`Steps.Curve.raw_drop`](../lean/Steps/CurveFrameDrop.lean#L38) · [`Steps.Curve.tall_shape`](../lean/Steps/CurveFrames.lean#L14) · [`Steps.Curve.local_lift`](../lean/Steps/CurveLift.lean#L30) · [`Steps.Curve.rule_cubic`](../lean/Steps/CurveCubic.lean#L50) · [`Steps.Curve.thin_gain`](../lean/Steps/CurveThinGain.lean#L39) · [`Steps.Curve.narrow_grid`](../lean/Steps/CurveNarrowGrid.lean#L28) · [`Steps.Curve.pinned_count`](../lean/Steps/CurvePinned.lean#L53) · [`Steps.Sieve.first_common`](../lean/Steps/SieveInitial.lean#L33) · [`Steps.Sieve.all_classes`](../lean/Steps/SieveAll.lean#L33) · [`Steps.Sieve.centered_exact`](../lean/Steps/SieveExact.lean#L50) · [`Steps.Sieve.long_classes`](../lean/Steps/SieveWide.lean#L63) · [`Steps.Sieve.long_centered`](../lean/Steps/SieveHigh.lean#L14) · [`Steps.Sieve.admissible`](../lean/Steps/SieveAdmissible.lean#L53) · [`Steps.Sieve.representative`](../lean/Steps/SieveLeast.lean#L15)

## AB · Exact and approximate returns

[Paper p. 111](../paper/primorial-steps.pdf#page=111) · [Statement](../paper/primorial-steps.tex#L7990) · [README](../README.md?plain=1#L266)

The lower estimate counts lost ones under positive affine maps with fixed exponent between zero and 679/1826. The construction counts both types of error for shifts. The orders match in the stated cubic range. The last implication allows every exponent below both bounds and includes exact returns. In particular 29/78 allows every error exponent strictly below 20/39.

[`Steps.Returns.incidences`](../lean/Steps/ReturnIncidence.lean#L55) · [`Steps.Returns.alternatives`](../lean/Steps/ReturnDouble.lean#L28) · [`Steps.Returns.selected_class`](../lean/Steps/ReturnOverlap.lean#L49) · [`Steps.Returns.lower_uniform`](../lean/Steps/ReturnLower.lean#L71) · [`Steps.Returns.prime_tail`](../lean/Steps/ReturnTail.lean#L85) · [`Steps.Returns.rectangle`](../lean/Steps/ReturnRectangle.lean#L67) · [`Steps.Returns.upper`](../lean/Steps/ReturnUpper.lean#L48) · [`Steps.Returns.matching`](../lean/Steps/ReturnLaw.lean#L45) · [`Steps.Returns.robust`](../lean/Steps/ReturnNear.lean#L40) · [`Steps.Returns.near_return`](../lean/Steps/ReturnNear.lean#L59) · [`Steps.Sieve.return_lower`](../lean/Steps/SieveReturn.lean#L51)
