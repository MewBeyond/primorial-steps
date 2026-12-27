"""Compare the reviewed A-AB statements, sources and page links with the published record.

This detects drift. The comparison of mathematical prose with the formal
statements is a separate review. The hashes preserve that reviewed version.
"""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / "checks"
PAPER = ROOT / "paper" / "primorial-steps"
LETTERS = tuple("ABCDEFGHIJKLMNOPQRSTUVWXYZ")+("AA", "AB")
GROUPS = (tuple("ABCD"), tuple("EFG"), ("H",), tuple("IJKL"), tuple("MNOP"),
          tuple("QRS"), tuple("TUVWX"), ("Y", "Z"), ("AA", "AB"))
ROWS = [
    ("A",
     "Quadratic height is unconditional. `Long` removes the height bound using (S) or (I). The cutoff uses the base length and the height uses the actual length.",
     "Runs.low_runs Runs.runs Runs.normal_iff"),
    ("B",
     "Feasibility has the same two regimes as A. Both minima, the starts and the longest run refer to that choice of regime.",
     "Main.low_minimum Main.minimum Main.low_steps_iff Main.steps_iff Starts.low_minimizing_starts Starts.minimizing_starts Runs.low_longest Runs.longest"),
    ("C",
     "Assume `Long`. The change at the next prime power is included. No conclusion about an arbitrary multiplier beyond it is used.",
     "Starts.initial_steps Starts.initial_starts Starts.first_change"),
    ("D",
     "All five extensions are unconditional. The first theorem gives (i)–(iii), the next gives (iv), and the last applies with the given height for (v).",
     "Statements.extended_runs Powered.height_power_runs Uniform.saturated_runs"),
    ("E",
     "Here (Q) is `PrimeTest`. The real estimate `ThirdEstimate` is external. `Wide` is needed only for unrestricted height within this theorem. The baseline length is retained.",
     "PrimeInput.prime_test Second.second_low Second.second_band Powered.height_power_other Second.second_all SecondMinimum.second_minimum_low SecondMinimum.second_minimum SecondStarts.second_starts"),
    ("F",
     "Assume (I). Keep the baseline of E including (Q) in its window. The order test, explicit rectangle and actual finiteness of pairs are distinct conclusions.",
     "Upstream.integer_of_real Uniform.high_runs Uniform.high_other Uniform.uniform_runs Uniform.uniform_other Uniform.uniform_minimum Uniform.uniform_second Uniform.finite_exceptions"),
    ("G",
     "Assume (I). Both tests are equivalences with finite domains. Neither general test has been evaluated.",
     "Finite.box_bounds Finite.finite_squarefull Finite.finite_all"),
    ("H",
     "Assume the external triple estimate (P), `SupportReal`. The equivalence with `PairVisits` and `TailChecks` is a theorem. Both predicates are inputs to the minimum. Their evaluations and the alternative enumeration are external computations.",
     "Ranges.case_count Ranges.support_of_real Convergents.convergent_required Convergents.four_iff Convergents.four_minimum"),
    ("I",
     "Rate injectivity and existence of a unique best modulus are unconditional. The selection theorem includes a proof of the fixed-modulus prime number theorem (42). Add `Input` for the unrestricted height version.",
     "DistinctRates.rate_injective UniversalWinner.one_best Choice.any_set GlobalRates.global_leaders UniversalWinner.Race.universal_winner LawBoundary.tends LawSandwich.unblur LawMean.mean_value LawResidue.fixed_classes LawProved.fixed LawWinners.classified LawWinners.reversal_pair"),
    ("J",
     "Local prime gap where required. The finite range uses (50). The global comparison uses (50) and (51). The prime estimate for the link back to progressions is proved.",
     "FirstPrime.local_first FirstPrime.first_to_limit FirstChoice.unique_step FirstChoice.selected LawWinners.threshold"),
    ("K",
     "Assume `Signals`. Lean proves the frequency conclusions with both signs. The article obtains the profile conditions from Dirichlet GRH using the cited analytic theorem. The first comparison uses a single modulus, the centered conclusions permit a finite collection.",
     "StepMargin.all_orders LcmRace.both_coordinates LinearRace.linear_both"),
    ("L",
     "The classical oscillation (68) is `PrimeRace` in the required order. It is independent of GRH. Either order follows by interchanging the reduced residues. No density is asserted here.",
     "TwoClass.three TwoClass.four TwoClass.six TwoClass.two_lead"),
    ("M",
     "Use the family (F), `Pack.IntegerFamily`. Both the strict power bounds and the real lower limits are formal.",
     "FamilyInput.RealFamily.integer ThreeLower.three_lower Liminf.lower_indices"),
    ("N",
     "The neighbor powers, logarithmic factors and both lower estimates are unconditional. The upper estimate uses (F). The formal inequalities clear denominators in the powers.",
     "EndpointLog.endpoint_log EndpointLog.parts_log FullParts.unbounded_parts PartsEndpoint.bound_parts"),
    ("O",
     "Unconditional upper sequences for difference and start. Vanishing constants apply in the narrower ranges of O. Add (F) only for equality with the lower indices.",
     "TwoSpacing.difference_attained ThreeIndices.start_attained CubicBuild.fast_matched SmallStarts.start_matched SquareSpacing.square_difference SquareStart.square_start_gain Liminf.upper_par Liminf.real_indices"),
    ("P",
     "Unconditional upper sequences for the gcd. Fixed multipliers for two terms and orders two and three. Higher-order iteration gives the stated approaching exponents. Add (F) to obtain equality.",
     "SmallStarts.two_fixed LowGcd.square_gcd LowGcd.cube_gcd CloseGcd.gcd_exponents OddGcd.exponents TwistGcd.conic_exponents Liminf.upper_common Liminf.real_indices"),
    ("Q",
     "No external estimates. The polynomial is separable over the rationals and has degree at least two. The progression and depth are fixed in advance. `iterated` gives the height version.",
     "IteratedGain.iterated IteratedGain.divisors"),
    ("R",
     "No external estimates. Two terms suffice for the block inequality. The joint statement including two separate spacing constructions uses length at least three. The exponents are stored as integer pairs.",
     "TreeMove.pair_stream HigherParts.higher NeighborExponents.improved SavingsIndex.upper_pair"),
    ("S",
     "No external estimates. Both integer sample certificates and all polynomial identities are kernel inputs proved within the library. The depth comparison is for the indicated choices of r.",
     "TestSeven.data TestNine.data ShortMove.short_stream ShortWins.seven_short ShortWins.nine_short ShortWins.comparison ShortWins.all_depths"),
    ("T",
     "For arbitrary integer orders at least two. The two equivalences and absolute-value upgrade are unconditional. The zero statement is the other side of the equivalence. Neither a prime estimate nor the zero statement is an extra premise.",
     "MinimumLog.minimum_le_cost AverageMoment.envelope_moment CharacterTest.projected_moment ZeroCriterion.detects_zero IndependentPeriods.periods_distinct DifferenceIntegral.contour_estimate RootTransfer.right_prime_estimate Forward.forward Forward.sparse_equivalence PowerTower.tower_equivalence PowerTower.tower_rigidity Reflected.family_criterion"),
    ("U",
     "Unconditional equivalences with the same primitive statement. The general sequence condition assumes eventual divisibility and growth of the totient expression. The powerful multiples need only cover by divisibility.",
     "CutChoice.prepare_level CutChoice.prepared_expansion CutSieve.masked_bound CutPrice.price_bound CutCofinal.varied CutCofinal.chain_test CutFactorial.factorial_adequate CutFactorial.factorial_test CutFactorial.powerful_test CutFactorial.cover_test"),
    ("V",
     "Both critical exponents converge to the right edge without a zero hypothesis. The uniform statement quantifies over all tests satisfying the comparison conditions. The diagonal criterion approaches the proposed line strictly from above.",
     "LineScale.points_fit LinePower.powers_fit LineBounds.Fits.above LineBounds.Fits.visible LineLimit.uniform_edges LineLimit.critical_limit LineLimit.diagonal LineChains.Adequate.exhausts LineChains.powers_exhaust LineChains.global_edge LineChains.powers_edge LineDiagonal.factorial_diagonal LineDiagonal.factorial_power_limit LineDiagonal.factorial_point_limit"),
    ("W",
     "Both tests and both diagonal conclusions extend to maps with a fixed positive power saving in the displacement. The constants may vary. At a fixed positive integer power one observation per interval suffices. The equivalence requires no external prime estimates.",
     "MeshDilation.relative_weight MeshTotal.Mesh.energy MeshPacket.Grid.blend_bound MeshWindow.edge_window MeshMean.window_mean MeshSaving.transport MeshMinimum.minimum_motion MeshMeasure.point_gauge MeshMeasure.power_gauge MeshLimit.sample_uniform MeshLimit.sample_limit MeshDiagonal.sample_diagonal MeshSparse.Gauge.rescale MeshBlocks.block_power_limit MeshBlocks.block_point_limit MeshCriterion.block_moments MeshCriterion.factorial_blocks MeshCriterion.factorial_powers"),
    ("X",
     "Use the signals of K and right-half-strip nonvanishing at every modulus in the finite family. The derivation of the signals under Dirichlet GRH is external to Lean. At a fixed positive power saving, a frequent set of centers gives the two excursions at all nearby lengths and the gap for a single modulus. Power blocks are frequent in the index.",
     "MeshSaving.window_transport RunDensity.remove_large RunControl.control_half RunRep.half_rep RunSelect.worst_case RunUniform.all_variations RunJoint.joint_changes RunExtremes.long_excursions RunTheorem.whole_intervals RunBlocks.count_blocks RunPowers.power_intervals"),
    ("Y",
     "For every fixed exponent below 913/234 the logarithmic gap saves a power, uniformly in the order. From exponent 2 up to this open endpoint both windows and their classifications hold eventually, without a radical or prime input. The explicitly effective statement in E has its own hypothesis.",
     "BoxAbove.arbitrary_start BoxCluster.residue_count BoxCertificate.count_divisors BoxMain.count10 BoxLinear.Grid.tangent BoxTangent.tangent_count BoxBelow.below_count CurveCenter.centered_drop CurveTranslated.centered_grid CurveAmbient.translated_count CurveLeading.top_labels CurveLeadBudget.quad_index CurveSharpSix.sharp_slice CurveSlots.angled_shape CurveSkewVolume.skew_drop CurveShiftEight.eight_grid CurveSteepGrid.steep_grid CurveBroadCount.broad_count CurveBalanced.balanced_shape CurveExactSize.exact_size CurveExactCost.Aperture.coarse CurveExactCost.Aperture.fine CurveAdaptive.adaptive_ends CurveAdaptiveWindow.adaptive_slope CurveAdaptiveLayer.adaptive_layer CurveExactGrid.exact_grid CurveWideWindow.wide_window CurveWideCount.wide_count SieveCarrier.priced SieveLcm.logarithmic_saving SieveCollapse.collapse SieveHeight.height_reduction SieveFirst.extended_runs SieveFirst.extended_minimum SieveThird.eventual_test SieveSecond.extended_second SieveSecond.extended_second_minimum"),
    ("Z",
     "Below exponent 913/234 the count has a power saving even after multiplication by the divisor count of the squarefree common factor of polynomial size. The height formulation with exponent strictly above 234/913 also controls that factor.",
     "SieveZeta.density_exact SieveExact.common_exact SieveCommonCost.common_from_roots SieveTheorem.distribution SieveCommon.common_distribution SieveCommon.common_floor SieveExact.long_common SieveWhole.whole_fraction"),
    ("AA",
     "Every fixed exponent less than 679/913 is covered, in particular 29/39. The fixed saving for exponents below 145003/195004 applies to all admissible classes and to centering on the reduced classes. The bound on the least positive representative is strict.",
     "CurveFlat.rank_drop CurveRelation.certify CurvePrimes.supply CurveGain.flat_on_class CurveGrid.grid_count CurveCount.count_window CurveShelf.initial_count CurveFrameDrop.raw_drop CurveFrames.tall_shape CurveLift.local_lift CurveCubic.rule_cubic CurveThinGain.thin_gain CurveNarrowGrid.narrow_grid CurvePinned.pinned_count SieveInitial.first_common SieveAll.all_classes SieveExact.centered_exact SieveWide.long_classes SieveHigh.long_centered SieveAdmissible.admissible SieveLeast.representative"),
    ("AB",
     "The lower estimate counts lost ones under positive affine maps with fixed exponent between zero and 679/1826. The construction counts both types of error for shifts. The orders match in the stated cubic range. The last implication allows every exponent below both bounds and includes exact returns. In particular 29/78 allows every error exponent strictly below 20/39.",
     "ReturnIncidence.incidences ReturnDouble.alternatives ReturnOverlap.selected_class ReturnLower.lower_uniform ReturnTail.prime_tail ReturnRectangle.rectangle ReturnUpper.upper ReturnLaw.matching ReturnNear.robust ReturnNear.near_return SieveReturn.return_lower"),
]


def require(test, desc):
    if not test:
        raise ValueError(desc)


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8")


def declaration(ref):
    module, display = ref.split(".", 1)
    filename = "lean/Steps/"+module+".lean"
    source = read(ROOT / filename)
    namespace = re.search(r"^namespace ([\w.]+)$", source, re.M)[1]
    match = re.search(r"^(?:theorem|lemma) "+re.escape(display)+r"(?=[\s:(])", source, re.M)
    if not match and "." in display:
        inner, name = display.rsplit(".", 1)
        match = re.search(r"^(?:theorem|lemma) "+re.escape(name)+r"(?=[\s:(])", source, re.M)
        require(match and "\nnamespace "+inner+"\n" in source[:match.start()], "scope "+ref)
    require(match, "declaration "+ref)
    line = source.count("\n", 0, match.start()) + 1
    return f"[`{namespace}.{display}`](../{filename}#L{line})", digest(source)


def stamp():
    abstract_word = r"\subhead{Abstract}"
    tex = read(PAPER.with_suffix(".tex"))
    front = tex.split(abstract_word)[1].split(r"\clearpage")[0]
    document = read(ROOT / "README.md")
    require("由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成" in document, "credit")
    leads = re.findall(r"\\lead\{\\hyperref\[([A-Z]{1,2})\]\{([A-Z]{1,2}(?:--[A-Z]{1,2})?)\}\}", front)
    require(leads == [(g[0], g[0]+"--"+g[-1] if len(g) > 1 else g[0]) for g in GROUPS],
            "abstract groups")
    m = list(re.finditer(
        r"\\begin\{mainthm\}\[([^\]]+)\]\\label\{([A-Z]{1,2})\}(.*?)\\end\{mainthm\}",
        tex, re.S))
    readme = list(re.finditer(r"^\*\*([A-Z]{1,2})\.\*\* ", document, re.M))
    require(tuple(t[2] for t in m) == LETTERS, "paper order")
    require(tuple(t[1] for t in readme) == LETTERS, "README order")
    require(tuple(t[0] for t in ROWS) == LETTERS == sum(GROUPS, ()), "coverage")
    pdf = PdfReader(PAPER.with_suffix(".pdf"), strict=True)
    targets = pdf.named_destinations
    urls = set()
    for p in pdf.pages:
        for obj in p.get("/Annots", []):
            action = obj.get_object().get("/A", {})
            if "/D" in action:
                require(action["/D"] in targets, "dead internal reference")
            if "/URI" in action:
                urls.add(action["/URI"])
    references = {s.replace(r"\#", "#") for s in re.findall(r"\\refsrc\{([^}]+)\}", tex)}
    require(references == urls and len(urls) == 48, "external reference set")
    require(all(u.startswith("https://") for u in urls), "non-HTTPS reference")
    record = {"abstract": digest(front), "article": digest(tex), "README": digest(document),
              "lean": {}, "results": {}}
    for f in sorted((ROOT / "lean").rglob("*.lean")):
        path = f.relative_to(ROOT)
        if ".lake" not in path.parts and len(path.parts) <= 3:
            record["lean"][path.as_posix()] = digest(read(f))
    lines = [
        "# Theorems, hypotheses and proof files",
        "",
        "由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成",
        "",
        "The [abstract](../paper/primorial-steps.pdf#page=1) groups the results by topic. "
        "The letters in the [README](../README.md#results-and-hypotheses) follow the paper. "
        "Each entry links to the theorem, its scope and the Lean sources.",
        "",
        "Unconditional here allows published mathematical theorems. The Lean library "
        "takes the explicitly listed external estimates as premises. "
        "The large computations in H are separate from the [kernel replay](lean.txt).",
        "",
        "The [reviewed digests](scope.json) detect changes to the comparison. "
        "They do not establish the meaning of an English statement.",
    ]
    for i, (a, scope, decls) in enumerate(ROWS):
        group = next(g for g in GROUPS if a in g)
        pg = pdf.get_destination_page_number(targets[f"mainthm.{i+1}"])
        require("Theorem"+a in "".join(pdf.pages[pg].extract_text().split()), "PDF "+a)
        texline = tex.count("\n", 0, m[i].start()) + 1
        line = document.count("\n", 0, readme[i].start()) + 1
        end = readme[i+1].start() if i+1 < len(ROWS) else document.index("## Reproduction")
        block = document[readme[i].start():end].split("\n### ")[0].rstrip()
        ids = decls.split()
        require(len(set(ids)) == len(ids), "duplicate reference")
        formal = {key: declaration(key) for key in ids}
        record["results"][a] = {
            "abstract_group": group, "main": digest(m[i][0]), "readme": digest(block),
            "scope": digest(scope), "lean_files": {k: v[1] for k,v in formal.items()},
        }
        lines.extend([
            "", f"## {a} · {m[i][1]}", "",
            f"[Paper p. {pg+1}](../paper/primorial-steps.pdf#page={pg+1}) · "
            f"[Statement](../paper/primorial-steps.tex#L{texline}) · "
            f"[README](../README.md?plain=1#L{line})", "",
            scope, "", " · ".join(v[0] for v in formal.values()),
        ])
    return {"claims.md": "\n".join(lines)+"\n",
            "scope.json": json.dumps(record, indent=2, sort_keys=True)+"\n"}


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--record", action="store_true", help="refresh only after a new review")
    record = cli.parse_args().record
    for name, data in stamp().items():
        f = CHECK / name
        if record:
            f.write_text(data, encoding="utf-8", newline="\n")
        require(read(f) == data, "review mismatch in "+name)
    print("Matched 28 results, 9 abstract groups and 48 external references.")
    print("Checked", sum(len(row[2].split()) for row in ROWS), "links to Lean declarations.")


if __name__ == "__main__":
    main()
