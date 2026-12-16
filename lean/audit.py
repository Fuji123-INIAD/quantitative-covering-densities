"""Inventory for this project's top-level declarations. Fail closed on missing axiom reports."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def pins():
    for item in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        path = Path(".lake/packages") / item["name"]
        rev = git(path, "rev-parse", "HEAD")
        require(rev == item["rev"], f"revision mismatch {path}")
        require(not git(path, "status", "--porcelain", "-uall"), f"modified dependency {path}")
        print(item["name"], rev)
    require(Path("lean-toolchain").read_text().strip() ==
            Path(".lake/packages/mathlib/lean-toolchain").read_text().strip(), "toolchain mismatch")


if sys.argv[1] == "pins":
    pins()
    sys.exit()

library = sorted(Path("CoveringTheory").rglob("*.lean"))
tests = Path("Regression.lean")
out = Path("out")
names = []
kinds = {}
required = set("""
branch_min_rank integerApprox integer_approx CoversThreshold read_redundant redundantGap
weightCost typedCover typedQuot typedCosts typedWindow typedDensity weight_mono typed_window_exists typed_window_le typed_optimal_exists typed_equiv_pairs typed_pair_cost typed_pair_cover typed_hits weighted_offsets weighted_lower weighted_repair weighted_removed weighted_upper weighted_density_lower weighted_density_upper weighted_window weighted_nonneg weighted_free weighted_period common_typed_period weighted_separate_window weighted_zero_type typed_recode typed_table_window weighted_interval weighted_transfer weighted_compare
full_sound full_least full_cover full_complete full_unique enumeratePatterns_eq independentPatterns_eq independentPatterns_zero rowDim_card_iff integer_compression presentation_finiteIndex projection_exists projection_generates integerRows integerRows_eq uniform_trunc finiteTrunc_spec finiteTrunc_mono finiteTrunc_idem finiteTrunc_range finiteTrunc_local windowSearch_eq quotientCount_eq tableInterval tableInterval_law table_width table_common tableSteps_eq negative_line augment_iff solutions_sound solutions_cover spectrumTable spectrum_table spectrum_bounds spectrumAlgorithm constrained_spectrum integer_spectrum menuAlgorithm approximate_menu menu_candidate_lower menu_candidate_cover menuMinima menu_minima_cover next_rows_sound next_rows_X next_rows_cover menuOfGap menuOfPredicate menu_trial_exists menu_dyadic_gap readMenu_ok menu_to_integer integer_to_predicate menu_integer_image menu_presented_image menu_bits gapCheck_sound gapCheck_stops gapOfMenu oracleMenuOfGap oracleMenuOfPredicate oracleGapOfMenu oraclePredicateOfMenu oracleGapOfPredicate oraclePredicateOfGap interval_constant all_pattern_intervals
branch_dense branch_derived branch_bottom branch_critical branch_image branch_inf branch_max branch_iterate branch_terminal closure_branches derived_branches surviving_closure represent_space bundle_rows x_iff x_law y_criterion y_law x_necessary x_raise x_closed x_min span_rowLattice extend_rational feasibility branch_law constrained_closure constrained_nonempty constrained_image ratMemDec rowDim_eq intMemDec intMemCert_exists int_separating_modulus codedFind presented_exists meet_finite branchDec familyDec branchWitness
order_continuous order_lower order_minimal order_antichain order_max order_gap order_reverse membership_compact membership_metrizable membership_countable cone_open cone_closed closed_Y closed_X freq_continuous freq_antichain freq_max freq_gap freq_spectrum same_rank_finite exact_dense_X exact_dense_Y derived_X derived_Y derived_zero rank_spectrum_X rank_spectrum_Y extend_X extend_Y full_rank_finite fgSpectrum_eq finiteSpectrum_eq finite_spectrum_closure finite_spectrum_max finite_spectrum_rational
symInterval_folner symmetric_density domination_density fks_symmetric_iff huang_domination huang_triple
huang_branches huang_strict huangK_rank huangJ_rank huang_subset huangJ_freq huang_length
huang_gap huang_radius huang_liminf huang_upper hgap_count hgap_exists h_segment h_score_one
h_score_two h_extension h_clusters hblock_average huang_lower_of_clusters huang_formula maximal_liminf
triple_class_full triple_class triple_converse triple_extreme triple_offender tripleLength_mono
triple_max_int triple_limit triple_witness triple_lower triple_large_of triple_small_of triple_limit_of
fks_local fks_average fks_upper fks_lower_two triple_reflect fks_formula triple_large triple_small
triple_radius_limit triple_zero_error product_triple_lower product_triple_of_formula product_triple_liminf
product_triple_theta
primeShift_frobenius primeShift_local primeShift_dvd primeShift_equal prime_pair_lower prime_telescope
prime_global_discrepancy prime_count prime_density primeRow_length primeKer_admissible prime_radius
strict_index family_liminf prime_liminf product_prime_liminf product_prime_theta
fraction_product density_product_upper density_product_lower tile_product simplex_product
product_lift product_length productMap_surjective productKernel_mem productKernel_rank
product_freq product_gap product_comparison product_separation product_test product_four_liminf
radius_theta_of_pos product_four_theta two_classify two_order two_saturated two_trunc_closed
two_trunc_short two_count two_window two_even two_odd two_good_iff two_strict two_max two_gap
two_large two_small two_limit two_zero_error two_line two_small_int two_difference_order
folner_density folner_periodic folner_eventually_full folner_cover_bound lowerDensity_translate
setCover_translate box_bounds box_upper box_lower boxSpread_extrema boxMod_ker boxMod_onto
box_gap box_tendsto box_lower_tendsto restrict_cosets period_embedding copy_period ambient
density_deletion normalized_generates ambient_difference normalized_deletion model_map model_kernel
model_generates config_density config_injective config_saturated model_rank model_free_iff
rationalAffine_iff rational_realization affine_rank difference_rank independent_bound normalized_bounds
small_expansion exact_patch tiling_of_equality tiling_window equality_of_tiling density_eq_iff_tiling
finite_window expanded rootBall_iff_sum layer_iff_sum qSum_surjective normal_exists
normal_unique normal_min normal_down prefer_add normal_bij normal_card signed_cycle
forest_labels split_flow split_subwords normal_support received_direction support_mass_le
cut_mass downset_growth volume_mono volume_pos growth_add growth_strong growth_ratio
gamma_fg gamma_quotient_fg shape_card demand_sub_shape marked_interval winCount_pos freq_mono
recode_incidence table_window fibres_of_table table_equivalence table_data elementary_interval
rowLength_eq_norm ball_length steps_gt steps_ratio interval_compare short_int short_sat
intTrunc_le satTrunc_le elementary_int elementary_sat radius_bounds intRadius_bounds
radius_lower intRadius_lower
density_incidence freq_bot radius_test fourMarks_injective fourMap_surjective mem_fourKer
fourKer_rank fourKer_saturated fourLength_le fourRow_length four_freq four_eliminate
four_witness sum_forwardRes sum_reverseRes reverseRes_moment reverseRes_moment_le
four_average four_count four_density four_radius four_linear four_liminf four_theta four
mem_liftCentres shared_cover shared_count shared_bound shared_mean shared_window shared_transfer
pullback_count pullback_fraction refine_centres refine_period scalePeriod_le_index
scalePeriod_index scalePeriod_finite scale_refine scale_fraction
common_denominator transfer_contains transfer_finite period_map quotient_minimum quotient_fraction
grid_rat_iff rationalOn_iff transversal_card transversal_exists_of_pred transversal_exists
grid_fibres grid_lift_consistent grid_lift grid_tests grid_average finite_transfer rational_transfer
grid_dense lattice_minimum nearest_transversal nearest_support projection_no_collision
grid_numerator_det grid_range_index grid_index_bound projection_coercive coercive_det_pos
projection_det operator_dense strict_of_close pass_operator rational_projection eventually_projection
fixed_projection projection_periodic projection_fraction projection_matrix anisotropic
width_iff width_pos diameter_exists direction_le direction_max projection_scalar projection_direction
orthogonal_factor orthogonal_product projection_orthogonal
relationRank_eq rational_independent quotient_rank quotient_free_of_kernel
mem_hull_iff_real mem_satTrunc_iff_real saturated_iff_nsmul saturated_kernel
gsCoeff_rat gsStep_rat gsStep_orthogonal gsStep_energy gsStep_le round_energy rounded_step
gs_preserve round_preserves_new saturated_residual step_real_kernel
step_kernel step_rank step_kernel_le relationRank_strict correction_step schedule_sq schedule_lift
residual_marks shape_diameter residual_estimate terminal_estimate schedule_loop schedule_general schedule
radius_zero schedule_error threshold_pos threshold_factor threshold_lt_linear
nonlinear_error linear_error nonlinear_radius residual_radius numerical_iff restricted_minimum
profile_le_peak profile_max profile_last_lt comparisonC_small comparisonC_large
linear_sq nonlinear_le_linear compare_small compare_large threshold_limit schedule_limit
nonlinear_limit linear_limit
""".split())
for path in library + [tests]:
    src = path.read_text()
    require(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b", src), str(path))
    require(re.findall(r"^namespace (.*)$", src, re.M) == ["CoveringTheory"],
            f"review namespace in {path}")
    decls = re.findall(r"^(?:@\[simp\] )?(?:noncomputable )?(theorem|def|abbrev) (\w+)\b", src, re.M)
    candidates = re.findall(r"^(?:@\[[^\n]*?\] +)?(?:(?:noncomputable|private|protected|unsafe) +)*"
                            r"(?:def|abbrev|theorem|lemma|instance|class|structure|inductive|opaque|example) ",
                            src, re.M)
    require(len(decls) == len(candidates), f"unsupported declaration style in {path}")
    for kind, name in decls:
        names.append(name)
        kinds[name] = ("test" if kind == "theorem" else "test_def") if path == tests else kind
require(required <= set(names), f"missing major results {required - set(names)}")
require(len(set(names)) == len(names) and names, "empty or duplicate inventory")
if sys.argv[1] == "graph":
    rows = [s.split("\t") for s in (out / "deps.tsv").read_text().splitlines()]
    require(all(len(row) >= 4 for row in rows), "malformed Lean dependency output")
    records = {row[1]: row for row in rows}
    for row in rows:
        if row != records[row[1]]:
            require(re.search(r"\.eq_\d+$", row[1]) and
                    row[2:4] == records[row[1]][2:4] and
                    set(row[4:]) == set(records[row[1]][4:]), f"conflicting helper {row[1]}")
    nameset = set(names)
    prefix = "CoveringTheory."
    direct = {n[len(prefix):] for n in records if n.startswith(prefix) and n.count(".") == 1}
    require(nameset == direct, f"inventory mismatch {nameset ^ direct}")
    for name in names:
        _, _, k, body, *_ = records[prefix + name]
        require(body == "body", f"no body {name}")
        require((k == "theorem") == (kinds[name] in {"theorem", "test"}), f"kind mismatch {name}")
    for n in records:
        if n.startswith(prefix) and n.count(".") > 1:
            require("._" in n or re.search(r"\.(eq|match)_\d+$", n), f"inspect nested name {n}")

    def reachable(seeds):
        todo = [prefix + name for name in seeds]
        visited = set()
        while todo:
            n = todo.pop()
            if n in visited:
                continue
            visited.add(n)
            todo.extend(records[n][4:])
        return {n[len(prefix):] for n in visited if n.startswith(prefix) and n.count(".") == 1}

    targets = {
        "2.3": "elementary_interval table_data table_compare local_compare elementary_sat elementary_int radius_bounds intRadius_bounds",
        "5.1": "four four_liminf four_theta four_freq fourKer_saturated mem_fourKer fourMap_mark",
        "3.1": "anisotropic rationalOn_iff",
        "4.1": "residual_radius nonlinear_radius nonlinear_error radius_zero",
    }
    print(f"PASS {len(names)} explicit declarations reconciled with Lean module constants")
    print("Closures include the listed entry points, their types and bodies, traversing generated helpers.")
    for number, roots in targets.items():
        seeds = roots.split()
        deps = reachable(seeds)
        require(not any(kinds[n] in {"test", "test_def"} for n in deps), f"test in {number}")
        modules = sorted({records[prefix + n][0][len(prefix):] for n in deps})
        print(f"\n{number}  {len(deps)} explicit declarations in {len(modules)} library modules")
        print("Roots", *seeds)
        for module in modules:
            print(module, *sorted(n for n in deps if records[prefix + n][0] == prefix + module))
    sys.exit(0)

if sys.argv[1] == "generate":
    def client(file, command, targets):
        (out / (file + ".lean")).write_text("import Regression\n" + "".join(
            f"{command} CoveringTheory.{n}\n" for n in targets))

    client("Statements", "#check", names)
    for i in range(3):
        client(f"Audit{i}", "#print axioms", names[i::3])
elif sys.argv[1] == "run":
    from concurrent.futures import ThreadPoolExecutor

    def reports(i):
        result = subprocess.run(["lean", str(out / f"Audit{i}.lean")], stdout=subprocess.PIPE)
        if result.returncode:
            sys.stderr.buffer.write(result.stdout)
            result.check_returncode()
        return result.stdout.decode().splitlines()

    with ThreadPoolExecutor(max_workers=3) as workers:
        chunks = list(workers.map(reports, range(3)))
    for i, lines in enumerate(chunks):
        require(len(lines) == len(names[i::3]), f"report count mismatch in Audit{i}")
    for i in range(len(names)):
        print(chunks[i % 3][i // 3])
elif sys.argv[1] == "check":
    lines = (out / "axioms.txt").read_text().splitlines()
    found = set()
    for line in lines:
        hit = re.fullmatch(r"'CoveringTheory\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        require(hit, "unrecognized report: " + line)
        deps = set(hit[2].split(", ")) if hit[2] else set()
        require(deps <= {"propext", "Classical.choice", "Quot.sound"}, line)
        found.add(hit[1])
    require(found == set(names) and len(lines) == len(names), "incomplete audit")
    require(required <= found, "missing audited theorem")
    print(f"PASS {len(names)} declarations including tests. Allowed: propext Classical.choice Quot.sound")
    print("Primary results checked:", " ".join(sorted(required)))
    for kind in sorted(set(kinds.values())):
        print(kind, list(kinds.values()).count(kind))
    for path in library + [tests, Path("CoveringTheory.lean"), Path("Probe.lean"),
                           Path("lakefile.toml"), Path("lean-toolchain"), Path("lake-manifest.json"),
                           Path("Dependencies.lean"), Path("audit.py"), Path("verify.sh")]:
        print(hashlib.sha256(path.read_bytes()).hexdigest(), path)
else:
    sys.exit("choose pins, graph, generate, run or check")
