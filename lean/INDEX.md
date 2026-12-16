# Numbered results

Each row gives selected entry points in `CoveringTheory`. Look up the TeX label in [the source](../paper/main.tex), the declaration in [the types](verification/statements.txt), and the representation and assumptions in [the detailed mapping](THEOREM_MAPPING.md). Multiple declarations can implement one result.

| Number | TeX label | Scope | Entry points |
|---|---|---|---|
| 2.1 | `loc:window` | Finite windows and expanded sets | `finite_window`, `expanded`, `separate_finite` |
| 2.2 | `loc:growth` | Word growth for arbitrary K | `growth_add`, `growth_strong`, `growth_ratio` |
| 2.3 | `loc:elementary` | Table and relative truncation | `elementary_interval`, `table_data`, `table_compare`, `local_compare`, `elementary_sat`, `elementary_int`, `radius_bounds`, `intRadius_bounds` |
| 3.1 | `proj:matrix` | Determinant, density and rational witness | `anisotropic`, `rationalOn_iff` |
| 3.2 | `proj:shared` | Shared lift and average | `shared_cover`, `shared_count`, `shared_mean`, `shared_transfer` |
| 3.3 | `proj:transfer` | One target fraction for all grids | `rational_transfer`, `grid_average`, `grid_lift_consistent`, `quotient_fraction` |
| 3.4 | `proj:direction` | Directional and orthogonal bounds | `width_pos`, `direction_max`, `projection_direction`, `projection_orthogonal` |
| 4.1 | `rad:main` | Nonlinear threshold and cap zero | `residual_radius`, `nonlinear_error`, `nonlinear_radius`, `radius_zero` |
| 4.2 | `rad:schedule` | Arbitrary positive thresholds | `schedule`, `schedule_general`, `schedule_sq`, `terminal_estimate` |
| 4.3 | `rad:compare` | Linear comparison and limits | `threshold_lt_linear`, `linear_error`, `comparisonC_small`, `comparisonC_large`, `linear_sq`, `compare_small`, `compare_large`, `nonlinear_limit`, `linear_limit` |
| 5.1 | `low:four` | Four points | `four`, `four_freq`, `fourKer_saturated`, `mem_fourKer`, `fourMap_mark`, `four_liminf`, `four_theta` |
| 5.2 | `low:prime` | Odd prime discrepancy and radius | `primeKer_admissible`, `primeRow_length`, `primeKer_relation`, `prime_density`, `prime_radius`, `prime_liminf` |
| 5.3 | `low:max` | Maximal rank | `huang_formula`, `huang_domination`, `huang_branches`, `huang_strict`, `huang_length`, `huang_radius`, `maximal_liminf` |
| 5.4 | `ex:three` | Three points | `triple_class_full`, `triple_converse`, `fks_formula`, `triple_extreme`, `triple_large`, `triple_small`, `triple_radius_limit`, `triple_zero_error` |
| 5.5 | `low:product` | All product cases | `tile_product`, `productKernel_rank`, `product_length`, `product_triple_liminf`, `product_four_liminf`, `product_prime_liminf`, `product_triple_theta`, `product_four_theta`, `product_prime_theta` |
| 5.6 | `ex:two` | Two points with torsion | `two_classify`, `two_difference_order`, `two_saturated`, `two_even`, `two_odd`, `two_line`, `two_good_iff`, `two_large`, `two_small_int`, `two_limit`, `two_zero_error` |
| A.1 | `prelim:finite-window` | Følner sequences and box errors | `folner_density`, `folner_periodic`, `folner_eventually_full`, `lowerDensity_translate`, `box_bounds`, `box_tendsto`, `box_lower_tendsto` |
| A.2 | `prelim:ambient` | Ambient normalization | `ambient`, `ambient_difference` |
| A.3 | `prelim:model` | Bounds and labelled affine model | `density_quotient`, `normalized_deletion`, `normalized_bounds`, `config_density`, `config_injective`, `config_saturated`, `model_free_iff`, `model_kernel`, `model_generates`, `rationalAffine_iff`, `affine_rank`, `difference_rank`, `model_rank` |
| A.4 | `prelim:tiling` | Arbitrary tilings | `density_eq_iff_tiling` |
| B.1 | `str:order` | Order and compact subgroup space | `order_continuous`, `order_antichain`, `order_max`, `order_gap`, `order_reverse`, `membership_compact`, `closed_X`, `closed_Y`, `freq_continuous`, `freq_antichain`, `freq_max`, `freq_gap`, `freq_spectrum` |
| B.2 | `str:rank` | Rank derivatives and images | `same_rank_finite`, `exact_dense_X`, `exact_dense_Y`, `derived_X`, `derived_Y`, `derived_zero`, `rank_spectrum_X`, `rank_spectrum_Y` |
| B.3 | `str:finite` | Finite abelian groups | `fgSpectrum_eq`, `finiteSpectrum_eq`, `finite_spectrum_closure`, `finite_spectrum_max`, `finite_spectrum_rational` |
| C.1 | `alg:feasibility` | Branch decision and filtration | `feasibility`, `branch_law`, `branch_min_rank`, `branch_dense`, `branch_iterate`, `branch_terminal`, `branch_inf`, `branch_max`, `constrained_closure`, `constrained_image`, `familyDec`, `branchWitness` |
| C.2 | `alg:spectrum` | Full constrained image | `all_pattern_intervals`, `tableInterval_law`, `constrained_spectrum`, `integer_spectrum`, `spectrum_bounds` |
| C.3 | `alg:menus` | Approximate antichain | `approximate_menu`, `integer_approx`, `menu_candidate_lower`, `menu_minima_cover`, `next_rows_cover`, `next_rows_X` |
| C.4 | `alg:oracle` | Relative oracle conversions | `oracleMenuOfGap`, `oracleMenuOfPredicate`, `oraclePredicateOfMenu`, `oracleGapOfMenu`, `oraclePredicateOfGap`, `oracleGapOfPredicate`, `read_redundant`, `redundantGap` |
| D.1 | `wt:window` | Nonnegative typed costs | `typed_window_exists`, `weighted_period`, `weighted_window`, `weighted_separate_window`, `typed_table_window`, `weighted_interval`, `weighted_compare`, `weighted_zero_type` |
