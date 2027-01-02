<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization.** Of the 109 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv), 71 compared theorems (and 101 mapped declarations in total, plus 8 compiled non-vacuous witnesses) are proved in Lean with zero custom Lean axioms, covering five standalone analytic, topological, measure-theoretic, linear-algebraic, and functional-analytic engines together with abstract-context formulations of Theorems 1.1–1.9 and Theorems 4.1–58.1 across Parts I–VII. Eight unmapped foundation rows—covering concrete negatively curved Riemannian manifolds and Anosov geodesic flows (Facts 3.1–3.4), semiclassical Carleman and local X-ray estimates (Section 4), universal-cover visual boundaries and Frostman visual content (Sections 5–12), multi-scale bump wave-packet and Yamabe/scalar-curvature metric perturbations (Sections 13–22), Jacobi-field crossing plaques and semiclassical defect measures (Sections 23–33 and 42–46), Fourier-integral transfer operators, subanalytic sheet stratification, and normal-operator models (Sections 34–41 and 47–50), Banach-manifold Lyapunov–Schmidt reduction (Sections 41 and 51–54), and real-analytic Łojasiewicz/Puiseux arc selection (Sections 55–58)—remain outside the formalized scope or appear as explicit typed hypotheses, including steps of this paper's own geometric and microlocal proofs passed as hypotheses to the abstract main-theorem statements (listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean verified all 71 compared proofs, 30 additional library-audited declarations, 8 compiled witnesses, and supporting modules. | Passed |
| nanoda | Independent kernel checked the exported proof terms. | Passed |
| Comparator | The theorems that are proved are exactly the ones we state in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_marked_length_local_recovery/
<!-- LIVE-LINKS-END -->

# Marked Length Local Recovery and Explicit Rigid Families (Lean 4)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_marked_length_local_recovery).

Theorem numbers as in version 2 of the paper.

## Scope and Honest Summary

This package provides a partial Lean 4 formalization (71 compared declarations, 101 mapped declarations in total, plus 8 compiled non-vacuous witnesses in `MarkedLengthRecovery/Defs/Witnesses.lean`) of *The Burns–Katok (1985) Conjecture Holds for All but Countably Many Metrics in Explicit Families* (version 2).

### 1. Unconditional Pure-Mathlib Core Engines (Zero Geometric/Cited Hypotheses)

Five standalone proof modules prove core analytic, topological, measure-theoretic, linear-algebraic, and functional-analytic arguments of the paper directly in Mathlib (37 compared engine theorems plus supporting lemmas and 4 unconditional body cores):

- **Local recovery, Carleman bootstraps, and visual Cantor geometry (`MarkedLengthRecovery/Engines/LocalRecovery.lean`):** Superlinear Carleman scale iteration (`carleman_scale_iteration`), super-exponential Carleman weight vanishing for `1/2 < α < 1` without assuming monotonicity of `M` (`carleman_exp_weight_vanish`), polynomial-prefactor exponential-rate amplification (`carleman_exp_rate_amplify`), symmetric bilinear vanishing from quadratic vanishing on an open ball (`symm_bilinear_eq_zero_of_quad_eq_zero_on_ball`), frozen-symbol potential gauge reduction (`frozen_symbol_potential_reduction`), `2^m` independent component replacement cardinality (`independent_replacement_card`), dense unique isometric extension between complete metric spaces (`unique_isometry_extension_dense`), linear escape-path unboundedness (`escape_path_unbounded`), and binary Cantor ultrametric non-isolation and uncountability (`binary_cantor_no_isolated_points`, `binary_cantor_uncountable`).
- **Explicit families, countability, and Hausdorff dimension scaling (`MarkedLengthRecovery/Engines/ExplicitFamilies.lean`):** Baire residuality (`residual_of_countable_open_dense`), trace-free determinant identity `∏ exp(t λ_i) = 1` (`prod_exp_eq_one_of_sum_zero`), second-countable isolated-set countability and product projection countability (`countable_of_isolated_in_secondCountable`, `countable_image_of_isolated_pairs`), compact-set finiteness of closed isolated intersections (`finite_inter_compact_of_closed_isolated`), lower `α`-Hölder ratio divergence (`lower_holder_ratio_tendsto_top`), compact finite fibers under local separation (`finite_fiber_on_compact_of_local_sep`), lacunary scale splitting (`lacunary_scale_split`), and Mathlib Hausdorff dimension scaling `dimH (f '' D) = α⁻¹ * dimH D` under a global lower `α`-Hölder bound on `D` (implying global injectivity on `D`) together with upper `β`-Hölder bounds for all `β < α` (`dimH_image_eq_inv_mul_of_biHolder`).
- **Crossings, power optimization, and Weyl asymptotics (`MarkedLengthRecovery/Engines/CrossingsAndPartners.lean`):** Strictly monotone crossing-form kernel disjointness, unique crossing time, and antipodal symmetry (`crossing_kernels_disjoint_of_strictMono`, `crossing_time_unique_of_vec`, `crossing_kernel_antipodal`), sublevel power optimization `D(R) ≤ 2 C R^{n - ε}` (`partner_power_optimize`), odd-corank mod-4 arithmetic (`oddcorank_equator_mod_four`), sub-polynomial meeting-powers contradiction (`meeting_powers_no_poly_upper`), and Weyl squeeze limit (`weyl_limit_of_bounds`).
- **Transfer compactness and normal-operator models (`MarkedLengthRecovery/Engines/TransferCompactness.lean`):** Strong-induction finite bipartite iterative measure pruning (`iterative_pruning_nonempty`, Theorem 36.1 core), Hilbert orthogonal projection norm-one characterization (`orthogonalProjection_norm_eq_iff`), power-decay boundedness of norm-one parameters and strict supremum `< 1` (`power_decay_norm_one_bounded`, `power_decay_strict_sup_lt_one`), and finite-dimensionality of matched subspaces whenever `‖K - T‖ ≤ θ < 1` for a finite-rank operator `T` (`finiteDimensional_matched_subspace_of_essNorm_lt_one`).
- **Formal expansions of all orders and sharp discrepancy exponents (`MarkedLengthRecovery/Engines/FormalStability.lean`):** Local isolation from polynomial lower bounds (`local_isolation_of_formal_lower_bound`, Theorem 54.1 core), formal arcs of arbitrary leading order `m ≥ 1` tail estimate and exclusion of conical polynomial lower bounds (`formal_arc_trunc_tail_bound`, `formal_arc_excludes_lower_bound`, Theorem 55.1 core), exact minimal linear-measurement characterization (`exists_linear_measurements_iff`, Theorem 56.1), sharp discrepancy exponent supremum formulas (`sharpExponent_eq_inv_rat`, `sharp_exponent_trichotomy` yielding `β_* ∈ {0, 1} ∪ (ℚ ∩ (0, 1/2])` and `¬ stabAdmissible 1`), and zero-dimensional countable image union countability (`countable_of_countable_union_fin0_images`).

### 2. Abstract-Context Formulations of Main and Body Theorems & Explicit Hypotheses

The introductory main theorems (`thm_1_1_introlocal` through `thm_1_9_introstability`) and the abstract-context body theorems across Parts I–VII are proved over abstract geometric/analytic contexts (`LocalRecoveryContext`, `ComponentVisualContext`, `AmbientDistanceContext`, `BairePerturbationContext`, `ShrinkingProbesContext`, `RigidFamilyContext`, `LengthSeparationContext`, `LinearizedPartnerContext`, `CrossingGeometryContext`, `TransferStructureContext`, `ExactNormalContext`, `PairModuliContext`, `FormalStabilityContext`) with explicit typed hypotheses (zero custom Lean axioms), preserving key scope conditions of version 2: the starting metric `g₀` may remain exceptional in Theorems 1.5 and 16.1–21.1, the essential norm hypothesis `κ < 1` is preserved in Theorems 1.8, 1.9, 41.1, 51.1, 52.1, and 58.1, formal arcs of all orders `m ≥ 1` are preserved in Theorems 55.1–58.1, and both extra geometric hypotheses (`NoCoveringComponent` from Theorem 35.1 and `NoClosedOneForms` from Theorem 48.1) are explicitly preserved in Theorem 49.1 (`exactnormal`).

In particular, this package takes the following external results and own geometric/microlocal proof steps of the paper as explicit typed hypotheses (zero custom Lean axioms):

- **Cited literature inputs (Facts 3.1–3.4 and references):** Negatively curved Riemannian and Anosov geodesic-flow foundations, Livšic and X-ray transform results (Otal, Croke, Hamenstädt, Gromov, Guillarmou–Lefeuvre, Uhlmann–Vasy, Cekić–Lefeuvre), and subanalytic/Łojasiewicz geometry.
- **Own geometric and microlocal steps and context simplifications passed as hypotheses or outside scope:** Concrete Riemannian-manifold instantiation of the abstract contexts; semiclassical Carleman and local X-ray estimates (`carleman_step` — using the simplified pure quadratic bound `M(s) ≤ C M(2s/3)^2` in place of Section 4's `C s^m M(2s/3)^{3/2} + C e^{-c_1 s}`, `weight_lower`, `initial_small`, `vanish_implies_isometry`); universal-cover visual boundary barriers, Gromov visual metrics, and Frostman Hausdorff content (`numComponents`, `replaceChoice`, `replaceChoice_inj`, `barrier_holds`, `cantor_holds`, `no_isolated_ends`, `hausdorffDimLower`, `local_content_holds`, `intrinsic_escape_holds` — with `ComponentVisualContext` bundling `0 < s_n ≤ dimH idealSet` and `cantor_holds`, so it models the `m ≥ 1` width-hypothesis setting rather than the `m = 0` isometric case of Theorem 6.1; and `AmbientDistanceContext.dense_of_small_complement : Dense O` + `surj_of_extension`, which model only the final dense isometric extension step after Section 11's geometric extension across complements with nonempty interior); multi-scale bump wave-packet perturbations, Yamabe/scalar-curvature constraints, and entire probes (`avoidSet_open`, `avoidSet_dense`, `rigid_of_mem_iInter`, `pairs_isolated`, `constraints_hold`, `volume_density_holds`, `holder_holds`, `lower_holder`, `dimH_scaling`); Jacobi-field crossing plaques, semiclassical defect measures, sublevel bounds, topological odd-corank bundle obstructions, and Weyl bounds (`sublevel_bound`, `finiteDim_of_no_closed`, `no_closed_of_oddcorank`, `noncompact_of_closed`, `compact_and_gain_of_analytic_no_closed`, `weyl_upper`, `weyl_lower`, `nearMeet_subpoly`, `odd_completion_bound`, and the geometric properties in `CrossingGeometryContext`); Fourier-integral transfer operator localization, analytic sheet stratification, and normal-operator models (`analytic_sheets_holds`, `noncompact_of_plaque`, `noncompact_of_transverse`, `modelNorm_le_kappa`, `quartic_upper`, `power_decay_case`, `upper_bound_exact`, `normOne_finite`, `normOne_iff_eq_one`, `normal_twists_eq`); Banach-manifold Lyapunov–Schmidt Lipschitz covers (`lip_isLip`, `spectra_covered`, `rough_dim_holds`, `anchored_stability_holds`, `rad_covered`, `formalRad_zero_cover` — with `PairModuliContext` fixing a single uniform dimension `d₀ - b` across the cover, matching local Theorem 41.1 rather than varying per-pair dimensions in global Theorem 1.8); and real-analytic Puiseux/Łojasiewicz rational stability order extraction (`no_stab_of_inter`, `stab_of_U_bot`, `never_one`, `rational_order`).

For a complete row-by-row map of all 109 claims (71 compared declarations, 30 additional library-audited declarations, and 8 unmapped foundation rows), see [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and the reading guide [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to Verify

Install `elan` (which automatically installs the Lean toolchain pinned in `lean-toolchain`), then run from this `lean/` directory:

```bash
./scripts/check.sh && lake --no-cache comparator --config=comparator.json
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
...
Your solution is okay!
```

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
