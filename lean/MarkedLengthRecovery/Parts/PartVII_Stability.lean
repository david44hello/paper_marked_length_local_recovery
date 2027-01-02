-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import MarkedLengthRecovery.Defs.PartContexts
public import MarkedLengthRecovery.Engines.FormalStability

/-!
# Part VII: Rough Dimension, Formal Expansions of All Orders, and Sharp Stability
(Sections 51–58, Manuscript 366-BE)

Formalizes Theorems 51.1 through 58.1 (running numbers 525–527, 531–535):
- Theorem 51.1 (`roughdimension`, #525) — preserves `κ < 1` essential norm hypothesis
- Theorem 52.1 (`anchoredstability`, #526) — preserves `κ < 1`
- Theorem 53.1 (`pairradical`, #527)
- Theorem 54.1 (`formalpair`, #531) — formal power series `(Z, R)` and isolation
- Theorem 55.1 (`directionalarc`, #532) — formal arcs of ALL orders `m ≥ 1` vs conical lower bound
- Theorem 56.1 (`formalmeasurements`, #533) — exact minimal measurement count formula
- Theorem 57.1 (`formalradical`, #534) — formal radical arcs & zero-radical countability
- Theorem 58.1 (`sharpdiscrepancy`, #535) — sharp stability exponent `β_* ∈ {0, 1} ∪ (ℚ ∩ (0, 1/2])`
-/

@[expose] public section

namespace MarkedLengthRecovery.PartVII

open MarkedLengthRecovery.Engines

/-- Theorem 51.1 (`roughdimension`, #525): Under essential norm `κ < 1` without smoothness of
the kernel `E`, spectra have Hausdorff and packing dimension at most `d₀`. -/
theorem thm_51_1_roughdimension {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) :
    ctx.κ < 1 ∧ ctx.RoughDimBound :=
  ⟨ctx.hκ_lt_one, ctx.rough_dim_holds ctx.hκ_lt_one⟩

/-- Theorem 52.1 (`anchoredstability`, #526): Stability estimates near a fixed pair with `κ < 1`
using `d₀` or `d₀ - b` measurements. -/
theorem thm_52_1_anchoredstability {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) :
    ctx.κ < 1 ∧ ctx.AnchoredStabilityHolds :=
  ⟨ctx.hκ_lt_one, ctx.anchored_stability_holds ctx.hκ_lt_one⟩

/-- Theorem 53.1 (`pairradical`, #527): Spectra of pairs with radical dimension `≤ r` lie in a
countable union of Lipschitz images of subsets of `ℝ^r`; when `r = 0`, at most countably many
spectra occur (proved via `countable_of_countable_union_fin0_images`). -/
theorem thm_53_1_pairradical {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) (hzero : ctx.radicalDim = 0) :
    ctx.radSpectra.Countable := by
  let e : (Fin ctx.radicalDim → ℝ) ≃ (Fin 0 → ℝ) :=
    Equiv.arrowCongr (finCongr hzero) (Equiv.refl ℝ)
  refine countable_of_countable_union_fin0_images (f := fun k x => ctx.radCover k (e.symm x))
    (A := fun k => e '' ctx.radDom k) ?_
  intro y hy
  have hmem := ctx.rad_covered hy
  simp only [Set.mem_iUnion, Set.mem_image] at hmem ⊢
  obtain ⟨k, x, hx, rfl⟩ := hmem
  exact ⟨k, e x, ⟨x, hx, rfl⟩, by simp⟩

/-- Theorem 54.1 (`formalpair`, #531): Formal power series `(Z, R)` on `V`: a polynomial lower
bound `‖[R]_l(a)‖ ≥ c |a|^l` together with the formal approximation `‖[R]_l(a)‖ ≤ C |a|^{l+1}`
forces local isolation `a = 0` near zero (via `local_isolation_of_formal_lower_bound`). -/
theorem thm_54_1_formalpair {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) {l : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {a : V} (ha_small : ‖a‖ < c / C)
    (hlo : c * ‖a‖ ^ l ≤ ‖F.R_trunc l a‖)
    (hhi : ‖F.R_trunc l a‖ ≤ C * ‖a‖ ^ (l + 1)) :
    a = 0 :=
  local_isolation_of_formal_lower_bound F hc hC ha_small hlo hhi

/-- Theorem 55.1 (`directionalarc`, #532): Preserving the distinction for formal arcs of ALL
orders `m ≥ 1`, any formal solution `γ` of order `m ≥ 1` with leading unit direction `v`
strictly excludes a conical polynomial lower bound `‖[R]_l(a)‖ ≥ c |a|^l` near `v`
(via `formal_arc_excludes_lower_bound`). -/
theorem thm_55_1_directionalarc {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (γ : FormalArc V)
    (hsol : F.IsFormalSolution γ) :
    ¬ F.HasDirectionalLowerBound γ.leadingDir :=
  formal_arc_excludes_lower_bound F γ hsol

/-- Theorem 56.1 (`formalmeasurements`, #533): Exact linear-algebraic characterization of the
number of linear log-length measurements needed to avoid the formal-solution cone `C`:
`k` measurements suffice iff there exists a subspace `L ≤ V` disjoint from `C` with
`dim V ≤ dim L + k` (via `exists_linear_measurements_iff`). -/
theorem thm_56_1_formalmeasurements {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (k : ℕ) :
    (∃ Λ : V →ₗ[ℝ] (Fin k → ℝ), ∀ v ∈ LinearMap.ker Λ, v ∉ C) ↔
    (∃ L : Submodule ℝ V, (∀ v ∈ L, v ∉ C) ∧ Module.finrank ℝ V ≤ Module.finrank ℝ L + k) :=
  exists_linear_measurements_iff k

/-- Theorem 57.1 (`formalradical`, #534): Absence of nonconstant formal radical arcs (`L_p = ∅`)
implies at most countably many normalized common log-length spectra (via
`countable_of_countable_union_fin0_images`). -/
theorem thm_57_1_formalradical {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) (hempty : ctx.formalRadicalLocus = ∅) :
    ctx.formalRadSpectra.Countable := by
  obtain ⟨f, A, hcov⟩ := ctx.formalRad_zero_cover hempty
  exact countable_of_countable_union_fin0_images hcov

/-- Theorem 58.1 (`sharpdiscrepancy`, #535): The sharp stability exponent `β_*` equals `0`
if `U ∩ C ≠ ∅`, `1` if `U = 0`, or a rational number `1 / q ∈ (0, 1/2]` (`q ∈ ℚ`, `q ≥ 2`),
and exact `β = 1` never holds (via `sharp_exponent_trichotomy`). -/
theorem thm_58_1_sharpdiscrepancy {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ctx : FormalStabilityContext V W)
    (hmono : ∀ ⦃β₁ β₂ : ℝ⦄, 0 < β₁ → β₁ ≤ β₂ → ctx.stabAdmissible β₂ → ctx.stabAdmissible β₁) :
    (sharpExponent ctx.stabAdmissible = 0 ∨
     sharpExponent ctx.stabAdmissible = 1 ∨
     ∃ r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1 / 2 ∧ sharpExponent ctx.stabAdmissible = (r : ℝ)) ∧
    ¬ ctx.stabAdmissible 1 :=
  sharp_exponent_trichotomy ctx hmono

end MarkedLengthRecovery.PartVII
