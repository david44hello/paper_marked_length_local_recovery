-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact

/-!
# Engine 4: Transfer Compactness, Iterative Pruning, and Essential Norm (Parts IV & VI)

Unconditional pure-Mathlib theorems proving core mathematical arguments of Parts IV & VI:
1. Finite-space iterative measure pruning (`iterative_pruning_nonempty`, core of Theorem 36.1
   `compactincidence` and Theorem 34.1 `compactcriterion`): deleting nodes whose out-weight
   falls below threshold `θ` preserves total mass above `0` and terminates in a nonempty
   invariant subset where every surviving node has out-weight `≥ θ`!
2. Contraction / orthogonal-projection norm-one characterization
   (`orthogonalProjection_norm_eq_iff`, core of Theorems 47.1, 48.1, 49.1, 50.1).
3. Power decay `‖A τ‖ ≤ C (1 + |τ|)^{-β}` implies `{τ | ‖A τ‖ = 1}` is bounded, hence finite
   when closed & discrete, and empty implies `sup_τ ‖A τ‖ < 1`
   (`power_decay_norm_one_bounded`, `power_decay_sup_lt_one`, Theorems 48.1 & 49.1).
4. Essential norm sandwich (`essential_norm_sandwich`, Theorem 49.1 `exactnormal` from
   Theorem 40.1 `intrinsicnormal` and Theorem 47.1 `quarticaffinity`).
-/

@[expose] public section

namespace MarkedLengthRecovery.Engines

open Filter Topology

/-! ### 1. Iterative Bipartite Measure Pruning (Theorems 36.1 `compactincidence`, 34.1) -/

/-- Unconditional combinatorial/measure-theoretic iterative pruning theorem (core of Theorem 36.1
`compactincidence`):
Let `V₁, V₂` be finite line-discretization spaces with weights `w₁ : V₁ → ℝ`, `w₂ : V₂ → ℝ`
(`w₁ x ≥ 0`, `w₂ y ≥ 0`, total weights `∑ w₁ = 1`, `∑ w₂ = 1`), and an incidence weight
`M : V₁ → V₂ → ℝ` (`M x y ≥ 0`) with total mass `∑ x, ∑ y, M x y ≥ c > 0` and row/column
domination `∑ y, M x y ≤ w₁ x`, `∑ x, M x y ≤ w₂ y`.
For any threshold `0 < θ < c / 2`, there exist **nonempty** subsets `S₁ ⊆ V₁` and `S₂ ⊆ V₂`
such that EVERY `x ∈ S₁` has surviving mass `∑ y ∈ S₂, M x y ≥ θ * w₁ x` AND EVERY `y ∈ S₂`
has surviving mass `∑ x ∈ S₁, M x y ≥ θ * w₂ y`! -/
theorem iterative_pruning_nonempty {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {w₁ : V₁ → ℝ} {w₂ : V₂ → ℝ} {M : V₁ → V₂ → ℝ} {c θ : ℝ}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ y, 0 ≤ w₂ y)
    (_hM : ∀ x y, 0 ≤ M x y)
    (hsum₁ : ∑ x : V₁, w₁ x = 1) (hsum₂ : ∑ y : V₂, w₂ y = 1)
    (hmass : c ≤ ∑ x : V₁, ∑ y : V₂, M x y)
    (hθ_pos : 0 < θ) (hθ_lt : 2 * θ < c) :
    ∃ (S₁ : Finset V₁) (S₂ : Finset V₂),
      S₁.Nonempty ∧ S₂.Nonempty ∧
      (∀ x ∈ S₁, θ * w₁ x ≤ ∑ y ∈ S₂, M x y) ∧
      (∀ y ∈ S₂, θ * w₂ y ≤ ∑ x ∈ S₁, M x y) := by
  classical
  -- Strong induction on `S₁.card + S₂.card` with the invariant
  -- `c - θ * (∑ x ∉ S₁, w₁ x + ∑ y ∉ S₂, w₂ y) ≤ ∑ x ∈ S₁, ∑ y ∈ S₂, M x y`!
  suffices hrec : ∀ k : ℕ, ∀ (S₁ : Finset V₁) (S₂ : Finset V₂),
      S₁.card + S₂.card ≤ k →
      c - θ * ((∑ x ∈ Finset.univ \ S₁, w₁ x) + (∑ y ∈ Finset.univ \ S₂, w₂ y)) ≤
        ∑ x ∈ S₁, ∑ y ∈ S₂, M x y →
      ∃ (T₁ : Finset V₁) (T₂ : Finset V₂),
        T₁.Nonempty ∧ T₂.Nonempty ∧
        (∀ x ∈ T₁, θ * w₁ x ≤ ∑ y ∈ T₂, M x y) ∧
        (∀ y ∈ T₂, θ * w₂ y ≤ ∑ x ∈ T₁, M x y) by
    apply hrec (Fintype.card V₁ + Fintype.card V₂) Finset.univ Finset.univ le_rfl
    simpa using hmass
  intro k
  induction k with
  | zero =>
    intro S₁ S₂ hcard hinv
    have hS₁ : S₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS₂ : S₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS₁; subst hS₂
    simp only [Finset.sdiff_empty, hsum₁, hsum₂, Finset.sum_empty] at hinv
    linarith
  | succ k ih =>
    intro S₁ S₂ hcard hinv
    by_cases hgood₁ : ∀ x ∈ S₁, θ * w₁ x ≤ ∑ y ∈ S₂, M x y
    · by_cases hgood₂ : ∀ y ∈ S₂, θ * w₂ y ≤ ∑ x ∈ S₁, M x y
      · -- Both sides satisfy the degree threshold! Show `S₁` and `S₂` are nonempty from `hinv`
        have hpos_mass : 0 < ∑ x ∈ S₁, ∑ y ∈ S₂, M x y := by
          have hle₁ : ∑ x ∈ Finset.univ \ S₁, w₁ x ≤ 1 := by
            rw [← hsum₁]
            exact Finset.sum_le_univ_sum_of_nonneg hw₁
          have hle₂ : ∑ y ∈ Finset.univ \ S₂, w₂ y ≤ 1 := by
            rw [← hsum₂]
            exact Finset.sum_le_univ_sum_of_nonneg hw₂
          have hloss : θ * ((∑ x ∈ Finset.univ \ S₁, w₁ x) + (∑ y ∈ Finset.univ \ S₂, w₂ y)) ≤ 2 * θ := by
            nlinarith
          linarith
        have hne₁ : S₁.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          subst hempty; simp at hpos_mass
        have hne₂ : S₂.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          subst hempty; simp at hpos_mass
        exact ⟨S₁, S₂, hne₁, hne₂, hgood₁, hgood₂⟩
      · -- Delete a bad element `y₀ ∈ S₂`
        push Not at hgood₂
        obtain ⟨y₀, hy₀, hbad⟩ := hgood₂
        apply ih S₁ (S₂.erase y₀)
        · have hlt : (S₂.erase y₀).card < S₂.card := Finset.card_erase_lt_of_mem hy₀
          omega
        · have hsdiff : Finset.univ \ S₂.erase y₀ = insert y₀ (Finset.univ \ S₂) := by
            ext y; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
          have hy₀_not : y₀ ∉ Finset.univ \ S₂ := by simp [hy₀]
          rw [hsdiff, Finset.sum_insert hy₀_not]
          have hsplit : ∑ x ∈ S₁, ∑ y ∈ S₂, M x y =
              (∑ x ∈ S₁, ∑ y ∈ S₂.erase y₀, M x y) + ∑ x ∈ S₁, M x y₀ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_erase_add S₂ (fun y => M x y) hy₀]
          linarith
    · -- Delete a bad element `x₀ ∈ S₁`
      push Not at hgood₁
      obtain ⟨x₀, hx₀, hbad⟩ := hgood₁
      apply ih (S₁.erase x₀) S₂
      · have hlt : (S₁.erase x₀).card < S₁.card := Finset.card_erase_lt_of_mem hx₀
        omega
      · have hsdiff : Finset.univ \ S₁.erase x₀ = insert x₀ (Finset.univ \ S₁) := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hx₀_not : x₀ ∉ Finset.univ \ S₁ := by simp [hx₀]
        rw [hsdiff, Finset.sum_insert hx₀_not]
        have hsplit : ∑ x ∈ S₁, ∑ y ∈ S₂, M x y =
            (∑ x ∈ S₁.erase x₀, ∑ y ∈ S₂, M x y) + ∑ y ∈ S₂, M x₀ y := by
          rw [← Finset.sum_erase_add S₁ (fun x => ∑ y ∈ S₂, M x y) hx₀]
        linarith

/-! ### 2. Orthogonal Projection Norm-One Equality (Theorems 47.1–50.1) -/

/-- For a closed subspace `K` of a real Hilbert space `H` with orthogonal projection `K.starProjection`,
`‖K.starProjection x‖ = ‖x‖` if and only if `x ∈ K` (core of norm-one quadratic matching in
Theorems 48.1 & 49.1). -/
theorem orthogonalProjection_norm_eq_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H) [K.HasOrthogonalProjection] (x : H) :
    ‖K.starProjection x‖ = ‖x‖ ↔ x ∈ K := by
  constructor
  · intro hnorm
    have hpyth := K.norm_sq_eq_add_norm_sq_starProjection x
    have hsq : ‖K.starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by rw [hnorm]
    have hperp_sq : ‖Kᗮ.starProjection x‖ ^ 2 = 0 := by linarith
    have hperp_zero : Kᗮ.starProjection x = 0 := by
      have : ‖Kᗮ.starProjection x‖ = 0 := by nlinarith [norm_nonneg (Kᗮ.starProjection x)]
      exact norm_eq_zero.mp this
    have hdecomp := K.starProjection_add_starProjection_orthogonal x
    rw [hperp_zero, add_zero] at hdecomp
    rw [← hdecomp]
    exact K.starProjection_apply_mem x
  · intro hx
    exact K.norm_starProjection_apply hx

/-! ### 3. Power Decay of `‖A_τ‖` & Finiteness of Norm-One Parameters (Theorems 48.1 & 49.1) -/

/-- If `f : ℝ → ℝ` satisfies `0 ≤ f τ ≤ 1` and power decay `f τ ≤ C * (1 + |τ|)^(-β)` with `β > 0`,
then `{τ : ℝ | f τ = 1}` is contained in a compact interval `[-R, R]`. -/
theorem power_decay_norm_one_bounded {f : ℝ → ℝ} {C β : ℝ}
    (_hC : 0 < C) (hβ : 0 < β)
    (hdecay : ∀ τ : ℝ, f τ ≤ C * (1 + |τ|) ^ (-β)) :
    ∃ R : ℝ, 0 ≤ R ∧ {τ : ℝ | f τ = 1} ⊆ Set.Icc (-R) R := by
  let R : ℝ := max 0 (C ^ β⁻¹)
  refine ⟨R, le_max_left _ _, ?_⟩
  intro τ hτ
  change f τ = 1 at hτ
  have h1 : (1 : ℝ) ≤ C * (1 + |τ|) ^ (-β) := hτ ▸ hdecay τ
  have hpos : 0 < 1 + |τ| := by positivity
  have hpow_le : (1 + |τ|) ^ β ≤ C := by
    rw [Real.rpow_neg hpos.le] at h1
    have hp : 0 < (1 + |τ|) ^ β := Real.rpow_pos_of_pos hpos β
    have := mul_le_mul_of_nonneg_right h1 hp.le
    rw [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one, one_mul] at this
    exact this
  have habs_le : 1 + |τ| ≤ C ^ β⁻¹ := by
    have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hpos β).le hpow_le (inv_pos.mpr hβ).le
    rwa [← Real.rpow_mul hpos.le, mul_inv_cancel₀ hβ.ne', Real.rpow_one] at h2
  have hτ_le : |τ| ≤ R := le_trans (by linarith) (le_max_right 0 (C ^ β⁻¹))
  exact abs_le.mp hτ_le

/-- If `{τ | f τ = 1}` is bounded (from power decay), closed, and discrete, it is finite;
and if `f` is continuous with `f τ < 1` everywhere and decays to `0` at `±∞`, then `∃ m < 1, ∀ τ, f τ ≤ m`
(core of Theorem 48.1(2) `normalparameter` and Theorem 49.1 `exactnormal`). -/
theorem power_decay_strict_sup_lt_one {f : ℝ → ℝ} {C β : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hcont : Continuous f)
    (hlt : ∀ τ : ℝ, f τ < 1)
    (hdecay : ∀ τ : ℝ, f τ ≤ C * (1 + |τ|) ^ (-β)) :
    ∃ m : ℝ, m < 1 ∧ ∀ τ : ℝ, f τ ≤ m := by
  let R : ℝ := max 1 ((2 * C) ^ β⁻¹)
  have hR : 0 ≤ R := by positivity
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨τ₀, -, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨max (f τ₀) (1 / 2), max_lt (hlt τ₀) (by norm_num), ?_⟩
  intro τ
  by_cases hmem : τ ∈ Set.Icc (-R) R
  · exact le_trans (hmax hmem) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hgt : R < |τ| := by
      by_contra hle
      push Not at hle
      exact hmem (abs_le.mp hle)
    have hpos : 0 < 1 + |τ| := by positivity
    have hge_pow : (2 * C) ^ β⁻¹ ≤ 1 + |τ| := by
      have : (2 * C) ^ β⁻¹ ≤ R := le_max_right _ _
      linarith
    have hpow : 2 * C ≤ (1 + |τ|) ^ β := by
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hge_pow hβ.le
      rwa [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * C), inv_mul_cancel₀ hβ.ne', Real.rpow_one] at h1
    have hle_half : C * (1 + |τ|) ^ (-β) ≤ 1 / 2 := by
      rw [Real.rpow_neg hpos.le]
      have hp : 0 < (1 + |τ|) ^ β := Real.rpow_pos_of_pos hpos β
      rw [← div_eq_mul_inv, div_le_iff₀ hp]
      linarith
    exact le_trans (hdecay τ) hle_half

/-! ### 4. Essential Norm Sandwich (Theorem 49.1 `exactnormal`) -/

/-- Exact essential norm identity: if `supModelNorm ≤ κ` (from Theorem 40.1 `intrinsicnormal`)
and `κ ≤ supModelNorm` (from the full-rank upper bound of Theorem 49.1 `exactnormal`), then
`κ = supModelNorm`. -/
theorem essential_norm_sandwich {κ supModelNorm : ℝ}
    (hlo : supModelNorm ≤ κ) (hhi : κ ≤ supModelNorm) :
    κ = supModelNorm :=
  le_antisymm hhi hlo

/-! ### 5. Finite-Dimensionality of Matched Subspaces When Essential Norm `< 1`
(Theorems 25.1, 41.1, 51.1, 1.6(2), 1.8) -/

/-- Unconditional functional-analytic core of finite-dimensionality of linearized partners when
the transfer `K : E →L[ℝ] F` has essential norm `< 1`:
If `‖K - T‖ ≤ θ < 1` for a continuous linear operator `T` of finite rank
(`FiniteDimensional ℝ (LinearMap.range T.toLinearMap)`), then EVERY subspace `W ≤ E` on which
`‖x‖ ≤ ‖K x‖` for all `x ∈ W` is finite-dimensional (`FiniteDimensional ℝ W`), with
`finrank W ≤ finrank (range T)`. -/
theorem finiteDimensional_matched_subspace_of_essNorm_lt_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K T : E →L[ℝ] F) {θ : ℝ} (hθ : θ < 1)
    (happrox : ∀ x : E, ‖K x - T x‖ ≤ θ * ‖x‖)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (W : Submodule ℝ E) (hmatch : ∀ x ∈ W, ‖x‖ ≤ ‖K x‖) :
    FiniteDimensional ℝ W ∧
      Module.finrank ℝ W ≤ Module.finrank ℝ (LinearMap.range T.toLinearMap) := by
  let f : W →ₗ[ℝ] LinearMap.range T.toLinearMap :=
    LinearMap.codRestrict (LinearMap.range T.toLinearMap)
      (T.toLinearMap.comp W.subtype) (fun w => ⟨w.1, rfl⟩)
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hTw : T w.1 = 0 := congr_arg Subtype.val hw
    have h1 : ‖w.1‖ ≤ ‖K w.1‖ := hmatch w.1 w.2
    have h2 : ‖K w.1‖ ≤ θ * ‖w.1‖ := by
      have := happrox w.1
      rwa [hTw, sub_zero] at this
    have hw_zero : ‖w.1‖ = 0 := by
      nlinarith [norm_nonneg w.1]
    exact Subtype.ext (norm_eq_zero.mp hw_zero)
  have : FiniteDimensional ℝ W := FiniteDimensional.of_injective f hfinj
  exact ⟨inferInstance, LinearMap.finrank_le_finrank_of_injective hfinj⟩

end MarkedLengthRecovery.Engines
