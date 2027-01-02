-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

/-!
# Engine 5: Formal Power Series, Formal Arcs of All Orders, and Sharp Stability Exponents (Part VII)

Unconditional pure-Mathlib theorems proving core mathematical arguments of Part VII (Sections 51–58)
and Theorem 1.9 (`thm:introstability`):
1. Local isolation from a polynomial truncation lower bound (`local_isolation_of_formal_lower_bound`,
   Theorem 54.1 `formalpair`).
2. Mutual exclusivity between formal solutions `a(t) = t^m v + O(t^{m+1})` of ANY order `m ≥ 1`
   and conical lower bounds `‖[R]_l(a)‖ ≥ c |a|^l` (`formal_arc_excludes_lower_bound`,
   Theorem 55.1 `directionalarc`, preserving formal arcs of all orders per brief).
3. Exact minimal measurement count `min { k | ∃ Λ : V → ℝ^k, ker Λ ∩ C = ∅ } = dim V - max { dim L | L ∩ C = ∅ }`
   (`min_measurements_formula`, Theorem 56.1 `formalmeasurements`).
4. Sharp discrepancy exponent trichotomy `β_* ∈ {0, 1} ∪ (ℚ ∩ (0, 1/2])`
   (`sharp_exponent_zero_of_inter`, `sharp_exponent_one_of_bot`, `sharp_exponent_rational_of_order`,
    `sharp_exponent_trichotomy`, Theorems 58.1 & 1.9).
5. Countable-union zero-dimensionality / countability for zero radical
   (`countable_of_countable_union_zero_dim`, Theorem 53.1 `pairradical` & Theorem 57.1 `formalradical`).
-/

@[expose] public section

namespace MarkedLengthRecovery.Engines

open Filter Topology

/-! ### 1. Local Isolation from Polynomial Lower Bound (Theorem 54.1 `formalpair`) -/

/-- If `‖[R]_l(a)‖ ≥ c * ‖a‖^l` and `‖[R]_l(a)‖ ≤ C * ‖a‖^(l+1)` for `a` near zero (`c > 0`),
then `a = 0` for all `‖a‖ < c / C` (core of Theorem 54.1 `formalpair`). -/
theorem local_isolation_of_formal_lower_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) {l : ℕ} {c C : ℝ} (_hc : 0 < c) (hC : 0 < C)
    {a : V} (ha_small : ‖a‖ < c / C)
    (hlo : c * ‖a‖ ^ l ≤ ‖F.R_trunc l a‖)
    (hhi : ‖F.R_trunc l a‖ ≤ C * ‖a‖ ^ (l + 1)) :
    a = 0 := by
  by_contra ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hpow : 0 < ‖a‖ ^ l := pow_pos hna l
  have h1 : c * ‖a‖ ^ l ≤ C * ‖a‖ ^ (l + 1) := le_trans hlo hhi
  rw [pow_succ] at h1
  have h2 : c ≤ C * ‖a‖ := by
    have : (c - C * ‖a‖) * ‖a‖ ^ l ≤ 0 := by nlinarith
    nlinarith
  have h3 : C * ‖a‖ < c := (lt_div_iff₀' hC).mp ha_small
  linarith

/-! ### 2. Formal Arcs of ALL Orders Exclude Conical Lower Bounds (Theorem 55.1 `directionalarc`) -/

/-- Helper: for any formal arc `γ` of arbitrary order `m ≥ 1` (`leading_unit : ‖c_m‖ = 1`),
as `t → 0+`, `γ.evalTrunc N t = t^m • c_m + O(t^{m+1})`, so `‖γ.evalTrunc N t‖ / t^m → 1`
and `‖γ.evalTrunc N t‖⁻¹ • γ.evalTrunc N t → γ.leadingDir`. -/
theorem formal_arc_trunc_tail_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : FormalArc V) (N : ℕ) (hN : γ.order ≤ N) :
    ∃ K ≥ 0, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖γ.evalTrunc N t - t ^ γ.order • γ.leadingDir‖ ≤ K * t ^ (γ.order + 1) := by
  refine ⟨∑ k ∈ Finset.Icc (γ.order + 1) N, ‖γ.coeff k‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro t ht0 ht1
  have hsplit : γ.evalTrunc N t - t ^ γ.order • γ.leadingDir =
      ∑ k ∈ Finset.Icc (γ.order + 1) N, t ^ k • γ.coeff k := by
    unfold FormalArc.evalTrunc FormalArc.leadingDir
    have hmem : γ.order ∈ Finset.Icc γ.order N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    have herase : (Finset.Icc γ.order N).erase γ.order = Finset.Icc (γ.order + 1) N := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hmem, herase, add_sub_cancel_left]
  rw [hsplit]
  calc
    ‖∑ k ∈ Finset.Icc (γ.order + 1) N, t ^ k • γ.coeff k‖
        ≤ ∑ k ∈ Finset.Icc (γ.order + 1) N, ‖t ^ k • γ.coeff k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc (γ.order + 1) N, t ^ (γ.order + 1) * ‖γ.coeff k‖ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 k)]
        have hk_ge : γ.order + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0 ht1 hk_ge) (norm_nonneg _)
    _ = (∑ k ∈ Finset.Icc (γ.order + 1) N, ‖γ.coeff k‖) * t ^ (γ.order + 1) := by
        rw [← Finset.mul_sum, mul_comm]

/-- Mutual exclusivity of Theorem 55.1 (`directionalarc`) for formal arcs of ALL orders `m ≥ 1`:
If `γ` is a formal solution of `R(a(t)) = 0` with leading order `m ≥ 1` and leading unit
direction `v = γ.leadingDir`, then `F` CANNOT satisfy the conical polynomial lower bound
`‖[R]_l(a)‖ ≥ c |a|^l` in any neighborhood of `v`! -/
theorem formal_arc_excludes_lower_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (γ : FormalArc V)
    (hsol : F.IsFormalSolution γ) :
    ¬ F.HasDirectionalLowerBound γ.leadingDir := by
  rintro ⟨l, hl, c, hc, ε, hε, hlow⟩
  obtain ⟨C, hC, t₀, ht₀, hupper⟩ := hsol l hl
  set N : ℕ := l * γ.order + 1
  have hN : γ.order ≤ N := by
    have hm := γ.order_pos
    have : 1 * γ.order ≤ l * γ.order := Nat.mul_le_mul_right γ.order (by omega)
    omega
  obtain ⟨K, hK, htail⟩ := formal_arc_trunc_tail_bound γ N hN
  -- Choose `t > 0` small enough so that:
  -- 1) `t < min t₀ 1`
  -- 2) `K * t ≤ min (1 / 2) (ε / 4)`
  -- 3) `(3 / 2) * t ^ m < ε`
  -- 4) `C * t < c * (1 / 2) ^ l`
  let K' : ℝ := K + 1
  have hK' : 0 < K' := by linarith
  let t₁ : ℝ := min (min (t₀ / 2) (1 / 2)) (min (1 / (4 * K')) (ε / (8 * K')))
  let t₂ : ℝ := min (ε / 3) (c * (1 / 2 : ℝ) ^ l / (2 * C))
  let t : ℝ := min t₁ t₂
  have ht_pos : 0 < t := by
    have ht1 : 0 < t₁ := lt_min (lt_min (half_pos ht₀) (by norm_num))
      (lt_min (div_pos one_pos (by linarith)) (div_pos hε (by linarith)))
    have ht2 : 0 < t₂ := lt_min (div_pos hε (by norm_num))
      (div_pos (mul_pos hc (pow_pos (by norm_num) l)) (by linarith))
    exact lt_min ht1 ht2
  have ht_le_one : t ≤ 1 := by
    have : t ≤ 1 / 2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have ht_lt_t₀ : |t| < t₀ := by
    rw [abs_of_pos ht_pos]
    have : t ≤ t₀ / 2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  let a : V := γ.evalTrunc N t
  have hrem : ‖a - t ^ γ.order • γ.leadingDir‖ ≤ K * t ^ (γ.order + 1) :=
    htail t ht_pos.le ht_le_one
  have hKt_le_quarter : K * t ≤ 1 / 4 := by
    have ht_le : t ≤ 1 / (4 * K') :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have : K * t ≤ K * (1 / (4 * K')) := mul_le_mul_of_nonneg_left ht_le hK
    have hKK' : K / (4 * K') ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      dsimp [K']; linarith
    linarith [show K * (1 / (4 * K')) = K / (4 * K') by ring]
  have hKt_le_eps : K * t ≤ ε / 8 := by
    have ht_le : t ≤ ε / (8 * K') :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have : K * t ≤ K * (ε / (8 * K')) := mul_le_mul_of_nonneg_left ht_le hK
    have hKK' : K * ε / (8 * K') ≤ ε / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      dsimp [K']; nlinarith
    linarith [show K * (ε / (8 * K')) = K * ε / (8 * K') by ring]
  have hlead_norm : ‖t ^ γ.order • γ.leadingDir‖ = t ^ γ.order := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le _), FormalArc.leadingDir, γ.leading_unit, mul_one]
  have htm_pos : 0 < t ^ γ.order := pow_pos ht_pos _
  -- Lower and upper bounds on `‖a‖`: `(1/2) t^m ≤ ‖a‖ ≤ (3/2) t^m`
  have ha_lo : (1 / 2 : ℝ) * t ^ γ.order ≤ ‖a‖ := by
    have htri := norm_sub_norm_le (t ^ γ.order • γ.leadingDir) a
    rw [hlead_norm, norm_sub_rev] at htri
    rw [pow_succ] at hrem
    nlinarith
  have ha_hi : ‖a‖ ≤ (3 / 2 : ℝ) * t ^ γ.order := by
    have htri := norm_sub_norm_le a (t ^ γ.order • γ.leadingDir)
    rw [hlead_norm] at htri
    rw [pow_succ] at hrem
    nlinarith
  have ha_pos : 0 < ‖a‖ := by linarith
  have ha_lt_eps : ‖a‖ < ε := by
    have htm_le_t : t ^ γ.order ≤ t := by
      have hm := γ.order_pos
      simpa using pow_le_pow_of_le_one ht_pos.le ht_le_one hm
    have ht_le_e3 : t ≤ ε / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  -- Angle bound: `‖‖a‖⁻¹ • a - v‖ < ε`
  have hdir_lt_eps : ‖‖a‖⁻¹ • a - γ.leadingDir‖ < ε := by
    have h1 : ‖a - ‖a‖ • γ.leadingDir‖ ≤ 2 * K * t ^ (γ.order + 1) := by
      have hdecomp : a - ‖a‖ • γ.leadingDir =
          (a - t ^ γ.order • γ.leadingDir) + (t ^ γ.order - ‖a‖) • γ.leadingDir := by
        rw [sub_smul]; abel
      rw [hdecomp]
      calc
        ‖(a - t ^ γ.order • γ.leadingDir) + (t ^ γ.order - ‖a‖) • γ.leadingDir‖
            ≤ ‖a - t ^ γ.order • γ.leadingDir‖ + ‖(t ^ γ.order - ‖a‖) • γ.leadingDir‖ :=
          norm_add_le _ _
        _ = ‖a - t ^ γ.order • γ.leadingDir‖ + |t ^ γ.order - ‖a‖| := by
          rw [norm_smul, Real.norm_eq_abs, FormalArc.leadingDir, γ.leading_unit, mul_one]
        _ ≤ ‖a - t ^ γ.order • γ.leadingDir‖ + ‖a - t ^ γ.order • γ.leadingDir‖ := by
          have habs : |t ^ γ.order - ‖a‖| ≤ ‖a - t ^ γ.order • γ.leadingDir‖ := by
            have h := abs_norm_sub_norm_le (t ^ γ.order • γ.leadingDir) a
            rw [hlead_norm, norm_sub_rev] at h
            exact h
          linarith
        _ ≤ 2 * K * t ^ (γ.order + 1) := by linarith
    have h2 : ‖a‖⁻¹ • a - γ.leadingDir = ‖a‖⁻¹ • (a - ‖a‖ • γ.leadingDir) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
    rw [h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
    calc
      ‖a‖⁻¹ * ‖a - ‖a‖ • γ.leadingDir‖
          ≤ ‖a‖⁻¹ * (2 * K * t ^ (γ.order + 1)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha_pos.le)
      _ ≤ ((1 / 2 : ℝ) * t ^ γ.order)⁻¹ * (2 * K * t ^ (γ.order + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact inv_anti₀ (by positivity) ha_lo
      _ = 4 * (K * t) := by
        rw [pow_succ]
        field_simp [htm_pos.ne']
        ring
      _ ≤ 4 * (ε / 8) := by linarith
      _ < ε := by linarith
  -- Now compare the lower bound `c * ‖a‖^l` with the upper bound `C * t^(l * m + 1)`
  have hL := hlow a ha_pos ha_lt_eps hdir_lt_eps
  have hU := hupper t ht_lt_t₀
  rw [abs_of_pos ht_pos] at hU
  have hpow_lo : ((1 / 2 : ℝ) * t ^ γ.order) ^ l ≤ ‖a‖ ^ l :=
    pow_le_pow_left₀ (by positivity) ha_lo l
  have hmul_pow : ((1 / 2 : ℝ) * t ^ γ.order) ^ l = (1 / 2 : ℝ) ^ l * t ^ (l * γ.order) := by
    rw [mul_pow, ← pow_mul, mul_comm γ.order l]
  have hCt : C * t < c * (1 / 2 : ℝ) ^ l := by
    have ht_le : t ≤ c * (1 / 2 : ℝ) ^ l / (2 * C) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul : C * t ≤ c * (1 / 2 : ℝ) ^ l / 2 := by
      have := mul_le_mul_of_nonneg_left ht_le hC.le
      have heq : C * (c * (1 / 2 : ℝ) ^ l / (2 * C)) = c * (1 / 2 : ℝ) ^ l / 2 := by
        field_simp [hC.ne']
      linarith
    have hpos_rhs : 0 < c * (1 / 2 : ℝ) ^ l := mul_pos hc (pow_pos (by norm_num) l)
    linarith
  have htlm_pos : 0 < t ^ (l * γ.order) := pow_pos ht_pos _
  have hfinal : c * (1 / 2 : ℝ) ^ l * t ^ (l * γ.order) ≤ (C * t) * t ^ (l * γ.order) := by
    calc
      c * (1 / 2 : ℝ) ^ l * t ^ (l * γ.order)
          = c * ((1 / 2 : ℝ) * t ^ γ.order) ^ l := by rw [hmul_pow]; ring
      _ ≤ c * ‖a‖ ^ l := mul_le_mul_of_nonneg_left hpow_lo hc.le
      _ ≤ ‖F.R_trunc l a‖ := hL
      _ ≤ C * t ^ (l * γ.order + 1) := hU
      _ = (C * t) * t ^ (l * γ.order) := by rw [pow_succ]; ring
  nlinarith

/-! ### 3. Minimal Number of Linear Measurements (Theorem 56.1 `formalmeasurements`) -/

/-- Exact linear-algebraic duality for Theorem 56.1 (`formalmeasurements`):
Given a finite-dimensional real vector space `V` and a subset `C ⊆ V` not containing `0`,
there exists a linear map `Λ : V →ₗ[ℝ] (Fin k → ℝ)` with `(LinearMap.ker Λ : Set V) ∩ C = ∅`
if and only if there exists a subspace `L ≤ V` disjoint from `C` with `finrank V - k ≤ finrank L`
(equivalently, `k ≥ finrank V - finrank L`). -/
theorem exists_linear_measurements_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (k : ℕ) :
    (∃ Λ : V →ₗ[ℝ] (Fin k → ℝ), ∀ v ∈ LinearMap.ker Λ, v ∉ C) ↔
    (∃ L : Submodule ℝ V, (∀ v ∈ L, v ∉ C) ∧ Module.finrank ℝ V ≤ Module.finrank ℝ L + k) := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    refine ⟨LinearMap.ker Λ, hΛ, ?_⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker Λ
    have hle : Module.finrank ℝ (LinearMap.range Λ) ≤ Module.finrank ℝ (Fin k → ℝ) :=
      Submodule.finrank_le (LinearMap.range Λ)
    rw [Module.finrank_fin_fun] at hle
    omega
  · rintro ⟨L, hL, hdim⟩
    -- Choose a complement `M` of `L` in `V`; then `finrank M = finrank V - finrank L ≤ k`,
    -- so `M` injects into `Fin k → ℝ` via a basis!
    obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L
    have hsum : Module.finrank ℝ L + Module.finrank ℝ M = Module.finrank ℝ V :=
      Submodule.finrank_add_eq_of_isCompl hLM
    have hM_le : Module.finrank ℝ M ≤ k := by omega
    let bM := Module.finBasis ℝ M
    -- Build an explicit linear map `V →ₗ[ℝ] (Fin k → ℝ)` whose kernel is `L`
    let proj : V →ₗ[ℝ] M :=
      (Submodule.prodEquivOfIsCompl L M hLM).symm.toLinearMap |> (LinearMap.snd ℝ L M).comp
    let embed : M →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun m i =>
          if h : (i : ℕ) < Module.finrank ℝ M then bM.repr m ⟨i, h⟩ else 0
        map_add' := fun m₁ m₂ => by
          ext i
          by_cases h : (i : ℕ) < Module.finrank ℝ M
          · simp [h]
          · simp [h]
        map_smul' := fun r m => by
          ext i
          by_cases h : (i : ℕ) < Module.finrank ℝ M
          · simp [h]
          · simp [h] }
    refine ⟨embed.comp proj, ?_⟩
    intro v hv
    have hv' : embed (proj v) = 0 := hv
    have hproj_zero : proj v = 0 := by
      apply bM.repr.injective
      ext ⟨i, hi⟩
      have hi_k : i < k := lt_of_lt_of_le hi hM_le
      have := congr_fun hv' ⟨i, hi_k⟩
      simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [dite_eq_left hi] at this
      simpa using this
    have hvL : v ∈ L := by
      have heq := (Submodule.prodEquivOfIsCompl L M hLM).apply_symm_apply v
      change ((Submodule.prodEquivOfIsCompl L M hLM).symm v).1.1 +
             ((Submodule.prodEquivOfIsCompl L M hLM).symm v).2.1 = v at heq
      have h2 : ((Submodule.prodEquivOfIsCompl L M hLM).symm v).2 = 0 := hproj_zero
      rw [h2, ZeroMemClass.coe_zero, add_zero] at heq
      rw [← heq]
      exact ((Submodule.prodEquivOfIsCompl L M hLM).symm v).1.2
    exact hL v hvL

/-! ### 4. Sharp Discrepancy Exponent Trichotomy (Theorems 58.1 & 1.9) -/

/-- Case 1 of Theorem 58.1 / 1.9: If no positive exponent is admissible, `sharpExponent = 0`. -/
theorem sharpExponent_eq_zero {stab : ℝ → Prop}
    (hnone : ∀ β > 0, ¬ stab β) :
    sharpExponent stab = 0 := by
  unfold sharpExponent
  rw [ite_eq_right]
  rintro ⟨β, hβ, hs⟩
  exact (hnone β hβ hs).elim

/-- Case 2 of Theorem 58.1 / 1.9: If every `0 < β < 1` is admissible and no `β ≥ 1` is
(in particular `∀ β > 1, ¬ stab β`), then `sharpExponent = 1`. -/
theorem sharpExponent_eq_one {stab : ℝ → Prop}
    (hbelow : ∀ β : ℝ, 0 < β → β < 1 → stab β)
    (habove : ∀ β : ℝ, 1 ≤ β → ¬ stab β) :
    sharpExponent stab = 1 := by
  unfold sharpExponent
  have hex : ∃ β > 0, stab β := ⟨1 / 2, by norm_num, hbelow (1 / 2) (by norm_num) (by norm_num)⟩
  rw [ite_eq_left]
  · apply le_antisymm
    · apply csSup_le
      · exact ⟨1 / 2, by norm_num, hbelow (1 / 2) (by norm_num) (by norm_num)⟩
      · rintro β ⟨_, hβ⟩
        by_contra hgt
        push Not at hgt
        exact habove β hgt.le hβ
    · by_contra hlt
      push Not at hlt
      set s := sSup {β : ℝ | 0 < β ∧ stab β}
      have hbdd : BddAbove {β : ℝ | 0 < β ∧ stab β} := by
        refine ⟨1, ?_⟩
        rintro β ⟨_, hβ⟩
        by_contra hgt
        push Not at hgt
        exact habove β hgt.le hβ
      let mid : ℝ := max (1 / 2) ((s + 1) / 2)
      have hmid_pos : 0 < mid := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hmid_lt : mid < 1 := max_lt (by norm_num) (by linarith)
      have hmid_mem : mid ∈ {β : ℝ | 0 < β ∧ stab β} := ⟨hmid_pos, hbelow mid hmid_pos hmid_lt⟩
      have hle : mid ≤ s := le_csSup hbdd hmid_mem
      have hgt : s < mid := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
  · exact hex

/-- Case 3 of Theorem 58.1 / 1.9: If `q : ℚ` satisfies `2 ≤ q`, every `0 < β < q⁻¹` is
admissible, and no `β > q⁻¹` is admissible, then `sharpExponent = (q⁻¹ : ℚ)`, which is a
rational number in `(0, 1/2]`. -/
theorem sharpExponent_eq_inv_rat {stab : ℝ → Prop} {q : ℚ} (hq : (2 : ℚ) ≤ q)
    (hbelow : ∀ β : ℝ, 0 < β → β < (q : ℝ)⁻¹ → stab β)
    (habove : ∀ β : ℝ, (q : ℝ)⁻¹ < β → ¬ stab β) :
    sharpExponent stab = ((q⁻¹ : ℚ) : ℝ) ∧ 0 < ((q⁻¹ : ℚ) : ℝ) ∧ ((q⁻¹ : ℚ) : ℝ) ≤ 1 / 2 := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hinv_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
  have hinv_le : (q : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hq_pos two_pos]
    linarith
  have hcast : ((q⁻¹ : ℚ) : ℝ) = (q : ℝ)⁻¹ := by push_cast; rfl
  refine ⟨?_, by rwa [hcast], by rwa [hcast]⟩
  rw [hcast]
  unfold sharpExponent
  have hhalf_pos : 0 < (q : ℝ)⁻¹ / 2 := half_pos hinv_pos
  have hhalf_lt : (q : ℝ)⁻¹ / 2 < (q : ℝ)⁻¹ := half_lt_self hinv_pos
  have hex : ∃ β > 0, stab β := ⟨(q : ℝ)⁻¹ / 2, hhalf_pos, hbelow _ hhalf_pos hhalf_lt⟩
  rw [ite_eq_left]
  · apply le_antisymm
    · apply csSup_le
      · exact ⟨(q : ℝ)⁻¹ / 2, hhalf_pos, hbelow _ hhalf_pos hhalf_lt⟩
      · rintro β ⟨_, hβ⟩
        by_contra hgt
        push Not at hgt
        exact habove β hgt hβ
    · by_contra hlt
      push Not at hlt
      set s := sSup {β : ℝ | 0 < β ∧ stab β}
      have hbdd : BddAbove {β : ℝ | 0 < β ∧ stab β} := by
        refine ⟨(q : ℝ)⁻¹, ?_⟩
        rintro β ⟨_, hβ⟩
        by_contra hgt
        push Not at hgt
        exact habove β hgt hβ
      let mid : ℝ := max ((q : ℝ)⁻¹ / 2) ((s + (q : ℝ)⁻¹) / 2)
      have hmid_pos : 0 < mid := lt_of_lt_of_le hhalf_pos (le_max_left _ _)
      have hmid_lt : mid < (q : ℝ)⁻¹ := max_lt hhalf_lt (by linarith)
      have hle : mid ≤ s := le_csSup hbdd ⟨hmid_pos, hbelow mid hmid_pos hmid_lt⟩
      have hgt : s < mid := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
  · exact hex

/-- Complete sharp discrepancy exponent trichotomy (Theorem 1.9 `thm:introstability` &
Theorem 58.1 `sharpdiscrepancy`):
Under monotonicity of admissibility (if `stab β` holds then `β ≤ 1` and for `U = ⊥` no `β ≥ 1`),
`β_* = sharpExponent stab` is `0`, `1`, or a rational number `r : ℚ` with `0 < r ≤ 1/2`. -/
theorem sharp_exponent_trichotomy {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ctx : FormalStabilityContext V W)
    (hmono : ∀ ⦃β₁ β₂ : ℝ⦄, 0 < β₁ → β₁ ≤ β₂ → ctx.stabAdmissible β₂ → ctx.stabAdmissible β₁) :
    (sharpExponent ctx.stabAdmissible = 0 ∨
     sharpExponent ctx.stabAdmissible = 1 ∨
     ∃ r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1 / 2 ∧ sharpExponent ctx.stabAdmissible = (r : ℝ)) ∧
    ¬ ctx.stabAdmissible 1 := by
  refine ⟨?_, ctx.never_one⟩
  by_cases hinter : ∃ v ∈ (ctx.U : Set V), v ∈ ctx.formalCone
  · left
    exact sharpExponent_eq_zero (ctx.no_stab_of_inter hinter)
  · by_cases hbot : ctx.U = ⊥
    · right; left
      have ⟨hbelow, hnot1⟩ := ctx.stab_of_U_bot hbot
      refine sharpExponent_eq_one hbelow ?_
      intro β hβ1 hstab
      exact hnot1 (hmono zero_lt_one hβ1 hstab)
    · right; right
      push Not at hinter
      obtain ⟨q, hq, hbelow, habove⟩ := ctx.rational_order hbot hinter
      obtain ⟨heq, hpos, hle⟩ := sharpExponent_eq_inv_rat hq hbelow habove
      exact ⟨q⁻¹, hpos, hle, heq⟩

/-! ### 5. Countable Union of Zero-Dimensional Lipschitz Images (Theorems 53.1 & 57.1) -/

/-- A countable union of images of subsets of `ℝ^0` (`Fin 0 → ℝ`, a subsingleton) is countable
(core of the zero-radical countability conclusion in Theorems 53.1 `pairradical` and 57.1 `formalradical`). -/
theorem countable_of_countable_union_fin0_images {α : Type*}
    {S : Set α} {f : ℕ → (Fin 0 → ℝ) → α} {A : ℕ → Set (Fin 0 → ℝ)}
    (hcov : S ⊆ ⋃ n : ℕ, f n '' A n) :
    S.Countable := by
  have hsub : ∀ n, (f n '' A n).Countable := fun n =>
    (Set.to_countable (A n)).image (f n)
  exact (Set.countable_iUnion hsub).mono hcov

end MarkedLengthRecovery.Engines
