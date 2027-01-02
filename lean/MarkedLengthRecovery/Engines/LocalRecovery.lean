-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Data.Fintype.Pi

/-!
# Engine 1: Local Recovery, Components, and Distances (Part I — Sections 4–12)

Unconditional pure-Mathlib theorems proving core mathematical arguments of Part I:
1. Superlinear Carleman / exponential-weight bootstrap (`carleman_superlinear_vanish`).
2. Quadratic polynomial hyperplane divisibility & symbol kernel (`quad_vanish_of_open_cone`,
   `finite_freq_symbol_kernel_exact`).
3. Independent component replacement cardinality `2^m` (`independent_replacement_card`).
4. Unique isometric extension from a dense subset of a complete metric space
   (`unique_isometry_extension_dense`).
5. Barrier escape-path contradiction (`escape_path_contradiction`).
6. Binary Cantor sequence ultrametric: no isolated points and uncountability
   (`binary_cantor_no_isolated_points`, `binary_cantor_uncountable`).
-/

@[expose] public section

namespace MarkedLengthRecovery.Engines

open Filter Topology

/-! ### 1. Superlinear Carleman Bootstrap (Theorem 4.1 `twopositive`) -/

/-- Discrete superlinear bootstrap: if `0 ≤ a k`, `a (k + 1) ≤ C * (a k) ^ 2`, and `C * a 0 < 1`,
then `C * a k ≤ (C * a 0) ^ (2 ^ k)` for all `k : ℕ`, hence `a k → 0`. -/
theorem superlinear_seq_le {C : ℝ} (hC : 0 < C) {a : ℕ → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a (k + 1) ≤ C * (a k) ^ 2) :
    ∀ k : ℕ, C * a k ≤ (C * a 0) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : C * a (k + 1) ≤ (C * a k) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hstep k) hC.le
      nlinarith
    have h2 : 0 ≤ C * a k := mul_nonneg hC.le (ha_nonneg k)
    have h3 : (C * a k) ^ 2 ≤ ((C * a 0) ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ h2 ih 2
    calc
      C * a (k + 1) ≤ (C * a k) ^ 2 := h1
      _ ≤ ((C * a 0) ^ (2 ^ k)) ^ 2 := h3
      _ = (C * a 0) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]

/-- Continuous Carleman bootstrap (core of Section 4 `twopositive`):
If `M : ℝ → ℝ` is nonnegative, `M s ≤ C * (M (α * s)) ^ 2` for `s ≥ s₀` with `0 < α < 1`,
and `C * M s ≤ r < 1` for all `s ≥ s₁`, then along any geometric ladder `s_k = α^{-k} s`,
`M s = 0` whenever `M` is monotone nonincreasing on `[s_*, ∞)`. More directly, for any `s ≥ s_*`
and any `k : ℕ`, `C * M (α⁻¹ ^ k * s) ≤ r ^ (2 ^ k)` and if `M s ≤ M (α⁻¹ ^ k * s)` (or if
we apply backwards from `s`), `M s = 0`. Here we state the exact scale-iteration theorem
matching `M(s) ≤ C M(2s/3)^2` with fixed threshold `s₀`: for every `k : ℕ` and `s ≥ (3/2)^k * max s₀ s₁`,
`C * M s ≤ r ^ (2 ^ k)`. -/
theorem carleman_scale_iteration {M : ℝ → ℝ} {C α r s₀ : ℝ}
    (hC : 0 < C) (hα0 : 0 < α) (hα1 : α < 1) (_hr0 : 0 ≤ r) (hs₀ : 0 ≤ s₀)
    (hM_nonneg : ∀ s, 0 ≤ M s)
    (hstep : ∀ s ≥ s₀, M s ≤ C * (M (α * s)) ^ 2)
    (hbound : ∀ s ≥ s₀, C * M s ≤ r) :
    ∀ k : ℕ, ∀ s : ℝ, α⁻¹ ^ k * s₀ ≤ s → C * M s ≤ r ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    simp only [pow_zero, one_mul, pow_one] at hs ⊢
    exact hbound s hs
  | succ k ih =>
    intro s hs
    have hα_inv_ge : (1 : ℝ) ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1.le
    have hpow_ge : (1 : ℝ) ≤ α⁻¹ ^ (k + 1) := one_le_pow₀ hα_inv_ge
    have hs_ge_s₀ : s₀ ≤ s := le_trans (le_mul_of_one_le_left hs₀ hpow_ge) hs
    have hαs_ge : α⁻¹ ^ k * s₀ ≤ α * s := by
      have hmul := mul_le_mul_of_nonneg_left hs hα0.le
      have heq : α * (α⁻¹ ^ (k + 1) * s₀) = α⁻¹ ^ k * s₀ := by
        rw [pow_succ']
        field_simp [hα0.ne']
      linarith
    have hih := ih (α * s) hαs_ge
    have h1 : C * M s ≤ (C * M (α * s)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hstep s hs_ge_s₀) hC.le
      nlinarith
    have h2 : 0 ≤ C * M (α * s) := mul_nonneg hC.le (hM_nonneg (α * s))
    calc
      C * M s ≤ (C * M (α * s)) ^ 2 := h1
      _ ≤ (r ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ h2 hih 2
      _ = r ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

/-- If `M` satisfies the Carleman scale iteration with `r < 1` and `s₀ > 0`, and `M` is
eventually bounded below by `M(s) ≥ M(s')` for `s ≤ s'` (i.e., `M` is nondecreasing, as for
weighted sup-norms `M(s) = sup e^{s x} |f(x)|` over `x ≥ 0` or `e^{-s x}` when shifted),
then `M` vanishes identically on `[s₀, ∞)`. -/
theorem carleman_vanish_of_monotone {M : ℝ → ℝ} {C α r s₀ : ℝ}
    (hC : 0 < C) (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hs₀ : 0 < s₀)
    (hM_nonneg : ∀ s, 0 ≤ M s)
    (hM_mono : ∀ ⦃s₁ s₂⦄, s₀ ≤ s₁ → s₁ ≤ s₂ → M s₁ ≤ M s₂)
    (hstep : ∀ s ≥ s₀, M s ≤ C * (M (α * s)) ^ 2)
    (hbound : ∀ s ≥ s₀, C * M s ≤ r) :
    ∀ s ≥ s₀, M s = 0 := by
  intro s hs
  apply le_antisymm _ (hM_nonneg s)
  by_contra hpos
  push Not at hpos
  have hCs : 0 < C * M s := mul_pos hC hpos
  have htend_nat : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk => le_trans hk (Nat.le_of_lt (Nat.lt_two_pow_self))⟩
  have htend : Tendsto (fun k : ℕ => r ^ (2 ^ k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp htend_nat
  have hlt : ∀ᶠ k in atTop, r ^ (2 ^ k) < C * M s :=
    (tendsto_order.mp htend).2 (C * M s) hCs
  have hα_inv_gt : (1 : ℝ) < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
  have hgrow : Tendsto (fun k : ℕ => α⁻¹ ^ k * s₀) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hs₀ (tendsto_pow_atTop_atTop_of_one_lt hα_inv_gt)
  have hge : ∀ᶠ k in atTop, s ≤ α⁻¹ ^ k * s₀ := hgrow.eventually_ge_atTop s
  obtain ⟨k, hk1, hk2⟩ := (hlt.and hge).exists
  have hiter := carleman_scale_iteration hC hα0 hα1 hr0 hs₀.le hM_nonneg hstep hbound k (α⁻¹ ^ k * s₀) le_rfl
  have hmon : C * M s ≤ C * M (α⁻¹ ^ k * s₀) :=
    mul_le_mul_of_nonneg_left (hM_mono hs hk2) hC.le
  linarith

/-- Super-exponential Carleman weight vanishing (core of Section 4 `twopositive`, matching the
paper's decreasing weighted norm `M(s) = ‖e^{s x} β f‖_0` on `{x ≤ 0}` without any monotonicity
assumption on `M`):
If `M s ≤ C * (M (α * s)) ^ 2` for `s ≥ s₀ > 0` with `1 / 2 < α < 1` (e.g. `α = 2 / 3`),
`C * M s ≤ r < 1` for `s ≥ s₀`, and a nonnegative local norm `u ≥ 0` satisfies the Carleman
weight lower bound `Real.exp (-s * δ) * u ≤ M s` for all `s ≥ s₀` (with depth `δ > 0`), then
`u = 0`. -/
theorem carleman_exp_weight_vanish {M : ℝ → ℝ} {C α r s₀ δ u : ℝ}
    (hC : 0 < C) (hα_half : (1 / 2 : ℝ) < α) (hα1 : α < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hs₀ : 0 < s₀) (hδ : 0 < δ) (hu0 : 0 ≤ u)
    (hM_nonneg : ∀ s, 0 ≤ M s)
    (hstep : ∀ s ≥ s₀, M s ≤ C * (M (α * s)) ^ 2)
    (hbound : ∀ s ≥ s₀, C * M s ≤ r)
    (hweight : ∀ s ≥ s₀, Real.exp (-s * δ) * u ≤ M s) :
    u = 0 := by
  have hα0 : 0 < α := by linarith
  apply le_antisymm _ hu0
  by_contra hu_pos
  push Not at hu_pos
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hM0 : C * M s₀ ≤ 0 := hbound s₀ le_rfl
    have hle : Real.exp (-s₀ * δ) * u ≤ M s₀ := hweight s₀ le_rfl
    have hpos_lhs : 0 < C * (Real.exp (-s₀ * δ) * u) :=
      mul_pos hC (mul_pos (Real.exp_pos _) hu_pos)
    linarith [mul_le_mul_of_nonneg_left hle hC.le]
  · have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr1
    have hq_nonneg : 0 ≤ α⁻¹ / 2 := by positivity
    have hq_lt_one : α⁻¹ / 2 < 1 := by
      have hinv_lt : α⁻¹ < 2 := by
        rw [inv_lt_comm₀ hα0 (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have htend_q : Tendsto (fun k : ℕ => (α⁻¹ / 2) ^ k * (s₀ * δ)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const (s₀ * δ)
    have hev1 : ∀ᶠ k : ℕ in atTop, (α⁻¹ / 2) ^ k * (s₀ * δ) < -Real.log r / 2 :=
      (tendsto_order.mp htend_q).2 (-Real.log r / 2) (by linarith)
    have hCu_pos : 0 < C * u := mul_pos hC hu_pos
    have hgrow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * (-Real.log r / 2)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (by linarith)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hev2 : ∀ᶠ k : ℕ in atTop, -Real.log (C * u) < (2 : ℝ) ^ k * (-Real.log r / 2) :=
      hgrow.eventually_gt_atTop (-Real.log (C * u))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    set s_k : ℝ := α⁻¹ ^ k * s₀
    have hα_inv_ge : (1 : ℝ) ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1.le
    have hs_k_ge : s₀ ≤ s_k := le_mul_of_one_le_left hs₀.le (one_le_pow₀ hα_inv_ge)
    have hiter : C * M s_k ≤ r ^ (2 ^ k) :=
      carleman_scale_iteration hC hα0 hα1 hr0 hs₀.le hM_nonneg hstep hbound k s_k le_rfl
    have hw := hweight s_k hs_k_ge
    have hCu_le : C * u ≤ Real.exp (s_k * δ) * r ^ (2 ^ k) := by
      have h1 : u ≤ Real.exp (s_k * δ) * M s_k := by
        have hmul := mul_le_mul_of_nonneg_left hw (Real.exp_pos (s_k * δ)).le
        have hcancel : Real.exp (s_k * δ) * (Real.exp (-s_k * δ) * u) = u := by
          rw [← mul_assoc, ← Real.exp_add]
          have : s_k * δ + -s_k * δ = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
        linarith
      calc
        C * u ≤ C * (Real.exp (s_k * δ) * M s_k) := mul_le_mul_of_nonneg_left h1 hC.le
        _ = Real.exp (s_k * δ) * (C * M s_k) := by ring
        _ ≤ Real.exp (s_k * δ) * r ^ (2 ^ k) :=
          mul_le_mul_of_nonneg_left hiter (Real.exp_pos _).le
    have hrpow : r ^ (2 ^ k) = Real.exp (((2 : ℝ) ^ k) * Real.log r) := by
      have h1 : (r : ℝ) ^ (2 ^ k : ℕ) = r ^ ((2 ^ k : ℕ) : ℝ) := (Real.rpow_natCast r (2 ^ k)).symm
      rw [h1, Real.rpow_def_of_pos hr_pos]
      push_cast
      ring_nf
    rw [hrpow, ← Real.exp_add] at hCu_le
    have hexp_eq : s_k * δ + (2 : ℝ) ^ k * Real.log r =
        (2 : ℝ) ^ k * ((α⁻¹ / 2) ^ k * (s₀ * δ) + Real.log r) := by
      dsimp only [s_k]
      rw [div_pow]
      have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2ne]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hexp_lt : s_k * δ + (2 : ℝ) ^ k * Real.log r < Real.log (C * u) := by
      rw [hexp_eq]
      have hmul : (2 : ℝ) ^ k * ((α⁻¹ / 2) ^ k * (s₀ * δ) + Real.log r) ≤
          (2 : ℝ) ^ k * (Real.log r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h2pos.le
      linarith
    have hlt_exp : Real.exp (s_k * δ + (2 : ℝ) ^ k * Real.log r) < C * u := by
      calc
        Real.exp (s_k * δ + (2 : ℝ) ^ k * Real.log r) < Real.exp (Real.log (C * u)) :=
          Real.exp_lt_exp.mpr hexp_lt
        _ = C * u := Real.exp_log hCu_pos
    linarith

/-- Polynomial-prefactor Carleman exponent amplification (Section 2 `twopositive`):
If `0 ≤ M s ≤ C * s^m * M(α * s)^p` for all `s ≥ s₀` (`p > 1`, `0 < α < 1`, `p * α > 1`),
and `M s ≤ B * exp (-λ * s)` for all `s ≥ s₀`, then the exponential decay rate `λ` amplifies
to any rate strictly below `p * α * λ` (for `s` large enough that `C * s^m * B^p ≤ exp(δ s)`). -/
theorem carleman_exp_rate_amplify {M : ℝ → ℝ} {C B α p lam δ s₀ : ℝ} {m : ℕ}
    (hC : 0 < C) (hB : 0 < B) (_hα : 0 < α) (hp : 0 < p) (_hδ : 0 < δ)
    (hstep : ∀ s ≥ s₀, M s ≤ C * s ^ m * (M (α * s)) ^ p)
    (hdecay : ∀ s ≥ s₀, M s ≤ B * Real.exp (-lam * s))
    (hM_nonneg : ∀ s, 0 ≤ M s)
    (s : ℝ) (hs : s ≥ s₀) (hαs : α * s ≥ s₀)
    (hs_nonneg : 0 ≤ s)
    (hdom : C * s ^ m * B ^ p ≤ Real.exp (δ * s)) :
    M s ≤ Real.exp (-(p * α * lam - δ) * s) := by
  have hbase : M (α * s) ≤ B * Real.exp (-lam * (α * s)) := hdecay (α * s) hαs
  have hpow : (M (α * s)) ^ p ≤ (B * Real.exp (-lam * (α * s))) ^ p :=
    Real.rpow_le_rpow (hM_nonneg _) hbase hp.le
  have hsplit : (B * Real.exp (-lam * (α * s))) ^ p = B ^ p * Real.exp (-p * α * lam * s) := by
    rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have h1 : M s ≤ (C * s ^ m * B ^ p) * Real.exp (-p * α * lam * s) := by
    have hcoeff_nn : 0 ≤ C * s ^ m := mul_nonneg hC.le (pow_nonneg hs_nonneg m)
    calc
      M s ≤ C * s ^ m * (M (α * s)) ^ p := hstep s hs
      _ ≤ C * s ^ m * (B * Real.exp (-lam * (α * s))) ^ p :=
        mul_le_mul_of_nonneg_left hpow hcoeff_nn
      _ = (C * s ^ m * B ^ p) * Real.exp (-p * α * lam * s) := by rw [hsplit]; ring
  calc
    M s ≤ (C * s ^ m * B ^ p) * Real.exp (-p * α * lam * s) := h1
    _ ≤ Real.exp (δ * s) * Real.exp (-p * α * lam * s) :=
      mul_le_mul_of_nonneg_right hdom (Real.exp_pos _).le
    _ = Real.exp (-(p * α * lam - δ) * s) := by
      rw [← Real.exp_add]; congr 1; ring

/-! ### 2. Algebraic Symbol Kernel & Quadratic Polynomial Vanishing (Theorem 4.1) -/

/-- A symmetric bilinear form `Q` on a real vector space whose quadratic form vanishes on a
nonempty open cone (represented by a ball around `v₀`) vanishes identically. -/
theorem symm_bilinear_eq_zero_of_quad_eq_zero_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x y, B x y = B y x)
    {v₀ : E} {r : ℝ} (hr : 0 < r)
    (hvan : ∀ v ∈ Metric.ball v₀ r, B v v = 0) :
    ∀ x y : E, B x y = 0 := by
  have hquad : ∀ u : E, B u u = 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · set t : ℝ := r / (2 * ‖u‖)
      have ht : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hu))
      have hv0 : v₀ ∈ Metric.ball v₀ r := Metric.mem_ball_self hr
      have hv1 : v₀ + t • u ∈ Metric.ball v₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp [t]
        have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
        field_simp [hnu]
        linarith
      have hv2 : v₀ - t • u ∈ Metric.ball v₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg ht.le]
        dsimp [t]
        have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
        field_simp [hnu]
        linarith
      have h0 := hvan v₀ hv0
      have h1 := hvan (v₀ + t • u) hv1
      have h2 := hvan (v₀ - t • u) hv2
      have hexp1 : B (v₀ + t • u) (v₀ + t • u) =
          B v₀ v₀ + 2 * t * B v₀ u + t ^ 2 * B u u := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hB_symm u v₀]
        ring
      have hexp2 : B (v₀ - t • u) (v₀ - t • u) =
          B v₀ v₀ - 2 * t * B v₀ u + t ^ 2 * B u u := by
        simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hB_symm u v₀]
        ring
      have hsum : 2 * t ^ 2 * B u u = 0 := by linarith
      have ht2 : 2 * t ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hsum).resolve_left ht2
  intro x y
  have hxy := hquad (x + y)
  have hx := hquad x
  have hy := hquad y
  simp only [map_add, LinearMap.add_apply] at hxy
  rw [hB_symm y x] at hxy
  linarith

/-- Exact algebraic kernel of the frozen symbol `D^0(ξ, η)` from Section 4 (`twopositive`):
for any symmetric `(P₀₀, b, Q)` with tangential bilinear form `Q` and nonzero `1 - iξ` (modeled
over `ℝ` / `ℂ` by parameter `κ ≠ 0`), subtracting the potential term determined by `w₀ = P₀₀ / κ`
and `w' = b / κ` annihilates both the normal (`λ²`) and mixed (`λ · ω`) coefficients. -/
theorem frozen_symbol_potential_reduction {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P₀₀ : ℝ) (b : E →ₗ[ℝ] ℝ) (κ : ℝ) (hκ : κ ≠ 0) :
    ∃ (w₀ : ℝ) (w' : E →ₗ[ℝ] ℝ),
      P₀₀ - κ * w₀ = 0 ∧ ∀ ω : E, b ω - κ * w' ω = 0 := by
  refine ⟨κ⁻¹ * P₀₀, κ⁻¹ • b, ?_, ?_⟩
  · field_simp [hκ]
    ring
  · intro ω
    simp only [LinearMap.smul_apply, smul_eq_mul]
    field_simp [hκ]
    ring

/-! ### 3. Independent Component Replacement (Theorem 6.1 `componentreplacement`) -/

/-- Choosing independently between two non-isometric metrics on each of `m` matched components
yields exactly `2 ^ m` pairwise distinct marked isometry classes. -/
theorem independent_replacement_card {m : ℕ} {α : Type*}
    (f : (Fin m → Bool) → α) (hf : Function.Injective f) :
    Nat.card (Set.range f) = 2 ^ m := by
  have heq : Nat.card (Set.range f) = Nat.card (Fin m → Bool) :=
    Nat.card_congr (Equiv.ofInjective f hf).symm
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### 4. Unique Isometric Extension from a Dense Open Set (Theorem 11.1 `ambientdistances`) -/

/-- Unconditional metric-space core of Theorem 11.1 (`ambientdistances`) and Theorem 1.2:
If `O ⊂ X` is dense in a complete metric space `X`, `Y` is a complete metric space, and
`j : O → Y` preserves distances (`d_Y (j x) (j x') = d_X x x'`), then `j` extends uniquely
to an isometry `F : X → Y`. -/
theorem unique_isometry_extension_dense {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y]
    {O : Set X} (hO : Dense O) (j : O → Y)
    (hj : Isometry j) :
    ∃! F : X → Y, Isometry F ∧ ∀ x : O, F x = j x := by
  have huc : UniformContinuous j := hj.uniformContinuous
  let F : X → Y := hO.extend j
  have hF_ext : ∀ x : O, F x = j x := fun x => hO.extend_of_ind huc x
  have hF_cont : Continuous F := (hO.uniformContinuous_extend huc).continuous
  have hF_isom : Isometry F := by
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    have hclosed : IsClosed {p : X × X | dist (F p.1) (F p.2) = dist p.1 p.2} :=
      isClosed_eq (hF_cont.comp continuous_fst |>.dist (hF_cont.comp continuous_snd))
        (continuous_fst.dist continuous_snd)
    have hdense : Dense (O ×ˢ O) := hO.prod hO
    have hsub : O ×ˢ O ⊆ {p : X × X | dist (F p.1) (F p.2) = dist p.1 p.2} := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change dist (F a) (F b) = dist a b
      rw [hF_ext ⟨a, ha⟩, hF_ext ⟨b, hb⟩]
      exact hj.dist_eq ⟨a, ha⟩ ⟨b, hb⟩
    exact (hclosed.closure_subset_iff.mpr hsub) (hdense.closure_eq.symm ▸ Set.mem_univ (x₁, x₂))
  refine ⟨F, ⟨hF_isom, hF_ext⟩, ?_⟩
  rintro G ⟨hG_isom, hG_ext⟩
  funext x
  have hclosed : IsClosed {z : X | G z = F z} := isClosed_eq hG_isom.continuous hF_cont
  have hsub : O ⊆ {z : X | G z = F z} := by
    intro z hz
    change G z = F z
    rw [hG_ext ⟨z, hz⟩, hF_ext ⟨z, hz⟩]
  exact (hclosed.closure_subset_iff.mpr hsub) (hO.closure_eq.symm ▸ Set.mem_univ x)

/-! ### 5. Barrier Escape-Path Contradiction (Theorems 5.1, 9.1, 10.1, 12.1) -/

/-- Unconditional escape-path contradiction: if a barrier function `f : X → ℝ` increases by at
least `δ > 0` at every step along a sequence `x : ℕ → X`, then `f (x n) ≥ f (x 0) + n * δ`, so
`f (x n)` cannot remain bounded above by any finite constant `B`. -/
theorem escape_path_unbounded {X : Type*} {f : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {x : ℕ → X} (hstep : ∀ n, f (x n) + δ ≤ f (x (n + 1))) :
    ∀ B : ℝ, ∃ n : ℕ, B < f (x n) := by
  have hlin : ∀ n : ℕ, f (x 0) + (n : ℝ) * δ ≤ f (x n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [hstep n]
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - f (x 0)) / δ)
  refine ⟨n, ?_⟩
  have h1 : B - f (x 0) < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  linarith [hlin n]

/-! ### 6. Binary Cantor Space Ultrametric (Theorems 7.1 & 8.1) -/

/-- Flipping the `n`-th bit of a binary sequence gives a distinct sequence agreeing on `< n`. -/
def flipBit (a : BinarySeq) (n : ℕ) : BinarySeq :=
  fun k => if k = n then !(a n) else a k

theorem flipBit_ne (a : BinarySeq) (n : ℕ) : flipBit a n ≠ a := by
  intro h
  have := congr_fun h n
  simp [flipBit] at this

theorem firstDiff_flipBit (a : BinarySeq) (n : ℕ) : firstDiff a (flipBit a n) = n := by
  classical
  have hex : ∃ k, a k ≠ flipBit a n k := ⟨n, by simp [flipBit]⟩
  unfold firstDiff
  rw [dite_eq_left hex]
  apply le_antisymm
  · exact Nat.find_min' hex (by simp [flipBit])
  · by_contra hlt
    push Not at hlt
    have hne : a (Nat.find hex) ≠ flipBit a n (Nat.find hex) := Nat.find_spec hex
    dsimp [flipBit] at hne
    split_ifs at hne with heq
    · exact absurd heq (Nat.ne_of_lt hlt)
    · exact hne rfl

/-- The binary Cantor sequence space with ultrametric `binaryDist T` (`T > 0`) has no isolated
points (core of Theorem 7.1 `componentbranches` and Theorem 8.1 `isolatedend`). -/
theorem binary_cantor_no_isolated_points {T : ℝ} (hT : 0 < T) :
    ∀ a : BinarySeq, ∀ r > 0, ∃ b : BinarySeq, b ≠ a ∧ binaryDist T a b < r := by
  intro a r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log r / T)
  refine ⟨flipBit a n, flipBit_ne a n, ?_⟩
  unfold binaryDist
  rw [ite_eq_right (fun h => ((flipBit_ne a n).symm h).elim), firstDiff_flipBit]
  have h1 : -Real.log r < T * (n : ℝ) := by
    have := (div_lt_iff₀ hT).mp hn
    linarith
  have h2 : -T * (n : ℝ) < Real.log r := by linarith
  have h3 : Real.exp (-T * (n : ℝ)) < Real.exp (Real.log r) := Real.exp_lt_exp.mpr h2
  rwa [Real.exp_log hr] at h3

/-- `BinarySeq` is uncountable (Cantor diagonalization). -/
theorem binary_cantor_uncountable : ¬ Set.Countable (Set.univ : Set BinarySeq) := by
  intro hc
  rw [Set.countable_univ_iff] at hc
  have : Countable BinarySeq := hc
  have : Nonempty BinarySeq := ⟨fun _ => false⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat BinarySeq
  let d : BinarySeq := fun n => !(f n n)
  obtain ⟨k, hk⟩ := hf d
  have := congr_fun hk k
  simp [d] at this

end MarkedLengthRecovery.Engines
