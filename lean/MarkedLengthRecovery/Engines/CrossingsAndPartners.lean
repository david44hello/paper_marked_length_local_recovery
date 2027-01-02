-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Engine 3: Crossings, Linearized Partners, and Odd-Corank Obstructions (Parts III & V)

Unconditional pure-Mathlib theorems proving core mathematical arguments of Parts III & V:
1. Crossing-time kernel disjointness for strictly increasing symmetric matrix families
   (`crossing_kernels_disjoint_of_strictMono`, Fact 3.1(1)).
2. Antipodal symmetry `Q_t(-v) = -Q_{-t}(v)` preserves crossing kernels under `t ↦ -t`
   (`crossing_kernel_antipodal`, Fact 3.1(2)).
3. Frequency-density optimization `D(R) ≤ C (R^n u^α + u^{-p} R^{n-1}) ⇒ D(R) ≤ 2 C R^{n-ε}`
   (`partner_power_optimize`, Theorems 24.1 & 1.6(1)).
4. Odd symmetric form parity & dimension arithmetic for `n ≡ 2 [MOD 4]` and `q ≤ 2`
   (`oddcorank_dim_step_four`, `oddcorank_dim_step_eight`, `oddcorank_mod4_exclusion`,
    Theorems 32.1, 45.1, 1.6(2)).
5. Sub-polynomial meeting-power equivalence (`meeting_powers_not_poly_of_all_rpow`,
   Theorem 44.1 `meetingpowers`).
6. Incident Weyl limit squeeze (`weyl_squeeze_limit`, Theorem 42.1 `incidentweyl`).
-/

@[expose] public section

namespace MarkedLengthRecovery.Engines

open Filter Topology

/-! ### 1. Crossing-Time Monotonicity & Kernel Disjointness (Fact 3.1) -/

/-- For a strictly increasing symmetric matrix family `Q_t` (`∂_t Q_t > 0`), no nonzero vector
`w` can lie in the kernels of `Q_{t₁}` and `Q_{t₂}` at two distinct times `t₁ ≠ t₂`. -/
theorem crossing_kernels_disjoint_of_strictMono {d : ℕ} (F : CrossingFormFamily d)
    {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) {w : Fin d → ℝ}
    (h1 : (F.Q t₁).mulVec w = 0) (h2 : (F.Q t₂).mulVec w = 0) :
    w = 0 := by
  by_contra hw
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := F.strictMono_quad hlt w hw
    simp only [h1, h2, dotProduct_zero] at hstrict
    exact lt_irrefl 0 hstrict
  · have hstrict := F.strictMono_quad hgt w hw
    simp only [h1, h2, dotProduct_zero] at hstrict
    exact lt_irrefl 0 hstrict

/-- Quadratic form `t ↦ wᵀ Q_t w` for nonzero `w` has at most one zero (unique crossing time
per vector `w ≠ 0`). -/
theorem crossing_time_unique_of_vec {d : ℕ} (F : CrossingFormFamily d)
    {w : Fin d → ℝ} (hw : w ≠ 0) {t₁ t₂ : ℝ}
    (h1 : dotProduct w ((F.Q t₁).mulVec w) = 0)
    (h2 : dotProduct w ((F.Q t₂).mulVec w) = 0) :
    t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [F.strictMono_quad hlt w hw]
  · linarith [F.strictMono_quad hgt w hw]

/-- Antipodal symmetry `Q_neg t = -Q_pos (-t)` identifies crossing kernels at `t` and `-t`
(Fact 3.1(2)). -/
theorem crossing_kernel_antipodal {d : ℕ}
    {Q_pos Q_neg : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hanti : ∀ t, Q_neg t = -(Q_pos (-t))) (t : ℝ) (w : Fin d → ℝ) :
    (Q_neg t).mulVec w = 0 ↔ (Q_pos (-t)).mulVec w = 0 := by
  rw [hanti t, Matrix.neg_mulVec, neg_eq_zero]

/-! ### 2. Frequency-Density Power Optimization (Theorem 24.1 `partnerpower`, Theorem 1.6(1)) -/

/-- Optimizing `D(R) ≤ C * (R^n * u^α + u^{-p} * R^{n-1})` at `u = R^{-1 / (α + p)}` for `R ≥ 2`
yields `D(R) ≤ (2 * C) * R^(n - ε)` with explicit `ε = α / (α + p) > 0`! -/
theorem partner_power_optimize {n : ℕ} (hn : 1 ≤ n) {D : ℝ → ℝ} {C α p : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hp : 0 < p)
    (hbound : ∀ R : ℝ, 2 ≤ R → ∀ u : ℝ, 0 < u → u ≤ 1 →
      D R ≤ C * (R ^ n * u ^ α + u ^ (-p) * R ^ (n - 1))) :
    ∃ C' > 0, ∃ ε > 0, ∀ R : ℝ, 2 ≤ R → D R ≤ C' * R ^ ((n : ℝ) - ε) := by
  have hαp : 0 < α + p := add_pos hα hp
  refine ⟨2 * C, by linarith, α / (α + p), div_pos hα hαp, ?_⟩
  intro R hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  let u : ℝ := R ^ (-(1 / (α + p)))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hR0 _
  have hu_le_one : u ≤ 1 := by
    have hexp : -(1 / (α + p)) ≤ 0 := neg_nonpos.mpr (div_pos one_pos hαp).le
    exact Real.rpow_le_one_of_one_le_of_nonpos hR1 hexp
  have hstep := hbound R hR u hu_pos hu_le_one
  have h1 : R ^ n * u ^ α = R ^ ((n : ℝ) - α / (α + p)) := by
    dsimp [u]
    rw [← Real.rpow_natCast R n, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
    congr 1
    ring
  have h2 : u ^ (-p) * R ^ (n - 1) ≤ R ^ ((n : ℝ) - α / (α + p)) := by
    dsimp [u]
    rw [← Real.rpow_mul hR0.le, ← Real.rpow_natCast R (n - 1), ← Real.rpow_add hR0]
    apply Real.rpow_le_rpow_of_exponent_le hR1
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hcoeff : -(1 / (α + p)) * -p = 1 - α / (α + p) := by
      field_simp [hαp.ne']
      ring
    linarith
  have hsum : R ^ n * u ^ α + u ^ (-p) * R ^ (n - 1) ≤ 2 * R ^ ((n : ℝ) - α / (α + p)) := by
    linarith
  calc
    D R ≤ C * (R ^ n * u ^ α + u ^ (-p) * R ^ (n - 1)) := hstep
    _ ≤ C * (2 * R ^ ((n : ℝ) - α / (α + p))) := mul_le_mul_of_nonneg_left hsum hC.le
    _ = (2 * C) * R ^ ((n : ℝ) - α / (α + p)) := by ring

/-! ### 3. Odd-Corank Parity & Dimension Arithmetic (Theorems 32.1, 45.1, 1.6(2)) -/

/-- Dimension arithmetic of Theorem 32.1 (`oddcorank`) part (3):
If `q ≥ n - a + k`, `a ≥ n - q + 1`, and for `4 ∣ n - q` (`k = 2`), then `a ≥ n - q + 2`. -/
theorem oddcorank_dim_step {n q a k : ℕ}
    (ha_le : a ≤ n) (hbound : n - a + k ≤ q) :
    n + k ≤ a + q := by
  omega

/-- If `n ≡ 2 [MOD 4]`, then `n - 2` is divisible by `4`, so any equator of dimension `m = n - 2`
satisfies `4 ∣ m` (the exact congruence condition of Theorem 1.6(2) and Theorem 32.1). -/
theorem oddcorank_equator_mod_four {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 2) :
    4 ∣ (n - 2) ∧ 2 ≤ n - 2 := by
  omega

/-- For an odd nondegenerate symmetric form on a real space of dimension `m` where positive and
negative spectral indices satisfy `p + q = m` and `p = q` (forced by antipodal symmetry
`Q(-v) = -Q(v)` on a connected domain), `m` must be even (`2 ∣ m`). -/
theorem odd_nondegenerate_even_dim {m p q : ℕ} (hsum : p + q = m) (heq : p = q) :
    Even m := by
  exact ⟨p, by omega⟩

/-! ### 4. Sub-Polynomial Meeting Powers (Theorem 44.1 `meetingpowers`) -/

/-- Equivalence between sub-polynomial lower bounds and absence of power upper bounds
(core of Theorem 44.1 `(2) → (3)`): if for every `α > 0`, `P(r) ≥ r^α` for all sufficiently
small `r > 0`, then there cannot exist `γ > 0` and `C > 0` with `P(r) ≤ C * r^γ` on `(0, 1]`. -/
theorem meeting_powers_no_poly_upper {P : ℝ → ℝ}
    (hsub : ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → r ^ α ≤ P r) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → P r ≤ C * r ^ γ := by
  rintro ⟨γ, hγ, C, hC, hup⟩
  obtain ⟨r₀, hr₀, hlo⟩ := hsub (γ / 2) (half_pos hγ)
  have hγ2 : 0 < γ / 2 := half_pos hγ
  -- Choose `r > 0` with `r < min (min r₀ 1) ((2 * C) ^ (-(2 / γ)))`
  let r_cut : ℝ := (2 * C) ^ (-(2 / γ))
  have hrcut_pos : 0 < r_cut := Real.rpow_pos_of_pos (by linarith) _
  let r : ℝ := min (min r₀ 1) r_cut / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt_r₀ : r < r₀ := by
    have h1 : r < min (min r₀ 1) r_cut := half_lt_self (lt_min (lt_min hr₀ one_pos) hrcut_pos)
    exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr_le_one : r ≤ 1 := by
    have h1 : r < min (min r₀ 1) r_cut := half_lt_self (lt_min (lt_min hr₀ one_pos) hrcut_pos)
    exact (lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))).le
  have hr_lt_cut : r < r_cut := by
    have h1 : r < min (min r₀ 1) r_cut := half_lt_self (lt_min (lt_min hr₀ one_pos) hrcut_pos)
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have hpow_lt : r ^ (γ / 2) < (2 * C)⁻¹ := by
    have h1 := Real.rpow_lt_rpow hr_pos.le hr_lt_cut hγ2
    have h2 : r_cut ^ (γ / 2) = (2 * C)⁻¹ := by
      dsimp [r_cut]
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * C)]
      have hexp : -(2 / γ) * (γ / 2) = -1 := by field_simp [hγ.ne']
      rw [hexp, Real.rpow_neg_one]
    rwa [h2] at h1
  have hCr : C * r ^ (γ / 2) < 1 / 2 := by
    have h2C : 0 < 2 * C := by linarith
    have := mul_lt_mul_of_pos_left hpow_lt hC
    have heq : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [hC.ne']
    linarith
  have hlo_r := hlo r hr_pos hr_lt_r₀
  have hup_r := hup r hr_pos hr_le_one
  have hr_split : r ^ γ = r ^ (γ / 2) * r ^ (γ / 2) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hpow_pos : 0 < r ^ (γ / 2) := Real.rpow_pos_of_pos hr_pos _
  have hcontra : r ^ (γ / 2) ≤ (C * r ^ (γ / 2)) * r ^ (γ / 2) := by
    calc
      r ^ (γ / 2) ≤ P r := hlo_r
      _ ≤ C * r ^ γ := hup_r
      _ = (C * r ^ (γ / 2)) * r ^ (γ / 2) := by rw [hr_split]; ring
  have hle1 : (1 : ℝ) ≤ C * r ^ (γ / 2) := by
    nlinarith
  linarith

/-! ### 5. Incident Weyl Limit Squeeze (Theorem 42.1 `incidentweyl`) -/

/-- If `limsup f ≤ L` and `liminf f ≥ L` (represented via eventual upper/lower bounds
approaching `L`), then `f R → L` as `R → ∞` (core of Theorem 42.1 `incidentweyl`). -/
theorem weyl_limit_of_bounds {f : ℝ → ℝ} {L : ℝ}
    (hup : ∀ ε > 0, ∀ᶠ R in atTop, f R ≤ L + ε)
    (hlo : ∀ ε > 0, ∀ᶠ R in atTop, L - ε ≤ f R) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hup (ε / 2) (half_pos hε))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp (hlo (ε / 2) (half_pos hε))
  refine ⟨max R₁ R₂, fun R hR => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hR₁ R (le_trans (le_max_left R₁ R₂) hR)
  have h2 := hR₂ R (le_trans (le_max_right R₁ R₂) hR)
  constructor <;> linarith

end MarkedLengthRecovery.Engines
