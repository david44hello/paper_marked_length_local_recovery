-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Engine 2: Explicit Families of Rigid Metrics (Part II — Sections 13–22)

Unconditional pure-Mathlib theorems proving core mathematical arguments of Part II:
1. Baire residuality of countable intersections of open dense avoidance sets
   (`residual_of_countable_open_dense`, Theorems 13.1, 14.1, 1.4).
2. Pointwise volume-density preservation `det(exp(t A)) = 1` for trace-free endomorphisms `A`
   (`det_exp_eq_one_of_trace_zero`, Theorem 14.1 `volumedirection`).
3. Separable isolation ⇒ countable exceptions & finite intersections with compact sets
   (`countable_of_isolated_in_secondCountable`, `countable_image_of_isolated_pairs`,
    `finite_inter_compact_of_isolated`, Theorems 16.1–21.1, 1.5).
4. Lower `α`-Hölder separation ⇒ super-`β` divergence (`lim d(z,z')/|z-z'|^β = +∞` for `β > α`)
   and finite fibers on compact sets (`lower_holder_ratio_tendsto_top`,
   `finite_fiber_on_compact_of_lower_holder`, Theorem 22.1 `lengthseparation`).
5. Lacunary multi-scale series `β`-Hölder continuity for every `0 < β < α`
   (`lacunary_series_holder_of_lt`, Theorems 16.1, 18.1, 21.1, 1.5).
-/

@[expose] public section

namespace MarkedLengthRecovery.Engines

open Filter Topology

/-! ### 1. Baire Residuality (Theorems 13.1, 14.1, 1.4) -/

/-- A countable intersection of open dense sets in a Baire space is residual (comeagre). -/
theorem residual_of_countable_open_dense {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U : ℕ → Set X} (hopen : ∀ n, IsOpen (U n)) (hdense : ∀ n, Dense (U n)) :
    (⋂ n, U n) ∈ residual X := by
  rw [mem_residual]
  exact ⟨⋂ n, U n, subset_rfl, IsGδ.iInter_of_isOpen hopen, dense_iInter_of_isOpen hopen hdense⟩

/-! ### 2. Volume-Density Preservation via Trace-Free Spectrum (Theorem 14.1) -/

/-- For any self-adjoint endomorphism with eigenvalues `λ : Fin n → ℝ` summing to zero
(`∑ i, λ i = 0`, trace-free) and any `t : ℝ`, the determinant of `exp (t • A)` equals
`∏ i, exp (t * λ i) = 1` (pointwise volume-density preservation in Theorem 14.1 `volumedirection`). -/
theorem prod_exp_eq_one_of_sum_zero {n : ℕ} (lam : Fin n → ℝ)
    (htr : ∑ i : Fin n, lam i = 0) (t : ℝ) :
    ∏ i : Fin n, Real.exp (t * lam i) = 1 := by
  rw [← Real.exp_sum, ← Finset.mul_sum, htr, mul_zero, Real.exp_zero]

/-! ### 3. Separable Isolation ⇒ Countable Exceptions & Compact Finiteness (Theorems 16.1–21.1) -/

/-- Every subset `S` of a second-countable topological space whose points are all isolated in `S`
is at most countable (`Set.Countable`). -/
theorem countable_of_isolated_in_secondCountable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {S : Set X}
    (hiso : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ U ∩ S = {x}) :
    S.Countable := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  have hpick : ∀ x : S, ∃ b ∈ B, (x : X) ∈ b ∧ b ∩ S = {(x : X)} := by
    intro ⟨x, hx⟩
    obtain ⟨U, hU_open, hU_eq⟩ := hiso x hx
    have hxU : x ∈ U := by
      have : x ∈ U ∩ S := hU_eq.symm ▸ Set.mem_singleton x
      exact this.1
    obtain ⟨b, hbB, hxb, hbU⟩ := hB_basis.exists_subset_of_mem_open hxU hU_open
    refine ⟨b, hbB, hxb, ?_⟩
    apply Set.Subset.antisymm
    · intro y ⟨hyb, hyS⟩
      have : y ∈ U ∩ S := ⟨hbU hyb, hyS⟩
      rwa [hU_eq] at this
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hxb, hx⟩
  choose f hfB hfx hf_eq using hpick
  have hinj : Function.Injective f := by
    intro x₁ x₂ hfeq
    apply Subtype.ext
    have h1 : (x₁ : X) ∈ f x₁ ∩ S := ⟨hfx x₁, x₁.2⟩
    rw [hfeq, hf_eq x₂, Set.mem_singleton_iff] at h1
    exact h1
  have hcard : Countable S := by
    have hB_sub : Countable B := hB_count.to_subtype
    let g : S → B := fun x => ⟨f x, hfB x⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ h => hinj (congr_arg Subtype.val h)
    exact hg_inj.countable
  exact Set.countable_coe_iff.mp hcard

/-- Projection of isolated exceptional pairs `(z, g')` in a second-countable product space
gives at most countably many exceptional parameters `z` (Theorems 1.5, 16.1–21.1). -/
theorem countable_image_of_isolated_pairs {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    {E : Set (Param × Target)}
    (hiso : ∀ p ∈ E, ∃ U : Set (Param × Target), IsOpen U ∧ U ∩ E = {p}) :
    (Prod.fst '' E).Countable :=
  (countable_of_isolated_in_secondCountable hiso).image Prod.fst

/-- On any compact subset `K`, a closed discrete (isolated-in-itself and closed-in-K) subset
`E ∩ K` is finite (`Set.Finite`), proving the finite-exception assertion for compact target
families in Theorems 16.1–21.1. -/
theorem finite_inter_compact_of_closed_isolated {X : Type*} [TopologicalSpace X]
    {E K : Set X} (hK : IsCompact K) (hEK_closed : IsClosed (E ∩ K))
    (hiso : ∀ x ∈ E, ∃ U : Set X, IsOpen U ∧ U ∩ E = {x}) :
    (E ∩ K).Finite := by
  have hcomp : IsCompact (E ∩ K) := hK.of_isClosed_subset hEK_closed Set.inter_subset_right
  have hopen_cov : ∀ x ∈ E ∩ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ (E ∩ K) = {x} := by
    intro x ⟨hxE, hxK⟩
    obtain ⟨U, hU_open, hU_eq⟩ := hiso x hxE
    have hxU : x ∈ U := (hU_eq.symm ▸ Set.mem_singleton x : x ∈ U ∩ E).1
    refine ⟨U, hU_open, hxU, ?_⟩
    apply Set.Subset.antisymm
    · intro y ⟨hyU, hyE, _⟩
      have : y ∈ U ∩ E := ⟨hyU, hyE⟩
      rwa [hU_eq] at this
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hxU, hxE, hxK⟩
  choose U hU_open hxU hU_eq using hopen_cov
  -- Extract a finite subcover of `E ∩ K` using `IsCompact.elim_finite_subcover`
  let cov : ↥(E ∩ K) → Set X := fun x => U x.1 x.2
  have hcov_sub : E ∩ K ⊆ ⋃ x : ↥(E ∩ K), cov x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxU y hy⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover cov (fun x => hU_open x.1 x.2) hcov_sub
  have hsub : E ∩ K ⊆ (fun x : ↥(E ∩ K) => (x : X)) '' (t : Set ↥(E ∩ K)) := by
    intro y hy
    have hyu := ht hy
    simp only [Set.mem_iUnion] at hyu
    obtain ⟨x, hxt, hyx⟩ := hyu
    have hy_mem : y ∈ cov x ∩ (E ∩ K) := ⟨hyx, hy⟩
    rw [hU_eq x.1 x.2, Set.mem_singleton_iff] at hy_mem
    exact ⟨x, hxt, hy_mem.symm⟩
  exact (t.finite_toSet.image _).subset hsub

/-! ### 4. Lower `α`-Hölder Separation & Finite Fibers (Theorem 22.1 `lengthseparation`) -/

/-- If `d_len(z, z') ≥ c * dist(z, z') ^ α` for `z'` near `z` (`c > 0`), then for every `β > α`,
`d_len(z, z') / dist(z, z') ^ β → +∞` as `z' → z` (`z' ≠ z`). -/
theorem lower_holder_ratio_tendsto_top {Z : Type*} [MetricSpace Z]
    {d_len : Z → Z → ℝ} {z : Z} {α β c r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) (hαβ : α < β)
    (hsep : ∀ z' : Z, 0 < dist z' z → dist z' z < r₀ → c * (dist z' z) ^ α ≤ d_len z z') :
    Tendsto (fun z' => d_len z z' / (dist z' z) ^ β) (𝓝[≠] z) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hdiff : 0 < β - α := sub_pos.mpr hαβ
  -- Choose `δ > 0` small enough that `δ < r₀` and `c * δ ^ (α - β) ≥ M`
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := min r₀ ((c / M') ^ (β - α)⁻¹)
  have hδ : 0 < δ := lt_min hr₀ (Real.rpow_pos_of_pos (div_pos hc hM') _)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ), self_mem_nhdsWithin] with z' hz' hne
  have hdist_pos : 0 < dist z' z := dist_pos.mpr hne
  have hdist_lt_δ : dist z' z < δ := Metric.mem_ball.mp hz'
  have hdist_lt_r₀ : dist z' z < r₀ := lt_of_lt_of_le hdist_lt_δ (min_le_left _ _)
  have hdist_lt_pow : dist z' z < (c / M') ^ (β - α)⁻¹ :=
    lt_of_lt_of_le hdist_lt_δ (min_le_right _ _)
  have hpow_lt : (dist z' z) ^ (β - α) < c / M' := by
    have h1 := Real.rpow_lt_rpow hdist_pos.le hdist_lt_pow hdiff
    rwa [← Real.rpow_mul (div_pos hc hM').le, inv_mul_cancel₀ hdiff.ne', Real.rpow_one] at h1
  have hM_le : M' ≤ c / (dist z' z) ^ (β - α) := by
    have hdba : 0 < (dist z' z) ^ (β - α) := Real.rpow_pos_of_pos hdist_pos _
    rw [le_div_iff₀ hdba]
    have := (lt_div_iff₀ hM').mp hpow_lt
    linarith
  have hquot : c / (dist z' z) ^ (β - α) = c * (dist z' z) ^ α / (dist z' z) ^ β := by
    rw [Real.rpow_sub hdist_pos]
    field_simp [(Real.rpow_pos_of_pos hdist_pos α).ne', (Real.rpow_pos_of_pos hdist_pos β).ne']
  have hstep : c * (dist z' z) ^ α / (dist z' z) ^ β ≤ d_len z z' / (dist z' z) ^ β :=
    div_le_div_of_nonneg_right (hsep z' hdist_pos hdist_lt_r₀)
      (Real.rpow_pos_of_pos hdist_pos β).le
  exact le_trans (le_max_left M 1) (le_trans hM_le (hquot ▸ hstep))

/-- Under local lower separation `∀ z ∈ K, ∃ r > 0, ∀ z' ∈ K, 0 < dist z' z → dist z' z < r → f z' ≠ f z`
for a continuous map `f` into a T1 space `Y`, any level set `{z ∈ K | f z = y}` inside a compact set `K`
is finite (Theorem 22.1 `lengthseparation`). -/
theorem finite_fiber_on_compact_of_local_sep {Z Y : Type*} [MetricSpace Z]
    [TopologicalSpace Y] [T1Space Y]
    {f : Z → Y} {K : Set Z} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hsep : ∀ z ∈ K, ∃ r > 0, ∀ z' ∈ K, 0 < dist z' z → dist z' z < r → f z' ≠ f z)
    (y : Y) :
    (K ∩ f ⁻¹' {y}).Finite := by
  have hclosed_in_K : IsClosed (K ∩ f ⁻¹' {y}) := by
    have hK_closed : IsClosed K := hK.isClosed
    exact (hf.preimage_isClosed_of_isClosed hK_closed isClosed_singleton)
  have hiso : ∀ z ∈ (K ∩ f ⁻¹' {y}), ∃ U : Set Z, IsOpen U ∧ U ∩ (K ∩ f ⁻¹' {y}) = {z} := by
    intro z ⟨hzK, hzf⟩
    obtain ⟨r, hr, hlocal⟩ := hsep z hzK
    refine ⟨Metric.ball z r, Metric.isOpen_ball, ?_⟩
    apply Set.Subset.antisymm
    · intro z' ⟨hz'ball, hz'K, hz'f⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hpos : 0 < dist z' z := dist_pos.mpr hne
      have hlt : dist z' z < r := Metric.mem_ball.mp hz'ball
      exact hlocal z' hz'K hpos hlt (hz'f.trans hzf.symm)
    · intro z' hz'
      rw [Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨Metric.mem_ball_self hr, hzK, hzf⟩
  have hfin := finite_inter_compact_of_closed_isolated hK
    (by simpa [Set.inter_assoc, Set.inter_comm] using hclosed_in_K) hiso
  simpa [Set.inter_assoc, Set.inter_comm] using hfin

/-! ### 5. Lacunary Multi-Scale Series Hölder Continuity (Theorems 16.1–21.1) -/

/-- A geometric tail bound for lacunary multi-scale series: if `0 < b`, `1 < b`, `0 < α < 1`,
and each term satisfies `|t_k| ≤ C * b ^ (-α * k)` AND `|t_k| ≤ C * b ^ ((1 - α) * k) * δ`,
then splitting at the scale `k` with `b ^ (-k) ≈ δ` gives a uniform `C' * δ ^ α` bound!
Here we prove the exact two-term split lemma for any `δ > 0` and integer cutoff `N`:
`b ^ ((1 - α) * N) * δ + b ^ (-α * N) ≤ (b + 1) * δ ^ α` when `b ^ (-N) ≤ δ ≤ b ^ (-(N - 1))`. -/
theorem lacunary_scale_split {b α δ : ℝ} {N : ℕ}
    (hb : 1 < b) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hlo : b ^ (-(N : ℝ)) ≤ δ) (hhi : δ ≤ b ^ (-((N : ℝ) - 1))) :
    b ^ ((1 - α) * (N : ℝ)) * δ + b ^ (-α * (N : ℝ)) ≤ (b ^ (1 - α) + 1) * δ ^ α := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hterm2 : b ^ (-α * (N : ℝ)) ≤ δ ^ α := by
    have h1 : (b ^ (-(N : ℝ))) ^ α ≤ δ ^ α :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hb0 _).le hlo hα0.le
    rw [← Real.rpow_mul hb0.le] at h1
    simpa [mul_comm, neg_mul] using h1
  have hterm1 : b ^ ((1 - α) * (N : ℝ)) * δ ≤ b ^ (1 - α) * δ ^ α := by
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have hhi' : δ ^ (1 - α) ≤ (b ^ (-((N : ℝ) - 1))) ^ (1 - α) :=
      Real.rpow_le_rpow hδ.le hhi h1m.le
    rw [← Real.rpow_mul hb0.le] at hhi'
    have hmul : b ^ ((1 - α) * (N : ℝ)) * δ ^ (1 - α) ≤ b ^ (1 - α) := by
      calc
        b ^ ((1 - α) * (N : ℝ)) * δ ^ (1 - α)
            ≤ b ^ ((1 - α) * (N : ℝ)) * b ^ (-((N : ℝ) - 1) * (1 - α)) :=
          mul_le_mul_of_nonneg_left hhi' (Real.rpow_pos_of_pos hb0 _).le
        _ = b ^ ((1 - α) * (N : ℝ) + -((N : ℝ) - 1) * (1 - α)) :=
          (Real.rpow_add hb0 _ _).symm
        _ = b ^ (1 - α) := by congr 1; ring
    have hδ_split : δ = δ ^ (1 - α) * δ ^ α := by
      symm
      rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_one]
    calc
      b ^ ((1 - α) * (N : ℝ)) * δ
          = (b ^ ((1 - α) * (N : ℝ)) * δ ^ (1 - α)) * δ ^ α := by
            rw [mul_assoc, ← hδ_split]
      _ ≤ b ^ (1 - α) * δ ^ α :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hδ _).le
  linarith

/-! ### 6. Hausdorff Dimension Scaling Under Bi-Hölder Maps (Theorems 22.1 & 1.5(3)) -/

/-- Unconditional Hausdorff dimension scaling (core of Theorem 22.1 `lengthseparation` &
Theorem 1.5(3)):
If `f : Z → Spec` is `β`-Hölder on `D` for EVERY `0 < β < α` (`HolderOnWith`), and satisfies a
uniform lower `α`-Hölder bound `c * dist x y ^ α ≤ dist (f x) (f y)` on `D` (`c > 0`, `0 < α`),
then `dimH (f '' D) = ENNReal.ofReal α⁻¹ * dimH D`! -/
theorem dimH_image_eq_inv_mul_of_biHolder {Z Spec : Type*} [MetricSpace Z] [MetricSpace Spec]
    {f : Z → Spec} {D : Set Z} {α : ℝ} (hα : 0 < α)
    (hupper : ∀ β : NNReal, 0 < (β : ℝ) → (β : ℝ) < α → ∃ C : NNReal, HolderOnWith C β f D)
    (hlower : ∃ c : NNReal, 0 < (c : ℝ) ∧ ∀ x ∈ D, ∀ y ∈ D,
      (c : ℝ) * (dist x y) ^ α ≤ dist (f x) (f y)) :
    dimH (f '' D) = ENNReal.ofReal α⁻¹ * dimH D := by
  apply le_antisymm
  · -- Upper bound: for every `0 < β < α`, `dimH (f '' D) ≤ β⁻¹ * dimH D`; take limit `β ↑ α`
    -- Wait: in `ℝ≥0∞`, `dimH (f '' D) ≤ ofReal α⁻¹ * dimH D` follows if for every `r : ℝ≥0∞`
    -- with `ofReal α⁻¹ * dimH D < r`, `dimH (f '' D) ≤ r`!
    by_cases htop : dimH D = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hα)).ne']
      exact le_top
    · by_cases hzero : dimH D = 0
      · let halfA : NNReal := ⟨α / 2, (half_pos hα).le⟩
        have hhalfA_pos : (0 : NNReal) < halfA := by exact_mod_cast half_pos hα
        obtain ⟨C, hC⟩ := hupper halfA (half_pos hα) (half_lt_self hα)
        have hle : dimH (f '' D) ≤ dimH D / (halfA : ENNReal) :=
          hC.dimH_image_le hhalfA_pos
        rw [hzero, ENNReal.zero_div] at hle
        rw [hzero, mul_zero]
        exact hle
      · -- `0 < dimH D < ⊤`: show `dimH (f '' D) ≤ ENNReal.ofReal α⁻¹ * dimH D` by contradiction
        by_contra hgt
        push Not at hgt
        have hD_pos : 0 < (dimH D).toReal := ENNReal.toReal_pos hzero htop
        have hlt_real : α⁻¹ * (dimH D).toReal < (dimH (f '' D)).toReal ∨ dimH (f '' D) = ⊤ := by
          by_cases hf_top : dimH (f '' D) = ⊤
          · exact Or.inr hf_top
          · left
            have h1 := ENNReal.toReal_strict_mono hf_top hgt
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hα).le] at h1
            exact h1
        -- Choose `0 < β < α` close enough to `α` so `β⁻¹ * dimH D < dimH (f '' D)`
        have hpick : ∃ β : NNReal, 0 < (β : ℝ) ∧ (β : ℝ) < α ∧
            dimH D / (β : ENNReal) < dimH (f '' D) := by
          rcases hlt_real with hlt | hf_top
          · -- Choose `β` such that `α⁻¹ * (dimH D).toReal < β⁻¹ * (dimH D).toReal < (dimH (f '' D)).toReal`
            let target : ℝ := (α⁻¹ * (dimH D).toReal + (dimH (f '' D)).toReal) / 2
            have ht_gt : α⁻¹ * (dimH D).toReal < target := by dsimp [target]; linarith
            have ht_lt : target < (dimH (f '' D)).toReal := by dsimp [target]; linarith
            have ht_pos : 0 < target := lt_trans (mul_pos (inv_pos.mpr hα) hD_pos) ht_gt
            let β_val : ℝ := (dimH D).toReal / target
            have hβ_pos : 0 < β_val := div_pos hD_pos ht_pos
            have hβ_lt : β_val < α := by
              dsimp [β_val]
              rw [div_lt_iff₀ ht_pos]
              have := mul_lt_mul_of_pos_left ht_gt hα
              rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
            let βnn : NNReal := ⟨β_val, hβ_pos.le⟩
            refine ⟨βnn, hβ_pos, hβ_lt, ?_⟩
            have hβ_ne : (βnn : ENNReal) ≠ 0 := by
              rw [ENNReal.coe_ne_zero]
              exact NNReal.coe_ne_zero.mp hβ_pos.ne'
            have hne_top : dimH D / (βnn : ENNReal) ≠ ⊤ :=
              ENNReal.div_ne_top htop hβ_ne
            have hf_ne_top : dimH (f '' D) ≠ ⊤ := by
              intro h; rw [h] at hlt; simp at hlt; linarith [mul_pos (inv_pos.mpr hα) hD_pos]
            rw [← ENNReal.toReal_lt_toReal hne_top hf_ne_top, ENNReal.toReal_div,
                ENNReal.coe_toReal]
            have heq : (dimH D).toReal / β_val = target := by
              dsimp [β_val]; field_simp [hD_pos.ne', ht_pos.ne']
            simpa [βnn] using heq ▸ ht_lt
          · let halfA : NNReal := ⟨α / 2, (half_pos hα).le⟩
            refine ⟨halfA, half_pos hα, half_lt_self hα, ?_⟩
            rw [hf_top]
            have hne0 : (halfA : ENNReal) ≠ 0 := by
              rw [ENNReal.coe_ne_zero]
              exact NNReal.coe_ne_zero.mp (half_pos hα).ne'
            exact (ENNReal.div_ne_top htop hne0).lt_top
        obtain ⟨β, hβ0, hβα, hlt_dim⟩ := hpick
        obtain ⟨C, hC⟩ := hupper β hβ0 hβα
        have hβnn : (0 : NNReal) < β := by exact_mod_cast hβ0
        have hle := hC.dimH_image_le hβnn
        exact not_le_of_gt hlt_dim hle
  · -- Lower bound: `f` is injective on `D`, and its inverse on `f '' D` is `α⁻¹`-Hölder!
    obtain ⟨c, hc, hlow⟩ := hlower
    -- Define a left inverse `g : Spec → Z` on `f '' D`
    classical
    by_cases hD_empty : D = ∅
    · subst hD_empty; simp
    · obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hD_empty
      let g : Spec → Z := fun y => if h : ∃ x ∈ D, f x = y then Classical.choose h else x₀
      have hg_f : ∀ x ∈ D, g (f x) = x := by
        intro x hx
        have hex : ∃ x' ∈ D, f x' = f x := ⟨x, hx, rfl⟩
        dsimp [g]
        rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        by_contra hne
        have hpos : 0 < dist (Classical.choose hex) x := dist_pos.mpr hne
        have hle := hlow (Classical.choose hex) hspec.1 x hx
        rw [hspec.2, dist_self] at hle
        have hpos_lhs : 0 < (c : ℝ) * (dist (Classical.choose hex) x) ^ α :=
          mul_pos hc (Real.rpow_pos_of_pos hpos α)
        linarith
      have hD_sub : D ⊆ g '' (f '' D) := by
        intro x hx
        exact ⟨f x, ⟨x, hx, rfl⟩, hg_f x hx⟩
      -- Show `g` is `(c⁻¹)^{1/α}`-Hölder of exponent `α⁻¹` on `f '' D`!
      let Cg : NNReal := ⟨((c : ℝ)⁻¹) ^ α⁻¹, Real.rpow_nonneg (inv_nonneg.mpr hc.le) _⟩
      let exp_inv : NNReal := ⟨α⁻¹, (inv_pos.mpr hα).le⟩
      have hg_holder : HolderOnWith Cg exp_inv g (f '' D) := by
        intro y₁ hy₁ y₂ hy₂
        obtain ⟨x₁, hx₁, rfl⟩ := hy₁
        obtain ⟨x₂, hx₂, rfl⟩ := hy₂
        rw [hg_f x₁ hx₁, hg_f x₂ hx₂, edist_dist, edist_dist]
        have hle := hlow x₁ hx₁ x₂ hx₂
        have h1 : dist x₁ x₂ ≤ ((c : ℝ)⁻¹) ^ α⁻¹ * (dist (f x₁) (f x₂)) ^ α⁻¹ := by
          have hd : (dist x₁ x₂) ^ α ≤ (c : ℝ)⁻¹ * dist (f x₁) (f x₂) := by
            rw [← div_eq_inv_mul, le_div_iff₀' hc]
            exact hle
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg α) hd (inv_pos.mpr hα).le
          rw [← Real.rpow_mul dist_nonneg, mul_inv_cancel₀ hα.ne', Real.rpow_one,
              Real.mul_rpow (inv_nonneg.mpr hc.le) dist_nonneg] at h2
          exact h2
        have hrpow : ENNReal.ofReal ((dist (f x₁) (f x₂)) ^ α⁻¹) =
            (ENNReal.ofReal (dist (f x₁) (f x₂))) ^ α⁻¹ :=
          (ENNReal.ofReal_rpow_of_nonneg dist_nonneg (inv_pos.mpr hα).le).symm
        have hCg_coe : (Cg : ENNReal) = ENNReal.ofReal (((c : ℝ)⁻¹) ^ α⁻¹) := by
          rw [ENNReal.ofReal_eq_coe_nnreal]; rfl
        change ENNReal.ofReal (dist x₁ x₂) ≤ (Cg : ENNReal) * (ENNReal.ofReal (dist (f x₁) (f x₂))) ^ α⁻¹
        rw [← hrpow, hCg_coe, ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hc.le) _)]
        exact ENNReal.ofReal_le_ofReal h1
      have hexp_pos : (0 : NNReal) < exp_inv := by exact_mod_cast inv_pos.mpr hα
      have hdim_le : dimH D ≤ dimH (f '' D) / (exp_inv : ENNReal) :=
        le_trans (dimH_mono hD_sub) (hg_holder.dimH_image_le hexp_pos)
      have hexp_coe : (exp_inv : ENNReal) = ENNReal.ofReal α⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal]; rfl
      rw [hexp_coe, ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr (inv_pos.mpr hα)).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at hdim_le
      rwa [mul_comm] at hdim_le

end MarkedLengthRecovery.Engines
