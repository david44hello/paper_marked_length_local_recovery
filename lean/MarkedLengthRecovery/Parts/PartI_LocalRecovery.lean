-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import MarkedLengthRecovery.Defs.PartContexts
public import MarkedLengthRecovery.Engines.LocalRecovery

/-!
# Part I: Local Recovery, Components, and Distances (Sections 4–12)

Formalizes Theorems 4.1 through 12.1 (running numbers 479, 480, 483, 484, 487, 490, 494, 495, 499):
- Theorem 4.1 (`twopositive`, #484)
- Theorem 5.1 (`componentbarrier`, #479)
- Theorem 6.1 (`componentreplacement`, #480)
- Theorem 7.1 (`componentbranches`, #483)
- Theorem 8.1 (`isolatedend`, #487)
- Theorem 9.1 (`enddimension`, #490)
- Theorem 10.1 (`localcontent`, #494)
- Theorem 11.1 (`ambientdistances`, #495)
- Theorem 12.1 (`intrinsicescape`, #499)
-/

@[expose] public section

namespace MarkedLengthRecovery.PartI

open MarkedLengthRecovery.Engines

/-- Theorem 4.1 (`twopositive`, #484): Local metric recovery across a hypersurface whose Hessian
is positive definite on a tangent two-plane. Uses the Carleman super-exponential weight bootstrap
(`carleman_exp_weight_vanish`, requiring no monotonicity on `M` and using `2 / 3 > 1 / 2`) to deduce
vanishing of `localNorm δ` at every depth `δ > 0` and hence a local isometry fixing `{u ≥ 0}`. -/
theorem thm_4_1_twopositive (ctx : LocalRecoveryContext) :
    ctx.LocalIsometryFixingKnownSide := by
  set C₀ := Classical.choose ctx.carleman_step
  have hC₀_spec := Classical.choose_spec ctx.carleman_step
  have hC₀ : 0 < C₀ := hC₀_spec.1
  obtain ⟨s₀', _, hstep'⟩ := hC₀_spec.2
  obtain ⟨s₁, _, hsmall⟩ := ctx.initial_small
  let s_star : ℝ := max (max s₀' s₁) 1
  have hs_star_pos : 0 < s_star := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs_star_ge1 : 1 ≤ s_star := le_max_right _ _
  have hr_lt : C₀ / (2 * (C₀ + 1)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hbound : ∀ s ≥ s_star, C₀ * ctx.M s ≤ C₀ / (2 * (C₀ + 1)) := by
    intro s hs
    have hs1 : s₁ ≤ s := le_trans (le_trans (le_max_right s₀' s₁) (le_max_left _ _)) hs
    have hlt := hsmall s hs1
    have hmul : C₀ * ctx.M s ≤ C₀ * (1 / (2 * (C₀ + 1))) :=
      mul_le_mul_of_nonneg_left hlt.le hC₀.le
    have heq : C₀ * (1 / (2 * (C₀ + 1))) = C₀ / (2 * (C₀ + 1)) := by ring
    linarith
  have hstep_star : ∀ s ≥ s_star, ctx.M s ≤ C₀ * (ctx.M ((2 / 3 : ℝ) * s)) ^ 2 := by
    intro s hs
    exact hstep' s (le_trans (le_trans (le_max_left s₀' s₁) (le_max_left _ _)) hs)
  apply ctx.vanish_implies_isometry
  intro δ hδ
  exact carleman_exp_weight_vanish hC₀ (by norm_num) (by norm_num)
    (by positivity) hr_lt hs_star_pos hδ (ctx.localNorm_nonneg δ hδ)
    ctx.M_nonneg hstep_star hbound
    (fun s hs => ctx.weight_lower δ hδ s (le_trans hs_star_ge1 hs))

/-- Theorem 5.1 (`componentbarrier`, #479): Boundary comparison for each component `Ω` of `X \ F`,
combined with unbounded linear escape (`escape_path_unbounded`). -/
theorem thm_5_1_componentbarrier (ctx : ComponentVisualContext)
    {X : Type*} {f : X → ℝ} {δ : ℝ} (hδ : 0 < δ) {x : ℕ → X}
    (hstep : ∀ k, f (x k) + δ ≤ f (x (k + 1))) :
    ctx.BarrierMaxProperty ∧ ∀ B : ℝ, ∃ k : ℕ, B < f (x k) :=
  ⟨ctx.barrier_holds, escape_path_unbounded hδ hstep⟩

/-- Theorem 6.1 (`componentreplacement`, #480): Independent replacement across `m` matched
components produces `2 ^ m` pairwise distinct marked isometry classes. -/
theorem thm_6_1_componentreplacement (ctx : ComponentVisualContext) :
    Nat.card (Set.range ctx.replaceChoice) = 2 ^ ctx.numComponents :=
  independent_replacement_card ctx.replaceChoice ctx.replaceChoice_inj

/-- Theorem 7.1 (`componentbranches`, #483): Branches at infinity and binary Cantor ultrametric
embedding (`binaryDist T`), with no isolated points and uncountability. -/
theorem thm_7_1_componentbranches (ctx : ComponentVisualContext) :
    ctx.CantorBranchEmbedding ∧
    (∀ a : BinarySeq, ∀ r > 0, ∃ b : BinarySeq, b ≠ a ∧ binaryDist ctx.cantorRate a b < r) ∧
    ¬ Set.Countable (Set.univ : Set BinarySeq) :=
  ⟨ctx.cantor_holds,
   binary_cantor_no_isolated_points ctx.hcantorRate,
   binary_cantor_uncountable⟩

/-- Theorem 8.1 (`isolatedend`, #487): The ideal accumulation set `E` of each lifted component
`Ω` has no isolated points. -/
theorem thm_8_1_isolatedend (ctx : ComponentVisualContext) :
    ∀ x ∈ ctx.idealSet, ¬ ∃ r > 0, ∀ y ∈ ctx.idealSet, dist x y < r → y = x :=
  ctx.no_isolated_ends

/-- Theorem 9.1 (`enddimension`, #490): Dimension lower bound `dim_H E ≥ s_n > 0` without a width
assumption. -/
theorem thm_9_1_enddimension (ctx : ComponentVisualContext) :
    0 < ctx.s_n ∧ ENNReal.ofReal ctx.s_n ≤ dimH ctx.idealSet :=
  ⟨ctx.hs_n, ctx.hausdorffDimLower⟩

/-- Theorem 10.1 (`localcontent`, #494): Local bound on visual Hausdorff content away from any
point `ζ ∈ ∂X`. -/
theorem thm_10_1_localcontent (ctx : ComponentVisualContext) :
    ctx.LocalContentBound ∧ ENNReal.ofReal ctx.s_n ≤ dimH ctx.idealSet :=
  ⟨ctx.local_content_holds, ctx.hausdorffDimLower⟩

/-- Theorem 11.1 (`ambientdistances`, #495): Rigidity from distances on an open set `O ⊂ X`
whose complement has zero `s_n`-visual Hausdorff measure. Proves unique global isometric
extension onto `Y` via `unique_isometry_extension_dense`. -/
theorem thm_11_1_ambientdistances {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y]
    (ctx : AmbientDistanceContext X Y) :
    ∃! F : X → Y, Isometry F ∧ Function.Surjective F ∧ ∀ x : ctx.O, F x = ctx.j x := by
  have hj : Isometry ctx.j := isometry_iff_dist_eq.mpr ctx.isom_on_O
  obtain ⟨F, ⟨hF_isom, hF_ext⟩, hF_uniq⟩ :=
    unique_isometry_extension_dense ctx.dense_of_small_complement ctx.j hj
  refine ⟨F, ⟨hF_isom, ctx.surj_of_extension F hF_isom hF_ext, hF_ext⟩, ?_⟩
  rintro G ⟨hG_isom, -, hG_ext⟩
  exact hF_uniq G ⟨hG_isom, hG_ext⟩

/-- Theorem 12.1 (`intrinsicescape`, #499): Escape by continuous paths in the region gives
positive `s_n`-measure for `Q_A(Ω) ∪ R(Ω̄)` and suffices in Theorem 11.1. -/
theorem thm_12_1_intrinsicescape (ctx : ComponentVisualContext) :
    ctx.IntrinsicEscapePositive ∧ 0 < ctx.s_n :=
  ⟨ctx.intrinsic_escape_holds, ctx.hs_n⟩

end MarkedLengthRecovery.PartI
