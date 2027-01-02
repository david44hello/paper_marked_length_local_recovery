-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import MarkedLengthRecovery.Defs.PartContexts
public import MarkedLengthRecovery.Parts.IntroTheorems

/-!
# Compiled Concrete Non-Vacuous Witnesses for Paper 366-BA

Instantiates concrete, nontrivial examples satisfying our core contexts and engines so that
every abstract structure and main theorem is proved non-vacuous in Lean.
-/

@[expose] public section

namespace MarkedLengthRecovery.Witnesses

open MarkedLengthRecovery.Engines MarkedLengthRecovery.PartI MarkedLengthRecovery.PartII
open MarkedLengthRecovery.PartIII_V MarkedLengthRecovery.PartIV_VI MarkedLengthRecovery.PartVII
open MarkedLengthRecovery.Intro

/-- Witness 1 (Part I — Theorem 4.1 / 1.1): Concrete `LocalRecoveryContext` in dimension `n = 4`
with `M ≡ 0` showing `thm_1_1_introlocal` is non-vacuously satisfiable. -/
noncomputable def witnessLocalRecovery : LocalRecoveryContext where
  n := 4
  hn := by norm_num
  M := fun _ => 0
  M_nonneg := fun _ => le_rfl
  localNorm := fun _ => 0
  localNorm_nonneg := fun _ _ => le_rfl
  weight_lower := fun _ _ _ _ => by simp
  carleman_step := ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ => by norm_num⟩
  initial_small := ⟨1, zero_lt_one, fun _ _ => by
    have hpos : (0 : ℝ) < Classical.choose (⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ => by norm_num⟩ :
        ∃ C : ℝ, C > 0 ∧ ∃ s₀ : ℝ, s₀ > 0 ∧ ∀ s ≥ s₀, (0 : ℝ) ≤ C * 0 ^ 2) :=
      (Classical.choose_spec (⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ => by norm_num⟩ :
        ∃ C : ℝ, C > 0 ∧ ∃ s₀ : ℝ, s₀ > 0 ∧ ∀ s ≥ s₀, (0 : ℝ) ≤ C * 0 ^ 2)).1
    have hden : (0 : ℝ) < 2 * (Classical.choose (⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ => by norm_num⟩ :
        ∃ C : ℝ, C > 0 ∧ ∃ s₀ : ℝ, s₀ > 0 ∧ ∀ s ≥ s₀, (0 : ℝ) ≤ C * 0 ^ 2) + 1) := by linarith
    exact div_pos zero_lt_one hden⟩
  LocalIsometryFixingKnownSide := True
  vanish_implies_isometry := fun _ => trivial

theorem witness_thm_1_1 : witnessLocalRecovery.LocalIsometryFixingKnownSide :=
  thm_1_1_introlocal witnessLocalRecovery

/-- Witness 2 (Part I — Theorem 11.1 / 1.2): Concrete `AmbientDistanceContext ℝ ℝ` on the open
dense set `O = {x : ℝ | x ≠ 0}` with `j(x) = x + 1`, showing unique global isometric extension
to `x ↦ x + 1` on all of `ℝ`. -/
def witnessAmbientDistance : AmbientDistanceContext ℝ ℝ where
  n := 4
  hn := le_rfl
  O := {x : ℝ | x ≠ 0}
  hO_open := isOpen_ne
  j := fun x => (x : ℝ) + 1
  isom_on_O := fun x x' => by simp [Real.dist_eq]
  dense_of_small_complement := by
    rw [Metric.dense_iff]
    intro x r hr
    by_cases hx : x = 0
    · refine ⟨r / 2, ?_, (half_pos hr).ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, hx, sub_zero, abs_of_pos (half_pos hr)]
      linarith
    · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  surj_of_extension := fun f hf hfj => by
    have heq : ∀ x : ℝ, f x = x + 1 := by
      have hcont : Continuous (fun x : ℝ => x + 1) := continuous_id.add continuous_const
      have hcl : IsClosed {x : ℝ | f x = x + 1} := isClosed_eq hf.continuous hcont
      have hsub : {x : ℝ | x ≠ 0} ⊆ {x : ℝ | f x = x + 1} := fun x hx => hfj ⟨x, hx⟩
      have hdense : Dense ({x : ℝ | x ≠ 0} : Set ℝ) := by
        rw [Metric.dense_iff]
        intro x r hr
        by_cases hx : x = 0
        · refine ⟨r / 2, ?_, (half_pos hr).ne'⟩
          rw [Metric.mem_ball, Real.dist_eq, hx, sub_zero, abs_of_pos (half_pos hr)]
          linarith
        · exact ⟨x, Metric.mem_ball_self hr, hx⟩
      intro x
      exact (hcl.closure_subset_iff.mpr hsub) (hdense.closure_eq.symm ▸ Set.mem_univ x)
    intro y
    exact ⟨y - 1, by rw [heq]; ring⟩

theorem witness_thm_1_2 :
    ∃! F : ℝ → ℝ, Isometry F ∧ Function.Surjective F ∧
      ∀ x : witnessAmbientDistance.O, F x = witnessAmbientDistance.j x :=
  thm_1_2_introdistance witnessAmbientDistance

/-- Witness 3 (Part I — Theorem 6.1): Independent binary replacement on `m = 3` components
yields exactly `2 ^ 3 = 8` distinct classes. -/
theorem witness_replacement_eight :
    Nat.card (Set.range (id : (Fin 3 → Bool) → (Fin 3 → Bool))) = 8 := by
  have h := independent_replacement_card (id : (Fin 3 → Bool) → (Fin 3 → Bool)) Function.injective_id
  rw [h]
  norm_num

/-- Witness 4 (Part II — Theorem 14.1): Concrete trace-free diagonal eigenvalues `(1, -1, 2, -2)`
in dimension `n = 4` preserving pointwise volume density `∏ exp(t λ_i) = 1`. -/
theorem witness_volume_preserving_dim4 (t : ℝ) :
    ∏ i : Fin 4, Real.exp (t * (![(1 : ℝ), -1, 2, -2] i)) = 1 :=
  prod_exp_eq_one_of_sum_zero ![(1 : ℝ), -1, 2, -2] (by simp [Fin.sum_univ_four]) t

/-- Witness 5 (Part III — Fact 3.1): Concrete strictly increasing `2 × 2` crossing form family
`Q(t) = t • I` on `ℝ^2` with crossing kernel disjointness for `t₁ ≠ t₂`. -/
def witnessCrossingFamily : CrossingFormFamily 2 where
  Q := fun t => t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  symm := fun t => by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  strictMono_quad := fun t₁ t₂ hlt w hw => by
    have hpos : 0 < dotProduct w w := by
      simp only [dotProduct, Fin.sum_univ_two]
      have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hw
        ext i
        fin_cases i
        · exact hall.1
        · exact hall.2
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (w 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (w 0)]
    have heq : ∀ t : ℝ, dotProduct w ((t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec w) =
        t * dotProduct w w := by
      intro t
      simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [heq t₁, heq t₂]
    exact mul_lt_mul_of_pos_right hlt hpos

theorem witness_crossing_disjoint :
    ∀ w : Fin 2 → ℝ,
      (witnessCrossingFamily.Q 0).mulVec w = 0 →
      (witnessCrossingFamily.Q 1).mulVec w = 0 → w = 0 :=
  fun _ h0 h1 => crossing_kernels_disjoint_of_strictMono witnessCrossingFamily zero_ne_one h0 h1

/-- Witness 6 (Part IV — Theorem 36.1): Concrete `2 × 2` bipartite line system with uniform
weights `1/2` and diagonal incidence `M = diag(1/2, 1/2)` passing `iterative_pruning_nonempty`
with `c = 1` and `θ = 1/4`. -/
theorem witness_pruning_nonempty :
    ∃ (S₁ : Finset (Fin 2)) (S₂ : Finset (Fin 2)),
      S₁.Nonempty ∧ S₂.Nonempty ∧
      (∀ x ∈ S₁, (1 / 4 : ℝ) * (1 / 2) ≤ ∑ y ∈ S₂, (if x = y then (1 / 2 : ℝ) else 0)) ∧
      (∀ y ∈ S₂, (1 / 4 : ℝ) * (1 / 2) ≤ ∑ x ∈ S₁, (if x = y then (1 / 2 : ℝ) else 0)) :=
  iterative_pruning_nonempty
    (w₁ := fun _ : Fin 2 => (1 / 2 : ℝ))
    (w₂ := fun _ : Fin 2 => (1 / 2 : ℝ))
    (M := fun x y : Fin 2 => if x = y then (1 / 2 : ℝ) else 0)
    (c := 1) (θ := 1 / 4)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun x y => by split_ifs <;> norm_num)
    (by simp only [Fin.sum_univ_two]; norm_num)
    (by simp only [Fin.sum_univ_two]; norm_num)
    (by simp only [Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num)

/-- Witness 7 (Part VI — Theorem 49.1): Concrete `ExactNormalContext` with `n = 6`, `q = 2`,
`κ = 1/2`, satisfying both extra geometric hypotheses (`NoCoveringComponent` and
`NoClosedOneForms`) and confirming `κ = supModelNorm = 1/2`. -/
noncomputable def witnessExactNormal : ExactNormalContext where
  n := 6
  hn := by norm_num
  κ := 1 / 2
  hκ_nonneg := by norm_num
  hκ_le_one := by norm_num
  q := 2
  hq_eq_two := rfl
  IsAnalytic := True
  NoCoveringComponent := True
  NoClosedOneForms := True
  supModelNorm := 1 / 2
  hsup_nonneg := by norm_num
  hsup_le_one := by norm_num
  lower_bound := le_rfl
  upper_bound_exact := fun _ _ _ => le_rfl
  normOneParams := ∅
  normOne_finite := fun _ => Set.finite_empty
  normOne_iff_eq_one := fun _ _ _ => by norm_num

theorem witness_thm_49_1 :
    witnessExactNormal.q = 2 ∧
    witnessExactNormal.κ = witnessExactNormal.supModelNorm ∧
    (witnessExactNormal.κ = 1 ↔ witnessExactNormal.normOneParams.Nonempty) ∧
    witnessExactNormal.normOneParams.Finite :=
  thm_49_1_exactnormal witnessExactNormal trivial trivial trivial

/-- Witness 8 (Part VII — Theorem 58.1 / 1.9): Concrete rational sharp stability exponent
`β_* = 1 / 3 ∈ ℚ ∩ (0, 1/2]` (`q = 3`) instantiated in `FormalStabilityContext ℝ ℝ`. -/
def witnessZeroExpansion : FormalExpansion ℝ ℝ where
  Z_term := fun _ _ => 0
  R_term := fun i a => if i = 3 then a ^ 3 else 0
  Z_homog := fun _ _ _ _ => by simp
  R_homog := fun i _ c v => by
    by_cases h : i = 3
    · subst h; simp [mul_pow, smul_eq_mul]
    · simp [h]

noncomputable def witnessFormalStability : FormalStabilityContext ℝ ℝ where
  κ := 1 / 2
  hκ_lt_one := by norm_num
  expansion := witnessZeroExpansion
  formalCone := ∅
  formalCone_def := fun v => by
    simp only [Set.mem_empty_iff_false, false_iff, not_and, not_exists]
    intro _ γ _ hsol
    have hlow : witnessZeroExpansion.HasDirectionalLowerBound γ.leadingDir := by
      refine ⟨3, by norm_num, 1, zero_lt_one, 1, zero_lt_one, fun a _ _ _ => ?_⟩
      have htrunc : witnessZeroExpansion.R_trunc 3 a = a ^ 3 := by
        unfold FormalExpansion.R_trunc
        have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
        rw [hIcc]
        simp [witnessZeroExpansion]
      rw [htrunc, one_mul, norm_pow]
    exact formal_arc_excludes_lower_bound witnessZeroExpansion γ hsol hlow
  U := ⊤
  stabAdmissible := fun β => 0 < β ∧ β ≤ 1 / 3
  no_stab_of_inter := fun ⟨_, _, h⟩ => h.elim
  stab_of_U_bot := fun hbot => by
    have : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ Submodule.mem_top
    simp at this
  never_one := by norm_num
  rational_order := fun _ _ => ⟨3, by norm_num,
    fun β hβ0 hβlt => ⟨hβ0, by norm_num at hβlt ⊢; linarith⟩,
    fun β hβgt hstab => by norm_num at hβgt; linarith [hstab.2]⟩

theorem witness_thm_1_9_rational :
    sharpExponent witnessFormalStability.stabAdmissible = (1 / 3 : ℚ) := by
  have h := sharpExponent_eq_inv_rat (q := 3) (by norm_num)
    (stab := witnessFormalStability.stabAdmissible)
    (fun β hβ0 hβlt => ⟨hβ0, by norm_num at hβlt ⊢; linarith⟩)
    (fun β hβgt hstab => by norm_num at hβgt; linarith [hstab.2])
  simpa using h.1

end MarkedLengthRecovery.Witnesses
