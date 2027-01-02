-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Parts.PartI_LocalRecovery
public import MarkedLengthRecovery.Parts.PartII_Families
public import MarkedLengthRecovery.Parts.PartIII_V_Partners
public import MarkedLengthRecovery.Parts.PartIV_VI_Transfer
public import MarkedLengthRecovery.Parts.PartVII_Stability

/-!
# Introductory Main Theorems 1.1–1.9 of Paper 366-BA

Proves all 9 introductory theorems directly by combining the body theorems
exactly as specified in Section 1.5 ("Organization") of the published paper:
- Theorem 1.1 (`thm:introlocal`) = Theorem 4.1 (`twopositive`)
- Theorem 1.2 (`thm:introdistance`) = Theorem 11.1 (`ambientdistances`)
- Theorem 1.3 (`thm:introcomponents`) = Theorems 6.1 + 8.1 + 9.1
- Theorem 1.4 (`thm:introonefunction`) = Theorem 13.1(3) (`localconformal`)
- Theorem 1.5 (`thm:introcountable`) = Theorems 21.1 + 22.1
- Theorem 1.6 (`thm:intropartners`) = Theorems 24.1 + 25.1 + 32.1
- Theorem 1.7 (`thm:introcompact`) = Theorem 34.1 (`compactcriterion`)
- Theorem 1.8 (`thm:intropairs`) = Theorem 41.1 (`pairdimension`)
- Theorem 1.9 (`thm:introstability`) = Theorems 56.1 + 58.1
-/

@[expose] public section

namespace MarkedLengthRecovery.Intro

open MarkedLengthRecovery.PartI
open MarkedLengthRecovery.PartII
open MarkedLengthRecovery.PartIII_V
open MarkedLengthRecovery.PartIV_VI
open MarkedLengthRecovery.PartVII

/-- Theorem 1.1 (`thm:introlocal`, A convex two-plane suffices): deduced from Theorem 4.1. -/
theorem thm_1_1_introlocal (ctx : LocalRecoveryContext) :
    ctx.LocalIsometryFixingKnownSide :=
  thm_4_1_twopositive ctx

/-- Theorem 1.2 (`thm:introdistance`, Distances on an open set): deduced from Theorem 11.1. -/
theorem thm_1_2_introdistance {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y]
    (ctx : AmbientDistanceContext X Y) :
    ∃! F : X → Y, Isometry F ∧ Function.Surjective F ∧ ∀ x : ctx.O, F x = ctx.j x :=
  thm_11_1_ambientdistances ctx

/-- Theorem 1.3 (`thm:introcomponents`, Components away from the flat set): combines
Theorem 6.1 (`componentreplacement`), Theorem 8.1 (`isolatedend`), and Theorem 9.1 (`enddimension`). -/
theorem thm_1_3_introcomponents (ctx : ComponentVisualContext) :
    Nat.card (Set.range ctx.replaceChoice) = 2 ^ ctx.numComponents ∧
    (∀ x ∈ ctx.idealSet, ¬ ∃ r > 0, ∀ y ∈ ctx.idealSet, dist x y < r → y = x) ∧
    (0 < ctx.s_n ∧ ENNReal.ofReal ctx.s_n ≤ dimH ctx.idealSet) :=
  ⟨thm_6_1_componentreplacement ctx,
   thm_8_1_isolatedend ctx,
   thm_9_1_enddimension ctx⟩

/-- Theorem 1.4 (`thm:introonefunction`, One function for a whole family): deduced from Theorem 13.1. -/
theorem thm_1_4_introonefunction {FuncSpace : Type*} [TopologicalSpace FuncSpace]
    [BaireSpace FuncSpace] (ctx : BairePerturbationContext FuncSpace) :
    {f : FuncSpace | ctx.AllRigidFor f} ∈ residual FuncSpace :=
  thm_13_1_localconformal ctx

/-- Theorem 1.5 (`thm:introcountable`, At most countably many exceptions): combines
Theorem 21.1 (`scalarlengths`) and Theorem 22.1 (`lengthseparation`), preserving that `g = g₀`
may remain exceptional. -/
theorem thm_1_5_introcountable {Param Target Spec : Type*}
    [MetricSpace Param] [SecondCountableTopology Param]
    [TopologicalSpace Target] [SecondCountableTopology Target]
    [MetricSpace Spec]
    (ctxFam : RigidFamilyContext Param Target)
    (ctxSep : LengthSeparationContext Param Spec) :
    ctxFam.ConstraintsPreserved ∧
    (Prod.fst '' ctxFam.exceptionalPairs).Countable ∧
    ctxFam.HolderBelowAlpha ∧
    (∀ D : Set Param, dimH (ctxSep.logLength '' D) = ENNReal.ofReal ctxSep.α⁻¹ * dimH D) := by
  have h21 := thm_21_1_scalarlengths ctxFam
  have h22 := thm_22_1_lengthseparation ctxSep
  exact ⟨h21.1, h21.2.1, h21.2.2.2, h22.2.2⟩

/-- Theorem 1.6 (`thm:intropartners`, Bounds for linearized partners): combines
Theorem 24.1 (`partnerpower`), Theorem 25.1 (`equatortransfer`), and Theorem 32.1 (`oddcorank`). -/
theorem thm_1_6_intropartners (ctx : LinearizedPartnerContext) :
    (ctx.IsAnalyticNonIsometric → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ C' > 0, ∃ ε > 0, ∀ R : ℝ, 2 ≤ R → (ctx.D δ R : ℝ) ≤ C' * R ^ ((ctx.n : ℝ) - ε)) ∧
    (ctx.n % 4 = 2 → ctx.q ≤ 2 → ctx.FiniteDimPartners) := by
  refine ⟨fun han δ hδ0 hδ1 => thm_24_1_partnerpower ctx han hδ0 hδ1, fun hmod hq => ?_⟩
  exact thm_25_1_equatortransfer ctx (thm_32_1_oddcorank ctx hmod hq).2

/-- Theorem 1.7 (`thm:introcompact`, When the transfer is compact): deduced from Theorem 34.1. -/
theorem thm_1_7_introcompact (ctx : LinearizedPartnerContext) :
    (ctx.HasClosedLineSystem → ¬ ctx.TransferIsCompact) ∧
    (ctx.IsAnalyticNonIsometric → ¬ ctx.HasClosedLineSystem →
      ctx.TransferIsCompact ∧ ctx.HasSobolevGain) :=
  thm_34_1_compactcriterion ctx

/-- Theorem 1.8 (`thm:intropairs`, Pairs with compact transfer): deduced from Theorem 41.1
(`pairdimension`, with `b = 0` or general `b ≤ d₀`). -/
theorem thm_1_8_intropairs {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) :
    ctx.κ < 1 ∧
    ∃ (f : ℕ → (Fin (ctx.d₀ - ctx.b) → ℝ) → Spec) (A : ℕ → Set (Fin (ctx.d₀ - ctx.b) → ℝ)),
      (∀ k, ∃ L : NNReal, LipschitzOnWith L (f k) (A k)) ∧
      ctx.spectraSet ⊆ ⋃ k : ℕ, f k '' A k :=
  thm_41_1_pairdimension ctx

/-- Theorem 1.9 (`thm:introstability`, The best power near a pair): combines
Theorem 56.1 (`formalmeasurements`) and Theorem 58.1 (`sharpdiscrepancy`). -/
theorem thm_1_9_introstability {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ctx : FormalStabilityContext V W)
    (hmono : ∀ ⦃β₁ β₂ : ℝ⦄, 0 < β₁ → β₁ ≤ β₂ → ctx.stabAdmissible β₂ → ctx.stabAdmissible β₁) :
    (sharpExponent ctx.stabAdmissible = 0 ∨
     sharpExponent ctx.stabAdmissible = 1 ∨
     ∃ r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1 / 2 ∧ sharpExponent ctx.stabAdmissible = (r : ℝ)) ∧
    ¬ ctx.stabAdmissible 1 ∧
    ∀ k : ℕ,
      (∃ Λ : V →ₗ[ℝ] (Fin k → ℝ), ∀ v ∈ LinearMap.ker Λ, v ∉ ctx.formalCone) ↔
      (∃ L : Submodule ℝ V, (∀ v ∈ L, v ∉ ctx.formalCone) ∧
        Module.finrank ℝ V ≤ Module.finrank ℝ L + k) := by
  have h58 := thm_58_1_sharpdiscrepancy ctx hmono
  exact ⟨h58.1, h58.2, fun k => thm_56_1_formalmeasurements k⟩

end MarkedLengthRecovery.Intro
