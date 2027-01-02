-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Standalone Challenge Statements

Standalone definitions and 71 compared theorem statements for
*The Burns-Katok (1985) Conjecture Holds for All but Countably Many Metrics
in Explicit Families* (version 2). Imports Mathlib only. See `README.md`,
`WHAT_TO_READ.md`, and `CLAIM_MAP.tsv` for exact scope and explicit hypotheses.
-/

@[expose] public section

open Filter Topology

namespace MarkedLengthRecovery
def BinarySeq : Type := ℕ → Bool
noncomputable def firstDiff (a b : BinarySeq) : ℕ :=
  open Classical in
  if h : ∃ n, a n ≠ b n then Nat.find h else 0
noncomputable def binaryDist (T : ℝ) (a b : BinarySeq) : ℝ :=
  open Classical in
  if a = b then 0 else Real.exp (-T * (firstDiff a b : ℝ))
structure CrossingFormFamily (d : ℕ) where
  Q : ℝ → Matrix (Fin d) (Fin d) ℝ
  symm : ∀ t, (Q t).IsSymm
  strictMono_quad : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ < t₂ → ∀ w : Fin d → ℝ, w ≠ 0 →
    dotProduct w ((Q t₁).mulVec w) < dotProduct w ((Q t₂).mulVec w)
structure FormalExpansion (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  Z_term : ℕ → V → V
  R_term : ℕ → V → W
  Z_homog : ∀ i ≥ 2, ∀ (c : ℝ) (v : V), Z_term i (c • v) = c ^ i • Z_term i v
  R_homog : ∀ i ≥ 2, ∀ (c : ℝ) (v : V), R_term i (c • v) = c ^ i • R_term i v
def FormalExpansion.Z_trunc {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (l : ℕ) (a : V) : V :=
  a + ∑ i ∈ Finset.Icc 2 l, F.Z_term i a
def FormalExpansion.R_trunc {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (l : ℕ) (a : V) : W :=
  ∑ i ∈ Finset.Icc 2 l, F.R_term i a
structure FormalArc (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  order : ℕ
  order_pos : 1 ≤ order
  coeff : ℕ → V
  coeff_lt_zero : ∀ k < order, coeff k = 0
  leading_unit : ‖coeff order‖ = 1
def FormalArc.leadingDir {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : FormalArc V) : V :=
  γ.coeff γ.order
def FormalArc.evalTrunc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : FormalArc V) (N : ℕ) (t : ℝ) : V :=
  ∑ k ∈ Finset.Icc γ.order N, t ^ k • γ.coeff k
def FormalExpansion.IsFormalSolution {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (γ : FormalArc V) : Prop :=
  ∀ l ≥ 2, ∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, |t| < t₀ →
    ‖F.R_trunc l (γ.evalTrunc (l * γ.order + 1) t)‖ ≤ C * |t| ^ (l * γ.order + 1)
def FormalExpansion.HasDirectionalLowerBound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (v : V) : Prop :=
  ∃ l ≥ 2, ∃ c > 0, ∃ ε > 0, ∀ a : V, 0 < ‖a‖ → ‖a‖ < ε →
    ‖(‖a‖⁻¹ • a) - v‖ < ε → c * ‖a‖ ^ l ≤ ‖F.R_trunc l a‖
def AdmissibleExponent (stab : ℝ → Prop) (β : ℝ) : Prop :=
  0 < β ∧ stab β
noncomputable def sharpExponent (stab : ℝ → Prop) : ℝ :=
  open Classical in
  if ∃ β > 0, stab β then sSup {β : ℝ | 0 < β ∧ stab β} else 0
structure LocalRecoveryContext where
  n : ℕ
  hn : 3 ≤ n
  M : ℝ → ℝ
  M_nonneg : ∀ s, 0 ≤ M s
  localNorm : ℝ → ℝ
  localNorm_nonneg : ∀ δ > 0, 0 ≤ localNorm δ
  weight_lower : ∀ δ > 0, ∀ s ≥ 1, Real.exp (-s * δ) * localNorm δ ≤ M s
  carleman_step : ∃ C > 0, ∃ s₀ > 0, ∀ s ≥ s₀, M s ≤ C * (M ((2 / 3 : ℝ) * s)) ^ 2
  initial_small : ∃ s₁ > 0, ∀ s ≥ s₁, M s < (1 : ℝ) / (2 * (Classical.choose carleman_step + 1))
  LocalIsometryFixingKnownSide : Prop
  vanish_implies_isometry : (∀ δ > 0, localNorm δ = 0) → LocalIsometryFixingKnownSide
structure ComponentVisualContext where
  n : ℕ
  hn : 4 ≤ n
  s_n : ℝ
  hs_n : 0 < s_n
  numComponents : ℕ
  MarkedClass : Type
  replaceChoice : (Fin numComponents → Bool) → MarkedClass
  replaceChoice_inj : Function.Injective replaceChoice
  Boundary : Type
  [boundaryMetric : MetricSpace Boundary]
  idealSet : Set Boundary
  cantorRate : ℝ
  hcantorRate : 0 < cantorRate
  BarrierMaxProperty : Prop
  barrier_holds : BarrierMaxProperty
  CantorBranchEmbedding : Prop
  cantor_holds : CantorBranchEmbedding
  no_isolated_ends : ∀ x ∈ idealSet, ¬ ∃ r > 0, ∀ y ∈ idealSet, dist x y < r → y = x
  hausdorffDimLower : ENNReal.ofReal s_n ≤ dimH idealSet
  LocalContentBound : Prop
  local_content_holds : LocalContentBound
  IntrinsicEscapePositive : Prop
  intrinsic_escape_holds : IntrinsicEscapePositive
attribute [instance] ComponentVisualContext.boundaryMetric
structure AmbientDistanceContext (X Y : Type*) [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y] where
  n : ℕ
  hn : 4 ≤ n
  O : Set X
  hO_open : IsOpen O
  j : O → Y
  isom_on_O : ∀ x x' : O, dist (j x) (j x') = dist (x : X) (x' : X)
  dense_of_small_complement : Dense O
  surj_of_extension : ∀ f : X → Y, Isometry f → (∀ x : O, f x = j x) → Function.Surjective f
structure RigidFamilyContext (Param MetricSpaceTgt : Type*)
    [TopologicalSpace Param] [TopologicalSpace MetricSpaceTgt]
    [SecondCountableTopology Param] [SecondCountableTopology MetricSpaceTgt] where
  n : ℕ
  hn : 4 ≤ n
  d₀ : ℕ
  hd₀ : 1 ≤ d₀
  α : ℝ
  hα_pos : 0 < α
  hα_lt : α < 1
  exceptionalPairs : Set (Param × MetricSpaceTgt)
  pairs_isolated : ∀ p ∈ exceptionalPairs, ∃ U : Set (Param × MetricSpaceTgt),
    IsOpen U ∧ U ∩ exceptionalPairs = {p}
  g₀_param : Param
  ConstraintsPreserved : Prop
  constraints_hold : ConstraintsPreserved
  VolumeDensityPreserved : Prop
  volume_density_holds : VolumeDensityPreserved
  HolderBelowAlpha : Prop
  holder_holds : HolderBelowAlpha
structure LinearizedPartnerContext where
  n : ℕ
  hn : 4 ≤ n
  D : ℝ → ℝ → ℕ
  κ : ℝ
  hκ_nonneg : 0 ≤ κ
  hκ_le_one : κ ≤ 1
  q : ℕ
  hq_ge : 2 ≤ q
  hq_le : q ≤ n - 1
  HasClosedLineSystem : Prop
  IsAnalyticNonIsometric : Prop
  sublevel_bound : IsAnalyticNonIsometric → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧ ∃ p : ℝ, 0 < p ∧ ∀ R : ℝ, 2 ≤ R → ∀ u : ℝ, 0 < u → u ≤ 1 →
      (D δ R : ℝ) ≤ C * (R ^ n * u ^ α + u ^ (-p) * R ^ (n - 1))
  FiniteDimPartners : Prop
  finiteDim_of_no_closed : ¬ HasClosedLineSystem → FiniteDimPartners
  no_closed_of_oddcorank : n % 4 = 2 → q ≤ 2 → ¬ HasClosedLineSystem
  TransferIsCompact : Prop
  HasSobolevGain : Prop
  noncompact_of_closed : HasClosedLineSystem → ¬ TransferIsCompact
  compact_and_gain_of_analytic_no_closed :
    IsAnalyticNonIsometric → ¬ HasClosedLineSystem → TransferIsCompact ∧ HasSobolevGain
structure ExactNormalContext where
  n : ℕ
  hn : 4 ≤ n
  κ : ℝ
  hκ_nonneg : 0 ≤ κ
  hκ_le_one : κ ≤ 1
  q : ℕ
  hq_eq_two : q = 2
  IsAnalytic : Prop
  NoCoveringComponent : Prop
  NoClosedOneForms : Prop
  supModelNorm : ℝ
  hsup_nonneg : 0 ≤ supModelNorm
  hsup_le_one : supModelNorm ≤ 1
  lower_bound : supModelNorm ≤ κ
  upper_bound_exact : IsAnalytic → NoCoveringComponent → NoClosedOneForms → κ ≤ supModelNorm
  normOneParams : Set ℝ
  normOne_finite : NoClosedOneForms → normOneParams.Finite
  normOne_iff_eq_one : IsAnalytic → NoCoveringComponent → NoClosedOneForms →
    (κ = 1 ↔ normOneParams.Nonempty)
structure FormalStabilityContext (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] where
  κ : ℝ
  hκ_lt_one : κ < 1
  expansion : FormalExpansion V W
  formalCone : Set V
  formalCone_def : ∀ v : V, v ∈ formalCone ↔
    ‖v‖ = 1 ∧ ∃ γ : FormalArc V, γ.leadingDir = v ∧ expansion.IsFormalSolution γ
  U : Submodule ℝ V
  stabAdmissible : ℝ → Prop
  no_stab_of_inter : (∃ v ∈ (U : Set V), v ∈ formalCone) → ∀ β > 0, ¬ stabAdmissible β
  stab_of_U_bot : U = ⊥ → (∀ β : ℝ, 0 < β → β < 1 → stabAdmissible β) ∧ ¬ stabAdmissible 1
  never_one : ¬ stabAdmissible 1
  rational_order : U ≠ ⊥ → (∀ v ∈ (U : Set V), v ∉ formalCone) →
    ∃ q : ℚ, (2 : ℚ) ≤ q ∧
      (∀ β : ℝ, 0 < β → β < (q : ℝ)⁻¹ → stabAdmissible β) ∧
      (∀ β : ℝ, (q : ℝ)⁻¹ < β → ¬ stabAdmissible β)
structure BairePerturbationContext (FuncSpace : Type*) [TopologicalSpace FuncSpace]
    [BaireSpace FuncSpace] where
  n : ℕ
  hn : 4 ≤ n
  avoidSet : ℕ → Set FuncSpace
  avoidSet_open : ∀ k, IsOpen (avoidSet k)
  avoidSet_dense : ∀ k, Dense (avoidSet k)
  AllRigidFor : FuncSpace → Prop
  rigid_of_mem_iInter : ∀ f ∈ ⋂ k, avoidSet k, AllRigidFor f
  A_mat : Matrix (Fin n) (Fin n) ℝ
  A_trace_zero : A_mat.trace = 0
structure LengthSeparationContext (Z Spec : Type*) [MetricSpace Z] [MetricSpace Spec] where
  d₀ : ℕ
  hd₀ : 1 ≤ d₀
  α : ℝ
  hα_pos : 0 < α
  hα_lt : α < 1
  logLength : Z → Spec
  logLength_cont : Continuous logLength
  lower_holder : ∀ z : Z, ∃ c > 0, ∃ r₀ > 0, ∀ z' : Z,
    0 < dist z' z → dist z' z < r₀ → c * (dist z' z) ^ α ≤ dist (logLength z) (logLength z')
  dimH_scaling : ∀ D : Set Z,
    dimH (logLength '' D) = ENNReal.ofReal α⁻¹ * dimH D
structure CrossingGeometryContext where
  n : ℕ
  hn : 4 ≤ n
  q : ℕ
  hq_ge : 2 ≤ q
  hq_le : q ≤ n - 1
  a : ℕ
  ha_le : a ≤ n
  D : ℝ → ℝ → ℕ
  PartnerDensityLittleO : Prop
  partner_density_holds : PartnerDensityLittleO
  EquatorAtomsProperty : Prop
  equator_atoms_holds : EquatorAtomsProperty
  PlaqueRankFormula : Prop
  plaque_rank_holds : PlaqueRankFormula
  DenseIncidenceEquiv : Prop
  dense_incidence_holds : DenseIncidenceEquiv
  StationaryRanksProperty : Prop
  stationary_ranks_holds : StationaryRanksProperty
  HypersurfaceFlowConjugacy : Prop
  hypersurface_flow_holds : q = 2 → HypersurfaceFlowConjugacy
  EquatorExponentDichotomy : Prop
  equator_exponent_holds : EquatorExponentDichotomy
  LineClustersProperty : Prop
  line_clusters_holds : q < n - 1 → LineClustersProperty
  weylCoeff : ℝ
  weylRatio : ℝ → ℝ
  weyl_upper : ∀ ε > 0, ∀ᶠ R in Filter.atTop, weylRatio R ≤ weylCoeff + ε
  weyl_lower : ∀ ε > 0, ∀ᶠ R in Filter.atTop, weylCoeff - ε ≤ weylRatio R
  meetingProb : ℝ
  MeetingProbEquiv : Prop
  meeting_prob_holds : MeetingProbEquiv
  nearMeetProb : ℝ → ℝ
  nearMeet_subpoly : ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → r ^ α ≤ nearMeetProb r
  nullityGain : ℕ
  odd_completion_bound : n - a + nullityGain ≤ q
  KernelFlagsProperty : Prop
  kernel_flags_holds : KernelFlagsProperty
structure TransferStructureContext where
  n : ℕ
  hn : 4 ≤ n
  q : ℕ
  hq_ge : 2 ≤ q
  hq_le : q ≤ n - 1
  κ : ℝ
  hκ_nonneg : 0 ≤ κ
  hκ_le_one : κ ≤ 1
  AnalyticSheetsDecomp : Prop
  analytic_sheets_holds : q = 2 → AnalyticSheetsDecomp
  TransferIsCompact : Prop
  HasNoncompactPlaque : Prop
  noncompact_of_plaque : HasNoncompactPlaque → ¬ TransferIsCompact
  HasTransverseNormals : Prop
  noncompact_of_transverse : HasTransverseNormals → ¬ TransferIsCompact
  modelNorm : ℝ → ℝ
  modelNorm_cont : Continuous modelNorm
  modelNorm_le_kappa : ∀ τ : ℝ, modelNorm τ ≤ κ
  quarticMax : ℝ
  quartic_upper : κ ≤ quarticMax
  quartic_le_one : quarticMax ≤ 1
  NoClosedOneForms : Prop
  power_decay_case : NoClosedOneForms →
    ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ ∀ τ : ℝ, modelNorm τ ≤ C * (1 + |τ|) ^ (-β)
  twistMax : ℝ
  normal_twists_eq : (∀ τ, modelNorm τ ≤ twistMax) ∧ twistMax ≤ κ
structure PairModuliContext (V W Spec : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec] where
  κ : ℝ
  hκ_lt_one : κ < 1
  d₀ : ℕ
  b : ℕ
  hb_le : b ≤ d₀
  spectraSet : Set Spec
  lipCover : ℕ → (Fin (d₀ - b) → ℝ) → Spec
  lipDom : ℕ → Set (Fin (d₀ - b) → ℝ)
  lip_isLip : ∀ k, ∃ L : NNReal, LipschitzOnWith L (lipCover k) (lipDom k)
  spectra_covered : spectraSet ⊆ ⋃ k : ℕ, lipCover k '' lipDom k
  RoughDimBound : Prop
  rough_dim_holds : κ < 1 → RoughDimBound
  AnchoredStabilityHolds : Prop
  anchored_stability_holds : κ < 1 → AnchoredStabilityHolds
  radicalDim : ℕ
  radSpectra : Set Spec
  radCover : ℕ → (Fin radicalDim → ℝ) → Spec
  radDom : ℕ → Set (Fin radicalDim → ℝ)
  rad_covered : radSpectra ⊆ ⋃ k : ℕ, radCover k '' radDom k
  expansion : FormalExpansion V W
  formalRadicalLocus : Set V
  formalRadical_def : ∀ v : V, v ∈ formalRadicalLocus ↔
    ‖v‖ = 1 ∧ ∃ γ : FormalArc V, γ.leadingDir = v ∧ expansion.IsFormalSolution γ
  formalRadSpectra : Set Spec
  formalRad_zero_cover : formalRadicalLocus = ∅ →
    ∃ (f : ℕ → (Fin 0 → ℝ) → Spec) (A : ℕ → Set (Fin 0 → ℝ)),
      formalRadSpectra ⊆ ⋃ k : ℕ, f k '' A k
end MarkedLengthRecovery

namespace MarkedLengthRecovery.Engines
theorem carleman_scale_iteration {M : ℝ → ℝ} {C α r s₀ : ℝ}
    (hC : 0 < C) (hα0 : 0 < α) (hα1 : α < 1) (_hr0 : 0 ≤ r) (hs₀ : 0 ≤ s₀)
    (hM_nonneg : ∀ s, 0 ≤ M s)
    (hstep : ∀ s ≥ s₀, M s ≤ C * (M (α * s)) ^ 2)
    (hbound : ∀ s ≥ s₀, C * M s ≤ r) :
    ∀ k : ℕ, ∀ s : ℝ, α⁻¹ ^ k * s₀ ≤ s → C * M s ≤ r ^ (2 ^ k) := by sorry
theorem carleman_exp_weight_vanish {M : ℝ → ℝ} {C α r s₀ δ u : ℝ}
    (hC : 0 < C) (hα_half : (1 / 2 : ℝ) < α) (hα1 : α < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hs₀ : 0 < s₀) (hδ : 0 < δ) (hu0 : 0 ≤ u)
    (hM_nonneg : ∀ s, 0 ≤ M s)
    (hstep : ∀ s ≥ s₀, M s ≤ C * (M (α * s)) ^ 2)
    (hbound : ∀ s ≥ s₀, C * M s ≤ r)
    (hweight : ∀ s ≥ s₀, Real.exp (-s * δ) * u ≤ M s) :
    u = 0 := by sorry
theorem carleman_exp_rate_amplify {M : ℝ → ℝ} {C B α p lam δ s₀ : ℝ} {m : ℕ}
    (hC : 0 < C) (hB : 0 < B) (_hα : 0 < α) (hp : 0 < p) (_hδ : 0 < δ)
    (hstep : ∀ s ≥ s₀, M s ≤ C * s ^ m * (M (α * s)) ^ p)
    (hdecay : ∀ s ≥ s₀, M s ≤ B * Real.exp (-lam * s))
    (hM_nonneg : ∀ s, 0 ≤ M s)
    (s : ℝ) (hs : s ≥ s₀) (hαs : α * s ≥ s₀)
    (hs_nonneg : 0 ≤ s)
    (hdom : C * s ^ m * B ^ p ≤ Real.exp (δ * s)) :
    M s ≤ Real.exp (-(p * α * lam - δ) * s) := by sorry
theorem symm_bilinear_eq_zero_of_quad_eq_zero_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x y, B x y = B y x)
    {v₀ : E} {r : ℝ} (hr : 0 < r)
    (hvan : ∀ v ∈ Metric.ball v₀ r, B v v = 0) :
    ∀ x y : E, B x y = 0 := by sorry
theorem frozen_symbol_potential_reduction {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P₀₀ : ℝ) (b : E →ₗ[ℝ] ℝ) (κ : ℝ) (hκ : κ ≠ 0) :
    ∃ (w₀ : ℝ) (w' : E →ₗ[ℝ] ℝ),
      P₀₀ - κ * w₀ = 0 ∧ ∀ ω : E, b ω - κ * w' ω = 0 := by sorry
theorem independent_replacement_card {m : ℕ} {α : Type*}
    (f : (Fin m → Bool) → α) (hf : Function.Injective f) :
    Nat.card (Set.range f) = 2 ^ m := by sorry
theorem unique_isometry_extension_dense {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y]
    {O : Set X} (hO : Dense O) (j : O → Y)
    (hj : Isometry j) :
    ∃! F : X → Y, Isometry F ∧ ∀ x : O, F x = j x := by sorry
theorem escape_path_unbounded {X : Type*} {f : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {x : ℕ → X} (hstep : ∀ n, f (x n) + δ ≤ f (x (n + 1))) :
    ∀ B : ℝ, ∃ n : ℕ, B < f (x n) := by sorry
theorem binary_cantor_no_isolated_points {T : ℝ} (hT : 0 < T) :
    ∀ a : BinarySeq, ∀ r > 0, ∃ b : BinarySeq, b ≠ a ∧ binaryDist T a b < r := by sorry
theorem binary_cantor_uncountable : ¬ Set.Countable (Set.univ : Set BinarySeq) := by sorry
theorem residual_of_countable_open_dense {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U : ℕ → Set X} (hopen : ∀ n, IsOpen (U n)) (hdense : ∀ n, Dense (U n)) :
    (⋂ n, U n) ∈ residual X := by sorry
theorem prod_exp_eq_one_of_sum_zero {n : ℕ} (lam : Fin n → ℝ)
    (htr : ∑ i : Fin n, lam i = 0) (t : ℝ) :
    ∏ i : Fin n, Real.exp (t * lam i) = 1 := by sorry
theorem countable_of_isolated_in_secondCountable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {S : Set X}
    (hiso : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ U ∩ S = {x}) :
    S.Countable := by sorry
theorem countable_image_of_isolated_pairs {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    {E : Set (Param × Target)}
    (hiso : ∀ p ∈ E, ∃ U : Set (Param × Target), IsOpen U ∧ U ∩ E = {p}) :
    (Prod.fst '' E).Countable := by sorry
theorem finite_inter_compact_of_closed_isolated {X : Type*} [TopologicalSpace X]
    {E K : Set X} (hK : IsCompact K) (hEK_closed : IsClosed (E ∩ K))
    (hiso : ∀ x ∈ E, ∃ U : Set X, IsOpen U ∧ U ∩ E = {x}) :
    (E ∩ K).Finite := by sorry
theorem lower_holder_ratio_tendsto_top {Z : Type*} [MetricSpace Z]
    {d_len : Z → Z → ℝ} {z : Z} {α β c r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) (hαβ : α < β)
    (hsep : ∀ z' : Z, 0 < dist z' z → dist z' z < r₀ → c * (dist z' z) ^ α ≤ d_len z z') :
    Tendsto (fun z' => d_len z z' / (dist z' z) ^ β) (𝓝[≠] z) atTop := by sorry
theorem finite_fiber_on_compact_of_local_sep {Z Y : Type*} [MetricSpace Z]
    [TopologicalSpace Y] [T1Space Y]
    {f : Z → Y} {K : Set Z} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hsep : ∀ z ∈ K, ∃ r > 0, ∀ z' ∈ K, 0 < dist z' z → dist z' z < r → f z' ≠ f z)
    (y : Y) :
    (K ∩ f ⁻¹' {y}).Finite := by sorry
theorem lacunary_scale_split {b α δ : ℝ} {N : ℕ}
    (hb : 1 < b) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hlo : b ^ (-(N : ℝ)) ≤ δ) (hhi : δ ≤ b ^ (-((N : ℝ) - 1))) :
    b ^ ((1 - α) * (N : ℝ)) * δ + b ^ (-α * (N : ℝ)) ≤ (b ^ (1 - α) + 1) * δ ^ α := by sorry
theorem dimH_image_eq_inv_mul_of_biHolder {Z Spec : Type*} [MetricSpace Z] [MetricSpace Spec]
    {f : Z → Spec} {D : Set Z} {α : ℝ} (hα : 0 < α)
    (hupper : ∀ β : NNReal, 0 < (β : ℝ) → (β : ℝ) < α → ∃ C : NNReal, HolderOnWith C β f D)
    (hlower : ∃ c : NNReal, 0 < (c : ℝ) ∧ ∀ x ∈ D, ∀ y ∈ D,
      (c : ℝ) * (dist x y) ^ α ≤ dist (f x) (f y)) :
    dimH (f '' D) = ENNReal.ofReal α⁻¹ * dimH D := by sorry
theorem crossing_kernels_disjoint_of_strictMono {d : ℕ} (F : CrossingFormFamily d)
    {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) {w : Fin d → ℝ}
    (h1 : (F.Q t₁).mulVec w = 0) (h2 : (F.Q t₂).mulVec w = 0) :
    w = 0 := by sorry
theorem crossing_time_unique_of_vec {d : ℕ} (F : CrossingFormFamily d)
    {w : Fin d → ℝ} (hw : w ≠ 0) {t₁ t₂ : ℝ}
    (h1 : dotProduct w ((F.Q t₁).mulVec w) = 0)
    (h2 : dotProduct w ((F.Q t₂).mulVec w) = 0) :
    t₁ = t₂ := by sorry
theorem crossing_kernel_antipodal {d : ℕ}
    {Q_pos Q_neg : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hanti : ∀ t, Q_neg t = -(Q_pos (-t))) (t : ℝ) (w : Fin d → ℝ) :
    (Q_neg t).mulVec w = 0 ↔ (Q_pos (-t)).mulVec w = 0 := by sorry
theorem partner_power_optimize {n : ℕ} (hn : 1 ≤ n) {D : ℝ → ℝ} {C α p : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hp : 0 < p)
    (hbound : ∀ R : ℝ, 2 ≤ R → ∀ u : ℝ, 0 < u → u ≤ 1 →
      D R ≤ C * (R ^ n * u ^ α + u ^ (-p) * R ^ (n - 1))) :
    ∃ C' > 0, ∃ ε > 0, ∀ R : ℝ, 2 ≤ R → D R ≤ C' * R ^ ((n : ℝ) - ε) := by sorry
theorem oddcorank_equator_mod_four {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 2) :
    4 ∣ (n - 2) ∧ 2 ≤ n - 2 := by sorry
theorem meeting_powers_no_poly_upper {P : ℝ → ℝ}
    (hsub : ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → r ^ α ≤ P r) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → P r ≤ C * r ^ γ := by sorry
theorem weyl_limit_of_bounds {f : ℝ → ℝ} {L : ℝ}
    (hup : ∀ ε > 0, ∀ᶠ R in atTop, f R ≤ L + ε)
    (hlo : ∀ ε > 0, ∀ᶠ R in atTop, L - ε ≤ f R) :
    Tendsto f atTop (𝓝 L) := by sorry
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
      (∀ y ∈ S₂, θ * w₂ y ≤ ∑ x ∈ S₁, M x y) := by sorry
theorem orthogonalProjection_norm_eq_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H) [K.HasOrthogonalProjection] (x : H) :
    ‖K.starProjection x‖ = ‖x‖ ↔ x ∈ K := by sorry
theorem power_decay_norm_one_bounded {f : ℝ → ℝ} {C β : ℝ}
    (_hC : 0 < C) (hβ : 0 < β)
    (hdecay : ∀ τ : ℝ, f τ ≤ C * (1 + |τ|) ^ (-β)) :
    ∃ R : ℝ, 0 ≤ R ∧ {τ : ℝ | f τ = 1} ⊆ Set.Icc (-R) R := by sorry
theorem power_decay_strict_sup_lt_one {f : ℝ → ℝ} {C β : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hcont : Continuous f)
    (hlt : ∀ τ : ℝ, f τ < 1)
    (hdecay : ∀ τ : ℝ, f τ ≤ C * (1 + |τ|) ^ (-β)) :
    ∃ m : ℝ, m < 1 ∧ ∀ τ : ℝ, f τ ≤ m := by sorry
theorem finiteDimensional_matched_subspace_of_essNorm_lt_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K T : E →L[ℝ] F) {θ : ℝ} (hθ : θ < 1)
    (happrox : ∀ x : E, ‖K x - T x‖ ≤ θ * ‖x‖)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (W : Submodule ℝ E) (hmatch : ∀ x ∈ W, ‖x‖ ≤ ‖K x‖) :
    FiniteDimensional ℝ W ∧
      Module.finrank ℝ W ≤ Module.finrank ℝ (LinearMap.range T.toLinearMap) := by sorry
theorem local_isolation_of_formal_lower_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) {l : ℕ} {c C : ℝ} (_hc : 0 < c) (hC : 0 < C)
    {a : V} (ha_small : ‖a‖ < c / C)
    (hlo : c * ‖a‖ ^ l ≤ ‖F.R_trunc l a‖)
    (hhi : ‖F.R_trunc l a‖ ≤ C * ‖a‖ ^ (l + 1)) :
    a = 0 := by sorry
theorem formal_arc_trunc_tail_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : FormalArc V) (N : ℕ) (hN : γ.order ≤ N) :
    ∃ K ≥ 0, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖γ.evalTrunc N t - t ^ γ.order • γ.leadingDir‖ ≤ K * t ^ (γ.order + 1) := by sorry
theorem formal_arc_excludes_lower_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (γ : FormalArc V)
    (hsol : F.IsFormalSolution γ) :
    ¬ F.HasDirectionalLowerBound γ.leadingDir := by sorry
theorem exists_linear_measurements_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (k : ℕ) :
    (∃ Λ : V →ₗ[ℝ] (Fin k → ℝ), ∀ v ∈ LinearMap.ker Λ, v ∉ C) ↔
    (∃ L : Submodule ℝ V, (∀ v ∈ L, v ∉ C) ∧ Module.finrank ℝ V ≤ Module.finrank ℝ L + k) := by sorry
theorem sharpExponent_eq_inv_rat {stab : ℝ → Prop} {q : ℚ} (hq : (2 : ℚ) ≤ q)
    (hbelow : ∀ β : ℝ, 0 < β → β < (q : ℝ)⁻¹ → stab β)
    (habove : ∀ β : ℝ, (q : ℝ)⁻¹ < β → ¬ stab β) :
    sharpExponent stab = ((q⁻¹ : ℚ) : ℝ) ∧ 0 < ((q⁻¹ : ℚ) : ℝ) ∧ ((q⁻¹ : ℚ) : ℝ) ≤ 1 / 2 := by sorry
theorem countable_of_countable_union_fin0_images {α : Type*}
    {S : Set α} {f : ℕ → (Fin 0 → ℝ) → α} {A : ℕ → Set (Fin 0 → ℝ)}
    (hcov : S ⊆ ⋃ n : ℕ, f n '' A n) :
    S.Countable := by sorry
end MarkedLengthRecovery.Engines

namespace MarkedLengthRecovery.Intro
theorem thm_1_1_introlocal (ctx : LocalRecoveryContext) :
    ctx.LocalIsometryFixingKnownSide := by sorry
theorem thm_1_2_introdistance {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y]
    (ctx : AmbientDistanceContext X Y) :
    ∃! F : X → Y, Isometry F ∧ Function.Surjective F ∧ ∀ x : ctx.O, F x = ctx.j x := by sorry
theorem thm_1_3_introcomponents (ctx : ComponentVisualContext) :
    Nat.card (Set.range ctx.replaceChoice) = 2 ^ ctx.numComponents ∧
    (∀ x ∈ ctx.idealSet, ¬ ∃ r > 0, ∀ y ∈ ctx.idealSet, dist x y < r → y = x) ∧
    (0 < ctx.s_n ∧ ENNReal.ofReal ctx.s_n ≤ dimH ctx.idealSet) := by sorry
theorem thm_1_4_introonefunction {FuncSpace : Type*} [TopologicalSpace FuncSpace]
    [BaireSpace FuncSpace] (ctx : BairePerturbationContext FuncSpace) :
    {f : FuncSpace | ctx.AllRigidFor f} ∈ residual FuncSpace := by sorry
theorem thm_1_5_introcountable {Param Target Spec : Type*}
    [MetricSpace Param] [SecondCountableTopology Param]
    [TopologicalSpace Target] [SecondCountableTopology Target]
    [MetricSpace Spec]
    (ctxFam : RigidFamilyContext Param Target)
    (ctxSep : LengthSeparationContext Param Spec) :
    ctxFam.ConstraintsPreserved ∧
    (Prod.fst '' ctxFam.exceptionalPairs).Countable ∧
    ctxFam.HolderBelowAlpha ∧
    (∀ D : Set Param, dimH (ctxSep.logLength '' D) = ENNReal.ofReal ctxSep.α⁻¹ * dimH D) := by sorry
theorem thm_1_6_intropartners (ctx : LinearizedPartnerContext) :
    (ctx.IsAnalyticNonIsometric → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ C' > 0, ∃ ε > 0, ∀ R : ℝ, 2 ≤ R → (ctx.D δ R : ℝ) ≤ C' * R ^ ((ctx.n : ℝ) - ε)) ∧
    (ctx.n % 4 = 2 → ctx.q ≤ 2 → ctx.FiniteDimPartners) := by sorry
theorem thm_1_7_introcompact (ctx : LinearizedPartnerContext) :
    (ctx.HasClosedLineSystem → ¬ ctx.TransferIsCompact) ∧
    (ctx.IsAnalyticNonIsometric → ¬ ctx.HasClosedLineSystem →
      ctx.TransferIsCompact ∧ ctx.HasSobolevGain) := by sorry
theorem thm_1_8_intropairs {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) :
    ctx.κ < 1 ∧
    ∃ (f : ℕ → (Fin (ctx.d₀ - ctx.b) → ℝ) → Spec) (A : ℕ → Set (Fin (ctx.d₀ - ctx.b) → ℝ)),
      (∀ k, ∃ L : NNReal, LipschitzOnWith L (f k) (A k)) ∧
      ctx.spectraSet ⊆ ⋃ k : ℕ, f k '' A k := by sorry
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
        Module.finrank ℝ V ≤ Module.finrank ℝ L + k) := by sorry
end MarkedLengthRecovery.Intro

namespace MarkedLengthRecovery.PartI
theorem thm_4_1_twopositive (ctx : LocalRecoveryContext) :
    ctx.LocalIsometryFixingKnownSide := by sorry
theorem thm_6_1_componentreplacement (ctx : ComponentVisualContext) :
    Nat.card (Set.range ctx.replaceChoice) = 2 ^ ctx.numComponents := by sorry
theorem thm_7_1_componentbranches (ctx : ComponentVisualContext) :
    ctx.CantorBranchEmbedding ∧
    (∀ a : BinarySeq, ∀ r > 0, ∃ b : BinarySeq, b ≠ a ∧ binaryDist ctx.cantorRate a b < r) ∧
    ¬ Set.Countable (Set.univ : Set BinarySeq) := by sorry
theorem thm_11_1_ambientdistances {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y]
    (ctx : AmbientDistanceContext X Y) :
    ∃! F : X → Y, Isometry F ∧ Function.Surjective F ∧ ∀ x : ctx.O, F x = ctx.j x := by sorry
end MarkedLengthRecovery.PartI

namespace MarkedLengthRecovery.PartII
theorem thm_13_1_localconformal {FuncSpace : Type*} [TopologicalSpace FuncSpace]
    [BaireSpace FuncSpace] (ctx : BairePerturbationContext FuncSpace) :
    {f : FuncSpace | ctx.AllRigidFor f} ∈ residual FuncSpace := by sorry
theorem thm_14_1_volumedirection {FuncSpace : Type*} [TopologicalSpace FuncSpace]
    [BaireSpace FuncSpace] (ctx : BairePerturbationContext FuncSpace)
    (lam : Fin ctx.n → ℝ) (htr : ∑ i : Fin ctx.n, lam i = 0) :
    {f : FuncSpace | ctx.AllRigidFor f} ∈ residual FuncSpace ∧
    ∀ t : ℝ, ∏ i : Fin ctx.n, Real.exp (t * lam i) = 1 := by sorry
theorem thm_16_1_continuousprobes {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    (ctx : RigidFamilyContext Param Target) :
    (Prod.fst '' ctx.exceptionalPairs).Countable ∧
    (∀ K : Set (Param × Target), IsCompact K → IsClosed (ctx.exceptionalPairs ∩ K) →
      (ctx.exceptionalPairs ∩ K).Finite) ∧
    ctx.HolderBelowAlpha := by sorry
theorem thm_21_1_scalarlengths {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    (ctx : RigidFamilyContext Param Target) :
    ctx.ConstraintsPreserved ∧
    (Prod.fst '' ctx.exceptionalPairs).Countable ∧
    (∀ K : Set (Param × Target), IsCompact K → IsClosed (ctx.exceptionalPairs ∩ K) →
      (ctx.exceptionalPairs ∩ K).Finite) ∧
    ctx.HolderBelowAlpha := by sorry
theorem thm_22_1_lengthseparation {Z Spec : Type*} [MetricSpace Z] [MetricSpace Spec]
    (ctx : LengthSeparationContext Z Spec) :
    (∀ z : Z, ∀ β : ℝ, ctx.α < β →
      Tendsto (fun z' => dist (ctx.logLength z) (ctx.logLength z') / (dist z' z) ^ β)
        (𝓝[≠] z) atTop) ∧
    (∀ K : Set Z, IsCompact K → ∀ y : Spec, (K ∩ ctx.logLength ⁻¹' {y}).Finite) ∧
    (∀ D : Set Z, dimH (ctx.logLength '' D) = ENNReal.ofReal ctx.α⁻¹ * dimH D) := by sorry
end MarkedLengthRecovery.PartII

namespace MarkedLengthRecovery.PartIII_V
theorem thm_24_1_partnerpower (ctx : LinearizedPartnerContext)
    (han : ctx.IsAnalyticNonIsometric) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C' > 0, ∃ ε > 0, ∀ R : ℝ, 2 ≤ R → (ctx.D δ R : ℝ) ≤ C' * R ^ ((ctx.n : ℝ) - ε) := by sorry
theorem thm_32_1_oddcorank (ctx : LinearizedPartnerContext)
    (hmod : ctx.n % 4 = 2) (hq : ctx.q ≤ 2) :
    4 ∣ (ctx.n - 2) ∧ ¬ ctx.HasClosedLineSystem := by sorry
end MarkedLengthRecovery.PartIII_V

namespace MarkedLengthRecovery.PartIV_VI
theorem thm_34_1_compactcriterion (ctx : LinearizedPartnerContext) :
    (ctx.HasClosedLineSystem → ¬ ctx.TransferIsCompact) ∧
    (ctx.IsAnalyticNonIsometric → ¬ ctx.HasClosedLineSystem →
      ctx.TransferIsCompact ∧ ctx.HasSobolevGain) := by sorry
theorem thm_36_1_compactincidence {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {w₁ : V₁ → ℝ} {w₂ : V₂ → ℝ} {M : V₁ → V₂ → ℝ} {c θ : ℝ}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ y, 0 ≤ w₂ y) (hM : ∀ x y, 0 ≤ M x y)
    (hsum₁ : ∑ x : V₁, w₁ x = 1) (hsum₂ : ∑ y : V₂, w₂ y = 1)
    (hmass : c ≤ ∑ x : V₁, ∑ y : V₂, M x y)
    (hθ_pos : 0 < θ) (hθ_lt : 2 * θ < c) :
    ∃ (S₁ : Finset V₁) (S₂ : Finset V₂),
      S₁.Nonempty ∧ S₂.Nonempty ∧
      (∀ x ∈ S₁, θ * w₁ x ≤ ∑ y ∈ S₂, M x y) ∧
      (∀ y ∈ S₂, θ * w₂ y ≤ ∑ x ∈ S₁, M x y) := by sorry
theorem thm_41_1_pairdimension {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) :
    ctx.κ < 1 ∧
    ∃ (f : ℕ → (Fin (ctx.d₀ - ctx.b) → ℝ) → Spec) (A : ℕ → Set (Fin (ctx.d₀ - ctx.b) → ℝ)),
      (∀ k, ∃ L : NNReal, LipschitzOnWith L (f k) (A k)) ∧
      ctx.spectraSet ⊆ ⋃ k : ℕ, f k '' A k := by sorry
end MarkedLengthRecovery.PartIV_VI

namespace MarkedLengthRecovery.PartIII_V
theorem thm_42_1_incidentweyl (ctx : CrossingGeometryContext) :
    Tendsto ctx.weylRatio atTop (𝓝 ctx.weylCoeff) := by sorry
theorem thm_44_1_meetingpowers (ctx : CrossingGeometryContext) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ctx.nearMeetProb r ≤ C * r ^ γ := by sorry
theorem thm_45_1_oddcompletion (ctx : CrossingGeometryContext) :
    ctx.n + ctx.nullityGain ≤ ctx.a + ctx.q := by sorry
end MarkedLengthRecovery.PartIII_V

namespace MarkedLengthRecovery.PartIV_VI
theorem thm_48_1_normalparameter (ctx : TransferStructureContext)
    (hno : ctx.NoClosedOneForms) :
    (∃ R : ℝ, 0 ≤ R ∧ {τ : ℝ | ctx.modelNorm τ = 1} ⊆ Set.Icc (-R) R) ∧
    ((∀ τ : ℝ, ctx.modelNorm τ < 1) → ∃ m < 1, ∀ τ : ℝ, ctx.modelNorm τ ≤ m) := by sorry
theorem thm_49_1_exactnormal (ctx : ExactNormalContext)
    (han : ctx.IsAnalytic)
    (hnocov : ctx.NoCoveringComponent)
    (hnoclosed : ctx.NoClosedOneForms) :
    ctx.q = 2 ∧
    ctx.κ = ctx.supModelNorm ∧
    (ctx.κ = 1 ↔ ctx.normOneParams.Nonempty) ∧
    ctx.normOneParams.Finite := by sorry
end MarkedLengthRecovery.PartIV_VI

namespace MarkedLengthRecovery.PartVII
theorem thm_53_1_pairradical {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) (hzero : ctx.radicalDim = 0) :
    ctx.radSpectra.Countable := by sorry
theorem thm_54_1_formalpair {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) {l : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {a : V} (ha_small : ‖a‖ < c / C)
    (hlo : c * ‖a‖ ^ l ≤ ‖F.R_trunc l a‖)
    (hhi : ‖F.R_trunc l a‖ ≤ C * ‖a‖ ^ (l + 1)) :
    a = 0 := by sorry
theorem thm_55_1_directionalarc {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (γ : FormalArc V)
    (hsol : F.IsFormalSolution γ) :
    ¬ F.HasDirectionalLowerBound γ.leadingDir := by sorry
theorem thm_56_1_formalmeasurements {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (k : ℕ) :
    (∃ Λ : V →ₗ[ℝ] (Fin k → ℝ), ∀ v ∈ LinearMap.ker Λ, v ∉ C) ↔
    (∃ L : Submodule ℝ V, (∀ v ∈ L, v ∉ C) ∧ Module.finrank ℝ V ≤ Module.finrank ℝ L + k) := by sorry
theorem thm_57_1_formalradical {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) (hempty : ctx.formalRadicalLocus = ∅) :
    ctx.formalRadSpectra.Countable := by sorry
theorem thm_58_1_sharpdiscrepancy {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ctx : FormalStabilityContext V W)
    (hmono : ∀ ⦃β₁ β₂ : ℝ⦄, 0 < β₁ → β₁ ≤ β₂ → ctx.stabAdmissible β₂ → ctx.stabAdmissible β₁) :
    (sharpExponent ctx.stabAdmissible = 0 ∨
     sharpExponent ctx.stabAdmissible = 1 ∨
     ∃ r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1 / 2 ∧ sharpExponent ctx.stabAdmissible = (r : ℝ)) ∧
    ¬ ctx.stabAdmissible 1 := by sorry
end MarkedLengthRecovery.PartVII
