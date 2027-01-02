-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Shared Definitions for Paper 366-BA (Marked Length Local Recovery)

All definitions and abstract geometric/analytic contexts used in the compared
theorem statements of `RegistryChallenge.lean` live here, keeping definitions
cleanly separated from proof modules.
-/

@[expose] public section

namespace MarkedLengthRecovery

/-! ## Core Structures for Pure-Mathlib Engines -/

/-- A binary sequence `ℕ → Bool` equipped with the ultrametric `exp (-T * firstDiff a b)`
used in Theorem 7.1 (`componentbranches`) and Theorem 8.1 (`isolatedend`). -/
def BinarySeq : Type := ℕ → Bool

/-- First index where two distinct binary sequences differ (0 if equal). -/
noncomputable def firstDiff (a b : BinarySeq) : ℕ :=
  open Classical in
  if h : ∃ n, a n ≠ b n then Nat.find h else 0

/-- Exponential ultrametric on `BinarySeq` with rate `T > 0`. -/
noncomputable def binaryDist (T : ℝ) (a b : BinarySeq) : ℝ :=
  open Classical in
  if a = b then 0 else Real.exp (-T * (firstDiff a b : ℝ))

/-- A symmetric matrix family `Q : ℝ → Matrix (Fin d) (Fin d) ℝ` representing the
strictly increasing crossing form `Q_t(v) = C_t(v)^* B_t(v)` from Fact 3.1. -/
structure CrossingFormFamily (d : ℕ) where
  Q : ℝ → Matrix (Fin d) (Fin d) ℝ
  symm : ∀ t, (Q t).IsSymm
  strictMono_quad : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ < t₂ → ∀ w : Fin d → ℝ, w ≠ 0 →
    dotProduct w ((Q t₁).mulVec w) < dotProduct w ((Q t₂).mulVec w)

/-- Formal power series expansion `(Z, R)` on a finite-dimensional real normed space `V`,
representing Theorem 54.1 (`formalpair`) and Theorems 55.1–58.1 (`366-BE`).
Here `Z_term i` and `R_term i` are homogeneous of degree `i` (for `i ≥ 2`). -/
structure FormalExpansion (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  Z_term : ℕ → V → V
  R_term : ℕ → V → W
  Z_homog : ∀ i ≥ 2, ∀ (c : ℝ) (v : V), Z_term i (c • v) = c ^ i • Z_term i v
  R_homog : ∀ i ≥ 2, ∀ (c : ℝ) (v : V), R_term i (c • v) = c ^ i • R_term i v

/-- Degree-`l` truncation `[Z]_l(a) = a + ∑_{i=2}^l Z_i(a)`. -/
def FormalExpansion.Z_trunc {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (l : ℕ) (a : V) : V :=
  a + ∑ i ∈ Finset.Icc 2 l, F.Z_term i a

/-- Degree-`l` truncation `[R]_l(a) = ∑_{i=2}^l R_i(a)`. -/
def FormalExpansion.R_trunc {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (l : ℕ) (a : V) : W :=
  ∑ i ∈ Finset.Icc 2 l, F.R_term i a

/-- A formal arc `a(t) = ∑_{k ≥ m} c_k t^k` of arbitrary leading order `m ≥ 1` in `V`,
preserving the paper's distinction for formal arcs of all orders (366-BE). -/
structure FormalArc (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  order : ℕ
  order_pos : 1 ≤ order
  coeff : ℕ → V
  coeff_lt_zero : ∀ k < order, coeff k = 0
  leading_unit : ‖coeff order‖ = 1

/-- Leading unit direction of a formal arc. -/
def FormalArc.leadingDir {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : FormalArc V) : V :=
  γ.coeff γ.order

/-- Polynomial evaluation of a formal arc truncated at degree `N`. -/
def FormalArc.evalTrunc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : FormalArc V) (N : ℕ) (t : ℝ) : V :=
  ∑ k ∈ Finset.Icc γ.order N, t ^ k • γ.coeff k

/-- A formal arc `γ` is a formal solution of `R(a(t)) = 0` to all orders if for every
truncation level `l ≥ 2` and every exponent `N ≥ l * γ.order`, evaluating `[R]_l` on
the truncated arc vanishes to order at least `l * γ.order + 1` as `t → 0`. -/
def FormalExpansion.IsFormalSolution {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (γ : FormalArc V) : Prop :=
  ∀ l ≥ 2, ∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, |t| < t₀ →
    ‖F.R_trunc l (γ.evalTrunc (l * γ.order + 1) t)‖ ≤ C * |t| ^ (l * γ.order + 1)

/-- Conical polynomial lower bound `(eq:directionaltest)` of Theorem 55.1 at unit direction `v`. -/
def FormalExpansion.HasDirectionalLowerBound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : FormalExpansion V W) (v : V) : Prop :=
  ∃ l ≥ 2, ∃ c > 0, ∃ ε > 0, ∀ a : V, 0 < ‖a‖ → ‖a‖ < ε →
    ‖(‖a‖⁻¹ • a) - v‖ < ε → c * ‖a‖ ^ l ≤ ‖F.R_trunc l a‖

/-- Stability exponent admissibility predicate for `‖z‖ ≤ C (μ + η^β)` near a pair. -/
def AdmissibleExponent (stab : ℝ → Prop) (β : ℝ) : Prop :=
  0 < β ∧ stab β

/-- Supremum `β_*` of admissible stability exponents (`0` if none exist), as in Theorem 1.9 / 58.1. -/
noncomputable def sharpExponent (stab : ℝ → Prop) : ℝ :=
  open Classical in
  if ∃ β > 0, stab β then sSup {β : ℝ | 0 < β ∧ stab β} else 0

/-! ## Abstract Geometric Contexts for Parts I–VII -/

/-- Part I Context: Local metric recovery across a hypersurface convex on a two-plane (Sec 4). -/
structure LocalRecoveryContext where
  n : ℕ
  hn : 3 ≤ n
  /-- Exponentially weighted difference norm `M(s)` on `{x ≤ 0}` (typically decreasing in `s`). -/
  M : ℝ → ℝ
  M_nonneg : ∀ s, 0 ≤ M s
  /-- Unweighted local norm `localNorm δ` supported on depth `[-δ, 0]` inside `{x ≤ 0}`. -/
  localNorm : ℝ → ℝ
  localNorm_nonneg : ∀ δ > 0, 0 ≤ localNorm δ
  /-- Carleman weight lower bound `e^{-s δ} localNorm δ ≤ M s` for `s ≥ 1` and `δ > 0`. -/
  weight_lower : ∀ δ > 0, ∀ s ≥ 1, Real.exp (-s * δ) * localNorm δ ≤ M s
  /-- Superlinear Carleman / semiclassical X-ray estimate on a two-plane cone (`α = 2 / 3 > 1 / 2`). -/
  carleman_step : ∃ C > 0, ∃ s₀ > 0, ∀ s ≥ s₀, M s ≤ C * (M ((2 / 3 : ℝ) * s)) ^ 2
  /-- Initial smallness / exponential decay after gauge removal of potentials. -/
  initial_small : ∃ s₁ > 0, ∀ s ≥ s₁, M s < (1 : ℝ) / (2 * (Classical.choose carleman_step + 1))
  /-- Vanishing of `localNorm δ` for every depth `δ > 0` implies a local isometry fixing `{u ≥ 0}`. -/
  LocalIsometryFixingKnownSide : Prop
  vanish_implies_isometry : (∀ δ > 0, localNorm δ = 0) → LocalIsometryFixingKnownSide

/-- Part I Context: Components away from the flat set and visual ideal boundary (Secs 5–12). -/
structure ComponentVisualContext where
  n : ℕ
  hn : 4 ≤ n
  s_n : ℝ
  hs_n : 0 < s_n
  /-- Number `m` of paired components of `M \ F` and `N \ F'`. -/
  numComponents : ℕ
  /-- Type of marked manifold classes produced by independent replacement. -/
  MarkedClass : Type
  replaceChoice : (Fin numComponents → Bool) → MarkedClass
  replaceChoice_inj : Function.Injective replaceChoice
  /-- Ideal accumulation set `E` of a lifted component `Ω` in the visual boundary. -/
  Boundary : Type
  [boundaryMetric : MetricSpace Boundary]
  idealSet : Set Boundary
  /-- Width hypothesis parameter `T > 0` for binary Cantor embedding (Theorem 7.1). -/
  cantorRate : ℝ
  hcantorRate : 0 < cantorRate
  /-- Barrier-comparison conclusion (Theorem 5.1). -/
  BarrierMaxProperty : Prop
  barrier_holds : BarrierMaxProperty
  /-- Existence of at least three ends and binary Cantor branch embedding (Theorem 7.1). -/
  CantorBranchEmbedding : Prop
  cantor_holds : CantorBranchEmbedding
  /-- No isolated points in `E` (Theorem 8.1). -/
  no_isolated_ends : ∀ x ∈ idealSet, ¬ ∃ r > 0, ∀ y ∈ idealSet, dist x y < r → y = x
  /-- Positive `s_n`-Hausdorff content and `dim_H E ≥ s_n` (Theorem 9.1). -/
  hausdorffDimLower : ENNReal.ofReal s_n ≤ dimH idealSet
  /-- Local visual content lower bound (Theorem 10.1). -/
  LocalContentBound : Prop
  local_content_holds : LocalContentBound
  /-- Intrinsic escape set `Q_A(Ω) ∪ R(Ω̄)` positive `s_n`-measure (Theorem 12.1). -/
  IntrinsicEscapePositive : Prop
  intrinsic_escape_holds : IntrinsicEscapePositive

attribute [instance] ComponentVisualContext.boundaryMetric

/-- Part I Context: Global isometric extension from distances on an open set `O ⊂ X` (Sec 11). -/
structure AmbientDistanceContext (X Y : Type*) [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y] where
  n : ℕ
  hn : 4 ≤ n
  O : Set X
  hO_open : IsOpen O
  j : O → Y
  isom_on_O : ∀ x x' : O, dist (j x) (j x') = dist (x : X) (x' : X)
  /-- Zero `s_n`-visual-measure condition propagates local extension to dense agreement. -/
  dense_of_small_complement : Dense O
  /-- Surjectivity onto complete connected `Y`. -/
  surj_of_extension : ∀ f : X → Y, Isometry f → (∀ x : O, f x = j x) → Function.Surjective f

/-- Part II Context: Generic residual families & explicit countably-exceptional families (Secs 13–22). -/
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
  /-- Exceptional pairs `(z, g')` admitting a non-isometric length-preserving marking. -/
  exceptionalPairs : Set (Param × MetricSpaceTgt)
  /-- Isolation of exceptional pairs from multi-scale bump wave-packet separation. -/
  pairs_isolated : ∀ p ∈ exceptionalPairs, ∃ U : Set (Param × MetricSpaceTgt),
    IsOpen U ∧ U ∩ exceptionalPairs = {p}
  /-- Starting metric `g₀` may belong to the exceptional set (explicitly preserved per brief). -/
  g₀_param : Param
  /-- Constraint preservation properties (scalar curvature, marked lengths up to L, volume). -/
  ConstraintsPreserved : Prop
  constraints_hold : ConstraintsPreserved
  /-- Volume-density preservation via trace-free endomorphism `A_p` (Theorem 14.1). -/
  VolumeDensityPreserved : Prop
  volume_density_holds : VolumeDensityPreserved
  /-- Hölder continuity of every exponent `< α` in each `C^k` norm. -/
  HolderBelowAlpha : Prop
  holder_holds : HolderBelowAlpha

/-- Part III & V Context: Linearized partners, crossing geometry, and odd-corank obstructions. -/
structure LinearizedPartnerContext where
  n : ℕ
  hn : 4 ≤ n
  /-- Frequency-restricted matched-variation dimension `D_δ(R)`. -/
  D : ℝ → ℝ → ℕ
  /-- Essential norm `κ ∈ [0, 1]` of the transfer operator `K`. -/
  κ : ℝ
  hκ_nonneg : 0 ≤ κ
  hκ_le_one : κ ≤ 1
  /-- Maximum crossing multiplicity `q` (`2 ≤ q ≤ n - 1`). -/
  q : ℕ
  hq_ge : 2 ≤ q
  hq_le : q ≤ n - 1
  /-- Existence of a closed system of lines `(D_M, D_N)`. -/
  HasClosedLineSystem : Prop
  /-- Analyticity & non-isometry hypotheses. -/
  IsAnalyticNonIsometric : Prop
  /-- Dimension bound input from Theorem 24.1 (`partnerpower`): `D_δ(R) ≤ C (R^n u^α + u^{-p} R^{n-1})`. -/
  sublevel_bound : IsAnalyticNonIsometric → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧ ∃ p : ℝ, 0 < p ∧ ∀ R : ℝ, 2 ≤ R → ∀ u : ℝ, 0 < u → u ≤ 1 →
      (D δ R : ℝ) ≤ C * (R ^ n * u ^ α + u ^ (-p) * R ^ (n - 1))
  /-- Finite-dimensionality of linearized partner space modulo potential tensors. -/
  FiniteDimPartners : Prop
  /-- No closed system implies finite-dimensional partners (Theorem 25.1). -/
  finiteDim_of_no_closed : ¬ HasClosedLineSystem → FiniteDimPartners
  /-- `n ≡ 2 [MOD 4]` and `q ≤ 2` excludes closed systems (Theorem 32.1 `oddcorank`). -/
  no_closed_of_oddcorank : n % 4 = 2 → q ≤ 2 → ¬ HasClosedLineSystem
  /-- Compactness of the transfer operator `K`. -/
  TransferIsCompact : Prop
  /-- Sobolev gain `∃ β > 0, ∀ s, K : H^s → H^{s+β}` (Theorem 34.1 / 37.1). -/
  HasSobolevGain : Prop
  /-- Closed system implies noncompact transfer (Theorems 34.1(1), 38.1, 39.1). -/
  noncompact_of_closed : HasClosedLineSystem → ¬ TransferIsCompact
  /-- Analyticity + no closed system implies compactness + Sobolev gain (Theorems 34.1(2), 36.1, 37.1). -/
  compact_and_gain_of_analytic_no_closed :
    IsAnalyticNonIsometric → ¬ HasClosedLineSystem → TransferIsCompact ∧ HasSobolevGain

/-- Part VI Context: Exact essential norm for crossings of multiplicity `q = 2` (Theorems 47.1–50.1).
Explicitly preserves the two extra geometric hypotheses of result 529 (Theorem 49.1):
no covering component (from Theorem 35.1) and nonexistence of closed one-forms `α, α'`
satisfying `dφ = (π' Φ)^* α' - π^* α` (from Theorem 48.1). -/
structure ExactNormalContext where
  n : ℕ
  hn : 4 ≤ n
  /-- Essential norm `κ` of the transfer operator `K`. -/
  κ : ℝ
  hκ_nonneg : 0 ≤ κ
  hκ_le_one : κ ≤ 1
  /-- Maximum crossing multiplicity `q = 2`. -/
  q : ℕ
  hq_eq_two : q = 2
  /-- Real analytic metrics. -/
  IsAnalytic : Prop
  /-- Extra geometric hypothesis 1 of result 529 (Thm 49.1): no covering component in Thm 35.1. -/
  NoCoveringComponent : Prop
  /-- Extra geometric hypothesis 2 of result 529 (Thm 49.1): no closed 1-forms `dφ = (π'Φ)^*α' - π^*α`. -/
  NoClosedOneForms : Prop
  /-- Supremum of `‖A_τ^±‖` over component pairs, signs `±`, and real parameter `τ`. -/
  supModelNorm : ℝ
  hsup_nonneg : 0 ≤ supModelNorm
  hsup_le_one : supModelNorm ≤ 1
  /-- Lower bound `supModelNorm ≤ κ` from Theorem 40.1 (`intrinsicnormal`). -/
  lower_bound : supModelNorm ≤ κ
  /-- Upper bound `κ ≤ supModelNorm` under the extra hypotheses of Theorem 49.1 (`exactnormal`). -/
  upper_bound_exact : IsAnalytic → NoCoveringComponent → NoClosedOneForms → κ ≤ supModelNorm
  /-- Finiteness of norm-one parameters under `NoClosedOneForms` (Theorem 48.1(2) & 49.1). -/
  normOneParams : Set ℝ
  normOne_finite : NoClosedOneForms → normOneParams.Finite
  normOne_iff_eq_one : IsAnalytic → NoCoveringComponent → NoClosedOneForms →
    (κ = 1 ↔ normOneParams.Nonempty)

/-- Part VII Context: Pairs with compact transfer / essential norm `< 1` and sharp stability
(Theorems 41.1, 51.1–58.1, 1.8, 1.9). Preserves the `κ < 1` hypothesis and formal arcs of all orders. -/
structure FormalStabilityContext (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- Essential norm `κ` of the transfer operator; required `< 1`. -/
  κ : ℝ
  hκ_lt_one : κ < 1
  /-- Formal expansion `(Z, R)` on the finite-dimensional matched-variation space `V`. -/
  expansion : FormalExpansion V W
  /-- Closed cone `C ⊆ V` of leading unit directions of nonconstant formal solutions (all orders). -/
  formalCone : Set V
  formalCone_def : ∀ v : V, v ∈ formalCone ↔
    ‖v‖ = 1 ∧ ∃ γ : FormalArc V, γ.leadingDir = v ∧ expansion.IsFormalSolution γ
  /-- Kernel subspace `U ≤ V` of the finitely many chosen log-length linear combinations. -/
  U : Submodule ℝ V
  /-- Admissibility of stability exponent `β > 0` for estimate (eq:introstability). -/
  stabAdmissible : ℝ → Prop
  /-- If `U` meets `formalCone`, no positive exponent is admissible (Theorem 56.1 / 58.1). -/
  no_stab_of_inter : (∃ v ∈ (U : Set V), v ∈ formalCone) → ∀ β > 0, ¬ stabAdmissible β
  /-- If `U = ⊥`, every `0 < β < 1` is admissible, while `β = 1` never holds (Theorem 58.1). -/
  stab_of_U_bot : U = ⊥ → (∀ β : ℝ, 0 < β → β < 1 → stabAdmissible β) ∧ ¬ stabAdmissible 1
  /-- Exact `β = 1` never holds for any finite list of measurements (Theorem 58.1 / 1.9). -/
  never_one : ¬ stabAdmissible 1
  /-- Remaining case (`U ≠ ⊥` and `(U : Set V) ∩ formalCone = ∅`): rational order `q ∈ ℚ`, `2 ≤ q`,
  such that `stabAdmissible β ↔ 0 < β ∧ β ≤ 1 / q` (or `< 1 / q`, both giving `β_* = 1 / q`). -/
  rational_order : U ≠ ⊥ → (∀ v ∈ (U : Set V), v ∉ formalCone) →
    ∃ q : ℚ, (2 : ℚ) ≤ q ∧
      (∀ β : ℝ, 0 < β → β < (q : ℝ)⁻¹ → stabAdmissible β) ∧
      (∀ β : ℝ, (q : ℝ)⁻¹ < β → ¬ stabAdmissible β)

end MarkedLengthRecovery
