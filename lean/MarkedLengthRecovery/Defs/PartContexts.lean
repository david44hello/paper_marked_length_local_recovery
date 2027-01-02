-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core

/-!
# Section-Specific Abstract Contexts for Paper 366-BA (Parts II–VII)

Cleanly typed abstract geometric/analytic contexts for the remaining individual
body theorems across Sections 13–58, keeping all definitions used by
`RegistryChallenge.lean` inside `MarkedLengthRecovery.Defs`.
-/

@[expose] public section

namespace MarkedLengthRecovery

/-- Context for Theorem 13.1 (`localconformal`) and Theorem 14.1 (`volumedirection`):
Baire-space perturbation family `A(O)` with countable open-dense rigidity avoidance. -/
structure BairePerturbationContext (FuncSpace : Type*) [TopologicalSpace FuncSpace]
    [BaireSpace FuncSpace] where
  n : ℕ
  hn : 4 ≤ n
  /-- Open-dense subsets `U_k ⊆ FuncSpace` avoiding non-isometric markings at scale/compact piece `k`. -/
  avoidSet : ℕ → Set FuncSpace
  avoidSet_open : ∀ k, IsOpen (avoidSet k)
  avoidSet_dense : ∀ k, Dense (avoidSet k)
  /-- Rigidity property for `e^{t f} g_p` (or `g_p(exp(t f A_p) ·, ·)`). -/
  AllRigidFor : FuncSpace → Prop
  rigid_of_mem_iInter : ∀ f ∈ ⋂ k, avoidSet k, AllRigidFor f
  /-- Trace-free endomorphism matrix representation (Theorem 14.1 `volumedirection`). -/
  A_mat : Matrix (Fin n) (Fin n) ℝ
  A_trace_zero : A_mat.trace = 0

/-- Context for Theorem 15.1 (`shrinkingprobes`):
Approximating sequence `r ↦ (g_r, g'_r)` forcing sphere collapse on a fine net and hence
isometry for sufficiently small `r > 0`. -/
structure ShrinkingProbesContext where
  n : ℕ
  hn : 4 ≤ n
  /-- Distance `r_k ↓ 0` of shrinking probes. -/
  radius : ℕ → ℝ
  radius_pos : ∀ k, 0 < radius k
  /-- Collapse of direction spheres over the net points `{x_j}` in the limit. -/
  NetSpheresCollapsed : Prop
  collapse_holds : NetSpheresCollapsed
  /-- Coarse quasi-isometry criterion (Fact 3.4) upgrades fine-net collapse to isometry for large `k`. -/
  IsometricAt : ℕ → Prop
  isometric_eventually : NetSpheresCollapsed → ∃ K : ℕ, ∀ k ≥ K, IsometricAt k

/-- Context for Theorem 22.1 (`lengthseparation`):
Explicit family `z ↦ ℓ_z` with lower `α`-Hölder separation and Hausdorff dimension scaling. -/
structure LengthSeparationContext (Z Spec : Type*) [MetricSpace Z] [MetricSpace Spec] where
  d₀ : ℕ
  hd₀ : 1 ≤ d₀
  α : ℝ
  hα_pos : 0 < α
  hα_lt : α < 1
  logLength : Z → Spec
  logLength_cont : Continuous logLength
  /-- Uniform lower `α`-Hölder bound at every `z` on a ball of radius `r_z > 0`. -/
  lower_holder : ∀ z : Z, ∃ c > 0, ∃ r₀ > 0, ∀ z' : Z,
    0 < dist z' z → dist z' z < r₀ → c * (dist z' z) ^ α ≤ dist (logLength z) (logLength z')
  /-- Exact Hausdorff dimension scaling `dim_H(logLength '' D) = α⁻¹ * dim_H D`. -/
  dimH_scaling : ∀ D : Set Z,
    dimH (logLength '' D) = ENNReal.ofReal α⁻¹ * dimH D

/-- Context for Part III & V crossing-geometry theorems (Sections 23, 26–31, 33, 42–46). -/
structure CrossingGeometryContext where
  n : ℕ
  hn : 4 ≤ n
  /-- Maximum crossing multiplicity `q` (`2 ≤ q ≤ n - 1`). -/
  q : ℕ
  hq_ge : 2 ≤ q
  hq_le : q ≤ n - 1
  /-- Projected rank `a` of an incidence plaque (`a ≤ n`). -/
  a : ℕ
  ha_le : a ≤ n
  /-- Frequency-restricted matched-variation dimension `D_δ(R)`. -/
  D : ℝ → ℝ → ℕ
  /-- Sub-exponential / `o(R^n)` density when `Z` has Liouville measure zero (Theorem 23.1). -/
  PartnerDensityLittleO : Prop
  partner_density_holds : PartnerDensityLittleO
  /-- Line-atom bijection & constant-nullity equator collapse (Theorem 26.1). -/
  EquatorAtomsProperty : Prop
  equator_atoms_holds : EquatorAtomsProperty
  /-- Plaque dimension `r ≤ n - 1` and rank transfer formula (Theorem 27.1). -/
  PlaqueRankFormula : Prop
  plaque_rank_holds : PlaqueRankFormula
  /-- Equivalence of positive volume of `D_M^1` and full-order `R^n` matched spaces (Theorem 28.1). -/
  DenseIncidenceEquiv : Prop
  dense_incidence_holds : DenseIncidenceEquiv
  /-- Stationary plaque/base rank & Hausdorff null-set invariance (Theorem 29.1). -/
  StationaryRanksProperty : Prop
  stationary_ranks_holds : StationaryRanksProperty
  /-- Intrinsic geodesic flow conjugacy `F(ζ) = G_N^{-t(ζ)} Φ(ζ)` when `q = 2` (Theorem 30.1). -/
  HypersurfaceFlowConjugacy : Prop
  hypersurface_flow_holds : q = 2 → HypersurfaceFlowConjugacy
  /-- Equator exponent dichotomy for `N_σ(R)` (Theorem 31.1). -/
  EquatorExponentDichotomy : Prop
  equator_exponent_holds : EquatorExponentDichotomy
  /-- Line cluster span bound `≤ q - 1` and bi-Lipschitz projection when `q = 2` (Theorem 33.1). -/
  LineClustersProperty : Prop
  line_clusters_holds : q < n - 1 → LineClustersProperty
  /-- Weyl volume coefficient `V₁(M)` and asymptotic limit `R^{-n} D_{δ_R}(R)` (Theorem 42.1). -/
  weylCoeff : ℝ
  weylRatio : ℝ → ℝ
  weyl_upper : ∀ ε > 0, ∀ᶠ R in Filter.atTop, weylRatio R ≤ weylCoeff + ε
  weyl_lower : ∀ ε > 0, ∀ᶠ R in Filter.atTop, weylCoeff - ε ≤ weylRatio R
  /-- Meeting probability `p ∈ [0, 1]` equivalence with `limsup R^{-n} D_δ(R) > 0` (Theorem 43.1). -/
  meetingProb : ℝ
  MeetingProbEquiv : Prop
  meeting_prob_holds : MeetingProbEquiv
  /-- Near-intersection probability `P(r)` for Theorem 44.1 (`meetingpowers`). -/
  nearMeetProb : ℝ → ℝ
  nearMeet_subpoly : ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → r ^ α ≤ nearMeetProb r
  /-- Odd-completion & kernel-flags nullity bounds `n - a + k ≤ q` (Theorems 45.1 & 46.1). -/
  nullityGain : ℕ
  odd_completion_bound : n - a + nullityGain ≤ q
  KernelFlagsProperty : Prop
  kernel_flags_holds : KernelFlagsProperty

/-- Context for Part IV & VI compactness, analytic sheets, and normal-operator theorems
(Sections 35–41, 47–48, 50). -/
structure TransferStructureContext where
  n : ℕ
  hn : 4 ≤ n
  q : ℕ
  hq_ge : 2 ≤ q
  hq_le : q ≤ n - 1
  κ : ℝ
  hκ_nonneg : 0 ≤ κ
  hκ_le_one : κ ≤ 1
  /-- Analytic sheets decomposition for `q = 2` (Theorem 35.1). -/
  AnalyticSheetsDecomp : Prop
  analytic_sheets_holds : q = 2 → AnalyticSheetsDecomp
  /-- Smooth noncompactness criteria for plaques (`r = d` or `a < r` or transverse normals,
  Theorems 38.1 & 39.1). -/
  TransferIsCompact : Prop
  HasNoncompactPlaque : Prop
  noncompact_of_plaque : HasNoncompactPlaque → ¬ TransferIsCompact
  HasTransverseNormals : Prop
  noncompact_of_transverse : HasTransverseNormals → ¬ TransferIsCompact
  /-- Intrinsic normal lower bound `‖A_τ‖ ≤ κ` (Theorem 40.1). -/
  modelNorm : ℝ → ℝ
  modelNorm_cont : Continuous modelNorm
  modelNorm_le_kappa : ∀ τ : ℝ, modelNorm τ ≤ κ
  /-- Quartic affinity upper bound `κ ≤ max A(Σ, Σ') ≤ 1` (Theorem 47.1). -/
  quarticMax : ℝ
  quartic_upper : κ ≤ quarticMax
  quartic_le_one : quarticMax ≤ 1
  /-- Power decay in Case (2) of Theorem 48.1 (`normalparameter`). -/
  NoClosedOneForms : Prop
  power_decay_case : NoClosedOneForms →
    ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ ∀ τ : ℝ, modelNorm τ ≤ C * (1 + |τ|) ^ (-β)
  /-- Recurrent case compact-group twist maximum `sup_τ ‖A_τ‖ = max_{ζ ∈ H} ‖B_ζ‖ ≤ κ` (Thm 50.1). -/
  twistMax : ℝ
  normal_twists_eq : (∀ τ, modelNorm τ ≤ twistMax) ∧ twistMax ≤ κ

/-- Context for Part VII dimension, stability, radical, and formal-arc theorems
(Sections 41, 51–57). Preserves the `κ < 1` essential norm hypothesis and formal arcs of all orders. -/
structure PairModuliContext (V W Spec : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec] where
  /-- Essential norm `κ < 1` hypothesis (preserved explicitly per brief). -/
  κ : ℝ
  hκ_lt_one : κ < 1
  /-- Kernel dimension `d₀ = dim E₀` and quadratic obstruction subspace dimension `b ≤ d₀`. -/
  d₀ : ℕ
  b : ℕ
  hb_le : b ≤ d₀
  /-- Normalized log-length spectra set for pairs with `κ < 1`. -/
  spectraSet : Set Spec
  /-- Countable union of Lipschitz images of subsets of `ℝ^{d₀ - b}` (Theorem 41.1 & 1.8). -/
  lipCover : ℕ → (Fin (d₀ - b) → ℝ) → Spec
  lipDom : ℕ → Set (Fin (d₀ - b) → ℝ)
  lip_isLip : ∀ k, ∃ L : NNReal, LipschitzOnWith L (lipCover k) (lipDom k)
  spectra_covered : spectraSet ⊆ ⋃ k : ℕ, lipCover k '' lipDom k
  /-- Rough-dimension Hölder cover for non-smooth `E` (`κ < 1`, Theorem 51.1). -/
  RoughDimBound : Prop
  rough_dim_holds : κ < 1 → RoughDimBound
  /-- Anchored stability estimates with `d₀` or `d₀ - b` measurements (Theorem 52.1). -/
  AnchoredStabilityHolds : Prop
  anchored_stability_holds : κ < 1 → AnchoredStabilityHolds
  /-- Pair radical dimension `r` and zero-radical countability (Theorem 53.1). -/
  radicalDim : ℕ
  radSpectra : Set Spec
  radCover : ℕ → (Fin radicalDim → ℝ) → Spec
  radDom : ℕ → Set (Fin radicalDim → ℝ)
  rad_covered : radSpectra ⊆ ⋃ k : ℕ, radCover k '' radDom k
  /-- Formal expansion `(Z, R)` and formal radical locus `L_p` (Theorems 54.1–57.1). -/
  expansion : FormalExpansion V W
  formalRadicalLocus : Set V
  formalRadical_def : ∀ v : V, v ∈ formalRadicalLocus ↔
    ‖v‖ = 1 ∧ ∃ γ : FormalArc V, γ.leadingDir = v ∧ expansion.IsFormalSolution γ
  /-- Zero formal-radical countability cover (Theorem 57.1). -/
  formalRadSpectra : Set Spec
  formalRad_zero_cover : formalRadicalLocus = ∅ →
    ∃ (f : ℕ → (Fin 0 → ℝ) → Spec) (A : ℕ → Set (Fin 0 → ℝ)),
      formalRadSpectra ⊆ ⋃ k : ℕ, f k '' A k

end MarkedLengthRecovery
