-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import MarkedLengthRecovery.Defs.PartContexts
public import MarkedLengthRecovery.Engines.CrossingsAndPartners

/-!
# Parts III & V: Linearized Partners, Crossings, Thresholds, and Higher Multiplicities
(Sections 23–33 and Sections 42–46)

Formalizes Theorems 23.1–33.1 and 42.1–46.1 (running numbers 498, 502–515, 517):
- Theorem 23.1 (`partnerdensity`, #498)
- Theorem 24.1 (`partnerpower`, #502)
- Theorem 25.1 (`equatortransfer`, #503)
- Theorem 26.1 (`equatoratoms`, #504)
- Theorem 27.1 (`incidenceplaques`, #505)
- Theorem 28.1 (`denseincidence`, #506)
- Theorem 29.1 (`stationaryranks`, #507)
- Theorem 30.1 (`hypersurfaceflow`, #508)
- Theorem 31.1 (`equatorexponent`, #509)
- Theorem 32.1 (`oddcorank`, #510)
- Theorem 33.1 (`lineclusters`, #511)
- Theorem 42.1 (`incidentweyl`, #513)
- Theorem 43.1 (`meetingprobability`, #514)
- Theorem 44.1 (`meetingpowers`, #517)
- Theorem 45.1 (`oddcompletion`, #512)
- Theorem 46.1 (`kernelflags`, #515)
-/

@[expose] public section

namespace MarkedLengthRecovery.PartIII_V

open MarkedLengthRecovery.Engines Filter Topology

/-- Theorem 23.1 (`partnerdensity`, #498): Sub-order `o(R^n)` frequency density of linearized
partners when the coincidence set `Z` has Liouville measure zero. -/
theorem thm_23_1_partnerdensity (ctx : CrossingGeometryContext) :
    ctx.PartnerDensityLittleO :=
  ctx.partner_density_holds

/-- Theorem 24.1 (`partnerpower`, #502): Power saving `D_δ(R) ≤ C R^{n - ε}` for analytic
non-isometric pairs, proved directly via `partner_power_optimize` from the sublevel-set bound. -/
theorem thm_24_1_partnerpower (ctx : LinearizedPartnerContext)
    (han : ctx.IsAnalyticNonIsometric) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C' > 0, ∃ ε > 0, ∀ R : ℝ, 2 ≤ R → (ctx.D δ R : ℝ) ≤ C' * R ^ ((ctx.n : ℝ) - ε) := by
  obtain ⟨C, hC, α, hα, p, hp, hbound⟩ := ctx.sublevel_bound han δ hδ0 hδ1
  exact partner_power_optimize (by have := ctx.hn; omega : 1 ≤ ctx.n) hC hα hp hbound

/-- Theorem 25.1 (`equatortransfer`, #503): Absence of a closed system of lines `(D_M, D_N)`
forces finite-dimensionality of linearized partner inputs modulo potential tensors. -/
theorem thm_25_1_equatortransfer (ctx : LinearizedPartnerContext)
    (hno : ¬ ctx.HasClosedLineSystem) :
    ctx.FiniteDimPartners :=
  ctx.finiteDim_of_no_closed hno

/-- Theorem 26.1 (`equatoratoms`, #504): Constant nullity on an incident equator forces `B_0 = 0`,
and line atoms correspond bijectively with equal masses. -/
theorem thm_26_1_equatoratoms (ctx : CrossingGeometryContext) :
    ctx.EquatorAtomsProperty :=
  ctx.equator_atoms_holds

/-- Theorem 27.1 (`incidenceplaques`, #505): Orbit plaques of dimension `r ≤ n - 1` and rank
transfer formula `dim A - 1_{v ∈ A} = dim A' - 1_{w ∈ A'}`. -/
theorem thm_27_1_incidenceplaques (ctx : CrossingGeometryContext) :
    ctx.PlaqueRankFormula :=
  ctx.plaque_rank_holds

/-- Theorem 28.1 (`denseincidence`, #506): Equivalence between positive volume of `D_M^1` and
existence of `c R^n`-dimensional nearly matched subspaces. -/
theorem thm_28_1_denseincidence (ctx : CrossingGeometryContext) :
    ctx.DenseIncidenceEquiv :=
  ctx.dense_incidence_holds

/-- Theorem 29.1 (`stationaryranks`, #507): Stationary plaque and base ranks along orbits and
invariance of Hausdorff null sets under the transfer measure `λ`. -/
theorem thm_29_1_stationaryranks (ctx : CrossingGeometryContext) :
    ctx.StationaryRanksProperty :=
  ctx.stationary_ranks_holds

/-- Theorem 30.1 (`hypersurfaceflow`, #508): When maximum crossing multiplicity is `q = 2`,
all plaques project locally to hypersurfaces with conjugate intrinsic unit geodesic flows. -/
theorem thm_30_1_hypersurfaceflow (ctx : CrossingGeometryContext) (hq : ctx.q = 2) :
    ctx.HypersurfaceFlowConjugacy :=
  ctx.hypersurface_flow_holds hq

/-- Theorem 31.1 (`equatorexponent`, #509): Dichotomy for `N_σ(R)` depending on existence of an
equatorial incident line. -/
theorem thm_31_1_equatorexponent (ctx : CrossingGeometryContext) :
    ctx.EquatorExponentDichotomy :=
  ctx.equator_exponent_holds

/-- Theorem 32.1 (`oddcorank`, #510): Odd symmetric form corank obstruction: in dimensions
`n ≡ 2 [MOD 4]` with maximum crossing multiplicity `q ≤ 2`, `4 ∣ (n - 2)` and no closed system
of lines exists. -/
theorem thm_32_1_oddcorank (ctx : LinearizedPartnerContext)
    (hmod : ctx.n % 4 = 2) (hq : ctx.q ≤ 2) :
    4 ∣ (ctx.n - 2) ∧ ¬ ctx.HasClosedLineSystem :=
  ⟨(oddcorank_equator_mod_four ctx.hn hmod).1, ctx.no_closed_of_oddcorank hmod hq⟩

/-- Theorem 33.1 (`lineclusters`, #511): For `q < n - 1`, nearby incident lines span dimension
at most `q - 1`, and for `q = 2` the plaque projection is locally bi-Lipschitz. -/
theorem thm_33_1_lineclusters (ctx : CrossingGeometryContext) (hq : ctx.q < ctx.n - 1) :
    ctx.LineClustersProperty :=
  ctx.line_clusters_holds hq

/-- Theorem 42.1 (`incidentweyl`, #513): Exact leading Weyl coefficient limit
`R^{-n} D_{δ_R}(R) → (s κ_n / (2π)^n) V₁(M)`, proved via `weyl_limit_of_bounds`. -/
theorem thm_42_1_incidentweyl (ctx : CrossingGeometryContext) :
    Tendsto ctx.weylRatio atTop (𝓝 ctx.weylCoeff) :=
  weyl_limit_of_bounds ctx.weyl_upper ctx.weyl_lower

/-- Theorem 43.1 (`meetingprobability`, #514): Equivalence between positive intersection
probability `p > 0` and full-order `R^n` matched-variation subspaces. -/
theorem thm_43_1_meetingprobability (ctx : CrossingGeometryContext) :
    ctx.MeetingProbEquiv :=
  ctx.meeting_prob_holds

/-- Theorem 44.1 (`meetingpowers`, #517): Sub-polynomial lower bounds `∀ α > 0, P(r) ≥ r^α`
preclude any power upper bound `P(r) ≤ C r^γ`, proved via `meeting_powers_no_poly_upper`. -/
theorem thm_44_1_meetingpowers (ctx : CrossingGeometryContext) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ctx.nearMeetProb r ≤ C * r ^ γ :=
  meeting_powers_no_poly_upper ctx.nearMeet_subpoly

/-- Theorem 45.1 (`oddcompletion`, #512): Higher-multiplicity odd symmetric form obstruction
giving `n + k ≤ a + q` (`q ≥ n - a + k`). -/
theorem thm_45_1_oddcompletion (ctx : CrossingGeometryContext) :
    ctx.n + ctx.nullityGain ≤ ctx.a + ctx.q :=
  oddcorank_dim_step ctx.ha_le ctx.odd_completion_bound

/-- Theorem 46.1 (`kernelflags`, #515): Crossing kernels under prescribed even or odd linear
functional constraints on `TS^m`. -/
theorem thm_46_1_kernelflags (ctx : CrossingGeometryContext) :
    ctx.KernelFlagsProperty :=
  ctx.kernel_flags_holds

end MarkedLengthRecovery.PartIII_V
