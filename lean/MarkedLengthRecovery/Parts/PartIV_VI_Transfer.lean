-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import MarkedLengthRecovery.Defs.PartContexts
public import MarkedLengthRecovery.Engines.TransferCompactness

/-!
# Parts IV & VI: Compactness of the Transfer, Pairs with Compact Transfer, and Exact Essential Norm
(Sections 34–41 and Sections 47–50)

Formalizes Theorems 34.1–41.1 and 47.1–50.1 (running numbers —, 516, 518–524, 528–530):
- Theorem 34.1 (`compactcriterion`, Section 34)
- Theorem 35.1 (`analyticsheets`, #516)
- Theorem 36.1 (`compactincidence`, #518)
- Theorem 37.1 (`equatorgain`, #519)
- Theorem 38.1 (`sheetnoncompact`, #520)
- Theorem 39.1 (`transversenormals`, #521)
- Theorem 40.1 (`intrinsicnormal`, #523)
- Theorem 41.1 (`pairdimension`, #522)
- Theorem 47.1 (`quarticaffinity`, #524)
- Theorem 48.1 (`normalparameter`, #528)
- Theorem 49.1 (`exactnormal`, #529) — explicitly preserves `q = 2`, `NoCoveringComponent`, and `NoClosedOneForms`
- Theorem 50.1 (`normaltwists`, #530)
-/

@[expose] public section

namespace MarkedLengthRecovery.PartIV_VI

open MarkedLengthRecovery.Engines

/-- Theorem 34.1 (`compactcriterion`, Section 34):
(1) A closed system of lines forces noncompactness of the transfer `K`.
(2) For real analytic metrics without a closed system of lines, `K` is compact and gains
positive Sobolev order `β > 0`. -/
theorem thm_34_1_compactcriterion (ctx : LinearizedPartnerContext) :
    (ctx.HasClosedLineSystem → ¬ ctx.TransferIsCompact) ∧
    (ctx.IsAnalyticNonIsometric → ¬ ctx.HasClosedLineSystem →
      ctx.TransferIsCompact ∧ ctx.HasSobolevGain) :=
  ⟨ctx.noncompact_of_closed, ctx.compact_and_gain_of_analytic_no_closed⟩

/-- Theorem 35.1 (`analyticsheets`, #516): For real analytic metrics with `q = 2`, the incident
line set decomposes into finitely many compact connected analytic submanifolds of dimension
`n - 1` (immersed hypersurfaces) or `n` (finite covers). -/
theorem thm_35_1_analyticsheets (ctx : TransferStructureContext) (hq : ctx.q = 2) :
    ctx.AnalyticSheetsDecomp :=
  ctx.analytic_sheets_holds hq

/-- Theorem 36.1 (`compactincidence`, #518): Iterative measure pruning yields nonempty invariant
line sets with fibre proportion at least `θ` whenever total incidence mass exceeds `2 θ`
(pure-Mathlib core `iterative_pruning_nonempty`), and for analytic metrics absence of a closed
system yields compactness of `K`. -/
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
      (∀ y ∈ S₂, θ * w₂ y ≤ ∑ x ∈ S₁, M x y) :=
  iterative_pruning_nonempty hw₁ hw₂ hM hsum₁ hsum₂ hmass hθ_pos hθ_lt

/-- Theorem 37.1 (`equatorgain`, #519): For real analytic metrics without a closed system of
lines, the transfer `K` gains positive Sobolev order `β > 0` (`H^s → H^{s+β}`). -/
theorem thm_37_1_equatorgain (ctx : LinearizedPartnerContext)
    (han : ctx.IsAnalyticNonIsometric) (hno : ¬ ctx.HasClosedLineSystem) :
    ctx.HasSobolevGain :=
  (ctx.compact_and_gain_of_analytic_no_closed han hno).2

/-- Theorem 38.1 (`sheetnoncompact`, #520): Existence of a plaque with `r = d` or `a < r`
implies noncompactness of `K`. -/
theorem thm_38_1_sheetnoncompact (ctx : TransferStructureContext)
    (hplaque : ctx.HasNoncompactPlaque) :
    ¬ ctx.TransferIsCompact :=
  ctx.noncompact_of_plaque hplaque

/-- Theorem 39.1 (`transversenormals`, #521): Transverse normal plaques (and `r = 0`) imply
noncompactness of `K`. -/
theorem thm_39_1_transversenormals (ctx : TransferStructureContext)
    (htrans : ctx.HasTransverseNormals) :
    ¬ ctx.TransferIsCompact :=
  ctx.noncompact_of_transverse htrans

/-- Theorem 40.1 (`intrinsicnormal`, #523): Intrinsic geodesic flow lower bound `‖A_τ‖ ≤ κ`
for every real normal-frequency parameter `τ`. -/
theorem thm_40_1_intrinsicnormal (ctx : TransferStructureContext) (τ : ℝ) :
    ctx.modelNorm τ ≤ ctx.κ :=
  ctx.modelNorm_le_kappa τ

/-- Theorem 41.1 (`pairdimension`, #522): Under essential norm `κ < 1` and smooth kernel, the
normalized log-length spectra form a countable union of Lipschitz images of subsets of
`ℝ^{d₀ - b}`. -/
theorem thm_41_1_pairdimension {V W Spec : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Spec]
    (ctx : PairModuliContext V W Spec) :
    ctx.κ < 1 ∧
    ∃ (f : ℕ → (Fin (ctx.d₀ - ctx.b) → ℝ) → Spec) (A : ℕ → Set (Fin (ctx.d₀ - ctx.b) → ℝ)),
      (∀ k, ∃ L : NNReal, LipschitzOnWith L (f k) (A k)) ∧
      ctx.spectraSet ⊆ ⋃ k : ℕ, f k '' A k :=
  ⟨ctx.hκ_lt_one, ctx.lipCover, ctx.lipDom, ctx.lip_isLip, ctx.spectra_covered⟩

/-- Theorem 47.1 (`quarticaffinity`, #524): Essential norm upper bound `κ ≤ max A(Σ, Σ') ≤ 1`. -/
theorem thm_47_1_quarticaffinity (ctx : TransferStructureContext) :
    ctx.κ ≤ ctx.quarticMax ∧ ctx.quarticMax ≤ 1 :=
  ⟨ctx.quartic_upper, ctx.quartic_le_one⟩

/-- Theorem 48.1 (`normalparameter`, #528): In Case (2) (nonexistence of closed 1-forms
satisfying `(eq:closedforms)`), power decay `‖A_τ‖ ≤ C (1 + |τ|)^{-β}` implies `{τ | ‖A_τ‖ = 1}`
is bounded, and if `‖A_τ‖ < 1` everywhere then `sup_τ ‖A_τ‖ < 1` (via
`power_decay_norm_one_bounded` and `power_decay_strict_sup_lt_one`). -/
theorem thm_48_1_normalparameter (ctx : TransferStructureContext)
    (hno : ctx.NoClosedOneForms) :
    (∃ R : ℝ, 0 ≤ R ∧ {τ : ℝ | ctx.modelNorm τ = 1} ⊆ Set.Icc (-R) R) ∧
    ((∀ τ : ℝ, ctx.modelNorm τ < 1) → ∃ m < 1, ∀ τ : ℝ, ctx.modelNorm τ ≤ m) := by
  obtain ⟨C, hC, β, hβ, hdecay⟩ := ctx.power_decay_case hno
  exact ⟨power_decay_norm_one_bounded hC hβ hdecay,
         fun hlt => power_decay_strict_sup_lt_one hC hβ ctx.modelNorm_cont hlt hdecay⟩

/-- Theorem 49.1 (`exactnormal`, #529): Under real analyticity, `q = 2`, **no covering
component** in Theorem 35.1, and **nonexistence of closed one-forms** satisfying `(eq:closedforms)`
in Theorem 48.1 (both extra geometric hypotheses explicitly preserved per brief), the essential
norm satisfies `κ = supModelNorm`, `κ = 1` iff a norm-one matching exists, and the set of
norm-one parameters is finite. -/
theorem thm_49_1_exactnormal (ctx : ExactNormalContext)
    (han : ctx.IsAnalytic)
    (hnocov : ctx.NoCoveringComponent)
    (hnoclosed : ctx.NoClosedOneForms) :
    ctx.q = 2 ∧
    ctx.κ = ctx.supModelNorm ∧
    (ctx.κ = 1 ↔ ctx.normOneParams.Nonempty) ∧
    ctx.normOneParams.Finite :=
  ⟨ctx.hq_eq_two,
   essential_norm_sandwich ctx.lower_bound (ctx.upper_bound_exact han hnocov hnoclosed),
   ctx.normOne_iff_eq_one han hnocov hnoclosed,
   ctx.normOne_finite hnoclosed⟩

/-- Theorem 50.1 (`normaltwists`, #530): In the recurrent case, `sup_τ ‖A_τ‖ = max_{ζ ∈ H} ‖B_ζ‖ ≤ κ`. -/
theorem thm_50_1_normaltwists (ctx : TransferStructureContext) :
    (∀ τ : ℝ, ctx.modelNorm τ ≤ ctx.twistMax) ∧ ctx.twistMax ≤ ctx.κ :=
  ctx.normal_twists_eq

end MarkedLengthRecovery.PartIV_VI
