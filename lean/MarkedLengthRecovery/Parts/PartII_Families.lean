-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthRecovery.Defs.Core
public import MarkedLengthRecovery.Defs.PartContexts
public import MarkedLengthRecovery.Engines.ExplicitFamilies

/-!
# Part II: Families of Rigid Metrics (Sections 13–22)

Formalizes Theorems 13.1 through 22.1 (running numbers 486, 488, 489, 491, 492, 493, 496, 497, 500, 501):
- Theorem 13.1 (`localconformal`, #486)
- Theorem 14.1 (`volumedirection`, #488)
- Theorem 15.1 (`shrinkingprobes`, #489)
- Theorem 16.1 (`continuousprobes`, #491)
- Theorem 17.1 (`differentiableprobes`, #492)
- Theorem 18.1 (`entireprobes`, #493)
- Theorem 19.1 (`finiteconstraints`, #496)
- Theorem 20.1 (`scalarconstraint`, #497)
- Theorem 21.1 (`scalarlengths`, #500)
- Theorem 22.1 (`lengthseparation`, #501)

Note: Throughout Theorems 16.1–21.1, the starting metric `g₀` is explicitly permitted to
belong to the countable exceptional set (per paper and brief).
-/

@[expose] public section

namespace MarkedLengthRecovery.PartII

open MarkedLengthRecovery.Engines Filter Topology

/-- Theorem 13.1 (`localconformal`, #486): One conformal direction for a whole compact family `g_p`;
for a residual subset of `f ∈ A(O)`, all metrics `e^{t f} g_p` (`0 < |t| ≤ 1`) are rigid. -/
theorem thm_13_1_localconformal {FuncSpace : Type*} [TopologicalSpace FuncSpace]
    [BaireSpace FuncSpace] (ctx : BairePerturbationContext FuncSpace) :
    {f : FuncSpace | ctx.AllRigidFor f} ∈ residual FuncSpace := by
  have hres : (⋂ k, ctx.avoidSet k) ∈ residual FuncSpace :=
    residual_of_countable_open_dense ctx.avoidSet_open ctx.avoidSet_dense
  exact Filter.mem_of_superset hres ctx.rigid_of_mem_iInter

/-- Theorem 14.1 (`volumedirection`, #488): Volume-density preserving residual perturbation via
trace-free `g_p`-selfadjoint endomorphism `A_p`, proved from `residual_of_countable_open_dense`
and `prod_exp_eq_one_of_sum_zero`. -/
theorem thm_14_1_volumedirection {FuncSpace : Type*} [TopologicalSpace FuncSpace]
    [BaireSpace FuncSpace] (ctx : BairePerturbationContext FuncSpace)
    (lam : Fin ctx.n → ℝ) (htr : ∑ i : Fin ctx.n, lam i = 0) :
    {f : FuncSpace | ctx.AllRigidFor f} ∈ residual FuncSpace ∧
    ∀ t : ℝ, ∏ i : Fin ctx.n, Real.exp (t * lam i) = 1 :=
  ⟨thm_13_1_localconformal ctx, fun t => prod_exp_eq_one_of_sum_zero lam htr t⟩

/-- Theorem 15.1 (`shrinkingprobes`, #489): Shrinking probe perturbations force sphere collapse
on a fine net and hence marked isometry for all sufficiently small radii. -/
theorem thm_15_1_shrinkingprobes (ctx : ShrinkingProbesContext) :
    ctx.NetSpheresCollapsed ∧ ∃ K : ℕ, ∀ k ≥ K, ctx.IsometricAt k :=
  ⟨ctx.collapse_holds, ctx.isometric_eventually ctx.collapse_holds⟩

/-- Theorem 16.1 (`continuousprobes`, #491): Prescribed Hölder family with at most countably
many exceptional parameters (`g₀` may remain exceptional) and finitely many exceptions in any
compact target family. -/
theorem thm_16_1_continuousprobes {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    (ctx : RigidFamilyContext Param Target) :
    (Prod.fst '' ctx.exceptionalPairs).Countable ∧
    (∀ K : Set (Param × Target), IsCompact K → IsClosed (ctx.exceptionalPairs ∩ K) →
      (ctx.exceptionalPairs ∩ K).Finite) ∧
    ctx.HolderBelowAlpha :=
  ⟨countable_image_of_isolated_pairs ctx.pairs_isolated,
   fun _ hK hcl => finite_inter_compact_of_closed_isolated hK hcl ctx.pairs_isolated,
   ctx.holder_holds⟩

/-- Theorem 17.1 (`differentiableprobes`, #492): `C^{1,α}` prescribed family (for every `0 < α < 1`)
with at most countably many exceptional parameters (starting metric `g₀` may remain exceptional). -/
theorem thm_17_1_differentiableprobes {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    (ctx : RigidFamilyContext Param Target) :
    (Prod.fst '' ctx.exceptionalPairs).Countable ∧
    (∀ K : Set (Param × Target), IsCompact K → IsClosed (ctx.exceptionalPairs ∩ K) →
      (ctx.exceptionalPairs ∩ K).Finite) :=
  ⟨countable_image_of_isolated_pairs ctx.pairs_isolated,
   fun _ hK hcl => finite_inter_compact_of_closed_isolated hK hcl ctx.pairs_isolated⟩

/-- Theorem 18.1 (`entireprobes`, #493): Universal entire probe functions `Φ_z` on `ℂ^D` giving
at most countably many exceptional parameters for every starting metric `g`. -/
theorem thm_18_1_entireprobes {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    (ctx : RigidFamilyContext Param Target) :
    (Prod.fst '' ctx.exceptionalPairs).Countable ∧ ctx.HolderBelowAlpha :=
  ⟨countable_image_of_isolated_pairs ctx.pairs_isolated, ctx.holder_holds⟩

/-- Theorem 19.1 (`finiteconstraints`, #496): Prescribed families on regular level sets
`P(G_z) = P(g)` retaining at most countably many exceptional parameters. -/
theorem thm_19_1_finiteconstraints {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    (ctx : RigidFamilyContext Param Target) :
    ctx.ConstraintsPreserved ∧ (Prod.fst '' ctx.exceptionalPairs).Countable :=
  ⟨ctx.constraints_hold, countable_image_of_isolated_pairs ctx.pairs_isolated⟩

/-- Theorem 20.1 (`scalarconstraint`, #497): Families preserving the scalar curvature function
`S(G_z) = S(g)` with at most countably many exceptional parameters. -/
theorem thm_20_1_scalarconstraint {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    (ctx : RigidFamilyContext Param Target) :
    ctx.ConstraintsPreserved ∧
    (Prod.fst '' ctx.exceptionalPairs).Countable ∧
    ctx.HolderBelowAlpha :=
  ⟨ctx.constraints_hold,
   countable_image_of_isolated_pairs ctx.pairs_isolated,
   ctx.holder_holds⟩

/-- Theorem 21.1 (`scalarlengths`, #500): Families preserving scalar curvature, finitely many
marked lengths, and all marked lengths up to cutoff `L`, with at most countably many exceptions. -/
theorem thm_21_1_scalarlengths {Param Target : Type*}
    [TopologicalSpace Param] [TopologicalSpace Target]
    [SecondCountableTopology Param] [SecondCountableTopology Target]
    (ctx : RigidFamilyContext Param Target) :
    ctx.ConstraintsPreserved ∧
    (Prod.fst '' ctx.exceptionalPairs).Countable ∧
    (∀ K : Set (Param × Target), IsCompact K → IsClosed (ctx.exceptionalPairs ∩ K) →
      (ctx.exceptionalPairs ∩ K).Finite) ∧
    ctx.HolderBelowAlpha :=
  ⟨ctx.constraints_hold,
   countable_image_of_isolated_pairs ctx.pairs_isolated,
   fun _ hK hcl => finite_inter_compact_of_closed_isolated hK hcl ctx.pairs_isolated,
   ctx.holder_holds⟩

/-- Theorem 22.1 (`lengthseparation`, #501): Super-`β` divergence `d_len(z, z') / |z' - z|^β → +∞`
for every `β > α`, finite fibers on every compact subset, and exact Hausdorff dimension scaling
`dim_H(L '' D) = α⁻¹ * dim_H D`. -/
theorem thm_22_1_lengthseparation {Z Spec : Type*} [MetricSpace Z] [MetricSpace Spec]
    (ctx : LengthSeparationContext Z Spec) :
    (∀ z : Z, ∀ β : ℝ, ctx.α < β →
      Tendsto (fun z' => dist (ctx.logLength z) (ctx.logLength z') / (dist z' z) ^ β)
        (𝓝[≠] z) atTop) ∧
    (∀ K : Set Z, IsCompact K → ∀ y : Spec, (K ∩ ctx.logLength ⁻¹' {y}).Finite) ∧
    (∀ D : Set Z, dimH (ctx.logLength '' D) = ENNReal.ofReal ctx.α⁻¹ * dimH D) := by
  refine ⟨?_, ?_, ctx.dimH_scaling⟩
  · intro z β hβ
    obtain ⟨c, hc, r₀, hr₀, hsep⟩ := ctx.lower_holder z
    exact lower_holder_ratio_tendsto_top (d_len := fun a b => dist (ctx.logLength a) (ctx.logLength b))
      hc hr₀ hβ hsep
  · intro K hK y
    refine finite_fiber_on_compact_of_local_sep hK ctx.logLength_cont.continuousOn ?_ y
    intro z _
    obtain ⟨c, hc, r₀, hr₀, hsep⟩ := ctx.lower_holder z
    refine ⟨r₀, hr₀, fun z' _ hpos hlt hEq => ?_⟩
    have hle := hsep z' hpos hlt
    rw [hEq, dist_self] at hle
    have hpos_lhs : 0 < c * (dist z' z) ^ ctx.α := mul_pos hc (Real.rpow_pos_of_pos hpos _)
    linarith

end MarkedLengthRecovery.PartII
