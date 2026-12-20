/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.IntegralCoefficients
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The stabilizer action on the stalks of the orientation sheaf of `X_I^reg` off the boundary

Let `𝒜` be an implicit atlas with boundary, `x` a point of the regular locus `X_I^reg` off the
boundary `∂X_I`, and `g ∈ Γ_I` an element fixing `x`. Give `X_I^reg` its charts
`TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace`, so that it has an orientation sheaf
with coefficients in a commutative ring `k`. The homeomorphism of `X_I^reg` by which `g` acts
induces, through `SymplecticGeometry.orientationSheafStalkIsoOfIsHomeomorph` and `g x = x`, an
endomorphism of the stalk at `x` of that sheaf.

At a point off the boundary, the library's local orientability of an atlas with boundary
(`TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable`) asks for Tau Ceti's condition
(`TauCeti.ImplicitAtlas.IsLocallyOrientable`) on the action of `g` on the integral local homology
`Hₙ(X_I, X_I ∖ {x}; ULift ℤ)`, `n = d + dim E_I`, while Pardon's is a condition on the stalks of
the orientation sheaf. This file compares the two: the theorem
`orientationSheafStalkIsoOfIsHomeomorph_restrictAct_hom_comp_eqToHom_eq_intCast_smul`, in the
namespace `TauCeti.ImplicitAtlasWithBoundary`,
says that if `g` acts on the integral local homology as multiplication by an integer `u`, it acts
on the stalk as multiplication by the image of `u` in `k`. Such a `u` is `1` or `-1`
(`TauCeti.eq_one_or_eq_neg_one_of_localHomologyMap_uliftInt_eq_zsmul`).

The proof reads the stalk map as the map of local homology of the manifold interior of
`X_I^reg`
(`SymplecticGeometry.orientationSheafStalkIsoOfIsHomeomorph_hom_comp_eqToHom_eq_zsmul_iff`),
which is the complement of `∂X_I` (`TauCeti.ImplicitAtlasWithBoundary.interior_regLocus`); passes
to `X_I` along the open embedding of that interior, by Tau Ceti's
`TauCeti.localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding`; and changes the coefficients from
`ULift ℤ` to `k` by `TauCeti.localHomologyMap_eq_intCast_smul_of_uliftInt`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.2
  and A.6.2.
-/

public section

open CategoryTheory Topology SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The stabilizer action on the stalks of the orientation sheaf of `X_I^reg` off the
boundary.** Let `x` be a point of the regular locus `X_I^reg` off the boundary `∂X_I`, and
`g ∈ Γ_I` an element fixing `x`. If `g` acts on the integral local homology
`Hₙ(X_I, X_I ∖ {x}; ULift ℤ)`, `n = d + dim E_I`, as multiplication by an integer `u`, then the
endomorphism of the stalk at `x` of the orientation sheaf of `X_I^reg` (for the charts
`regLocusChartedSpace I`) given by the homeomorphism by which `g` acts on `X_I^reg`, followed by
the identification of the stalks at `g x = x`, is multiplication by the image of `u` in the
commutative ring `k`. -/
theorem orientationSheafStalkIsoOfIsHomeomorph_restrictAct_hom_comp_eqToHom_eq_intCast_smul
    (k : Type w) [CommRing k] {I : Finset A} (x : 𝒜.regLocus I) (hxb : (x : T I) ∉ 𝒜.boundary I)
    (g : (α : I) → Γ α) (hg : act I g x = x) {n : ℕ}
    (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) {u : ℤ}
    (h : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
      (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n = u • 𝟙 _) :
    letI := 𝒜.regLocusChartedSpace I
    (orientationSheafStalkIsoOfIsHomeomorph k (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (ImplicitAtlas.restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I g).toContinuousMap
        (Homeomorph.isHomeomorph _) x).hom ≫
      eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
        (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg))) =
      (u : k) • 𝟙 _ := by
  let := 𝒜.regLocusChartedSpace I
  set 𝓘 := modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)
  set e := ImplicitAtlas.restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I g
  have hx : x ∈ 𝓘.interior (𝒜.regLocus I) := by rw [interior_regLocus]; exact hxb
  set y : 𝓘.interior (𝒜.regLocus I) := ⟨x, hx⟩
  rw [Int.cast_smul_eq_zsmul, orientationSheafStalkIsoOfIsHomeomorph_hom_comp_eqToHom_eq_zsmul_iff
    k 𝓘 e.toContinuousMap (Homeomorph.isHomeomorph _) y
      (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg)),
    ← Int.cast_smul_eq_zsmul k]
  have hdim : Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      n := by
    rw [finrank_ulift, finrank_euclideanSpace_fin, regLocusDim_def]
    omega
  subst hdim
  refine localHomologyMap_eq_intCast_smul_of_uliftInt k (chartAt _ y) (mem_chart_source _ y)
    rfl _ ?_
  -- The manifold interior of `X_I^reg` is open in `X_I`.
  have hemb : IsOpenEmbedding (fun z : 𝓘.interior (𝒜.regLocus I) ↦ (z.val : T I)) :=
    (𝒜.isOpen_regLocus I).isOpenEmbedding_subtypeVal.comp
      (𝓘.isOpen_interior_of_finiteDimensional _).isOpenEmbedding_subtypeVal
  exact (localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ)) hemb y
    (fun z ↦ (ImplicitAtlas.coe_restrictAct_apply _ _).symm) _
    (Homeomorph.preimage_singleton_subset_of_apply_eq hg) _ u).1 h

end TauCeti.ImplicitAtlasWithBoundary
