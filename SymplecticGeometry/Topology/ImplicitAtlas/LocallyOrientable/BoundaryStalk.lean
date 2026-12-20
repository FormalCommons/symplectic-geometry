/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart
public import TauCeti.Topology.Homeomorph.Action
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.IntegralCoefficients
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusBoundary
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The stabilizer action on the stalks of the orientation sheaf of `X_I^reg` on the boundary

Let `𝒜` be an implicit atlas with boundary, `x` a point of the regular locus `X_I^reg` on the
boundary `∂X_I`, and `g ∈ Γ_I` an element fixing `x`. Give `X_I^reg` its charts
`TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace`, so that it has an orientation sheaf
with coefficients in a commutative ring `k`. The homeomorphism of `X_I^reg` by which `g` acts
induces, through `SymplecticGeometry.orientationSheafStalkIsoOfIsHomeomorph` and `g x = x`, an
endomorphism of the stalk at `x` of that sheaf.

At a point of the boundary, the library's local orientability of an atlas with boundary
(`TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable`) asks for Tau Ceti's condition
(`TauCeti.ImplicitAtlas.IsLocallyOrientable`) for the boundary atlas
`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`: a condition on the action of `g` on the
integral local homology `Hₙ(∂X_I, ∂X_I ∖ {x}; ULift ℤ)`, `n = d - 1 + dim E_I`, while Pardon's is
a condition on the stalks of the orientation sheaf of `X_I^reg`. This file compares the two. Its
main theorem, whose name is too long to quote on one line here, ends in
`_restrictAct_hom_comp_eqToHom_eq_intCast_smul_of_mem_boundary` and lives in the namespace
`TauCeti.ImplicitAtlasWithBoundary`. It says that if `g` acts on that integral local homology as
multiplication by an integer `u`, it acts on the stalk as multiplication by the image of `u` in
`k`. Such a `u` is `1` or `-1`
(`TauCeti.eq_one_or_eq_neg_one_of_localHomologyMap_uliftInt_eq_zsmul`).

The proof reads the stalk map, through the boundary isomorphism
`SymplecticGeometry.orientationSheafStalkIso`, as the map of local homology of the manifold
boundary of `X_I^reg` that the restriction of `g` induces
(`orientationSheafStalkIsoOfIsHomeomorph_halfSpaceOrSelf_hom_comp_eqToHom_eq_zsmul_iff`, in the
namespace `SymplecticGeometry`);
that manifold boundary is an open invariant subset of `∂X_I`
(`TauCeti.ImplicitAtlasWithBoundary.isOpenEmbedding_regLocusBoundaryInclusion` and
`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryInclusion_act`), so Tau Ceti's
`TauCeti.localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding` passes to `∂X_I`; there
`TauCeti.localHomologyMap_eq_intCast_smul_of_uliftInt` changes the coefficients from `ULift ℤ` to
`k`, with a chart of the boundary atlas
(`TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_of_mem_regLocus`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.2
  and A.6.2, and Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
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

/-- **The stabilizer action on the stalks of the orientation sheaf of `X_I^reg` on the
boundary.** Let `x` be a point of the regular locus `X_I^reg` on the boundary `∂X_I`, and
`g ∈ Γ_I` an element fixing `x`. If `g` acts on the integral local homology
`Hₙ(∂X_I, ∂X_I ∖ {x}; ULift ℤ)` of the thickening `∂X_I` of the boundary atlas,
`n = d - 1 + dim E_I`, as multiplication by an integer `u`, then the endomorphism of the stalk at
`x` of the orientation sheaf of `X_I^reg` (for the charts `regLocusChartedSpace I`) given by the
homeomorphism by which `g` acts on `X_I^reg`, followed by the identification of the stalks at
`g x = x`, is multiplication by the image of `u` in the commutative ring `k`. -/
theorem
 orientationSheafStalkIsoOfIsHomeomorph_restrictAct_hom_comp_eqToHom_eq_intCast_smul_of_mem_boundary
    (k : Type w) [CommRing k] {I : Finset A} (x : 𝒜.regLocus I) (hxb : (x : T I) ∈ 𝒜.boundary I)
    (g : (α : I) → Γ α) (hg : act I g x = x) {n : ℕ}
    (hn : (n : ℤ) = d - 1 + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) {u : ℤ}
    (h : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
      (ImplicitAtlas.restrictAct act 𝒜.boundary 𝒜.act_mem_boundary I g).toContinuousMap
      (Homeomorph.preimage_singleton_subset_of_apply_eq (x := ⟨x, hxb⟩)
        (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg))) n = u • 𝟙 _) :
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
  have hx : x ∈ 𝓘.boundary (𝒜.regLocus I) := by rw [boundary_regLocus]; exact hxb
  set y : 𝓘.boundary (𝒜.regLocus I) := ⟨x, hx⟩
  rw [Int.cast_smul_eq_zsmul,
    orientationSheafStalkIsoOfIsHomeomorph_halfSpaceOrSelf_hom_comp_eqToHom_eq_zsmul_iff k
      e.toContinuousMap (Homeomorph.isHomeomorph _) y
      (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg)),
    ← Int.cast_smul_eq_zsmul k]
  have hdim : 𝒜.regLocusDim I - 1 = n := by rw [regLocusDim_def]; omega
  rw [hdim]
  -- change of coefficients on `∂X_I`, with a chart of the boundary atlas at `x`
  have hxreg : (⟨x, hxb⟩ : 𝒜.boundary I) ∈ 𝒜.boundaryAtlas.regLocus I := by
    rw [regLocus_boundaryAtlas]
    exact x.property
  obtain ⟨n', hn', φ, hxφ⟩ := 𝒜.boundaryAtlas.exists_openPartialHomeomorph_of_mem_regLocus hxreg
  have hk := localHomologyMap_eq_intCast_smul_of_uliftInt k
    (φ.transHomeomorph Homeomorph.ulift.{w}.symm) hxφ
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]; omega) _ h
  rw [Int.cast_smul_eq_zsmul] at hk ⊢
  -- `hk` holds at the image of `y` in `∂X_I`, which is the point `x` of `∂X_I`
  have hk' : ∀ (p : 𝒜.boundary I) (_ : p = ⟨x, hxb⟩)
      (hF : (ImplicitAtlas.restrictAct act 𝒜.boundary 𝒜.act_mem_boundary I g).toContinuousMap ⁻¹'
        {p} ⊆ {p}),
      localHomologyMap (ModuleCat.of k k)
        (ImplicitAtlas.restrictAct act 𝒜.boundary 𝒜.act_mem_boundary I g).toContinuousMap hF n =
        u • 𝟙 _ := by
    rintro _ rfl _
    exact hk
  have hjy : 𝒜.regLocusBoundaryInclusion I y = ⟨x, hxb⟩ :=
    Subtype.ext (𝒜.coe_regLocusBoundaryInclusion_apply I y)
  have hFy : ImplicitAtlas.restrictAct act 𝒜.boundary 𝒜.act_mem_boundary I g
      (𝒜.regLocusBoundaryInclusion I y) = 𝒜.regLocusBoundaryInclusion I y := by
    rw [hjy]
    exact Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg)
  -- the manifold boundary of `X_I^reg` is an open invariant subset of `∂X_I`
  exact (localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding (ModuleCat.of k k)
    (𝒜.isOpenEmbedding_regLocusBoundaryInclusion I) y
    (fun z ↦ (𝒜.regLocusBoundaryInclusion_act I g z).symm) _
    (Homeomorph.preimage_singleton_subset_of_apply_eq hFy) n u).1
    (hk' _ hjy _)

end TauCeti.ImplicitAtlasWithBoundary
