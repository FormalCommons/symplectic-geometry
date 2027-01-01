/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.Proper
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Deformation
public import SymplecticGeometry.Topology.Sets.Compacts
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict
import SymplecticGeometry.Topology.Sheaves.KPresheaf.Pushforward

/-!
# The pushed-forward partial virtual complexes of a closed subthickening

Let `𝒞 = (𝒜.restrictThickening hC Y hY).restrictRegLocus hR` be the restriction of an implicit
atlas `𝒜` on `X` to a subthickening over a **closed** set `Y ⊆ X`, so that the inclusion
`Y → X` is proper (`IsClosed.isProperMap_subtypeVal`). Tau Ceti's inclusion of partial virtual
complexes (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion`) maps the partial virtual
complexes of `𝒞` to the pullback along `Y → X` of those of `𝒜`: at a compact `L ⊆ Y` it is a map
`R^𝒞_IJ(L) ⟶ R^𝒜_IJ(L)`. This file gives the other form, a map of K-presheaves on `X`
from the pushforward along `Y → X` (`TopCat.KPresheaf.pushforward`) of the partial virtual
complexes of `𝒞` to those of `𝒜`, whose component at a compact `K ⊆ X` is a map
`R^𝒞_IJ(K ∩ Y) ⟶ R^𝒜_IJ(K)`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion`). It is not a composite of
the pullback form with restrictions, since the restriction between `K ∩ Y` and `K` goes the other
way; it is induced, on invariant relative chains, by the inclusion of deformation pairs
`(D^𝒞, D^𝒞 ∖ Z_(K ∩ Y)) ⟶ (D^𝒜, D^𝒜 ∖ Z_K)`
(`TauCeti.ImplicitAtlas.Core.deformationPairInclusion`): the deformation spaces of `𝒞` lie over
`Y`, so a point of them outside the support of `K ∩ Y` is outside the support of `K`
(`TauCeti.ImplicitAtlas.Core.mapsTo_deformationInclusion_compl_deformationSupportHom`). These
maps of pairs, natural in `K`, are the map of deformation pairs
`TauCeti.ImplicitAtlas.Core.deformationPairPresheafHom` induced by the inclusion of deformation
spaces, along the proper preimage on the side of `𝒞` and the identity on the side of `𝒜`.

The map commutes with the comparisons of partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion_comp_
partialVirtualComplexMap`) and with the weighted interval arrows
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion_comp_
partialVirtualComplexArrow`), with the same weights `|Γ_(J ∖ J')|⁻¹`, since the groups of `𝒞` are
those of `𝒜`. Both are the case of the shared lemmas for maps along supports
(`whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexMap_app`
and its version for the interval arrows, in
`SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Deformation`) where the map
is the inclusion of deformation spaces, which commutes with the comparison maps of deformation
spaces (`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationMap`), and the compact sets
are read along the proper preimage on the side of `𝒞` and unchanged on the side of `𝒜`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6
  (the partial virtual complexes and their interval arrows) and §§6.1–6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {C : ∀ I : Finset A, Set (T I)}
  {hC : 𝒜.IsSubthickening C} {Y : Set X} {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y}
  {R : ∀ I : Finset A, Set (C I)} (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R)
  (hYc : IsClosed Y) (k : Type u) [CommRing k] (d : ℤ)

/-- The inclusion of deformation spaces maps the complement of `Z_(K ∩ Y) ⊆ D^𝒞_(I,J,B)` into the
complement of `Z_K ⊆ D^𝒜_(I,J,B)`, for every compact set `K ⊆ X`: here `Z_(K ∩ Y)` is the support
of the compact preimage of `K` under the proper inclusion `Y → X`
(`TopologicalSpace.Compacts.properPreimage`). -/
theorem mapsTo_deformationInclusion_compl_deformationSupportHom (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    Set.MapsTo (deformationInclusion hR I hJB)
      ((((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSupportHom I hJB).comp
        (Compacts.properPreimageOrderHom hYc.isProperMap_ofHom_subtypeVal) K)ᶜ
      (𝒜.deformationSupportHom I hJB K)ᶜ :=
  fun p hp h ↦ hp (deformationSupport_mono
    (Compacts.coe_properPreimage hYc.isProperMap_ofHom_subtypeVal K).superset
    ((deformationInclusion_mem_deformationSupport_iff hR p).1 h))

/-- **The inclusion of the pushed-forward partial virtual complexes** `R^𝒞_IJ(K ∩ Y) ⟶ R^𝒜_IJ(K)`
of the restriction `𝒞` of `𝒜` to a subthickening over a closed set `Y ⊆ X`, with regular loci
`R_I`: a map of K-presheaves on `X` from the pushforward along the proper inclusion `Y → X`
(`TopCat.KPresheaf.pushforward`) of the partial virtual complex of `𝒞` to that of `𝒜`. On a compact
set `K ⊆ X` it is the map of invariant relative chains
`C_(d + m_B - q)(D^𝒞, D^𝒞 ∖ Z_(K ∩ Y); o_(E_B)^∨)^(Γ_B) → C_(d + m_B - q)(D^𝒜, D^𝒜 ∖ Z_K;
o_(E_B)^∨)^(Γ_B)` induced by the inclusion of deformation pairs: the map of deformation pairs
(`TauCeti.ImplicitAtlas.Core.deformationPairPresheafHom`) induced by the inclusion of deformation
spaces, for the supports `K ↦ Z_(K ∩ Y)` of `𝒞` and `K ↦ Z_K` of `𝒜`. Both complexes are formed
with the same virtual dimension `d`. -/
def partialVirtualComplexPushforwardInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal Y))
        hYc.isProperMap_ofHom_subtypeVal).obj
      (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplex k d I hJB) ⟶
      𝒜.partialVirtualComplex k d I hJB :=
  Functor.whiskerRight
    (deformationPairPresheafHom (Compacts.properPreimageOrderHom hYc.isProperMap_ofHom_subtypeVal)
      OrderHom.id I hJB (deformationInclusion hR I hJB) (deformationInclusion_deformationAction hR)
      (mapsTo_deformationInclusion_compl_deformationSupportHom hR hYc I hJB))
    (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))

variable {hYc k d}

/-- The inclusion of the pushed-forward partial virtual complexes is the map of invariant
relative chains of the map of deformation pairs induced by the inclusion of deformation spaces,
along the proper preimage on the side of `𝒞` and the identity on the side of `𝒜`. -/
theorem partialVirtualComplexPushforwardInclusion_def (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    partialVirtualComplexPushforwardInclusion hR hYc k d I hJB =
      Functor.whiskerRight
        (deformationPairPresheafHom
          (Compacts.properPreimageOrderHom hYc.isProperMap_ofHom_subtypeVal) OrderHom.id I hJB
          (deformationInclusion hR I hJB) (deformationInclusion_deformationAction hR)
          (mapsTo_deformationInclusion_compl_deformationSupportHom hR hYc I hJB))
        (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The component at `K` of the inclusion of the pushed-forward partial virtual complexes is the
map of invariant relative chains induced by the inclusion of the deformation pair of `K ∩ Y` into
that of `K`. -/
theorem partialVirtualComplexPushforwardInclusion_app (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (partialVirtualComplexPushforwardInclusion hR hYc k d I hJB).app K =
      (invariantChainsFunctor ρ k B _).map
        (deformationPairInclusion hR I hJB (K := K.unop)
          (K' := Compacts.properPreimage hYc.isProperMap_ofHom_subtypeVal K.unop)
          (Compacts.coe_properPreimage _ _).superset) := by
  rw [partialVirtualComplexPushforwardInclusion_def, Functor.whiskerRight_app]
  -- Both maps of pairs are induced by the inclusion of deformation spaces.
  refine congrArg _ (NatTrans.ext (funext fun y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _
      fun p : ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB ↦ ?_)))
  exact (deformationPairPresheafHom_app_app_fst_apply I hJB _ _ _ K y p).trans
    (deformationPairInclusion_app_fst_apply hR I hJB _ y p).symm

/-- **The inclusion of the pushed-forward partial virtual complexes commutes with their
comparisons** `R_IJ ⟶ R_I'J'` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`), for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`, those of `𝒞` being pushed forward along `Y → X`. -/
@[reassoc]
theorem partialVirtualComplexPushforwardInclusion_comp_partialVirtualComplexMap
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    partialVirtualComplexPushforwardInclusion hR hYc k d I hJB ≫
        𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB =
      (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal Y))
          hYc.isProperMap_ofHom_subtypeVal).map
          (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplexMap k d hII'
            hI'J' hJ'J hJB) ≫
        partialVirtualComplexPushforwardInclusion hR hYc k d I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app]
  -- the map of deformation pairs of the inclusion, for `φ₁` the proper preimage and `φ₂ = id`
  exact whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexMap_app
    (φ₁ := Compacts.properPreimageOrderHom hYc.isProperMap_ofHom_subtypeVal)
    (φ₂ := OrderHom.id) k d hII' hI'J' hJ'J hJB _ _ _ _ _ _
    (fun p ↦ deformationInclusion_deformationMap hR hII' (hII'.trans hI'J') hJ'J hJB subset_rfl
      p 0) K

/-- **The inclusion of the pushed-forward partial virtual complexes commutes with the interval
arrows** (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`), those of `𝒞` being pushed
forward along `Y → X`: the comparisons commute with it, and the weights `|Γ_(J ∖ J')|⁻¹` are the
same, since the groups of the restriction are those of `𝒜`. -/
@[reassoc]
theorem partialVirtualComplexPushforwardInclusion_comp_partialVirtualComplexArrow
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    partialVirtualComplexPushforwardInclusion hR hYc k d I hJB ≫
        𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB =
      (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal Y))
          hYc.isProperMap_ofHom_subtypeVal).map
          (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplexArrow k hΓ d
            hII' hI'J' hJ'J hJB) ≫
        partialVirtualComplexPushforwardInclusion hR hYc k d I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app]
  exact whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexArrow_app
    (φ₁ := Compacts.properPreimageOrderHom hYc.isProperMap_ofHom_subtypeVal)
    (φ₂ := OrderHom.id) k d hΓ hII' hI'J' hJ'J hJB _ _ _ _ _ _
    (fun p ↦ deformationInclusion_deformationMap hR hII' (hII'.trans hI'J') hJ'J hJB subset_rfl
      p 0) K

end TauCeti.ImplicitAtlas.Core

end
