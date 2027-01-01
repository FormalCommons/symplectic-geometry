/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pushforward
public import SymplecticGeometry.Topology.Sets.Compacts

/-!
# Transport of the relative cone along a homeomorphism

For a proper map `g : Y → Y'`, the pushforward along `g` of the relative cone K-presheaf of
`(M, N)` on the compact sets of `Y` along a support map `Z` is the relative cone K-presheaf of
`(M, N)` on the compact sets of `Y'` along the support map `K ↦ Z(g⁻¹(K))`
(`SymplecticGeometry.pushforward_obj_relativeConeKPresheafOf`). So, for a homeomorphism
`φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the maps of relative cones that `φ` and
`φ.symm` induce (`SymplecticGeometry.relativeConeKPresheafOfMap`), which are inverse to each other
(`SymplecticGeometry.relativeConeKPresheafOfMap_homeomorph_hom_inv_id`), identify the pushforward
along `φ` of the relative cone K-presheaf of `(M, N)` with that of `(M', N')`
(`SymplecticGeometry.relativeConeKPresheafOfPushforwardIsoOfHomeomorph`).

For tame boundary subsets `N` and `N'` of Hausdorff `(n + 1)`-manifolds with boundary, taking the
cohomology in degree `0` gives the transport of the K-sheaf
`SymplecticGeometry.relativeConeHomologyZeroKSheaf` along `φ`
(`SymplecticGeometry.relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph`), and, through the
comparison `TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso` of the pushforward of the sheaf of
a K-sheaf with the sheaf of the pushforward K-sheaf, that of the sheaf
`SymplecticGeometry.relativeConeHomologyZeroSheaf`
(`SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph`). Its source is
written as the pushforward along `(TopCat.isoOfHomeo φ).hom`, as in
`SymplecticGeometry.orientationRelBoundarySheafPushforwardIsoOfHomeomorph`. On components at
compact sets, the transported section has at a compact `K ⊆ M'` the image under the map on `H⁰`
of `φ` of the component of the section at any compact `L ⊇ φ⁻¹(K)`, restricted to `φ⁻¹(K)`
(`SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict`).

The construction follows that of `TauCeti.localHomologySheafPushforwardIso` for the local homology
K-sheaves, with the maps of relative cones in place of those of local homology.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cones.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace TauCeti
open scoped Manifold

universe w v u

namespace SymplecticGeometry

section KPresheaf

variable {M M' : Type w} [TopologicalSpace M] [TopologicalSpace M'] {N : Set M} {N' : Set M'}
  {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A] [Abelian A] (R : A) (p : ℤ)

/-- For a proper map `g : Y → Y'` and a support map `Z` on the compact sets of `Y`, the
pushforward along `g` of the relative cone K-presheaf of `(M, N)` along `Z` is the relative cone
K-presheaf of `(M, N)` on the compact sets of `Y'` along the support map `K ↦ Z(g⁻¹(K))`. -/
theorem pushforward_obj_relativeConeKPresheafOf {Y Y' : TopCat.{w}} (Z : Compacts Y →o Set M)
    (g : C(Y, Y')) (hg : IsProperMap g) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom g) hg).obj (relativeConeKPresheafOf R N Z p) =
      relativeConeKPresheafOf R N (Z.comp (Compacts.properPreimageOrderHom (f := g) hg)) p := by
  rw [relativeConeKPresheafOf_def, relativeConeKPresheafOf_def, relativeConeInclusion_def,
    relativeConeInclusion_def]
  have key : ∀ (S : Compacts Y' →o Set N)
      (_ : S = (relativeConeSupportOf N Z).comp (Compacts.properPreimageOrderHom (f := g) hg))
      (h : ∀ K, ContinuousMap.subtypeVal N ⁻¹'
        (Z.comp (Compacts.properPreimageOrderHom (f := g) hg)) K ⊆ S K),
      (TopCat.KPresheaf.pushforward (TopCat.ofHom g) hg).obj
        (NatTrans.mappingConeFunctor (localChainKPresheafMap R (ContinuousMap.subtypeVal N)
          (subtypeVal_preimage_subset_relativeConeSupportOf N Z) p)) =
        NatTrans.mappingConeFunctor
          (localChainKPresheafMap R (ContinuousMap.subtypeVal N) h p) := by
    rintro S rfl h
    have e : Functor.whiskerLeft (Compacts.properPreimage_mono hg).functor.op
        (localChainKPresheafMap R (ContinuousMap.subtypeVal N)
          (subtypeVal_preimage_subset_relativeConeSupportOf N Z) p) =
        localChainKPresheafMap R (ContinuousMap.subtypeVal N) (X := Y')
          (Z := (relativeConeSupportOf N Z).comp (Compacts.properPreimageOrderHom (f := g) hg))
          (Z' := Z.comp (Compacts.properPreimageOrderHom (f := g) hg)) h p := by
      ext K : 2
      rw [Functor.whiskerLeft_app, localChainKPresheafMap_app, localChainKPresheafMap_app]
      rfl
    exact congrArg NatTrans.mappingConeFunctor e
  exact key _ (OrderHom.ext _ _ (funext fun K ↦ by
    simp only [OrderHom.comp_coe, Function.comp_apply]
    rw [relativeConeSupportOf_apply, relativeConeSupportOf_apply]; rfl)) _

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the map of relative
cones that `φ` induces, followed by the one that `φ.symm` induces, is the identity. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfMap_homeomorph_hom_inv_id {Y : TopCat.{w}} {Z : Compacts Y →o Set M}
    {Z' : Compacts Y →o Set M'} (φ : M ≃ₜ M') (hN : MapsTo φ N N') (hN' : MapsTo φ.symm N' N)
    (hZ : ∀ K, φ ⁻¹' Z' K ⊆ Z K) (hZ' : ∀ K, φ.symm ⁻¹' Z K ⊆ Z' K) :
    relativeConeKPresheafOfMap φ.toContinuousMap hN hZ p R ≫
        relativeConeKPresheafOfMap φ.symm.toContinuousMap hN' hZ' p R = 𝟙 _ := by
  refine (relativeConeKPresheafOfMap_comp _ _ _ _ _ _ _ _).trans ?_
  -- the composite is the identity of `M` only up to an equality, which is generalized here
  have key : ∀ (g : C(M, M)) (_ : g = ContinuousMap.id M) (hN : MapsTo g N N)
      (hZ : ∀ K, g ⁻¹' Z K ⊆ Z K), relativeConeKPresheafOfMap g hN hZ p R = 𝟙 _ := by
    rintro g rfl hN hZ
    exact relativeConeKPresheafOfMap_id (p := p) (R := R) hN hZ
  exact key _ (by ext; simp) _ _

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the map of relative
cones that `φ.symm` induces, followed by the one that `φ` induces, is the identity. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfMap_homeomorph_inv_hom_id {Y : TopCat.{w}} {Z : Compacts Y →o Set M}
    {Z' : Compacts Y →o Set M'} (φ : M ≃ₜ M') (hN : MapsTo φ N N') (hN' : MapsTo φ.symm N' N)
    (hZ : ∀ K, φ ⁻¹' Z' K ⊆ Z K) (hZ' : ∀ K, φ.symm ⁻¹' Z K ⊆ Z' K) :
    relativeConeKPresheafOfMap φ.symm.toContinuousMap hN' hZ' p R ≫
        relativeConeKPresheafOfMap φ.toContinuousMap hN hZ p R = 𝟙 _ := by
  simpa using relativeConeKPresheafOfMap_homeomorph_hom_inv_id R p φ.symm hN' hN hZ' hZ

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the pushforward along
`φ` of the relative cone K-presheaf of `(M, N)` is that of `(M', N')`: at a compact `K ⊆ M'`,
the map of relative cones from the cone of `(M, N)` at `φ⁻¹(K)` to that of `(M', N')` at `K`
that `φ` induces (`relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom`), with inverse the map
that `φ.symm` induces (`relativeConeKPresheafOfPushforwardIsoOfHomeomorph_inv`). -/
def relativeConeKPresheafOfPushforwardIsoOfHomeomorph (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom φ.toContinuousMap) φ.isProperMap).obj
        (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p) ≅
      relativeConeKPresheafOf R N' (Compacts.coeOrderHom (TopCat.of M')) p :=
  eqToIso (pushforward_obj_relativeConeKPresheafOf R p (Compacts.coeOrderHom (TopCat.of M))
      (Y' := TopCat.of M') φ.toContinuousMap φ.isProperMap) ≪≫
    { hom := relativeConeKPresheafOfMap φ.toContinuousMap hN
        (Z' := Compacts.coeOrderHom (TopCat.of M')) (fun _ ↦ Subset.rfl) p R
      inv := relativeConeKPresheafOfMap φ.symm.toContinuousMap hN'
        (Z := Compacts.coeOrderHom (TopCat.of M')) (fun _ _ hx ↦ by simpa using hx) p R
      hom_inv_id := relativeConeKPresheafOfMap_homeomorph_hom_inv_id _ _ _ _ _ _ _
      inv_hom_id := relativeConeKPresheafOfMap_homeomorph_inv_hom_id _ _ _ _ _ _ _ }

/-- `relativeConeKPresheafOfPushforwardIsoOfHomeomorph` is the identification
`pushforward_obj_relativeConeKPresheafOf` followed by the isomorphism whose two maps are the maps
of relative cones that `φ` and `φ.symm` induce. -/
lemma relativeConeKPresheafOfPushforwardIsoOfHomeomorph_def (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) :
    relativeConeKPresheafOfPushforwardIsoOfHomeomorph R p φ hN hN' =
      eqToIso (pushforward_obj_relativeConeKPresheafOf R p (Compacts.coeOrderHom (TopCat.of M))
          (Y' := TopCat.of M') φ.toContinuousMap φ.isProperMap) ≪≫
        { hom := relativeConeKPresheafOfMap φ.toContinuousMap hN
            (Z' := Compacts.coeOrderHom (TopCat.of M')) (fun _ ↦ Subset.rfl) p R
          inv := relativeConeKPresheafOfMap φ.symm.toContinuousMap hN'
            (Z := Compacts.coeOrderHom (TopCat.of M')) (fun _ _ hx ↦ by simpa using hx) p R
          hom_inv_id := relativeConeKPresheafOfMap_homeomorph_hom_inv_id _ _ _ _ _ _ _
          inv_hom_id := relativeConeKPresheafOfMap_homeomorph_inv_hom_id _ _ _ _ _ _ _ } :=
  (rfl)

/-- The isomorphism `relativeConeKPresheafOfPushforwardIsoOfHomeomorph` is the map of relative
cones `relativeConeKPresheafOfMap` of `φ`, for the support map `K ↦ φ⁻¹(K)` on the compact sets
of `M'`, read through `pushforward_obj_relativeConeKPresheafOf`. -/
lemma relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) :
    (relativeConeKPresheafOfPushforwardIsoOfHomeomorph R p φ hN hN').hom =
      eqToHom (pushforward_obj_relativeConeKPresheafOf R p (Compacts.coeOrderHom (TopCat.of M))
          (Y' := TopCat.of M') φ.toContinuousMap φ.isProperMap) ≫
        relativeConeKPresheafOfMap φ.toContinuousMap hN (Y := TopCat.of M')
          (Z := (Compacts.coeOrderHom (TopCat.of M)).comp
            (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap))
          (Z' := Compacts.coeOrderHom (TopCat.of M')) (fun _ ↦ Subset.rfl) p R :=
  (rfl)

/-- The inverse of `relativeConeKPresheafOfPushforwardIsoOfHomeomorph` is the map of relative
cones `relativeConeKPresheafOfMap` of `φ.symm`, into the relative cones for the support map
`K ↦ φ⁻¹(K)` on the compact sets of `M'`, read through
`pushforward_obj_relativeConeKPresheafOf`. -/
lemma relativeConeKPresheafOfPushforwardIsoOfHomeomorph_inv (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) :
    (relativeConeKPresheafOfPushforwardIsoOfHomeomorph R p φ hN hN').inv =
      relativeConeKPresheafOfMap φ.symm.toContinuousMap hN' (Y := TopCat.of M')
          (Z := Compacts.coeOrderHom (TopCat.of M'))
          (Z' := (Compacts.coeOrderHom (TopCat.of M)).comp
            (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap))
          (fun _ _ hx ↦ by simpa using hx) p R ≫
        eqToHom (pushforward_obj_relativeConeKPresheafOf R p (Compacts.coeOrderHom (TopCat.of M))
          (Y' := TopCat.of M') φ.toContinuousMap φ.isProperMap).symm :=
  (rfl)

end KPresheaf

variable {n : ℕ} {M M' : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] {N : Set M} {N' : Set M'} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ)

/-- For a homeomorphism `φ : M ≃ₜ M'` of Hausdorff `(n + 1)`-manifolds with boundary and tame
boundary subsets `N ⊆ M` and `N' ⊆ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the pushforward
along `φ` of the K-sheaf `relativeConeHomologyZeroKSheaf S hN` is
`relativeConeHomologyZeroKSheaf S hN'`: the cohomology in degree `0` of
`relativeConeKPresheafOfPushforwardIsoOfHomeomorph`. -/
def relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
    (TopCat.KSheaf.pushforward (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom
        φ.isProperMap).obj (relativeConeHomologyZeroKSheaf S hN) ≅
      relativeConeHomologyZeroKSheaf S hN' :=
  haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
  ObjectProperty.isoMk _
    (eqToIso (congrArg (TopCat.KPresheaf.pushforward _ φ.isProperMap).obj
        (relativeConeHomologyZeroKSheaf_obj S hN)) ≪≫
      Functor.isoWhiskerRight
        (relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN')
        (HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ≪≫
      eqToIso (relativeConeHomologyZeroKSheaf_obj S hN').symm)

/-- `relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph` is the isomorphism of K-sheaves
given by the cohomology in degree `0` of `relativeConeKPresheafOfPushforwardIsoOfHomeomorph`,
between the K-presheaves of the two K-sheaves (`relativeConeHomologyZeroKSheaf_obj`). -/
lemma relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph_def (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) :
    relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN' =
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
      ObjectProperty.isoMk _
        (eqToIso (congrArg (TopCat.KPresheaf.pushforward _ φ.isProperMap).obj
            (relativeConeHomologyZeroKSheaf_obj S hN)) ≪≫
          Functor.isoWhiskerRight
            (relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN')
            (HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ≪≫
          eqToIso (relativeConeHomologyZeroKSheaf_obj S hN').symm) :=
  (rfl)

/-- The morphism of K-presheaves underlying
`relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph` is the cohomology in degree `0` of
`(relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN').hom`, between the
K-presheaves of the two K-sheaves (`relativeConeHomologyZeroKSheaf_obj`). -/
lemma relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph_hom_hom (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
    (relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN').hom.hom =
      eqToHom (congrArg (TopCat.KPresheaf.pushforward _ φ.isProperMap).obj
          (relativeConeHomologyZeroKSheaf_obj S hN)) ≫
        Functor.whiskerRight
          (relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN').hom
          (HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ≫
        eqToHom (relativeConeHomologyZeroKSheaf_obj S hN').symm :=
  (rfl)

/-- At a compact `K ⊆ M'`, the component of
`relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph` is the map on `H⁰` of the component at
`K` of `(relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN').hom`, from the
cone of `(M, N)` at `φ⁻¹(K)` to that of `(M', N')` at `K`, with the values of the K-sheaves read
as cohomology of the cones by `relativeConeHomologyZeroKSheaf_obj`. -/
@[reassoc]
lemma relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph_hom_hom_app (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) (K : Compacts M') :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
    (relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN').hom.hom.app
          (op K) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op K)) (relativeConeHomologyZeroKSheaf_obj S hN')) =
      eqToHom (congrArg (fun P ↦ P.obj (op (Compacts.properPreimage φ.isProperMap K)))
          (relativeConeHomologyZeroKSheaf_obj S hN)) ≫
        HomologicalComplex.homologyMap
          ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN').hom.app
            (op K)) 0 := by
  rw [relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph_hom_hom]
  -- the K-presheaves of the K-sheaves are the cohomology of the cones up to `eqToHom`s, which
  -- cancel once the equalities are generalized
  have key : ∀ (Fo : TopCat.KPresheaf (ModuleCat.{w} Λ) (TopCat.of M))
      (hF : Fo = relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0)
      (Go : TopCat.KPresheaf (ModuleCat.{w} Λ) (TopCat.of M'))
      (hG : Go = relativeConeKPresheafOf S N' (Compacts.coeOrderHom (TopCat.of M')) (n + 1) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0),
      (eqToHom (congrArg (TopCat.KPresheaf.pushforward
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom φ.isProperMap).obj
            hF) ≫
          Functor.whiskerRight
            (relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN').hom
            (HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ≫
          eqToHom hG.symm).app (op K) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op K)) hG) =
      eqToHom (congrArg (fun P ↦ P.obj (op (Compacts.properPreimage φ.isProperMap K))) hF) ≫
        HomologicalComplex.homologyMap
          ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN').hom.app
            (op K)) 0 := by
    rintro _ rfl _ rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  exact key _ (relativeConeHomologyZeroKSheaf_obj S hN) _ (relativeConeHomologyZeroKSheaf_obj S hN')

/-- For a homeomorphism `φ : M ≃ₜ M'` of Hausdorff `(n + 1)`-manifolds with boundary and tame
boundary subsets `N ⊆ M` and `N' ⊆ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the pushforward
along `φ` of the sheaf `relativeConeHomologyZeroSheaf S hN` is
`relativeConeHomologyZeroSheaf S hN'`, through the maps on `H⁰` of the relative cones that `φ`
induces (`relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict`). Its source
is written as the pushforward along `(TopCat.isoOfHomeo φ).hom`, as in
`orientationRelBoundarySheafPushforwardIsoOfHomeomorph` and the equivariant structures. -/
def relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} Λ)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj
        (relativeConeHomologyZeroSheaf S hN) ≅
      relativeConeHomologyZeroSheaf S hN' :=
  haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
  (TopCat.Sheaf.pushforward _ _).mapIso
      (eqToIso (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN)) ≪≫
    (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso _ φ.isProperMap).app
      (relativeConeHomologyZeroKSheaf S hN) ≪≫
    (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M')).inverse.mapIso
      (relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN') ≪≫
    eqToIso (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN').symm

/-- `relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` is the comparison
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso` at the K-sheaf
`relativeConeHomologyZeroKSheaf S hN`, followed by the sheaf, under the equivalence of sheaves and
K-sheaves, of `relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph`, with the two sheaves
read as sheaves of K-sheaves by `relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj`. -/
lemma relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_def (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) :
    relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN' =
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
      (TopCat.Sheaf.pushforward _ _).mapIso
          (eqToIso (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN)) ≪≫
        (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso _ φ.isProperMap).app
          (relativeConeHomologyZeroKSheaf S hN) ≪≫
        (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M')).inverse.mapIso
          (relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN') ≪≫
        eqToIso (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN').symm :=
  (rfl)

/-- For a homeomorphism `φ : M ≃ₜ M'` as in
`relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph`, an open `U ⊆ M'`, a compact `K ⊆ U`
and a compact `L ⊆ φ⁻¹(U)` that contains `φ⁻¹(K)`, the isomorphism
`relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` followed by the component at `K` is the
component at `L`, restricted to `φ⁻¹(K)`, followed by the map on `H⁰` of the relative cones from
`φ⁻¹(K)` to `K` that `φ` induces (`relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom`). The
sections are read as sections of the presheaves of the K-sheaves by
`relativeConeHomologyZeroSheaf_presheaf`, and the values of the K-sheaves as cohomology of the
cones by `relativeConeHomologyZeroKSheaf_obj`. -/
@[reassoc]
theorem relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) (U : Opens M') (K : Compacts M') (hK : (K : Set M') ⊆ U)
    (L : Compacts M)
    (hL : (L : Set M) ⊆
      (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj U)
    (hKL : Compacts.properPreimage φ.isProperMap K ≤ L) :
    (relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN').hom.hom.app
          (op U) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op U)) (relativeConeHomologyZeroSheaf_presheaf S hN')) ≫
        (relativeConeHomologyZeroKSheaf S hN').obj.kRestrict U K hK ≫
        eqToHom (congrArg (fun P ↦ P.obj (op K)) (relativeConeHomologyZeroKSheaf_obj S hN')) =
      eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom
          (relativeConeHomologyZeroSheaf S hN) U) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op ((Opens.map
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj U)))
          (relativeConeHomologyZeroSheaf_presheaf S hN)) ≫
        (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict _ L hL ≫
        eqToHom (congrArg (fun P ↦ P.obj (op L)) (relativeConeHomologyZeroKSheaf_obj S hN)) ≫
        HomologicalComplex.homologyMap
          ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).map
            (homOfLE hKL).op) 0 ≫
        HomologicalComplex.homologyMap
          ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN').hom.app
            (op K)) 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
  let f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom
  let F := relativeConeHomologyZeroKSheaf S hN
  let G := relativeConeHomologyZeroKSheaf S hN'
  let ι := relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN'
  have h := TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_comp_map_app_kRestrict
    f φ.isProperMap ι.hom U K hK L hL hKL
  -- the sheaves are those of the K-sheaves up to `eqToHom`s, which cancel once the equalities
  -- are generalized
  have key : ∀ (P : TopCat.Sheaf (ModuleCat.{w} Λ) (TopCat.of M))
      (e₁ : P = (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M)).inverse.obj F)
      (P' : TopCat.Sheaf (ModuleCat.{w} Λ) (TopCat.of M'))
      (e₂ : (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M')).inverse.obj G = P')
      (hp : P.presheaf = F.obj.toPresheaf) (hp' : P'.presheaf = G.obj.toPresheaf),
      ((TopCat.Sheaf.pushforward _ f).map (eqToHom e₁) ≫
          (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso f φ.isProperMap).hom.app F ≫
          (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M')).inverse.map ι.hom ≫
          eqToHom e₂).hom.app (op U) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op U)) hp') ≫ G.obj.kRestrict U K hK =
      eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj f P U) ≫
        eqToHom (congrArg (fun Q ↦ Q.obj (op ((Opens.map f).obj U))) hp) ≫
        F.obj.kRestrict _ L hL ≫ F.obj.map (homOfLE hKL).op ≫ ι.hom.hom.app (op K) := by
    rintro P rfl P' rfl hp hp'
    simp only [eqToHom_refl, Category.comp_id]
    exact h
  have key₂ : F.obj.map (homOfLE hKL).op ≫
        (relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN').hom.hom.app
          (op K) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op K)) (relativeConeHomologyZeroKSheaf_obj S hN')) =
      eqToHom (congrArg (fun P ↦ P.obj (op L)) (relativeConeHomologyZeroKSheaf_obj S hN)) ≫
        HomologicalComplex.homologyMap
          ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).map
            (homOfLE hKL).op) 0 ≫
        HomologicalComplex.homologyMap
          ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1) φ hφN hφN').hom.app
            (op K)) 0 := by
    refine (whisker_eq _ (relativeConeHomologyZeroKSheafPushforwardIsoOfHomeomorph_hom_hom_app S
      φ hN hN' hφN hφN' K)).trans ?_
    rw [Functor.congr_hom (relativeConeHomologyZeroKSheaf_obj S hN) (homOfLE hKL).op]
    -- `rw` does not see these composites, whose objects type-check only up to unfolding the
    -- properness proof `φ.isProperMap` of the pushforward, so the steps are given as terms
    exact (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ ((eqToHom_trans_assoc _ _ _).trans
        (by rw [eqToHom_refl]; exact Category.id_comp _)))))
  rw [relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Iso.app_hom]
  rw [reassoc_of% (key _ (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN) _
    (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN').symm
    (relativeConeHomologyZeroSheaf_presheaf S hN) (relativeConeHomologyZeroSheaf_presheaf S hN'))]
  exact whisker_eq _ (whisker_eq _ (whisker_eq _ ((Category.assoc _ _ _).trans key₂)))
end SymplecticGeometry

end
