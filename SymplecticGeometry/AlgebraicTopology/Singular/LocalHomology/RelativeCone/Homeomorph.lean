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

For a proper map `g : M → M'`, the pushforward along `g` of the relative cone K-presheaf of
`(M, N)` on the compact sets of `M` is the relative cone K-presheaf of `(M, N)` on the compact sets
of `M'` along the support map `K ↦ g⁻¹(K)`
(`SymplecticGeometry.pushforward_obj_relativeConeKPresheafOf`). So, for a homeomorphism
`φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the maps of relative cones that `φ` and
`φ.symm` induce (`SymplecticGeometry.relativeConeKPresheafOfMap`) identify the pushforward along
`φ` of the relative cone K-presheaf of `(M, N)` with that of `(M', N')`
(`SymplecticGeometry.relativeConeKPresheafOfPushforwardIso`).

For tame boundary subsets `N` and `N'` of Hausdorff `(n + 1)`-manifolds with boundary, taking the
cohomology in degree `0` gives the transport of the K-sheaf
`SymplecticGeometry.relativeConeHomologyZeroKSheaf` along `φ`
(`SymplecticGeometry.relativeConeHomologyZeroKSheafPushforwardIso`), and, through the comparison
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso` of the pushforward of the sheaf of a K-sheaf
with the sheaf of the pushforward K-sheaf, that of the sheaf
`SymplecticGeometry.relativeConeHomologyZeroSheaf`
(`SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIso`). Its source is written as the
pushforward along `(TopCat.isoOfHomeo φ).hom`, as in
`SymplecticGeometry.orientationRelBoundarySheafPushforwardIsoOfHomeomorph`. On components at
compact sets, the transported section has at a compact `K ⊆ M'` the image under the map on `H⁰` of
`φ` of the component of the section at any compact `L ⊇ φ⁻¹(K)`, restricted to `φ⁻¹(K)`
(`SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIso_hom_app_kRestrict`).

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

/-- For a proper map `g : M → M'`, the pushforward along `g` of the relative cone K-presheaf of
`(M, N)` on the compact sets of `M` is the relative cone K-presheaf of `(M, N)` on the compact
sets of `M'` along the support map `K ↦ g⁻¹(K)`. -/
theorem pushforward_obj_relativeConeKPresheafOf (g : C(M, M')) (hg : IsProperMap g) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom g) hg).obj
        (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p) =
      relativeConeKPresheafOf R N ((Compacts.coeOrderHom (TopCat.of M)).comp
        (Compacts.properPreimageOrderHom (f := g) hg)) p := by
  rw [relativeConeKPresheafOf_def, relativeConeKPresheafOf_def, relativeConeInclusion_def,
    relativeConeInclusion_def]
  have key : ∀ (S : Compacts (TopCat.of M') →o Set N)
      (_ : S = (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))).comp
        (Compacts.properPreimageOrderHom (f := g) hg))
      (h : ∀ K, ContinuousMap.subtypeVal N ⁻¹' ((Compacts.coeOrderHom (TopCat.of M)).comp
        (Compacts.properPreimageOrderHom (f := g) hg)) K ⊆ S K),
      (TopCat.KPresheaf.pushforward (TopCat.ofHom g) hg).obj
        (NatTrans.mappingConeFunctor (localChainKPresheafMap R (ContinuousMap.subtypeVal N)
          (subtypeVal_preimage_subset_relativeConeSupportOf N
            (Compacts.coeOrderHom (TopCat.of M))) p)) =
        NatTrans.mappingConeFunctor
          (localChainKPresheafMap R (ContinuousMap.subtypeVal N) h p) := by
    rintro S rfl h
    have e : Functor.whiskerLeft (Compacts.properPreimage_mono hg).functor.op
        (localChainKPresheafMap R (ContinuousMap.subtypeVal N)
          (subtypeVal_preimage_subset_relativeConeSupportOf N
            (Compacts.coeOrderHom (TopCat.of M))) p) =
        localChainKPresheafMap R (ContinuousMap.subtypeVal N) (X := TopCat.of M')
          (Z := (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))).comp
            (Compacts.properPreimageOrderHom (f := g) hg))
          (Z' := (Compacts.coeOrderHom (TopCat.of M)).comp
            (Compacts.properPreimageOrderHom (f := g) hg)) h p := by
      ext K : 2
      rw [Functor.whiskerLeft_app, localChainKPresheafMap_app, localChainKPresheafMap_app]
      rfl
    exact congrArg NatTrans.mappingConeFunctor e
  exact key _ (OrderHom.ext _ _ (funext fun K ↦ by
    simp only [OrderHom.comp_coe, Function.comp_apply]
    rw [relativeConeSupportOf_apply, relativeConeSupportOf_apply]; rfl)) _

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the pushforward along
`φ` of the relative cone K-presheaf of `(M, N)` is that of `(M', N')`: at a compact `K ⊆ M'`, the
map of relative cones from the cone of `(M, N)` at `φ⁻¹(K)` to that of `(M', N')` at `K` that `φ`
induces (`relativeConeKPresheafOfPushforwardIso_hom`), with inverse the map that `φ.symm`
induces. -/
def relativeConeKPresheafOfPushforwardIso (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom φ.toContinuousMap) φ.isProperMap).obj
        (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p) ≅
      relativeConeKPresheafOf R N' (Compacts.coeOrderHom (TopCat.of M')) p :=
  have key : ∀ {X : Type w} [TopologicalSpace X] {N : Set X} {Z : Compacts (TopCat.of M') →o Set X}
      (g : C(X, X)) (_ : g = ContinuousMap.id X) (hN : MapsTo g N N)
      (hZ : ∀ K, g ⁻¹' Z K ⊆ Z K), relativeConeKPresheafOfMap g hN hZ p R = 𝟙 _ := by
    rintro X _ N Z g rfl hN hZ
    exact relativeConeKPresheafOfMap_id (p := p) (R := R) hN hZ
  eqToIso (pushforward_obj_relativeConeKPresheafOf R p φ.toContinuousMap φ.isProperMap) ≪≫
    { hom := relativeConeKPresheafOfMap φ.toContinuousMap hN
        (Z' := Compacts.coeOrderHom (TopCat.of M')) (fun _ ↦ Subset.rfl) p R
      inv := relativeConeKPresheafOfMap φ.symm.toContinuousMap hN'
        (Z := Compacts.coeOrderHom (TopCat.of M')) (fun _ _ hx ↦ by simpa using hx) p R
      hom_inv_id := (relativeConeKPresheafOfMap_comp _ _ _ _ _ _ _ _).trans
        (key _ (by ext; simp) _ _)
      inv_hom_id := (relativeConeKPresheafOfMap_comp _ _ _ _ _ _ _ _).trans
        (key _ (by ext; simp) _ _) }

/-- The isomorphism `relativeConeKPresheafOfPushforwardIso` is the map of relative cones
`relativeConeKPresheafOfMap` of `φ`, for the support map `K ↦ φ⁻¹(K)` on the compact sets of
`M'`, read through `pushforward_obj_relativeConeKPresheafOf`. -/
lemma relativeConeKPresheafOfPushforwardIso_hom (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) :
    (relativeConeKPresheafOfPushforwardIso R p φ hN hN').hom =
      eqToHom (pushforward_obj_relativeConeKPresheafOf R p φ.toContinuousMap φ.isProperMap) ≫
        relativeConeKPresheafOfMap φ.toContinuousMap hN (Y := TopCat.of M')
          (Z := (Compacts.coeOrderHom (TopCat.of M)).comp
            (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap))
          (Z' := Compacts.coeOrderHom (TopCat.of M')) (fun _ ↦ Subset.rfl) p R :=
  (rfl)
end KPresheaf

variable {n : ℕ} {M M' : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] {N : Set M} {N' : Set M'} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ)

/-- The sheaf `relativeConeHomologyZeroSheaf S hN` is the sheaf, under the equivalence of sheaves
and K-sheaves, of the K-sheaf `relativeConeHomologyZeroKSheaf S hN`. -/
lemma relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj
    (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheaf S hN =
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M)).inverse.obj
        (relativeConeHomologyZeroKSheaf S hN) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  exact (relativeConeHomologyZeroSheaf_def _ hN).trans <|
    (isPure_relativeConeKPresheafOf_coeOrderHom _ hN).homologyZeroSheaf_def.trans <|
      congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
        (relativeConeHomologyZeroKSheaf_def _ hN).symm

/-- For a homeomorphism `φ : M ≃ₜ M'` of Hausdorff `(n + 1)`-manifolds with boundary and tame
boundary subsets `N ⊆ M` and `N' ⊆ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the pushforward along
`φ` of the K-sheaf `relativeConeHomologyZeroKSheaf S hN` is `relativeConeHomologyZeroKSheaf S hN'`:
the cohomology in degree `0` of `relativeConeKPresheafOfPushforwardIso`. -/
def relativeConeHomologyZeroKSheafPushforwardIso (φ : M ≃ₜ M') (hN : IsTameBoundarySubset n N)
    (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N') (hφN' : MapsTo φ.symm N' N) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
    (TopCat.KSheaf.pushforward (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom
        φ.isProperMap).obj (relativeConeHomologyZeroKSheaf S hN) ≅
      relativeConeHomologyZeroKSheaf S hN' :=
  haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
  ObjectProperty.isoMk _
    (eqToIso (congrArg (TopCat.KPresheaf.pushforward _ φ.isProperMap).obj
        (relativeConeHomologyZeroKSheaf_obj S hN)) ≪≫
      Functor.isoWhiskerRight (relativeConeKPresheafOfPushforwardIso S (n + 1) φ hφN hφN')
        (HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ≪≫
      eqToIso (relativeConeHomologyZeroKSheaf_obj S hN').symm)

/-- The morphism of K-presheaves underlying `relativeConeHomologyZeroKSheafPushforwardIso` is the
cohomology in degree `0` of `relativeConeKPresheafOfPushforwardMap`, between the K-presheaves of
the two K-sheaves (`relativeConeHomologyZeroKSheaf_obj`). -/
lemma relativeConeHomologyZeroKSheafPushforwardIso_hom_hom (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
    (relativeConeHomologyZeroKSheafPushforwardIso S φ hN hN' hφN hφN').hom.hom =
      eqToHom (congrArg (TopCat.KPresheaf.pushforward _ φ.isProperMap).obj
          (relativeConeHomologyZeroKSheaf_obj S hN)) ≫
        Functor.whiskerRight
          (relativeConeKPresheafOfPushforwardIso S (n + 1) φ hφN hφN').hom
          (HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ≫
        eqToHom (relativeConeHomologyZeroKSheaf_obj S hN').symm :=
  (rfl)

/-- For a homeomorphism `φ : M ≃ₜ M'` of Hausdorff `(n + 1)`-manifolds with boundary and tame
boundary subsets `N ⊆ M` and `N' ⊆ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the pushforward along
`φ` of the sheaf `relativeConeHomologyZeroSheaf S hN` is `relativeConeHomologyZeroSheaf S hN'`,
through the maps on `H⁰` of the relative cones that `φ` induces
(`relativeConeHomologyZeroSheafPushforwardIso_hom_app_kRestrict`). Its source is written as the
pushforward along `(TopCat.isoOfHomeo φ).hom`, as in
`orientationRelBoundarySheafPushforwardIsoOfHomeomorph` and the equivariant structures. -/
def relativeConeHomologyZeroSheafPushforwardIso (φ : M ≃ₜ M') (hN : IsTameBoundarySubset n N)
    (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N') (hφN' : MapsTo φ.symm N' N) :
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
      (relativeConeHomologyZeroKSheafPushforwardIso S φ hN hN' hφN hφN') ≪≫
    eqToIso (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN').symm

/-- For a homeomorphism `φ : M ≃ₜ M'` as in `relativeConeHomologyZeroSheafPushforwardIso`, an open
`U ⊆ M'`, a compact `K ⊆ U` and a compact `L ⊆ φ⁻¹(U)` that contains `φ⁻¹(K)`, the isomorphism
`relativeConeHomologyZeroSheafPushforwardIso` followed by the component at `K` is the component
at `L`, restricted to `φ⁻¹(K)`, followed by the map on `H⁰` of the relative cones from `φ⁻¹(K)`
to `K` that `φ` induces (`relativeConeKPresheafOfPushforwardIso_hom`). The sections are read as
sections of the presheaves of the K-sheaves by `relativeConeHomologyZeroSheaf_presheaf`, and the
values of the K-sheaves as cohomology of the cones by `relativeConeHomologyZeroKSheaf_obj`. -/
@[reassoc]
theorem relativeConeHomologyZeroSheafPushforwardIso_hom_app_kRestrict (φ : M ≃ₜ M')
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) (U : Opens M') (K : Compacts M') (hK : (K : Set M') ⊆ U)
    (L : Compacts M)
    (hL : (L : Set M) ⊆
      (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj U)
    (hKL : Compacts.properPreimage φ.isProperMap K ≤ L) :
    (relativeConeHomologyZeroSheafPushforwardIso S φ hN hN' hφN hφN').hom.hom.app (op U) ≫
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
          ((relativeConeKPresheafOfPushforwardIso S (n + 1) φ hφN hφN').hom.app (op K)) 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M')
  let f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom
  let F := relativeConeHomologyZeroKSheaf S hN
  let G := relativeConeHomologyZeroKSheaf S hN'
  let ι := relativeConeHomologyZeroKSheafPushforwardIso S φ hN hN' hφN hφN'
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
  have key₂ : ∀ (Fo : TopCat.KPresheaf (ModuleCat.{w} Λ) (TopCat.of M))
      (hF : Fo = relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0)
      (Go : TopCat.KPresheaf (ModuleCat.{w} Λ) (TopCat.of M'))
      (hG : Go = relativeConeKPresheafOf S N' (Compacts.coeOrderHom (TopCat.of M')) (n + 1) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0),
      Fo.map (homOfLE hKL).op ≫
          (eqToHom (congrArg (TopCat.KPresheaf.pushforward f φ.isProperMap).obj hF) ≫
            Functor.whiskerRight (relativeConeKPresheafOfPushforwardIso S (n + 1) φ hφN hφN').hom
              (HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ≫
            eqToHom hG.symm).app (op K) ≫
          eqToHom (congrArg (fun P ↦ P.obj (op K)) hG) =
        eqToHom (congrArg (fun P ↦ P.obj (op L)) hF) ≫
          HomologicalComplex.homologyMap
            ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).map
              (homOfLE hKL).op) 0 ≫
          HomologicalComplex.homologyMap
            ((relativeConeKPresheafOfPushforwardIso S (n + 1) φ hφN hφN').hom.app (op K)) 0 := by
    rintro _ rfl _ rfl
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  rw [relativeConeHomologyZeroSheafPushforwardIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Iso.app_hom]
  rw [reassoc_of% (key _ (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN) _
    (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj S hN').symm
    (relativeConeHomologyZeroSheaf_presheaf S hN) (relativeConeHomologyZeroSheaf_presheaf S hN'))]
  simp only [ι, relativeConeHomologyZeroKSheafPushforwardIso_hom_hom]
  exact whisker_eq _ (whisker_eq _ (whisker_eq _ (key₂ _ (relativeConeHomologyZeroKSheaf_obj S hN)
    _ (relativeConeHomologyZeroKSheaf_obj S hN'))))

end SymplecticGeometry

end
