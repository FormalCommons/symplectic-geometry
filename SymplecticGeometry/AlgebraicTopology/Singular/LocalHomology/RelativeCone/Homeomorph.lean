/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pushforward
public import SymplecticGeometry.Topology.Sets.Compacts
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Disjoint

/-!
# Transport of the relative cone along a homeomorphism

For a proper map `g : Y → Y'`, the pushforward along `g` of the relative cone K-presheaf of
`(M, N)` on the compact sets of `Y` along a support map `Z` is the relative cone K-presheaf of
`(M, N)` on the compact sets of `Y'` along the support map `K ↦ Z(g⁻¹(K))`
(`SymplecticGeometry.pushforward_obj_relativeConeKPresheafOf`). So, for a homeomorphism
`φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the maps of relative cones that `φ` and
`φ.symm` induce (`SymplecticGeometry.relativeConeKPresheafOfMap`), which are inverse to each other
by `SymplecticGeometry.relativeConeKPresheafOfMap_homeomorph_hom_inv_id` of `RelativeCone/Map`,
identify the pushforward along `φ` of the relative cone K-presheaf of `(M, N)` with that of
`(M', N')` (`SymplecticGeometry.relativeConeKPresheafOfPushforwardIsoOfHomeomorph`).

For a self-homeomorphism `φ` of `M`, the component at a compact set of the map of relative cones
that `φ` induces along any support map is a restriction of the cone of `(M, N)` followed by a
component of this identification
(`SymplecticGeometry.relativeConeKPresheafOfMap_app_eq_comp_pushforwardIsoOfHomeomorph`).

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

Away from `N` and `N'`, the transport is read in local homology:

* `SymplecticGeometry.homologyMap_relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom_app_comp`:
  at a compact set `K ⊆ M'` disjoint from `N'` whose preimage `φ⁻¹(K)` is disjoint from `N`, the
  map on `H⁰` of the transport of the relative cones, read in local homology at both ends
  (`SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint`), is the map
  `H_(m+1)(M, M ∖ φ⁻¹(K)) ⟶ H_(m+1)(M', M' ∖ K)` of `φ`. This is
  `SymplecticGeometry.relativeConeKPresheafOfHomologyIsoOfDisjoint_hom_naturality` for the map of
  relative cones that `φ` induces, with the cone of `(M, N)` at `φ⁻¹(K)` read as the value at `K`
  of the cone along `K ↦ φ⁻¹(K)`
  (`SymplecticGeometry.homologyMap_eqToHom_comp_relativeConeKPresheafOfHomologyIsoOfDisjoint_hom`).
* `SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_germ_comp`:
  at a point `p ∉ N`, the germ at `φ p` of a transported section, read in `H_(n+1)(M', M' ∖ φ p)`,
  is the germ of the section at `p`, read in `H_(n+1)(M, M ∖ p)`, followed by the map of local
  homology of `φ`. It follows from the components lemma
  `SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict`
  and the lemma above. It is the counterpart for cones of the germ lemma
  `orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap`.

The construction follows that of `TauCeti.localHomologySheafPushforwardIso` for the local homology
K-sheaves, with the maps of relative cones in place of those of local homology.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cones.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Opposite Set TopologicalSpace TauCeti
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

/-- For a self-homeomorphism `φ` of `M` that keeps `N`, a compact `C ⊆ M` with `φ⁻¹(C) ⊆ C`, and
a support map `Z₂` on `Y₂` with `φ⁻¹(Z₂ K) ⊆ Z₂ K` for all `K` and `Z₂ K₂ = C`, the component at
`K₂` of the map of relative cones along `Z₂` induced by `φ` is the restriction of the cone of
`(M, N)` from `C` to `φ⁻¹(C)`, followed by the component at `C` of
`relativeConeKPresheafOfPushforwardIsoOfHomeomorph`, read through
`relativeConeKPresheafOf_obj_eq_of_eq`. -/
theorem relativeConeKPresheafOfMap_app_eq_comp_pushforwardIsoOfHomeomorph (φ : M ≃ₜ M)
    (hN : MapsTo φ N N) (hN' : MapsTo φ.symm N N) {C : Compacts M}
    (hC : φ ⁻¹' (C : Set M) ⊆ C) {Y₂ : TopCat.{w}} {Z₂ : Compacts Y₂ →o Set M}
    (hZ₂ : ∀ K, φ ⁻¹' Z₂ K ⊆ Z₂ K) {K₂ : (Compacts Y₂)ᵒᵖ} (hK₂ : Z₂ K₂.unop = C) :
    (relativeConeKPresheafOfMap φ.toContinuousMap hN hZ₂ p R).app K₂ =
      eqToHom (relativeConeKPresheafOf_obj_eq_of_eq R p (N := N)
        (Z := Compacts.coeOrderHom (TopCat.of M)) (K := op C) hK₂.symm) ≫
        (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p).map
          (homOfLE (show Compacts.properPreimage φ.isProperMap C ≤ C from hC)).op ≫
        (relativeConeKPresheafOfPushforwardIsoOfHomeomorph R p φ hN hN').hom.app (op C) ≫
        eqToHom (relativeConeKPresheafOf_obj_eq_of_eq R p (N := N) (Z := Z₂) (K := K₂)
          (Z' := Compacts.coeOrderHom (TopCat.of M)) (K' := op C) hK₂) := by
  let Z₃ : Compacts Y₂ →o Set M := ⟨fun K ↦ φ ⁻¹' Z₂ K, fun _ _ h ↦ preimage_mono (Z₂.monotone h)⟩
  have hZ₃ : Z₃ K₂.unop = φ ⁻¹' Z₂ K₂.unop := rfl
  have h3 : Z₃ K₂.unop = ((Compacts.coeOrderHom (TopCat.of M)).comp
      (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap)) C := by
    rw [hZ₃, hK₂]
    rfl
  rw [relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom, NatTrans.comp_app, eqToHom_app,
    relativeConeKPresheafOf_map_eq_relativeConeKPresheafOfMap_id_app (p := p) (R := R)
      (Z₂ := Z₂) (Z₂' := Z₃) (Set.mapsTo_id N) hZ₂ _ (K₂ := K₂) hK₂.symm h3.symm,
    relativeConeKPresheafOfMap_app_eq_of_eq φ.toContinuousMap hN (Y := TopCat.of M)
      (Z := (Compacts.coeOrderHom (TopCat.of M)).comp
        (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap))
      (Z' := Compacts.coeOrderHom (TopCat.of M)) (fun _ ↦ Subset.rfl) p R (Z₂ := Z₃) (Z₂' := Z₂)
      (fun _ ↦ subset_rfl) (K := op C) (K₂ := K₂) h3.symm hK₂.symm]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have key : ∀ {P Q Q' S S' : CochainComplex A ℤ} (a : P ⟶ Q) (b : Q ⟶ S) (e₁ : Q = Q')
      (e₂ : Q' = Q) (e₃ : S = S') (e₄ : S' = S),
      a ≫ eqToHom e₁ ≫ (eqToHom e₂ ≫ b ≫ eqToHom e₃) ≫ eqToHom e₄ = a ≫ b := by
    intro P Q Q' S S' a b e₁ e₂ e₃ e₄
    subst e₁ e₃
    simp
  refine Eq.trans ?_ (key _ _ _ _ _ _).symm
  rw [← NatTrans.comp_app]
  exact (congr_app (relativeConeKPresheafOfMap_comp (ContinuousMap.id M) (Set.mapsTo_id N)
    (Z' := Z₃) hZ₂ p R φ.toContinuousMap hN (fun _ ↦ subset_rfl)) K₂).symm
/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, and a compact set
`K ⊆ M'` disjoint from `N'` whose preimage `φ⁻¹(K)` is disjoint from `N`, the map on `H⁰` of the
component at `K` of `relativeConeKPresheafOfPushforwardIsoOfHomeomorph`, from the cone of `(M, N)`
at `φ⁻¹(K)` to that of `(M', N')` at `K`, read in local homology at both ends
(`relativeConeHomologyZeroIsoOfDisjoint`), is the map
`H_(m+1)(M, M ∖ φ⁻¹(K)) ⟶ H_(m+1)(M', M' ∖ K)` of `φ`. -/
theorem homologyMap_relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom_app_comp (m : ℕ)
    (φ : M ≃ₜ M') (hN : MapsTo φ N N') (hN' : MapsTo φ.symm N' N) {K : Compacts M'}
    (hK : Disjoint N' (Compacts.coeOrderHom (TopCat.of M') K))
    (hK' : Disjoint N (Compacts.coeOrderHom (TopCat.of M)
      (Compacts.properPreimage φ.isProperMap K))) :
    homologyMap ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph R (m + 1) φ hN hN').hom.app
        (op K)) 0 ≫ (relativeConeHomologyZeroIsoOfDisjoint R m hK).hom =
      (relativeConeHomologyZeroIsoOfDisjoint R m hK').hom ≫
        localHomologyMap R φ.toContinuousMap
          (S := (Compacts.properPreimage φ.isProperMap K : Set M)) (T := (K : Set M'))
          Subset.rfl (m + 1) := by
  have hZ : Compacts.coeOrderHom (TopCat.of M) (Compacts.properPreimage φ.isProperMap K) =
      ((Compacts.coeOrderHom (TopCat.of M)).comp
        (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap)) K :=
    -- the value at `K` of the composite of the two monotone maps, by definition
    rfl
  -- the component at `K` of the identification `pushforward_obj_relativeConeKPresheafOf` is the
  -- identification of the cone of `(M, N)` at `φ⁻¹(K)` with the value at `K` of the cone along
  -- `K ↦ φ⁻¹(K)`
  have he : (eqToHom (pushforward_obj_relativeConeKPresheafOf R (m + 1)
      (Compacts.coeOrderHom (TopCat.of M)) (Y' := TopCat.of M') φ.toContinuousMap
      φ.isProperMap)).app (op K) =
        eqToHom (relativeConeKPresheafOf_obj_eq_of_eq R (m + 1) (N := N) (Y := TopCat.of M')
          (Z := (Compacts.coeOrderHom (TopCat.of M)).comp
            (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap))
          (Z' := Compacts.coeOrderHom (TopCat.of M)) (K := op K)
          (K' := op (Compacts.properPreimage φ.isProperMap K)) hZ.symm) :=
    eqToHom_app _ _
  rw [relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom, NatTrans.comp_app, he,
    relativeConeHomologyZeroIsoOfDisjoint_def, relativeConeHomologyZeroIsoOfDisjoint_def]
  -- the cohomology of the cone of `(M, N)` at `φ⁻¹(K)` is also that of the value at `K` of the
  -- cone along `K ↦ φ⁻¹(K)`, and `rw` does not see through this, so the steps are joined by
  -- `Eq.trans`
  refine (eq_whisker (homologyMap_comp _ _ _) _).trans ((Category.assoc _ _ _).trans ?_)
  refine (whisker_eq _ (relativeConeKPresheafOfHomologyIsoOfDisjoint_hom_naturality R (m + 1)
    φ.toContinuousMap hN (Z := (Compacts.coeOrderHom (TopCat.of M)).comp
      (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap))
    (Z' := Compacts.coeOrderHom (TopCat.of M')) (fun _ ↦ Subset.rfl) hK' hK (m + 1) (i := 0)
    (by simp))).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (eq_whisker (homologyMap_eqToHom_comp_relativeConeKPresheafOfHomologyIsoOfDisjoint_hom
    R (m + 1) (Y := TopCat.of M) (Z := Compacts.coeOrderHom (TopCat.of M))
    (L := Compacts.properPreimage φ.isProperMap K) (Y' := TopCat.of M')
    (Z' := (Compacts.coeOrderHom (TopCat.of M)).comp
      (Compacts.properPreimageOrderHom (f := φ.toContinuousMap) φ.isProperMap)) (L' := K)
    hZ hK' hK' _ (m + 1) (i := 0) (by simp)) _).trans ?_
  have key : ∀ (S : Set M) (hS : Compacts.coeOrderHom (TopCat.of M)
      (Compacts.properPreimage φ.isProperMap K) = S) (h : φ ⁻¹' K ⊆ S),
      eqToHom (congrArg (localHomology R · (m + 1)) hS) ≫
        localHomologyMap R φ.toContinuousMap h (m + 1) =
      localHomologyMap R φ.toContinuousMap
        (S := (Compacts.properPreimage φ.isProperMap K : Set M)) (T := (K : Set M')) Subset.rfl
        (m + 1) := by
    rintro _ rfl _
    -- `exact`: the sets `Compacts.coeOrderHom _ (φ⁻¹(K))` and `φ⁻¹(K)` agree by unfolding
    exact Category.id_comp _
  exact (Category.assoc _ _ _).trans (whisker_eq _ (key _ hZ _))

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

/-- For a homeomorphism `φ : M ≃ₜ M'` of Hausdorff `(n + 1)`-manifolds with boundary and tame
boundary subsets `N`, `N'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, a point `p ∉ N` of `M` and an
open `W ∋ φ p` of `M'`, the germ at `φ p` of the image under
`relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` of a section over `φ⁻¹(W)`, read in
`H_(n+1)(M', M' ∖ φ p)` (`relativeConeHomologyZeroSheafStalkIso` and
`relativeConeHomologyZeroIsoOfNotMem`, as `φ p ∉ N'`), is the germ of the section at `p`, read in
`H_(n+1)(M, M ∖ p)` in the same way, followed by the map of local homology that `φ` induces. -/
theorem relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_germ_comp
    (hN : IsTameBoundarySubset n N) (hN' : IsTameBoundarySubset n N') (φ : M ≃ₜ M')
    (hφN : MapsTo φ N N') (hφN' : MapsTo φ.symm N' N) (W : Opens M') {p : M} (hp : p ∉ N)
    (hW : φ p ∈ W) :
    (relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph S φ hN hN' hφN hφN').hom.hom.app
          (op W) ≫
        (relativeConeHomologyZeroSheaf S hN').presheaf.germ W (φ p) hW ≫
        (relativeConeHomologyZeroSheafStalkIso S hN' (φ p)).hom ≫
        (relativeConeHomologyZeroIsoOfNotMem S n
          (fun h ↦ hp (by simpa using hφN' h) : φ p ∉ N')).hom =
      (relativeConeHomologyZeroSheaf S hN).presheaf.germ
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj W) p
          (Opens.mem_map.2 hW) ≫
        (relativeConeHomologyZeroSheafStalkIso S hN p).hom ≫
        (relativeConeHomologyZeroIsoOfNotMem S n hp).hom ≫
        localHomologyMap S φ.toContinuousMap (S := {p}) (T := {φ p})
          (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) (n + 1) := by
  have hL : (({p} : Compacts M) : Set M) ⊆
      (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj W := by
    rintro _ rfl
    exact hW
  have hKL : Compacts.properPreimage φ.isProperMap {φ p} ≤ {p} := fun x hx ↦
    φ.injective (Set.mem_singleton_iff.1 hx)
  rw [germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict_assoc
      S φ hN hN' hφN hφN' W {φ p} _ {p} hL hKL]
  simp only [eqToHom_trans_assoc]
  refine whisker_eq _ (whisker_eq _ (whisker_eq _ ?_))
  have hset : ∀ (A : Set M) (B : Set M') (hA : A = {p}) (hB : B = {φ p}) (h : φ ⁻¹' B ⊆ A),
      localHomologyMap S φ.toContinuousMap h (n + 1) ≫
        eqToHom (congrArg (fun s ↦ localHomology S s (n + 1)) hB) =
      eqToHom (congrArg (fun s ↦ localHomology S s (n + 1)) hA) ≫
        localHomologyMap S φ.toContinuousMap (S := {p}) (T := {φ p})
          (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) (n + 1) := by
    rintro _ _ rfl rfl _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hK : Disjoint N' (Compacts.coeOrderHom (TopCat.of M') {φ p}) := by
    rw [Compacts.coeOrderHom_singleton, disjoint_singleton_right]
    exact fun h ↦ hp (by simpa using hφN' h)
  have hpL : Disjoint N (Compacts.coeOrderHom (TopCat.of M) {p}) := by
    rwa [Compacts.coeOrderHom_singleton, disjoint_singleton_right]
  rw [relativeConeHomologyZeroIsoOfNotMem_hom, relativeConeHomologyZeroIsoOfNotMem_hom,
    Category.assoc (relativeConeHomologyZeroIsoOfDisjoint _ _ _).hom,
    ← hset _ _ (Compacts.coeOrderHom_singleton p) (Compacts.coeOrderHom_singleton (φ p))
      fun _ hx ↦ hKL hx]
  -- the map of relative cones of `φ`, restricted from `{p}` to `φ⁻¹{φ p}` and read in local
  -- homology, is the map of local homology of `φ`
  have hA : homologyMap ((relativeConeKPresheafOf S N
        (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).map (homOfLE hKL).op) 0 ≫
      homologyMap ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph S (n + 1)
        φ hφN hφN').hom.app (op {φ p})) 0 ≫
      (relativeConeHomologyZeroIsoOfDisjoint S n hK).hom =
    (relativeConeHomologyZeroIsoOfDisjoint S n hpL).hom ≫
      localHomologyMap S φ.toContinuousMap
        (S := (({p} : Compacts M) : Set M)) (T := (({φ p} : Compacts M') : Set M'))
        (fun _ hx ↦ hKL hx) (n + 1) := by
    -- the composites meet at the cohomology of the cone of `(M, N)` at `φ⁻¹{φ p}`, spelled as a
    -- value of the pushforward on one side and of the cone itself on the other, so `rw` does
    -- not see them and the steps are joined by `Eq.trans`
    exact (whisker_eq _ (homologyMap_relativeConeKPresheafOfPushforwardIsoOfHomeomorph_hom_app_comp
        S n φ hφN hφN' hK
        (hpL.mono_right ((Compacts.coeOrderHom (TopCat.of M)).monotone hKL)))).trans
      ((reassoc_of% (relativeConeHomologyZeroIsoOfDisjoint_hom_naturality S n hKL hpL)) _ |>.trans
        (whisker_eq _ (localHomologyRestriction_comp_localHomologyMap _ _ _ _ _)))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (eq_whisker hA _)
  exact (whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end SymplecticGeometry

end
