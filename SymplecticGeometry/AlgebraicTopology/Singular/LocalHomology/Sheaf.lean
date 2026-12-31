/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pushforward

/-!
# Sheaves of local homology K-sheaves under homeomorphisms

Let `f : X → Y` be a homeomorphism of locally compact Hausdorff spaces, and let `F` on `X` and
`G` on `Y` be K-sheaves of modules whose K-presheaves are the local homology K-presheaves
`K ↦ Hₖ(X, X ∖ K)` and `K ↦ Hₖ(Y, Y ∖ K)`, with coefficients in a module `R`. Under Tau Ceti's
equivalence of sheaves and K-sheaves `TopCat.sheafEquivKSheaf`, `F` and `G` give sheaves on `X`
and `Y`. This file identifies the pushforward along `f` of the sheaf of `F` with the sheaf of `G`:
`TauCeti.localHomologySheafPushforwardIso` is the comparison of the pushforward of the sheaf of a
K-sheaf with the sheaf of the pushforward K-sheaf
(`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`), followed by the sheaf of the isomorphism
of K-sheaves `TauCeti.localHomologyKSheafPushforwardIso`.

The orientation sheaves of the library are of this form: the sheaf of the orientation K-sheaf of
a manifold without boundary, and the orientation sheaf relative to the boundary of a space
charted on a half-space. Their transports along homeomorphisms,
`SymplecticGeometry.orientationSheafPushforwardIso` and
`SymplecticGeometry.orientationRelBoundarySheafPushforwardIso`, are cases of the one here.

## Main definitions

* `TauCeti.localHomologySheafPushforwardIso`: the pushforward along a homeomorphism of the sheaf
  of a local homology K-sheaf is the sheaf of the local homology K-sheaf of the target.

## Main results

* `TauCeti.localHomologySheafPushforwardIso_hom_app`: the map of germs along a compact `K ⊆ Y` is
  the map `Hₖ(X, X ∖ f⁻¹(K)) → Hₖ(Y, Y ∖ K)` of `f`.
* `TauCeti.localHomologySheafPushforwardIso_hom_app_kRestrict`: on components at compact sets,
  the transported section has at a compact `K ⊆ Y` the image under the map
  `Hₖ(X, X ∖ L) → Hₖ(Y, Y ∖ K)` of `f` of the component of the section at any compact `L` that
  contains `f⁻¹(K)`.
* `TauCeti.localHomologySheafPushforwardIso_hom_comp` and
  `TauCeti.localHomologySheafPushforwardIso_hom_id`: the isomorphism is functorial in `f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Topology

universe w

namespace TauCeti

variable {Λ : Type w} [Ring Λ] (R : ModuleCat.{w} Λ) {X Y : Type w} [TopologicalSpace X]
  [TopologicalSpace Y] [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]

/-- For a homeomorphism `f : X → Y` of locally compact Hausdorff spaces and K-sheaves `F` on `X`
and `G` on `Y` whose K-presheaves are the local homology K-presheaves `K ↦ Hₖ(X, X ∖ K)` and
`K ↦ Hₖ(Y, Y ∖ K)`, the pushforward along `f` of the sheaf of `F` is the sheaf of `G`, through
the maps of local homology that `f` induces (`localHomologySheafPushforwardIso_hom_app_kRestrict`).
-/
def localHomologySheafPushforwardIso (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ)
    {F : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of X)} (hF : F.obj = localHomologyKPresheaf R X k)
    {G : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of Y)}
    (hG : G.obj = localHomologyKPresheaf R Y k) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} Λ) (TopCat.ofHom f)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of X)).inverse.obj F) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of Y)).inverse.obj G :=
  (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso (TopCat.ofHom f) hf.isProperMap).app F ≪≫
    (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of Y)).inverse.mapIso
      (localHomologyKSheafPushforwardIso R f hf k hF hG)

/-- The isomorphism `localHomologySheafPushforwardIso` first identifies the pushforward along `f`
of the sheaf of `F` with the sheaf of its pushforward K-sheaf
(`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`), and then applies the inverse of the
equivalence of sheaves and K-sheaves on `Y` to `localHomologyKSheafPushforwardIso`. -/
theorem localHomologySheafPushforwardIso_def (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ)
    {F : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of X)} (hF : F.obj = localHomologyKPresheaf R X k)
    {G : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of Y)}
    (hG : G.obj = localHomologyKPresheaf R Y k) :
    localHomologySheafPushforwardIso R f hf k hF hG =
      (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso (TopCat.ofHom f) hf.isProperMap).app F ≪≫
        (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of Y)).inverse.mapIso
          (localHomologyKSheafPushforwardIso R f hf k hF hG) :=
  (rfl)

/-- For an open `U ⊆ Y`, a compact `K ⊆ U` and a compact `L ⊆ f⁻¹(U)` that contains `f⁻¹(K)`,
the isomorphism `localHomologySheafPushforwardIso` followed by the component at `K` is the
component at `L` followed by the map `Hₖ(X, X ∖ L) → Hₖ(Y, Y ∖ K)` of `f`, with the values of `F`
and `G` read as local homology through `hF` and `hG`. -/
theorem localHomologySheafPushforwardIso_hom_app_kRestrict (f : C(X, Y)) (hf : IsHomeomorph f)
    (k : ℕ) {F : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of X)}
    (hF : F.obj = localHomologyKPresheaf R X k) {G : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of Y)}
    (hG : G.obj = localHomologyKPresheaf R Y k) (U : Opens Y) (K : Compacts Y)
    (hK : (K : Set Y) ⊆ U) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map (TopCat.ofHom f)).obj U) (hKL : f ⁻¹' K ⊆ L) :
    (localHomologySheafPushforwardIso R f hf k hF hG).hom.hom.app (Opposite.op U) ≫
        G.obj.kRestrict U K hK =
      F.obj.kRestrict ((Opens.map (TopCat.ofHom f)).obj U) L hL ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L)) hF) ≫
        localHomologyMap R f hKL k ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K)) hG).symm := by
  have h := TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_comp_map_app_kRestrict
    (TopCat.ofHom f) hf.isProperMap (localHomologyKSheafPushforwardIso R f hf k hF hG).hom U K hK
    L hL hKL
  -- the `eqToHom`s of `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj` and
  -- `TopCat.Sheaf.pushforward_obj_obj_obj` are identities
  rw [TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_comp,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp] at h
  rw [localHomologySheafPushforwardIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, h]
  refine whisker_eq _ ?_
  rw [localHomologyKSheafPushforwardIso_hom_hom]
  obtain ⟨F, hF'⟩ := F
  obtain ⟨G, hG'⟩ := G
  dsimp only at hF hG
  subst hF hG
  -- `erw`: the composition is of the natural transformations underlying morphisms of
  -- K-presheaves, which `rw` does not see as a composition in the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [eqToHom_refl, NatTrans.id_app, Category.comp_id]
  -- `erw`: the restriction map is that of the pushforward K-presheaf, which is the local
  -- homology restriction only by unfolding the pushforward
  erw [localHomologyKPresheafPushforwardIso_hom_app, localHomologyKPresheaf_map]
  exact localHomologyRestriction_comp_localHomologyMap _ f _ _ _

/-- At a compact set `K ⊆ Y`, the map of germs along `K` that `localHomologySheafPushforwardIso`
induces is the map `Hₖ(X, X ∖ f⁻¹K) → Hₖ(Y, Y ∖ K)` that the homeomorphism `f` induces, read
through Tau Ceti's comparison of germs of a pushforward
(`TopCat.Presheaf.toKPresheafPushforwardIso`), through the counits of the equivalences of
sheaves and K-sheaves on `X` and on `Y`, and through `hF` and `hG`. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
theorem localHomologySheafPushforwardIso_hom_app (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ)
    {F : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of X)} (hF : F.obj = localHomologyKPresheaf R X k)
    {G : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of Y)}
    (hG : G.obj = localHomologyKPresheaf R Y k) (K : Compacts (TopCat.of Y)) :
    TopCat.Presheaf.toKPresheafFunctorMapApp
        (localHomologySheafPushforwardIso R f hf k hF hG).hom.hom K =
      (TopCat.Presheaf.toKPresheafPushforwardIso _ hf.isProperMap
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of X)).inverse.obj F).obj).hom.app
          (Opposite.op K) ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of X)).counitIso.hom.app F).hom.app
          (Opposite.op (Compacts.properPreimage hf.isProperMap K)) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op (Compacts.properPreimage hf.isProperMap K)))
          hF) ≫
        eqToHom (localHomologyKPresheaf_obj R X k
          (Opposite.op (Compacts.properPreimage hf.isProperMap K))) ≫
        localHomologyMap R f (S := f ⁻¹' (K : Set Y)) subset_rfl k ≫
        eqToHom (localHomologyKPresheaf_obj R Y k (Opposite.op K)).symm ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K)) hG).symm ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of Y)).counitIso.inv.app G).hom.app
          (Opposite.op K) := by
  rw [← TopCat.Presheaf.toKPresheafFunctorMap_app _ (Opposite.op K),
    ← TopCat.sheafEquivKSheaf_functor_map_hom, localHomologySheafPushforwardIso_def, Iso.trans_hom,
    Functor.map_comp, Iso.app_hom,
    TopCat.Sheaf.sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app,
    Functor.mapIso_hom, Equivalence.fun_inv_map]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    ObjectProperty.FullSubcategory.comp_hom, localHomologyKSheafPushforwardIso_hom_hom,
    TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso_hom_app_hom]
  -- `erw`: these compositions are of the natural transformations underlying morphisms of
  -- K-sheaves, which `rw` does not see as compositions in the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    TopCat.KSheaf.pushforward_map_hom_app, NatTrans.comp_app, NatTrans.comp_app]
  simp only [eqToHom_app]
  erw [localHomologyKPresheafPushforwardIso_hom_app]
  -- the two sides differ only in how `TopCat.ofHom f` and the inverse of the counit are written,
  -- and in the proofs of the equalities in `eqToHom`
  rfl

/-- **`localHomologySheafPushforwardIso` respects composition.** For homeomorphisms `f : X → Y`,
`g : Y → Z` and `a : X → Z` with `a = g ∘ f`, the isomorphism for `a` is the identification
`TopCat.Sheaf.pushforwardCompIsoOfEq` of the pushforward along `a` with the pushforward along `f`
followed by the one along `g`, then the pushforward along `g` of the isomorphism for `f`, then the
isomorphism for `g`. -/
@[reassoc]
theorem localHomologySheafPushforwardIso_hom_comp {Z : Type w} [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] (f : C(X, Y)) (hf : IsHomeomorph f) (g : C(Y, Z))
    (hg : IsHomeomorph g) (a : C(X, Z)) (ha : IsHomeomorph a)
    (e : TopCat.ofHom f ≫ TopCat.ofHom g = TopCat.ofHom a) (k : ℕ)
    {F : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of X)} (hF : F.obj = localHomologyKPresheaf R X k)
    {G : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of Y)} (hG : G.obj = localHomologyKPresheaf R Y k)
    {H : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of Z)}
    (hH : H.obj = localHomologyKPresheaf R Z k) :
    (localHomologySheafPushforwardIso R a ha k hF hH).hom =
      (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} Λ) e).inv.app _ ≫
        (TopCat.Sheaf.pushforward _ (TopCat.ofHom g)).map
          (localHomologySheafPushforwardIso R f hf k hF hG).hom ≫
        (localHomologySheafPushforwardIso R g hg k hG hH).hom := by
  obtain rfl : a = g.comp f := congrArg TopCat.Hom.hom e.symm
  -- `erw`: the `eqToHom` is between the pushforward along `g.comp f` and the iterated pushforward,
  -- which are equal by definition, but `rw` does not see its proof as one of `X = X`
  erw [TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app, eqToHom_refl, Category.id_comp]
  simp only [localHomologySheafPushforwardIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [localHomologyKSheafPushforwardIso_hom_comp R f hf g hg k hF hG hH, Functor.map_comp,
    Functor.map_comp, Category.assoc]
  -- The lemma is applied as a term, not rewritten with: the goal has `TopCat.ofHom (g.comp f)`
  -- where it has `TopCat.ofHom f ≫ TopCat.ofHom g`, and the two are equal only by definition.
  refine (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_comp_assoc (TopCat.ofHom f)
    hf.isProperMap (TopCat.ofHom g) hg.isProperMap _ _).trans (whisker_eq _ ?_)
  exact ((TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso _ hg.isProperMap).hom.naturality_assoc
    _ _).symm

/-- **`localHomologySheafPushforwardIso` respects the identity.** The isomorphism for the identity
of `X` is the identity. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
theorem localHomologySheafPushforwardIso_hom_id (hid : IsHomeomorph (ContinuousMap.id X)) (k : ℕ)
    {F : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of X)}
    (hF : F.obj = localHomologyKPresheaf R X k) :
    (localHomologySheafPushforwardIso R (ContinuousMap.id X) hid k hF hF).hom = 𝟙 _ := by
  simp only [localHomologySheafPushforwardIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    localHomologyKSheafPushforwardIso_hom_id]
  -- `erw`: the identity is that of the pushforward of `F` along the identity
  erw [CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).trans
    (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_id _)

end TauCeti

end
