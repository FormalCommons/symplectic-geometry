/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# The local homology K-presheaf under homeomorphisms and open embeddings

Tau Ceti's `TauCeti.localHomologyKPresheaf R X k` sends a compact set `K ⊆ X` to the local
homology `Hₖ(X, X ∖ K)`. This file shows that it is carried to itself by homeomorphisms: the
pushforward of the local homology K-presheaf of `X` along a homeomorphism `f : X → Y` is the
local homology K-presheaf of `Y`, through the maps of local homology that `f` induces. This
identification is functorial in `f`, by the functoriality of the maps of local homology
(`TauCeti.localHomologyKPresheafPushforwardIso_hom_comp`, `_hom_id`), and so is its form for
K-sheaves whose K-presheaves are these local homology K-presheaves
(`TauCeti.localHomologyKSheafPushforwardIso_hom_comp`, `_hom_id`).

It also shows that the local homology K-presheaf only depends on a neighbourhood of each compact
set: for an open embedding `j : M → N` into a Hausdorff space, the pullback
`K ↦ Hₖ(N, N ∖ j(K))` (Tau Ceti's `TopCat.KPresheaf.pullback`) of the local homology K-presheaf
of `N` is that of `M`, by excision (`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`) at
each compact set. The same then holds for K-sheaves whose K-presheaves are these local homology
K-presheaves.

For Hausdorff spaces charted on a finite-dimensional real normed space `E`, this gives
excision for Tau Ceti's orientation K-sheaf `TauCeti.orientationKSheaf`, the local homology
K-presheaf in the dimension of `E`, and its transport along homeomorphisms, which is functorial
in the same way (`TauCeti.orientationKSheafPushforwardIso_hom_comp`, `_hom_id`).

## Main results

* `TauCeti.pullback_obj_localHomologyKPresheaf`: the pullback of the local homology K-presheaf
  along any continuous map `f` is the local homology of the target along `K ↦ f(K)`.

* `TauCeti.isIso_localHomologyMap_of_isHomeomorph`: the map of local homology induced by a
  homeomorphism is an isomorphism, for sets that correspond under it. This is the
  `IsHomeomorph` form of Tau Ceti's `TauCeti.isIso_localHomologyMap_homeomorph`.

* `TauCeti.orientationKSheaf_congr_of_finrank_eq`: the orientation K-sheaf does not depend on the
  charts, nor on the model space beyond its dimension.

## Main definitions

* `TauCeti.localHomologyKPresheafPushforwardIso`: the pushforward of the local homology
  K-presheaf along a homeomorphism is the local homology K-presheaf of the target.
* `TauCeti.localHomologyKSheafPushforwardIso`: the same for K-sheaves whose K-presheaves are the
  local homology K-presheaves, in one degree.
* `TauCeti.localHomologyKPresheafPullbackIso`: the pullback of the local homology K-presheaf
  along an open embedding into a Hausdorff space is the local homology K-presheaf of the source.
* `TauCeti.localHomologyKSheafPullbackIso`: the same for K-sheaves whose K-presheaves are the
  local homology K-presheaves, in one degree.
* `TauCeti.orientationKSheafPullbackIso`: the case of the orientation K-sheaves of spaces charted
  on `E`.
* `TauCeti.orientationKSheafPushforwardIso`: the pushforward of the orientation K-sheaf along a
  homeomorphism of spaces charted on `E` is the orientation K-sheaf of the target, as a case of
  `TauCeti.localHomologyKSheafPushforwardIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: local homology,
  computed by excision in a neighbourhood.
-/

public section

noncomputable section

open CategoryTheory Set TopologicalSpace Topology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A] [Abelian A] (R : A)
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a homeomorphism `f : X → Y` and sets `S ⊆ X`, `T ⊆ Y` with `f⁻¹(T) ⊆ S` and
`f(S) ⊆ T`, the map `Hₖ(X, X ∖ S) → Hₖ(Y, Y ∖ T)` induced by `f` is an isomorphism. -/
theorem isIso_localHomologyMap_of_isHomeomorph {f : C(X, Y)} (hf : IsHomeomorph f) {S : Set X}
    {T : Set Y} (h : f ⁻¹' T ⊆ S) (h' : f '' S ⊆ T) (k : ℕ) :
    IsIso (localHomologyMap R f h k) := by
  rw [localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl :
    f = (hf.homeomorph f).toContinuousMap)]
  exact isIso_localHomologyMap_homeomorph R _ _
    (by rw [Homeomorph.preimage_symm]; exact h') k

/-- The map `Hₖ(X, X ∖ S) → Hₖ(Y, Y ∖ T)` induced by `f`, followed by the identification of
`Hₖ(Y, Y ∖ T)` with `Hₖ(Y, Y ∖ T')` along an equality `T = T'`, is the map
`Hₖ(X, X ∖ S) → Hₖ(Y, Y ∖ T')` induced by `f`. -/
lemma localHomologyMap_comp_eqToHom {f : C(X, Y)} {S : Set X} {T T' : Set Y}
    (h : f ⁻¹' T ⊆ S) (hT : T = T') (k : ℕ) :
    localHomologyMap R f h k ≫ eqToHom (congrArg (localHomology R · k) hT) =
      localHomologyMap R f (hT ▸ h) k := by
  subst hT
  rw [eqToHom_refl, Category.comp_id]

/-- The pushforward of the local homology K-presheaf `K ↦ Hₖ(X, X ∖ K)` along a homeomorphism
`f : X → Y` is the local homology K-presheaf of `Y`: at a compact `K ⊆ Y`, the map induced by `f`
identifies `Hₖ(X, X ∖ f⁻¹(K))` with `Hₖ(Y, Y ∖ K)`. -/
def localHomologyKPresheafPushforwardIso (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj
        (localHomologyKPresheaf R X k) ≅
      localHomologyKPresheaf R Y k :=
  NatIso.ofComponents
    (fun K ↦ @asIso _ _ _ _ (localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k)
      (isIso_localHomologyMap_of_isHomeomorph R hf _ (Set.image_preimage_subset _ _) k))
    fun _ ↦ (localHomologyRestriction_comp_localHomologyMap R f _ _ k).trans
      (localHomologyMap_comp_localHomologyRestriction R f _ _ k).symm

-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency (the objects of the K-presheaves
-- at `K` against the local homology groups), so `simp` cannot close it.
lemma localHomologyKPresheafPushforwardIso_hom_app (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ)
    (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    (localHomologyKPresheafPushforwardIso R f hf k).hom.app K =
      localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k :=
  (rfl)

/-! The four lemmas below let `simp` cancel `localHomologyKPresheafPushforwardIso` against its
inverse once `localHomologyKPresheafPushforwardIso_hom_app`, which is not a `simp` lemma and so is
passed to `simp` by name, has rewritten the component of the isomorphism. As for
`localHomologyKPresheafPullbackIso` below, the objects of the composites are given explicitly as
the objects of the two K-presheaves at `K`, which `simp` leaves there; the `_assoc` forms are
written out because `@[reassoc]` would give the middle object as the source or target of the map of
local homology, which is only definitionally equal to it. -/

/-- The map `Hₖ(X, X ∖ f⁻¹(K)) → Hₖ(Y, Y ∖ K)` induced by `f`, followed by the component at `K`
of the inverse of `localHomologyKPresheafPushforwardIso`, is the identity. -/
@[simp]
lemma localHomologyMap_comp_localHomologyKPresheafPushforwardIso_inv_app (f : C(X, Y))
    (hf : IsHomeomorph f) (k : ℕ) (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    CategoryStruct.comp
        (X := ((TopCat.KPresheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj
          (localHomologyKPresheaf R X k)).obj K)
        (Y := (localHomologyKPresheaf R Y k).obj K)
        (localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k)
        ((localHomologyKPresheafPushforwardIso R f hf k).inv.app K) =
      𝟙 _ := by
  simpa only [localHomologyKPresheafPushforwardIso_hom_app] using
    (localHomologyKPresheafPushforwardIso R f hf k).hom_inv_id_app K

@[simp]
lemma localHomologyMap_comp_localHomologyKPresheafPushforwardIso_inv_app_assoc (f : C(X, Y))
    (hf : IsHomeomorph f) (k : ℕ) (K : (Compacts (TopCat.of Y))ᵒᵖ) {Z : A}
    (g : ((TopCat.KPresheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj
      (localHomologyKPresheaf R X k)).obj K ⟶ Z) :
    CategoryStruct.comp
        (X := ((TopCat.KPresheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj
          (localHomologyKPresheaf R X k)).obj K)
        (Y := (localHomologyKPresheaf R Y k).obj K)
        (localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k)
        ((localHomologyKPresheafPushforwardIso R f hf k).inv.app K ≫ g) =
      g := by
  simpa only [localHomologyKPresheafPushforwardIso_hom_app] using
    (localHomologyKPresheafPushforwardIso R f hf k).hom_inv_id_app_assoc K g

/-- The component at `K` of the inverse of `localHomologyKPresheafPushforwardIso`, followed by
the map `Hₖ(X, X ∖ f⁻¹(K)) → Hₖ(Y, Y ∖ K)` induced by `f`, is the identity. -/
@[simp]
lemma localHomologyKPresheafPushforwardIso_inv_app_comp_localHomologyMap (f : C(X, Y))
    (hf : IsHomeomorph f) (k : ℕ) (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    CategoryStruct.comp
        (Z := (localHomologyKPresheaf R Y k).obj K)
        ((localHomologyKPresheafPushforwardIso R f hf k).inv.app K)
        (localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k) =
      𝟙 _ := by
  simpa only [localHomologyKPresheafPushforwardIso_hom_app] using
    (localHomologyKPresheafPushforwardIso R f hf k).inv_hom_id_app K

@[simp]
lemma localHomologyKPresheafPushforwardIso_inv_app_comp_localHomologyMap_assoc (f : C(X, Y))
    (hf : IsHomeomorph f) (k : ℕ) (K : (Compacts (TopCat.of Y))ᵒᵖ) {Z : A}
    (g : (localHomologyKPresheaf R Y k).obj K ⟶ Z) :
    (localHomologyKPresheafPushforwardIso R f hf k).inv.app K ≫
        CategoryStruct.comp
          (X := ((TopCat.KPresheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj
            (localHomologyKPresheaf R X k)).obj K)
          (Y := (localHomologyKPresheaf R Y k).obj K)
          (localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k) g =
      g := by
  simpa only [localHomologyKPresheafPushforwardIso_hom_app] using
    (localHomologyKPresheafPushforwardIso R f hf k).inv_hom_id_app_assoc K g

/-- `localHomologyKPresheafPushforwardIso` for a composite `g ∘ f` of homeomorphisms is the
pushforward along `g` of the isomorphism for `f` followed by the isomorphism for `g`: at a compact
`K`, the map induced by `g ∘ f` is the map induced by `f` followed by the map induced by `g`. -/
@[reassoc]
lemma localHomologyKPresheafPushforwardIso_hom_comp {Z : Type w} [TopologicalSpace Z]
    (f : C(X, Y)) (hf : IsHomeomorph f) (g : C(Y, Z)) (hg : IsHomeomorph g) (k : ℕ) :
    (localHomologyKPresheafPushforwardIso R (g.comp f) (hg.comp hf) k).hom =
      (TopCat.KPresheaf.pushforward (TopCat.ofHom g) hg.isProperMap).map
          (localHomologyKPresheafPushforwardIso R f hf k).hom ≫
        (localHomologyKPresheafPushforwardIso R g hg k).hom := by
  ext K : 2
  -- `erw`: the component of the pushforward of a natural transformation at `K` is its component
  -- at the preimage of `K`, by definition
  erw [NatTrans.comp_app, localHomologyKPresheafPushforwardIso_hom_app R (g.comp f) (hg.comp hf),
    localHomologyKPresheafPushforwardIso_hom_app R g hg,
    TopCat.KPresheaf.pushforward_map_app, localHomologyKPresheafPushforwardIso_hom_app R f hf,
    localHomologyMap_comp]

/-- `localHomologyKPresheafPushforwardIso` for the identity is the identity: the identity induces
the identity on `Hₖ(X, X ∖ K)`. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
lemma localHomologyKPresheafPushforwardIso_hom_id (hid : IsHomeomorph (ContinuousMap.id X))
    (k : ℕ) :
    (localHomologyKPresheafPushforwardIso R (ContinuousMap.id X) hid k).hom = 𝟙 _ := by
  ext K : 2
  rw [localHomologyKPresheafPushforwardIso_hom_app, NatTrans.id_app]
  exact localHomologyMap_eq_id R rfl _ k

section KSheaf

variable [T2Space X] [T2Space Y] [LocallyCompactSpace Y]

/-- For a homeomorphism `f : X → Y` of Hausdorff spaces, `Y` locally compact, and K-sheaves `F`
on `X` and `G` on `Y` whose K-presheaves are the local homology K-presheaves `K ↦ Hₖ(X, X ∖ K)`
and `K ↦ Hₖ(Y, Y ∖ K)`, the pushforward of `F` along `f` is `G`. It is
`TauCeti.localHomologyKPresheafPushforwardIso`, read through `hF` and `hG`. -/
def localHomologyKSheafPushforwardIso (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ)
    {F : TopCat.KSheaf A (TopCat.of X)} (hF : F.obj = localHomologyKPresheaf R X k)
    {G : TopCat.KSheaf A (TopCat.of Y)} (hG : G.obj = localHomologyKPresheaf R Y k) :
    (TopCat.KSheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj F ≅ G :=
  ObjectProperty.isoMk _
    (eqToIso (congrArg (TopCat.KPresheaf.pushforward _ hf.isProperMap).obj hF) ≪≫
      localHomologyKPresheafPushforwardIso R f hf k ≪≫ eqToIso hG.symm)

/-- The morphism of K-presheaves underlying `localHomologyKSheafPushforwardIso` is
`TauCeti.localHomologyKPresheafPushforwardIso`, between the K-presheaves of the two K-sheaves. -/
lemma localHomologyKSheafPushforwardIso_hom_hom (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ)
    {F : TopCat.KSheaf A (TopCat.of X)} (hF : F.obj = localHomologyKPresheaf R X k)
    {G : TopCat.KSheaf A (TopCat.of Y)} (hG : G.obj = localHomologyKPresheaf R Y k) :
    (localHomologyKSheafPushforwardIso R f hf k hF hG).hom.hom =
      eqToHom (congrArg (TopCat.KPresheaf.pushforward _ hf.isProperMap).obj hF) ≫
        (localHomologyKPresheafPushforwardIso R f hf k).hom ≫ eqToHom hG.symm :=
  (rfl)

/-- `localHomologyKSheafPushforwardIso` for a composite `g ∘ f` of homeomorphisms is the
pushforward along `g` of the isomorphism for `f` followed by the isomorphism for `g`. -/
@[reassoc]
lemma localHomologyKSheafPushforwardIso_hom_comp {Z : Type w} [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] (f : C(X, Y)) (hf : IsHomeomorph f) (g : C(Y, Z))
    (hg : IsHomeomorph g) (k : ℕ)
    {F : TopCat.KSheaf A (TopCat.of X)} (hF : F.obj = localHomologyKPresheaf R X k)
    {G : TopCat.KSheaf A (TopCat.of Y)} (hG : G.obj = localHomologyKPresheaf R Y k)
    {H : TopCat.KSheaf A (TopCat.of Z)} (hH : H.obj = localHomologyKPresheaf R Z k) :
    (localHomologyKSheafPushforwardIso R (g.comp f) (hg.comp hf) k hF hH).hom =
      (TopCat.KSheaf.pushforward (TopCat.ofHom g) hg.isProperMap).map
          (localHomologyKSheafPushforwardIso R f hf k hF hG).hom ≫
        (localHomologyKSheafPushforwardIso R g hg k hG hH).hom := by
  have hmap : ((TopCat.KSheaf.pushforward (TopCat.ofHom g) hg.isProperMap).map
      (localHomologyKSheafPushforwardIso R f hf k hF hG).hom).hom =
      (TopCat.KPresheaf.pushforward (TopCat.ofHom g) hg.isProperMap).map
        (localHomologyKSheafPushforwardIso R f hf k hF hG).hom.hom := by
    ext K : 2
    rw [TopCat.KSheaf.pushforward_map_hom_app, TopCat.KPresheaf.pushforward_map_app]
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, hmap, localHomologyKSheafPushforwardIso_hom_hom,
    localHomologyKSheafPushforwardIso_hom_hom, localHomologyKSheafPushforwardIso_hom_hom]
  -- `erw`: the objects of the K-presheaves are written through those of the K-sheaves
  erw [localHomologyKPresheafPushforwardIso_hom_comp R f hf g hg]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- `localHomologyKSheafPushforwardIso` for the identity is the identity. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
lemma localHomologyKSheafPushforwardIso_hom_id [LocallyCompactSpace X]
    (hid : IsHomeomorph (ContinuousMap.id X)) (k : ℕ)
    {F : TopCat.KSheaf A (TopCat.of X)} (hF : F.obj = localHomologyKPresheaf R X k) :
    (localHomologyKSheafPushforwardIso R (ContinuousMap.id X) hid k hF hF).hom = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  rw [localHomologyKSheafPushforwardIso_hom_hom]
  -- `erw`: the objects of the K-presheaves are written through those of the K-sheaves
  erw [localHomologyKPresheafPushforwardIso_hom_id, Category.id_comp, eqToHom_trans]
  -- the pushforward along the identity of a K-presheaf is that K-presheaf, by definition
  rfl

end KSheaf

section Pullback

variable {M : Type w} [TopologicalSpace M] {Y : TopCat.{w}}

/-- The pullback along a continuous map `f : Y ⟶ M` (Tau Ceti's `TopCat.KPresheaf.pullback`) of
the local homology K-presheaf `L ↦ Hₙ(M, M ∖ L)` of `M` is the local homology of `M` along the
support map `K ↦ f(K)` on the compact subsets of `Y`. -/
theorem pullback_obj_localHomologyKPresheaf (f : Y ⟶ TopCat.of M) (n : ℕ) :
    (TopCat.KPresheaf.pullback f).obj (localHomologyKPresheaf R M n) =
      ((Compacts.coeOrderHom (TopCat.of M)).comp
        ⟨Compacts.map f f.hom.continuous, Compacts.map_mono _ _⟩).monotone.functor.op ⋙
          localHomologyFunctor R M n :=
  (rfl)

end Pullback

section OpenEmbedding

variable {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]

/-- **Excision for the local homology K-presheaf.** For an open embedding `j : M → N` into a
Hausdorff space, the pullback along `j` of the local homology K-presheaf `L ↦ Hₖ(N, N ∖ L)`,
which sends a compact `K ⊆ M` to `Hₖ(N, N ∖ j(K))`, is the local homology K-presheaf
`K ↦ Hₖ(M, M ∖ K)` of `M`. At `K`, its inverse is the map of local homology induced by `j`,
an isomorphism by excision (`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`). -/
def localHomologyKPresheafPullbackIso {j : C(M, N)} (hj : IsOpenEmbedding j) (k : ℕ) :
    (TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj (localHomologyKPresheaf R N k) ≅
      localHomologyKPresheaf R M k :=
  (NatIso.ofComponents (fun K ↦ localHomologyIsoOfIsOpenEmbeddingOfPreimage R hj
      (T := j '' (K.unop : Set M)) (hj.injective.preimage_image _)
      (K.unop.isCompact.image j.continuous).isClosed (image_subset_range _ _) k)
    fun _ ↦ by
      simp only [localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom]
      exact (localHomologyRestriction_comp_localHomologyMap R j _ _ k).trans
        (localHomologyMap_comp_localHomologyRestriction R j _ _ k).symm).symm

-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency (the objects of the K-presheaves
-- at `K` against the local homology groups), so `simp` cannot close it.
lemma localHomologyKPresheafPullbackIso_inv_app {j : C(M, N)} (hj : IsOpenEmbedding j) (k : ℕ)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localHomologyKPresheafPullbackIso R hj k).inv.app K =
      localHomologyMap R j (T := j '' (K.unop : Set M))
        (hj.injective.preimage_image _).subset k :=
  localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom R hj _ _ _ k

lemma localHomologyKPresheafPullbackIso_hom_app {j : C(M, N)} (hj : IsOpenEmbedding j) (k : ℕ)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localHomologyKPresheafPullbackIso R hj k).hom.app K =
      (localHomologyIsoOfIsOpenEmbeddingOfPreimage R hj (T := j '' (K.unop : Set M))
        (hj.injective.preimage_image _) (K.unop.isCompact.image j.continuous).isClosed
        (image_subset_range _ _) k).inv :=
  (rfl)

/-! The four lemmas below let `simp` cancel `localHomologyKPresheafPullbackIso` against its
inverse once `localHomologyKPresheafPullbackIso_inv_app`, which is not a `simp` lemma and so is
passed to `simp` by name, has rewritten the inverse. The objects of the composites are given
explicitly as those `simp` leaves there, the objects of the two K-presheaves at `K`, and not as
`Hₖ(M, M ∖ K)` and `Hₖ(N, N ∖ j(K))`, which the map of local homology has as its source and target
and which are only definitionally equal to them. -/

/-- The component at `K` of `localHomologyKPresheafPullbackIso`, followed by the map
`Hₖ(M, M ∖ K) → Hₖ(N, N ∖ j(K))` induced by `j`, is the identity. -/
@[simp]
lemma localHomologyKPresheafPullbackIso_hom_app_comp_localHomologyMap {j : C(M, N)}
    (hj : IsOpenEmbedding j) (k : ℕ) (K : (Compacts (TopCat.of M))ᵒᵖ) :
    CategoryStruct.comp
        (Z := ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj
          (localHomologyKPresheaf R N k)).obj K)
        ((localHomologyKPresheafPullbackIso R hj k).hom.app K)
        (localHomologyMap R j (T := j '' (K.unop : Set M))
          (hj.injective.preimage_image _).subset k) =
      𝟙 _ := by
  simpa only [localHomologyKPresheafPullbackIso_inv_app] using
    (localHomologyKPresheafPullbackIso R hj k).hom_inv_id_app K

@[simp]
lemma localHomologyKPresheafPullbackIso_hom_app_comp_localHomologyMap_assoc {j : C(M, N)}
    (hj : IsOpenEmbedding j) (k : ℕ) (K : (Compacts (TopCat.of M))ᵒᵖ) {Z : A}
    (g : ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj
      (localHomologyKPresheaf R N k)).obj K ⟶ Z) :
    (localHomologyKPresheafPullbackIso R hj k).hom.app K ≫
        CategoryStruct.comp (X := (localHomologyKPresheaf R M k).obj K)
          (Y := ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj
            (localHomologyKPresheaf R N k)).obj K)
          (localHomologyMap R j (T := j '' (K.unop : Set M))
            (hj.injective.preimage_image _).subset k) g =
      g := by
  simpa only [localHomologyKPresheafPullbackIso_inv_app] using
    (localHomologyKPresheafPullbackIso R hj k).hom_inv_id_app_assoc K g

/-- The map `Hₖ(M, M ∖ K) → Hₖ(N, N ∖ j(K))` induced by `j`, followed by the component at `K`
of `localHomologyKPresheafPullbackIso`, is the identity. -/
@[simp]
lemma localHomologyMap_comp_localHomologyKPresheafPullbackIso_hom_app {j : C(M, N)}
    (hj : IsOpenEmbedding j) (k : ℕ) (K : (Compacts (TopCat.of M))ᵒᵖ) :
    CategoryStruct.comp (X := (localHomologyKPresheaf R M k).obj K)
        (Y := ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj
          (localHomologyKPresheaf R N k)).obj K)
        (localHomologyMap R j (T := j '' (K.unop : Set M))
          (hj.injective.preimage_image _).subset k)
        ((localHomologyKPresheafPullbackIso R hj k).hom.app K) =
      𝟙 _ := by
  simpa only [localHomologyKPresheafPullbackIso_inv_app] using
    (localHomologyKPresheafPullbackIso R hj k).inv_hom_id_app K

@[simp]
lemma localHomologyMap_comp_localHomologyKPresheafPullbackIso_hom_app_assoc {j : C(M, N)}
    (hj : IsOpenEmbedding j) (k : ℕ) (K : (Compacts (TopCat.of M))ᵒᵖ) {Z : A}
    (g : (localHomologyKPresheaf R M k).obj K ⟶ Z) :
    CategoryStruct.comp (X := (localHomologyKPresheaf R M k).obj K)
        (Y := ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj
          (localHomologyKPresheaf R N k)).obj K)
        (localHomologyMap R j (T := j '' (K.unop : Set M))
          (hj.injective.preimage_image _).subset k)
        ((localHomologyKPresheafPullbackIso R hj k).hom.app K ≫ g) =
      g := by
  simpa only [localHomologyKPresheafPullbackIso_inv_app] using
    (localHomologyKPresheafPullbackIso R hj k).inv_hom_id_app_assoc K g

section KSheaf

variable [T2Space M] [LocallyCompactSpace M]

/-- **Excision for local homology K-sheaves.** For an open embedding `j : M → N` of Hausdorff
spaces with `M` locally compact, and K-sheaves `F` on `N` and `G` on `M` whose K-presheaves are
the local homology K-presheaves `L ↦ Hₖ(N, N ∖ L)` and `K ↦ Hₖ(M, M ∖ K)`, the pullback of `F`
along `j` is `G`. It is `TauCeti.localHomologyKPresheafPullbackIso`, read through `hF` and
`hG`. -/
def localHomologyKSheafPullbackIso {j : C(M, N)} (hj : IsOpenEmbedding j) (k : ℕ)
    {F : TopCat.KSheaf A (TopCat.of N)} (hF : F.obj = localHomologyKPresheaf R N k)
    {G : TopCat.KSheaf A (TopCat.of M)} (hG : G.obj = localHomologyKPresheaf R M k) :
    (TopCat.KSheaf.pullback (TopCat.ofHom j) hj.injective).obj F ≅ G :=
  ObjectProperty.isoMk _
    (eqToIso (by rw [TopCat.KSheaf.pullback_obj_obj, hF]) ≪≫
      localHomologyKPresheafPullbackIso R hj k ≪≫ eqToIso hG.symm)

/-- The component at a compact `K ⊆ M` of `localHomologyKSheafPullbackIso` is that of
`TauCeti.localHomologyKPresheafPullbackIso`, between the objects of the two K-sheaves. -/
lemma localHomologyKSheafPullbackIso_hom_hom_app {j : C(M, N)} (hj : IsOpenEmbedding j)
    (k : ℕ) {F : TopCat.KSheaf A (TopCat.of N)} (hF : F.obj = localHomologyKPresheaf R N k)
    {G : TopCat.KSheaf A (TopCat.of M)} (hG : G.obj = localHomologyKPresheaf R M k)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localHomologyKSheafPullbackIso R hj k hF hG).hom.hom.app K =
      eqToHom (congrArg (fun P ↦ ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj P).obj K)
          hF) ≫
        (localHomologyKPresheafPullbackIso R hj k).hom.app K ≫
        eqToHom (congrArg (fun P ↦ P.obj K) hG.symm) := by
  simp only [localHomologyKSheafPullbackIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  -- the two sides differ only in how the objects of the `eqToHom`s are written
  rfl

/-- For a compact `K ⊆ M` with image `T` in `N`, the component at `K` of
`localHomologyKSheafPullbackIso`, followed by the identification `hG` and the map
`Hₖ(M, M ∖ K) → Hₖ(N, N ∖ T)` induced by `j`, is the identity of `Hₖ(N, N ∖ T)`, written as an
`eqToHom` from the value of the pulled-back K-sheaf at `K`. -/
lemma localHomologyKSheafPullbackIso_hom_hom_app_comp_localHomologyMap {j : C(M, N)}
    (hj : IsOpenEmbedding j) (k : ℕ) {F : TopCat.KSheaf A (TopCat.of N)}
    (hF : F.obj = localHomologyKPresheaf R N k) {G : TopCat.KSheaf A (TopCat.of M)}
    (hG : G.obj = localHomologyKPresheaf R M k) (K : (Compacts (TopCat.of M))ᵒᵖ) {T : Set N}
    (hT : j '' (K.unop : Set M) = T) :
    (localHomologyKSheafPullbackIso R hj k hF hG).hom.hom.app K ≫
        CategoryStruct.comp (Y := (localHomologyKPresheaf R M k).obj K)
          (eqToHom (congrArg (fun P ↦ P.obj K) hG))
          (localHomologyMap R j (S := (K.unop : Set M)) (T := T)
            (hT ▸ (hj.injective.preimage_image _).subset) k) =
      eqToHom (by subst hT; rw [TopCat.KSheaf.pullback_obj_obj, hF]; rfl) := by
  subst hT
  rw [localHomologyKSheafPullbackIso_hom_hom_app]
  refine (Category.assoc (obj := A) _ _ _).trans ?_
  refine (congrArg _ (Category.assoc (obj := A) _ _ _)).trans ?_
  -- `erw`: the map of local homology starts at `Hₖ(M, M ∖ K)`, which is the object of the local
  -- homology K-presheaf at `K` only by `TauCeti.localHomologyKPresheaf_obj`
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    localHomologyKPresheafPullbackIso_hom_app_comp_localHomologyMap]
  exact Category.comp_id _

/-- `localHomologyKSheafPullbackIso_hom_hom_app_comp_localHomologyMap` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the map of local homology starts at
-- `Hₖ(M, M ∖ K)`, which is the object of the local homology K-presheaf at `K` only by unfolding,
-- so the generated form keeps the composite `(_ ≫ _) ≫ h` on the left side.
lemma localHomologyKSheafPullbackIso_hom_hom_app_comp_localHomologyMap_assoc {j : C(M, N)}
    (hj : IsOpenEmbedding j) (k : ℕ) {F : TopCat.KSheaf A (TopCat.of N)}
    (hF : F.obj = localHomologyKPresheaf R N k) {G : TopCat.KSheaf A (TopCat.of M)}
    (hG : G.obj = localHomologyKPresheaf R M k) (K : (Compacts (TopCat.of M))ᵒᵖ) {T : Set N}
    (hT : j '' (K.unop : Set M) = T) {Z : A} (h : localHomology R T k ⟶ Z) :
    (localHomologyKSheafPullbackIso R hj k hF hG).hom.hom.app K ≫
        CategoryStruct.comp (Y := (localHomologyKPresheaf R M k).obj K)
          (eqToHom (congrArg (fun P ↦ P.obj K) hG))
          (localHomologyMap R j (S := (K.unop : Set M)) (T := T)
            (hT ▸ (hj.injective.preimage_image _).subset) k ≫ h) =
      eqToHom (by subst hT; rw [TopCat.KSheaf.pullback_obj_obj, hF]; rfl) ≫ h :=
  (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    eq_whisker (localHomologyKSheafPullbackIso_hom_hom_app_comp_localHomologyMap R hj k hF hG K
      hT) h

/-- For a compact `K ⊆ M` with image `T` in `N`, the map `Hₖ(M, M ∖ K) → Hₖ(N, N ∖ T)` induced
by `j`, followed by the component at `K` of `localHomologyKSheafPullbackIso` and the
identification `hG`, is the identity of `Hₖ(M, M ∖ K)`; here `Hₖ(N, N ∖ T)` is identified with
the value at `K` of the pulled-back K-sheaf through `hF`. -/
lemma localHomologyMap_comp_localHomologyKSheafPullbackIso_hom_hom_app {j : C(M, N)}
    (hj : IsOpenEmbedding j) (k : ℕ) {F : TopCat.KSheaf A (TopCat.of N)}
    (hF : F.obj = localHomologyKPresheaf R N k) {G : TopCat.KSheaf A (TopCat.of M)}
    (hG : G.obj = localHomologyKPresheaf R M k) (K : (Compacts (TopCat.of M))ᵒᵖ) {T : Set N}
    (hT : j '' (K.unop : Set M) = T) :
    CategoryStruct.comp (X := (localHomologyKPresheaf R M k).obj K)
        (localHomologyMap R j (S := (K.unop : Set M)) (T := T)
          (hT ▸ (hj.injective.preimage_image _).subset) k)
        (eqToHom (by subst hT; rw [TopCat.KSheaf.pullback_obj_obj, hF]; rfl) ≫
          (localHomologyKSheafPullbackIso R hj k hF hG).hom.hom.app K ≫
          eqToHom (congrArg (fun P ↦ P.obj K) hG)) =
      𝟙 _ := by
  subst hT
  rw [localHomologyKSheafPullbackIso_hom_hom_app]
  -- `erw`: as above, the objects of the composites are equal only by
  -- `TauCeti.localHomologyKPresheaf_obj`
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact localHomologyMap_comp_localHomologyKPresheafPullbackIso_hom_app R hj k K

/- Written out rather than generated by `@[reassoc]` on the lemma above: there the composite
would stay bracketed as `(localHomologyMap … ≫ eqToHom … ≫ … ≫ eqToHom …) ≫ g`, since its
objects are those of the local homology K-presheaf only up to definitional equality, while
`simp` and the proofs that use it need the right-associated form below. The block comment
before the K-presheaf lemmas above says the same of those. -/
lemma localHomologyMap_comp_localHomologyKSheafPullbackIso_hom_hom_app_assoc {j : C(M, N)}
    (hj : IsOpenEmbedding j) (k : ℕ) {F : TopCat.KSheaf A (TopCat.of N)}
    (hF : F.obj = localHomologyKPresheaf R N k) {G : TopCat.KSheaf A (TopCat.of M)}
    (hG : G.obj = localHomologyKPresheaf R M k) (K : (Compacts (TopCat.of M))ᵒᵖ) {T : Set N}
    (hT : j '' (K.unop : Set M) = T) {Z : A} (g : (localHomologyKPresheaf R M k).obj K ⟶ Z) :
    CategoryStruct.comp (X := (localHomologyKPresheaf R M k).obj K)
        (localHomologyMap R j (S := (K.unop : Set M)) (T := T)
          (hT ▸ (hj.injective.preimage_image _).subset) k)
        (eqToHom (by subst hT; rw [TopCat.KSheaf.pullback_obj_obj, hF]; rfl) ≫
          (localHomologyKSheafPullbackIso R hj k hF hG).hom.hom.app K ≫
          CategoryStruct.comp (Y := (localHomologyKPresheaf R M k).obj K)
            (eqToHom (congrArg (fun P ↦ P.obj K) hG)) g) =
      g := by
  subst hT
  rw [localHomologyKSheafPullbackIso_hom_hom_app]
  -- `erw`: as above
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact localHomologyMap_comp_localHomologyKPresheafPullbackIso_hom_app_assoc R hj k K g

/-- The component at a compact `K ⊆ M` of the inverse of `localHomologyKSheafPullbackIso` is the
map `Hₖ(M, M ∖ K) → Hₖ(N, N ∖ j(K))` induced by `j`, between the values of the two K-sheaves. -/
lemma localHomologyKSheafPullbackIso_inv_hom_app {j : C(M, N)} (hj : IsOpenEmbedding j)
    (k : ℕ) {F : TopCat.KSheaf A (TopCat.of N)} (hF : F.obj = localHomologyKPresheaf R N k)
    {G : TopCat.KSheaf A (TopCat.of M)} (hG : G.obj = localHomologyKPresheaf R M k)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localHomologyKSheafPullbackIso R hj k hF hG).inv.hom.app K =
      eqToHom (congrArg (fun P ↦ P.obj K) hG) ≫
        localHomologyMap R j (T := j '' (K.unop : Set M))
          (hj.injective.preimage_image _).subset k ≫
        eqToHom (congrArg (fun P ↦ ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj P).obj K)
          hF.symm) := by
  simp only [localHomologyKSheafPullbackIso, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom,
    Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app,
    localHomologyKPresheafPullbackIso_inv_app]
  -- the two sides differ in the bracketing, and in how the objects of the `eqToHom`s are
  -- written
  exact Category.assoc (obj := A) _ _ _

end KSheaf

end OpenEmbedding

section Orientation

variable {Λ : Type w} [Ring Λ] (V : ModuleCat.{w} Λ) {M N : Type w} [TopologicalSpace M]
  [T2Space M] [TopologicalSpace N] [T2Space N] (E : Type w) [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [ChartedSpace E N]

/-- The orientation K-sheaf of a space charted on `E₁` is that of the same space charted on
`E₂`, if `E₁` and `E₂` have the same dimension: both are the local homology K-presheaf in that
degree, and the charts enter only the proof that it is a K-sheaf. -/
theorem orientationKSheaf_congr_of_finrank_eq {E₁ E₂ : Type w} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [i₁ : ChartedSpace E₁ M] [i₂ : ChartedSpace E₂ M]
    (h : Module.finrank ℝ E₁ = Module.finrank ℝ E₂) :
    orientationKSheaf V M E₁ = orientationKSheaf V M E₂ := by
  ext1
  rw [orientationKSheaf_obj, orientationKSheaf_obj, h]

/-- **Excision for the orientation K-sheaf.** For Hausdorff spaces `M` and `N` charted on a
finite-dimensional real normed space `E` and an open embedding `j : M → N`, the pullback along `j`
of the orientation K-sheaf of `N` is the orientation K-sheaf of `M`. It is
`TauCeti.localHomologyKSheafPullbackIso` in the dimension `n` of `E`, read through
`TauCeti.orientationKSheaf_obj`. -/
def orientationKSheafPullbackIso {j : C(M, N)} (hj : IsOpenEmbedding j) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (TopCat.KSheaf.pullback (TopCat.ofHom j) hj.injective).obj (orientationKSheaf V N E) ≅
      orientationKSheaf V M E :=
  haveI := ChartedSpace.locallyCompactSpace E M
  localHomologyKSheafPullbackIso V hj _ (orientationKSheaf_obj V N E) (orientationKSheaf_obj V M E)

/-- The component at a compact `K ⊆ M` of `orientationKSheafPullbackIso` is that of
`TauCeti.localHomologyKPresheafPullbackIso`, between the objects of the orientation K-sheaves. -/
lemma orientationKSheafPullbackIso_hom_hom_app {j : C(M, N)} (hj : IsOpenEmbedding j)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (orientationKSheafPullbackIso V E hj).hom.hom.app K =
      eqToHom (by rw [TopCat.KSheaf.pullback_obj_obj, orientationKSheaf_obj]) ≫
        (localHomologyKPresheafPullbackIso V hj (Module.finrank ℝ E)).hom.app K ≫
        eqToHom (by rw [orientationKSheaf_obj]) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  localHomologyKSheafPullbackIso_hom_hom_app V hj _ _ _ K

/-- The component at a compact `K ⊆ M` of `orientationKSheafPullbackIso`, followed by the map
`Hₙ(M, M ∖ K) → Hₙ(N, N ∖ j(K))` induced by `j`, `n = dim E`, is the identity, read between the
objects of the two orientation K-sheaves and those of the local homology K-presheaves. -/
lemma orientationKSheafPullbackIso_hom_hom_app_comp_localHomologyMap {j : C(M, N)}
    (hj : IsOpenEmbedding j) (K : (Compacts (TopCat.of M))ᵒᵖ) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (orientationKSheafPullbackIso V E hj).hom.hom.app K ≫
        CategoryStruct.comp (Y := (localHomologyKPresheaf V M (Module.finrank ℝ E)).obj K)
          (eqToHom (congrArg (fun P ↦ P.obj K) (orientationKSheaf_obj V M E)))
          (localHomologyMap V j (T := j '' (K.unop : Set M)) (hj.injective.preimage_image _).subset
            (Module.finrank ℝ E)) =
      eqToHom (congrArg (fun P ↦ ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj P).obj K)
        (orientationKSheaf_obj V N E)) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  localHomologyKSheafPullbackIso_hom_hom_app_comp_localHomologyMap V hj _ _ _ K rfl

lemma orientationKSheafPullbackIso_hom_hom_app_comp_localHomologyMap_assoc {j : C(M, N)}
    (hj : IsOpenEmbedding j) (K : (Compacts (TopCat.of M))ᵒᵖ) {Z : ModuleCat.{w} Λ}
    (g : ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj
      (localHomologyKPresheaf V N (Module.finrank ℝ E))).obj K ⟶ Z) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (orientationKSheafPullbackIso V E hj).hom.hom.app K ≫
        CategoryStruct.comp (Y := (localHomologyKPresheaf V M (Module.finrank ℝ E)).obj K)
          (eqToHom (congrArg (fun P ↦ P.obj K) (orientationKSheaf_obj V M E)))
          (CategoryStruct.comp
            (Y := ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj
              (localHomologyKPresheaf V N (Module.finrank ℝ E))).obj K)
            (localHomologyMap V j (T := j '' (K.unop : Set M))
              (hj.injective.preimage_image _).subset (Module.finrank ℝ E)) g) =
      eqToHom (congrArg (fun P ↦ ((TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj P).obj K)
        (orientationKSheaf_obj V N E)) ≫ g :=
  haveI := ChartedSpace.locallyCompactSpace E M
  localHomologyKSheafPullbackIso_hom_hom_app_comp_localHomologyMap_assoc V hj _ _ _ K rfl g

/-- For Hausdorff spaces `M` and `N` charted on a finite-dimensional real normed space `E` and a
homeomorphism `f : M → N`, the pushforward along `f` of the orientation K-sheaf of `M` is the
orientation K-sheaf of `N`. It is `TauCeti.localHomologyKSheafPushforwardIso` in the dimension
`n` of `E`, read through `TauCeti.orientationKSheaf_obj`. -/
def orientationKSheafPushforwardIso (f : C(M, N)) (hf : IsHomeomorph f) :
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.KSheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj (orientationKSheaf V M E) ≅
      orientationKSheaf V N E :=
  haveI := ChartedSpace.locallyCompactSpace E N
  localHomologyKSheafPushforwardIso V f hf _ (orientationKSheaf_obj V M E)
    (orientationKSheaf_obj V N E)

/-- The morphism of K-presheaves underlying `orientationKSheafPushforwardIso` is
`TauCeti.localHomologyKPresheafPushforwardIso`, between the K-presheaves of the orientation
K-sheaves. -/
lemma orientationKSheafPushforwardIso_hom_hom (f : C(M, N)) (hf : IsHomeomorph f) :
    haveI := ChartedSpace.locallyCompactSpace E N
    (orientationKSheafPushforwardIso V E f hf).hom.hom =
      eqToHom (congrArg (TopCat.KPresheaf.pushforward _ hf.isProperMap).obj
          (orientationKSheaf_obj V M E)) ≫
        (localHomologyKPresheafPushforwardIso V f hf (Module.finrank ℝ E)).hom ≫
        eqToHom (orientationKSheaf_obj V N E).symm :=
  haveI := ChartedSpace.locallyCompactSpace E N
  localHomologyKSheafPushforwardIso_hom_hom V f hf _ _ _

/-- `orientationKSheafPushforwardIso` for a composite `g ∘ f` of homeomorphisms is the pushforward
along `g` of the isomorphism for `f` followed by the isomorphism for `g`. -/
@[reassoc]
lemma orientationKSheafPushforwardIso_hom_comp {P : Type w} [TopologicalSpace P] [T2Space P]
    [ChartedSpace E P] (f : C(M, N)) (hf : IsHomeomorph f) (g : C(N, P)) (hg : IsHomeomorph g) :
    haveI := ChartedSpace.locallyCompactSpace E N
    haveI := ChartedSpace.locallyCompactSpace E P
    (orientationKSheafPushforwardIso V E (g.comp f) (hg.comp hf)).hom =
      (TopCat.KSheaf.pushforward (TopCat.ofHom g) hg.isProperMap).map
          (orientationKSheafPushforwardIso V E f hf).hom ≫
        (orientationKSheafPushforwardIso V E g hg).hom :=
  haveI := ChartedSpace.locallyCompactSpace E N
  haveI := ChartedSpace.locallyCompactSpace E P
  localHomologyKSheafPushforwardIso_hom_comp V f hf g hg _ _ _ _

/-- `orientationKSheafPushforwardIso` for the identity is the identity. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
lemma orientationKSheafPushforwardIso_hom_id (hid : IsHomeomorph (ContinuousMap.id M)) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (orientationKSheafPushforwardIso V E (ContinuousMap.id M) hid).hom = 𝟙 _ :=
  haveI := ChartedSpace.locallyCompactSpace E M
  localHomologyKSheafPushforwardIso_hom_id V hid _ _

end Orientation

end TauCeti

end
