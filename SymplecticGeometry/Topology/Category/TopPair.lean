/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Homotopy.Contractible
import SymplecticGeometry.Topology.ContinuousMap.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Maps of topological pairs

Supplements to Tau Ceti's `TauCeti/Topology/Category/TopPair.lean`: the cancellation of the maps
of ambient spaces of an isomorphism of pairs against those of its inverse, homotopies of maps of
pairs, where maps of pairs send subspaces, where isomorphisms of pairs of the form `(X, A)`
send points, how the associator of `TopCat` matches the subspaces of iterated products of
pairs, how the product of the complements of two points, as pairs, is the complement of a
point of the product, and how a product of pairs of subsets is a pair of nested subsets.

## Main results

* `TopPair.mapsTo_fst_of_hom`: a map of pairs `(X, A) ⟶ (Y, B)` sends `A` into `B`, and
  `TopPair.ofSubsetMap_hom_fst` recovers it from its map of ambient spaces.
* `TopPair.mapsTo_fst_of_hom_ofInclusion`: a map of pairs of nested subsets `(t, s) ⟶ (t', s')`
  sends the preimage of `s` in `t` into that of `s'` in `t'`.
* `TopPair.ofInclusion_hom_ext`: two maps of pairs into a pair `(t, s)` of nested subsets of `X`
  are equal once their images agree as points of `X`.
* `TopPair.ofSubsetIso_hom_fst` and `TopPair.ofSubsetIso_inv_fst`: the isomorphism of pairs that
  Tau Ceti's `TopPair.ofSubsetIso` builds from a homeomorphism, and its inverse, are that
  homeomorphism and its inverse on ambient spaces; `TopPair.ofSubsetIso_hom_fst_apply` and
  `TopPair.ofSubsetIso_inv_fst_apply` say the same on points, and
  `TopPair.isoOfSubsetRange_trans_ofSubsetIso_hom_fst_apply` says the same after
  `TopPair.isoOfSubsetRange`.
* `TopPair.ofSubsetIsoOfEq`: for equal subsets `A = B` of `X`, the isomorphism of pairs
  `(X, A) ≅ (X, B)` that is the identity on ambient spaces.
* `TopPair.isoOfSubsetRange_hom_naturality`: the naturality of Tau Ceti's
  `TopPair.isoOfSubsetRange` in maps of pairs, stated with `TopPair.toOfSubset` below, and
  `TopPair.isoOfSubsetRange_hom_ofSubset`, which computes it for a pair of the form `(X, A)`.
* `TopPair.ofSubsetLift`: the map of pairs `(X, B) ⟶ Q` given by a map `f : X ⟶ Q.fst` that sends
  `B` into the range of the embedding of `Q`; it is `f` on ambient spaces
  (`TopPair.ofSubsetLift_fst`); it is the only map of pairs that is `f` on ambient spaces
  (`TopPair.eq_ofSubsetLift`), and `TopPair.ofSubsetLift_comp` and
  `TopPair.ofSubsetMap_comp_ofSubsetLift` compose it with maps of pairs on either side.
* `TopPair.toOfSubset`: dually, the map of pairs `P ⟶ (Y, B')` given by a map `g : P.fst ⟶ Y`
  that sends the range of the embedding of `P` into `B'`; it is `g` on ambient spaces
  (`TopPair.toOfSubset_fst`), it is the only such map of pairs (`TopPair.eq_toOfSubset`), and
  `TopPair.comp_toOfSubset` and `TopPair.toOfSubset_comp_ofSubsetMap` compose it with maps of
  pairs on either side.
* `TopPair.ofSubsetEmpty`: the pair `(T, ∅)` of a topological space `T` and its empty subset,
  with its subset typed `∅ : Set T` so that point lemmas about maps of pairs out of it or into it
  stay in `simp` normal form, with its ambient space (`TopPair.ofSubsetEmpty_fst`) and the
  instance `TopPair.isEmpty_ofSubsetEmpty_snd` saying that its subspace is empty. Mathlib's
  `TopPair.ofTopCat` is an isomorphic pair, with the empty type as subspace; this one is a pair
  `TopPair.ofSubset`, so the maps of pairs built from subsets apply.
* `TopPair.ofSubsetEmptyMap`: the map of pairs `(T, ∅) ⟶ (T', ∅)` of a continuous map
  `f : C(T, T')`, which is `f` on ambient spaces (`TopPair.ofSubsetEmptyMap_fst` and its point
  form); it sends the identity to the identity and composites to composites
  (`TopPair.ofSubsetEmptyMap_id`, `TopPair.ofSubsetEmptyMap_comp`).
* `TopPair.ofSubsetEmptyFst` and `TopPair.ofSubsetEmptyZeroSection`: the first projection
  `X × V → X` and the zero section `x ↦ (x, 0)`, as the maps `TopPair.ofSubsetEmptyMap`, with
  their maps of ambient spaces (`TopPair.ofSubsetEmptyFst_fst`,
  `TopPair.ofSubsetEmptyZeroSection_fst`) and their values at points; the zero section followed
  by the projection is the identity (`TopPair.ofSubsetEmptyZeroSection_comp_ofSubsetEmptyFst`).
* `TopPair.Homotopic.comp`: composites of homotopic maps of pairs are homotopic, with the
  one-sided cases `TopPair.Homotopic.comp_left` and `TopPair.Homotopic.comp_right`; these are the
  relations that Mathlib's `TopPair.Homotopy.comp` gives.
* `TopPair.Homotopy.ofHomotopyFstOfLift`: a homotopy of the maps of ambient spaces of two maps
  of pairs `P ⟶ Q`, with a lift of its restriction to the subspace of `P` through the embedding
  of `Q`, is a homotopy of maps of pairs, which is that homotopy on ambient spaces
  (`TopPair.Homotopy.ofHomotopyFstOfLift_fst`). The two constructors below are its cases. Each of
  the three has pointwise lemmas `…_fst_apply` and `…_snd_apply` for its two components.
* `TopPair.Homotopy.ofHomotopyFst`: a homotopy of the maps of ambient spaces of two maps of pairs
  `P ⟶ (X, A)` that keeps the subspace of `P` inside `A` is a homotopy of maps of pairs, which is
  that homotopy on ambient spaces (`TopPair.Homotopy.ofHomotopyFst_fst`). It follows Tau Ceti's
  `TopPair.ofSubsetHomotopy`, but the source may be any pair and not only one of the form `(X, B)`.
  `TopPair.homotopic_of_homotopy_fst` is the resulting relation of homotopy.
* `TopPair.Homotopy.ofHomotopyFstOfInclusion`, with `TopPair.Homotopy.ofHomotopyFstOfInclusion_fst`,
  and `TopPair.homotopic_of_homotopy_fst_ofInclusion`: the same for maps into a pair `(t, s)` given
  by nested subsets `s ⊆ t`, following Tau Ceti's `TopPair.ofInclusionHomotopy` for any source
  pair.
* `TopPair.Homotopy.ofEq`: the constant homotopy between two equal maps of pairs, without a
  rewrite in its data.
* `TopPair.prodRightFst` and `TopPair.prodRightSection`: for a pair `P = (X, A)` and a space `Y`,
  the projection `(X × Y, A × Y) ⟶ (X, A)` from Tau Ceti's product pair `TopPair.prodRight`, and
  its section `x ↦ (x, y)` at a point `y`.
* `TopPair.prodRightHomotopy`: for contractible `Y`, a homotopy of maps of pairs from the
  projection followed by the section to the identity, which fixes the first coordinate. It is
  the version for pairs of Tau Ceti's `ContinuousMap.HomotopyEquiv.prodContractibleAt`, with the
  same homotopy.
* `TopPair.ofInclusionInclusion`: for nested subsets `s ⊆ t` and `s' ⊆ t'` with `s ⊆ s'` and
  `t ⊆ t'`, the inclusion of pairs `(t, s) ⟶ (t', s')`, with its identity and composition lemmas
  `TopPair.ofInclusionInclusion_id` and `TopPair.ofInclusionInclusion_comp`; on ambient spaces it
  is the inclusion `t ⊆ t'` (`TopPair.ofInclusionInclusion_fst`).
  `TopPair.eq_ofInclusionInclusion` says that a map of such pairs that fixes every point is this
  inclusion.
* `TopPair.iso_ofSubset_hom_fst_mapsTo_compl`: an isomorphism of pairs `(X, A) ≅ (Y, B)` maps
  `X ∖ A` into `Y ∖ B`.
* `TopPair.iso_ofSubset_compl_singleton_hom_fst_apply`: in particular, an isomorphism of pairs
  `(M, M ∖ {x}) ≅ (N, N ∖ {y})` sends `x` to `y`.
* `TopPair.ofSubsetComplSingletonIso`: for `y ∈ Y ⊆ X`, the pair `(Y, Y ∖ {y})` of the space `Y`
  is the pair `(Y, Y ∩ {y}ᶜ)` of subsets of `X`. It is built from Tau Ceti's
  `TopPair.ofSubsetIso` and `TopPair.ofSubsetPreimageValIso`, and like them it is the identity
  on points (`TopPair.ofSubsetComplSingletonIso_hom_fst` and its companions).
  `TopPair.ofSubsetComplSingletonIsoOfEq` is the same with `Y` replaced by a set `B = Y`, built
  in the same way from Tau Ceti's `Homeomorph.setCongr`.
* `TopPair.ofSubsetComplSingletonPreimageValIso`: for `y ∈ Y ⊆ W ⊆ X`, the same pair is the pair
  of the preimage of `Y` in `W` and its complement of `y`, as subsets of `W`, built in the same
  way from Tau Ceti's `Homeomorph.Set.preimageVal`.
* `TopPair.ofSubsetComplSingletonSubtypeValMap`: for a point `p` of a subset `A` of `M`, the
  inclusion of the pair `(A, A ∖ {p})` into `(M, M ∖ {p})`.
* `TopPair.inclusionToCompl`: for subsets `B`, `K` and `A` of `M` with `B ∩ A ⊆ K`, the
  inclusion of pairs `(B, B ∖ K) ⟶ (M, M ∖ A)`, determined by its map of ambient spaces, the
  inclusion `B ⊆ M` (`TopPair.eq_inclusionToCompl`). For `K = A` and `B` a preimage it is Tau
  Ceti's `TopCat.restrictPreimagePairMap`
  (`TopPair.inclusionToCompl_eq_restrictPreimagePairMap`). For `B = A'` and `K = A = {p}` it is
  `TopPair.ofSubsetComplSingletonSubtypeValMap` up to `TopPair.ofSubsetComplSingletonIso`
  (`TopPair.ofSubsetComplSingletonSubtypeValMap_eq_inclusionToCompl`).
* `TopCat.preimage_associator_hom_preimage_union`: the associator of `TopCat` identifies the
  subspaces `(A × Y ∪ X × B) × Z ∪ (X × Y) × D` and `A × (Y × Z) ∪ X × (B × Z ∪ Y × D)` of the
  two iterated products of three pairs.
* `TopCat.mapsTo_associator_hom_preimage_union`: hence the associator is a map of pairs from
  the first of these iterated products to the second.
* `TopPair.ofSubsetMap_inv_tensorHom_comp_inv_comp_eq`: a square of isomorphisms of pairs with
  the associator of `TopCat`, read with the inverses.
* `TopPair.prodComplIso`: for sets `S ⊆ X` and `T ⊆ Y`, in any universe, the product of the
  pairs `(X, X ∖ S)` and `(Y, Y ∖ T)` is the pair `(X × Y, X × Y ∖ S × T)`; it is Tau Ceti's
  `TauCeti.prodPairIso`, which is stated for spaces in `Type` only, built in the same way from
  `TopPair.ofSubsetIso`. Its map and the inverse are those of `TopCat.tensorObjIsoProd X Y`
  (`TopPair.prodComplIso_hom`, `TopPair.prodComplIso_inv`).
* `TopPair.prodComplSingletonIso`: the case of two points, the pair
  `(X × Y, X × Y ∖ {(x, y)})`, read from `TopPair.prodComplIso` along `{x} × {y} = {(x, y)}`.
* `TopPair.prodOfInclusionIso`: for a homeomorphism `e : X × Y ≃ₜ Z` that carries `S × T` onto
  `U`, and `V ⊆ U` whose points in `S × T` are those `(x, y)` with `x ∈ A` or `y ∈ B`, the product
  of the pairs of subsets `(S, S ∩ A)` and `(T, T ∩ B)` is the pair `(U, V)`. Its point lemmas
  `TopPair.coe_prodOfInclusionIso_hom_fst_apply`, `TopPair.fst_prodOfInclusionIso_inv_fst_apply`
  and `TopPair.snd_prodOfInclusionIso_inv_fst_apply` are stated in the form that `simp` uses.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1 (homotopies of maps of pairs).
-/

public section

open CategoryTheory

universe w

namespace TopPair

/-- For an isomorphism of pairs `e : P ≅ Q`, the map of ambient spaces of `e.hom` followed by
that of `e.inv` is the identity of `P.fst`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma Hom.fst_hom_inv_id {P Q : TopPair.{w}} (e : P ≅ Q) :
    Hom.fst e.hom ≫ Hom.fst e.inv = 𝟙 P.fst := by
  rw [← Hom.fst_comp, e.hom_inv_id, Hom.fst_id]

/-- For an isomorphism of pairs `e : P ≅ Q`, the map of ambient spaces of `e.inv` followed by
that of `e.hom` is the identity of `Q.fst`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma Hom.fst_inv_hom_id {P Q : TopPair.{w}} (e : P ≅ Q) :
    Hom.fst e.inv ≫ Hom.fst e.hom = 𝟙 Q.fst := by
  rw [← Hom.fst_comp, e.inv_hom_id, Hom.fst_id]

/-- For a natural isomorphism `α : F ≅ G` of functors into pairs, the map of ambient spaces of
the component `α.hom.app X` followed by that of `α.inv.app X` is the identity of `(F.obj X).fst`.
-/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma Hom.fst_hom_inv_id_app {C : Type*} [Category C] {F G : C ⥤ TopPair.{w}} (α : F ≅ G)
    (X : C) : Hom.fst (α.hom.app X) ≫ Hom.fst (α.inv.app X) = 𝟙 (F.obj X).fst := by
  rw [← Hom.fst_comp, Iso.hom_inv_id_app, Hom.fst_id]

/-- For a natural isomorphism `α : F ≅ G` of functors into pairs, the map of ambient spaces of
the component `α.inv.app X` followed by that of `α.hom.app X` is the identity of `(G.obj X).fst`.
-/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma Hom.fst_inv_hom_id_app {C : Type*} [Category C] {F G : C ⥤ TopPair.{w}} (α : F ≅ G)
    (X : C) : Hom.fst (α.inv.app X) ≫ Hom.fst (α.hom.app X) = 𝟙 (G.obj X).fst := by
  rw [← Hom.fst_comp, Iso.inv_hom_id_app, Hom.fst_id]

namespace Homotopic

variable {P Q R : TopPair.{w}}

/-- If `g₀` and `g₁` are homotopic maps of pairs, and so are `f₀` and `f₁`, then so are the
composites `f₀ ≫ g₀` and `f₁ ≫ g₁`. -/
theorem comp {f₀ f₁ : P ⟶ Q} {g₀ g₁ : Q ⟶ R} (hg : Homotopic g₀ g₁) (hf : Homotopic f₀ f₁) :
    Homotopic (f₀ ≫ g₀) (f₁ ≫ g₁) :=
  hg.map2 Homotopy.comp hf

/-- Precomposing homotopic maps of pairs `f` and `g` with a map of pairs `e` gives homotopic maps
`e ≫ f` and `e ≫ g`. -/
theorem comp_left {f g : Q ⟶ R} (h : Homotopic f g) (e : P ⟶ Q) : Homotopic (e ≫ f) (e ≫ g) :=
  h.comp ⟨Homotopy.refl e⟩

/-- Postcomposing homotopic maps of pairs `e` and `f` with a map of pairs `g` gives homotopic maps
`e ≫ g` and `f ≫ g`. -/
theorem comp_right {e f : P ⟶ Q} (h : Homotopic e f) (g : Q ⟶ R) : Homotopic (e ≫ g) (f ≫ g) :=
  Homotopic.comp ⟨Homotopy.refl g⟩ h

end Homotopic

/-- A map of pairs `(X, A) ⟶ (Y, B)` sends `A` into `B`. -/
theorem mapsTo_fst_of_hom {X Y : TopCat.{w}} {A : Set X} {B : Set Y}
    (f : ofSubset A ⟶ ofSubset B) : Set.MapsTo (Hom.fst f) A B :=
  fun _ hx ↦ mapsTo_range_map_of_hom f (by rwa [range_ofSubset_map])

/-- A map of pairs of nested subsets `(t, s) ⟶ (t', s')` sends the preimage of `s` in `t` into the
preimage of `s'` in `t'`. -/
theorem mapsTo_fst_of_hom_ofInclusion {X Y : TopCat.{w}} {s t : Set X} {s' t' : Set Y}
    {hst : s ⊆ t} {hst' : s' ⊆ t'} (f : ofInclusion hst ⟶ ofInclusion hst') :
    Set.MapsTo (Hom.fst f) (Subtype.val ⁻¹' s) (Subtype.val ⁻¹' s') := by
  simpa only [range_ofInclusion_map] using mapsTo_range_map f

/-- A map of pairs `(X, A) ⟶ (Y, B)` is the map of pairs that its map of ambient spaces gives. -/
theorem ofSubsetMap_hom_fst {X Y : TopCat.{w}} {A : Set X} {B : Set Y}
    (f : ofSubset A ⟶ ofSubset B) : ofSubsetMap (Hom.fst f) (mapsTo_fst_of_hom f) = f :=
  hom_ext_of_fst _ (ofSubsetMap_fst _ _)

/-- `TopPair.ofSubsetPreimageValIso` is natural in maps of pairs of nested subsets: for a map of
pairs `f : (t, s) ⟶ (t', s')`, reading `(t, s)` as the pair of `t` and the preimage of `s` and then
applying the map of ambient spaces of `f` is the same as applying `f` and then reading `(t', s')`
as the pair of `t'` and the preimage of `s'`. -/
theorem ofSubsetPreimageValIso_inv_comp_ofSubsetMap {X Y : TopCat.{w}} {s t : Set X}
    {s' t' : Set Y} (hst : s ⊆ t) (hst' : s' ⊆ t') (f : ofInclusion hst ⟶ ofInclusion hst') :
    (ofSubsetPreimageValIso hst).inv ≫ ofSubsetMap (Hom.fst f) (mapsTo_fst_of_hom_ofInclusion f) =
      f ≫ (ofSubsetPreimageValIso hst').inv :=
  hom_ext_of_fst _ <| by
    rw [Hom.fst_comp, Hom.fst_comp, ofSubsetPreimageValIso_inv_fst,
      ofSubsetPreimageValIso_inv_fst, ofSubsetMap_fst, Category.id_comp, Category.comp_id]

section ofSubsetIso

variable {X Y : TopCat.{w}} {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (h : ∀ x, x ∈ A ↔ e x ∈ B)

/-- The map of ambient spaces of the isomorphism of pairs `(X, A) ≅ (Y, B)` that a homeomorphism
`e : X ≃ₜ Y` induces is `e`. -/
theorem ofSubsetIso_hom_fst : Hom.fst (ofSubsetIso e h).hom = TopCat.ofHom e.toContinuousMap := by
  rw [ofSubsetIso_hom]
  -- Not a `rw`: `TopPair.ofSubsetMap_fst` types the map as one out of `(ofSubset A).fst`, which
  -- is `X` only after unfolding the abbreviation `TopPair.ofSubset`.
  exact ofSubsetMap_fst _ _

/-- The map of ambient spaces of the inverse of the isomorphism of pairs `(X, A) ≅ (Y, B)` that a
homeomorphism `e : X ≃ₜ Y` induces is `e.symm`. -/
theorem ofSubsetIso_inv_fst :
    Hom.fst (ofSubsetIso e h).inv = TopCat.ofHom e.symm.toContinuousMap := by
  rw [ofSubsetIso_inv]
  -- Not a `rw`, as in `TopPair.ofSubsetIso_hom_fst`.
  exact ofSubsetMap_fst _ _

/-- The isomorphism of pairs `(X, A) ≅ (Y, B)` that a homeomorphism `e : X ≃ₜ Y` induces is `e`
on points. -/
theorem ofSubsetIso_hom_fst_apply (x : X) : Hom.fst (ofSubsetIso e h).hom x = e x :=
  ConcreteCategory.congr_hom (ofSubsetIso_hom_fst e h) x

/-- The inverse of the isomorphism of pairs `(X, A) ≅ (Y, B)` that a homeomorphism `e : X ≃ₜ Y`
induces is `e.symm` on points. -/
theorem ofSubsetIso_inv_fst_apply (y : Y) : Hom.fst (ofSubsetIso e h).inv y = e.symm y :=
  ConcreteCategory.congr_hom (ofSubsetIso_inv_fst e h) y

end ofSubsetIso

section ofSubsetIsoOfEq

variable {X : TopCat.{w}} {A B C : Set X}

/-- For equal subsets `A = B` of a space `X`, the isomorphism of pairs `(X, A) ≅ (X, B)` that is the
identity of `X` on ambient spaces. -/
def ofSubsetIsoOfEq (h : A = B) : ofSubset A ≅ ofSubset B where
  hom := ofSubsetMap (𝟙 X) (by subst h; exact fun _ hx ↦ hx)
  inv := ofSubsetMap (𝟙 X) (by subst h; exact fun _ hx ↦ hx)
  hom_inv_id := (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (by exact fun _ hx ↦ hx)
    (Category.comp_id _)).trans (ofSubsetMap_id _)
  inv_hom_id := (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (by exact fun _ hx ↦ hx)
    (Category.comp_id _)).trans (ofSubsetMap_id _)

/-- `TopPair.ofSubsetIsoOfEq` is the map of pairs of the identity of `X`. -/
lemma ofSubsetIsoOfEq_hom (h : A = B) :
    (ofSubsetIsoOfEq h).hom = ofSubsetMap (𝟙 X) (by subst h; exact fun _ hx ↦ hx) :=
  (rfl)

/-- The inverse of `TopPair.ofSubsetIsoOfEq` is the map of pairs of the identity of `X`. -/
lemma ofSubsetIsoOfEq_inv (h : A = B) :
    (ofSubsetIsoOfEq h).inv = ofSubsetMap (𝟙 X) (by subst h; exact fun _ hx ↦ hx) :=
  (rfl)

/-- The map of ambient spaces of `TopPair.ofSubsetIsoOfEq` is the identity of `X`. -/
@[simp]
lemma ofSubsetIsoOfEq_hom_fst (h : A = B) : Hom.fst (ofSubsetIsoOfEq h).hom = 𝟙 _ :=
  ofSubsetMap_fst _ _

/-- The map of ambient spaces of the inverse of `TopPair.ofSubsetIsoOfEq` is the identity of
`X`. -/
@[simp]
lemma ofSubsetIsoOfEq_inv_fst (h : A = B) : Hom.fst (ofSubsetIsoOfEq h).inv = 𝟙 _ :=
  ofSubsetMap_fst _ _

/-- `TopPair.ofSubsetIsoOfEq` is the identity on points. -/
lemma ofSubsetIsoOfEq_hom_fst_apply (h : A = B) (x : X) :
    Hom.fst (ofSubsetIsoOfEq h).hom x = x := by
  rw [ofSubsetIsoOfEq_hom_fst, TopCat.id_app]

/-- The inverse of `TopPair.ofSubsetIsoOfEq` is the identity on points. -/
lemma ofSubsetIsoOfEq_inv_fst_apply (h : A = B) (x : X) :
    Hom.fst (ofSubsetIsoOfEq h).inv x = x := by
  rw [ofSubsetIsoOfEq_inv_fst, TopCat.id_app]

/-- `TopPair.ofSubsetIsoOfEq` for `A = A` is the identity of `(X, A)`. -/
@[simp]
lemma ofSubsetIsoOfEq_refl (h : A = A) : ofSubsetIsoOfEq h = Iso.refl (ofSubset A) :=
  Iso.ext (ofSubsetMap_id _)

/-- The inverse of `TopPair.ofSubsetIsoOfEq h` is `TopPair.ofSubsetIsoOfEq h.symm`. -/
@[simp]
lemma ofSubsetIsoOfEq_symm (h : A = B) : (ofSubsetIsoOfEq h).symm = ofSubsetIsoOfEq h.symm :=
  (rfl)

/-- The composite of `TopPair.ofSubsetIsoOfEq h` and `TopPair.ofSubsetIsoOfEq h'` is
`TopPair.ofSubsetIsoOfEq (h.trans h')`. -/
@[simp]
lemma ofSubsetIsoOfEq_trans (h : A = B) (h' : B = C) :
    ofSubsetIsoOfEq h ≪≫ ofSubsetIsoOfEq h' = ofSubsetIsoOfEq (h.trans h') :=
  Iso.ext (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _))

end ofSubsetIsoOfEq

/-- A pair `P` is isomorphic to `(Y, B)` through `TopPair.isoOfSubsetRange` and the isomorphism
that a homeomorphism `e : P.fst ≃ₜ Y` carrying the range of `P.map` onto `B` induces; on points of
the ambient space this isomorphism is `e`. -/
theorem isoOfSubsetRange_trans_ofSubsetIso_hom_fst_apply {P : TopPair.{w}} {Y : TopCat.{w}}
    {B : Set Y} (e : P.fst ≃ₜ Y) (h : ∀ x, x ∈ Set.range P.map ↔ e x ∈ B) (x : P.fst) :
    Hom.fst (isoOfSubsetRange P ≪≫ ofSubsetIso e h).hom x = e x := by
  rw [Iso.trans_hom, Hom.fst_comp, ConcreteCategory.comp_apply, isoOfSubsetRange_hom_fst_apply,
    ofSubsetIso_hom_fst_apply]

/-- For a pair `(X, A)` of a subset `A` of `X`, the isomorphism `TopPair.isoOfSubsetRange` with the
pair `(X, Set.range (ofSubset A).map)` is the map of pairs that the identity of `X` induces; the
range is `A` by `TopPair.range_ofSubset_map`. -/
theorem isoOfSubsetRange_hom_ofSubset {X : TopCat.{w}} {A : Set X}
    (h : Set.MapsTo (𝟙 X) A (Set.range (ofSubset A).map)) :
    (isoOfSubsetRange (ofSubset A)).hom = ofSubsetMap (𝟙 X) h :=
  hom_ext_of_fst _ ((isoOfSubsetRange_hom_fst _).trans (ofSubsetMap_fst (𝟙 X) h).symm)

section ofSubsetLift

variable {X : TopCat.{w}} {B : Set X} {Q : TopPair.{w}} (f : X ⟶ Q.fst)
  (h : Set.MapsTo f B (Set.range Q.map))

/-- The map of pairs `(X, B) ⟶ Q` given by a continuous map `f` from `X` to the ambient space of
`Q` that sends `B` into the subspace of `Q`, the range of its embedding. It is `f` on ambient
spaces (`TopPair.ofSubsetLift_fst`). -/
noncomputable def ofSubsetLift : ofSubset B ⟶ Q :=
  ofSubsetMap f h ≫ (isoOfSubsetRange Q).inv

theorem ofSubsetLift_def : ofSubsetLift f h = ofSubsetMap f h ≫ (isoOfSubsetRange Q).inv := (rfl)

/-- The map of ambient spaces of `TopPair.ofSubsetLift f h` is `f`. -/
theorem ofSubsetLift_fst : Hom.fst (ofSubsetLift f h) = f := by
  rw [ofSubsetLift_def, Hom.fst_comp, isoOfSubsetRange_inv_fst]
  -- Not a `rw`: as in `TopPair.ofSubsetIso_hom_fst`, the source of `Hom.fst (ofSubsetMap f h)`
  -- is `(ofSubset B).fst`, which is `X` only after unfolding `TopPair.ofSubset`.
  exact (Category.comp_id _).trans (ofSubsetMap_fst _ _)

/-- On points of `X`, `TopPair.ofSubsetLift f h` is `f`. -/
@[simp]
theorem ofSubsetLift_fst_apply (x : X) : Hom.fst (ofSubsetLift f h) x = f x :=
  ConcreteCategory.congr_hom (ofSubsetLift_fst f h) x

/-- A map of pairs `(X, B) ⟶ Q` whose map of ambient spaces is `f` is `TopPair.ofSubsetLift f h`:
the map that `TopPair.ofSubsetLift` gives is unique. -/
theorem eq_ofSubsetLift (φ : ofSubset B ⟶ Q) (hφ : Hom.fst φ = f) : φ = ofSubsetLift f h :=
  hom_ext_of_fst _ (hφ.trans (ofSubsetLift_fst f h).symm)

/-- Postcomposing `TopPair.ofSubsetLift f h` with a map of pairs `φ : Q ⟶ Q'` gives the map that
`TopPair.ofSubsetLift` builds from the composite of `f` with the map of ambient spaces of `φ`. -/
@[reassoc]
theorem ofSubsetLift_comp {Q' : TopPair.{w}} (φ : Q ⟶ Q') :
    ofSubsetLift f h ≫ φ = ofSubsetLift (f ≫ Hom.fst φ) ((mapsTo_range_map φ).comp h) :=
  eq_ofSubsetLift _ _ _ (by rw [Hom.fst_comp, ofSubsetLift_fst])

/-- Precomposing `TopPair.ofSubsetLift f h` with the map of pairs `(Y, A) ⟶ (X, B)` that a map
`g : Y ⟶ X` sending `A` into `B` induces gives the map that `TopPair.ofSubsetLift` builds from the
composite `g ≫ f`. -/
@[reassoc]
theorem ofSubsetMap_comp_ofSubsetLift {Y : TopCat.{w}} {A : Set Y} (g : Y ⟶ X)
    (hg : Set.MapsTo g A B) :
    ofSubsetMap g hg ≫ ofSubsetLift f h = ofSubsetLift (g ≫ f) (h.comp hg) :=
  eq_ofSubsetLift _ _ _ (by
    rw [Hom.fst_comp, ofSubsetLift_fst]
    -- Not a `rw`: as in `TopPair.ofSubsetLift_fst`, the target of `Hom.fst (ofSubsetMap g hg)` is
    -- `(ofSubset B).fst`, which is `X` only after unfolding `TopPair.ofSubset`.
    exact congrArg (· ≫ f) (ofSubsetMap_fst g hg))

end ofSubsetLift

section toOfSubset

variable {P : TopPair.{w}} {Y : TopCat.{w}} {B' : Set Y} (g : P.fst ⟶ Y)
  (h : Set.MapsTo g (Set.range P.map) B')

/-- The map of pairs `P ⟶ (Y, B')` given by a continuous map `g` from the ambient space of `P` to
`Y` that sends the subspace of `P`, the range of its embedding, into `B'`. It is `g` on ambient
spaces (`TopPair.toOfSubset_fst`). -/
noncomputable def toOfSubset : P ⟶ ofSubset B' :=
  (isoOfSubsetRange P).hom ≫ ofSubsetMap g h

theorem toOfSubset_def : toOfSubset g h = (isoOfSubsetRange P).hom ≫ ofSubsetMap g h := (rfl)

/-- The map of ambient spaces of `TopPair.toOfSubset g h` is `g`. -/
theorem toOfSubset_fst : Hom.fst (toOfSubset g h) = g := by
  rw [toOfSubset_def, Hom.fst_comp, isoOfSubsetRange_hom_fst]
  -- Not a `rw`: as in `TopPair.ofSubsetIso_hom_fst`, the source of `Hom.fst (ofSubsetMap g h)`
  -- is `(ofSubset (Set.range P.map)).fst`, which is `P.fst` only after unfolding
  -- `TopPair.ofSubset`.
  exact (Category.id_comp _).trans (ofSubsetMap_fst _ _)

/-- On points of the ambient space of `P`, `TopPair.toOfSubset g h` is `g`. -/
@[simp]
theorem toOfSubset_fst_apply (x : P.fst) : Hom.fst (toOfSubset g h) x = g x :=
  ConcreteCategory.congr_hom (toOfSubset_fst g h) x

/-- A map of pairs `P ⟶ (Y, B')` whose map of ambient spaces is `g` is `TopPair.toOfSubset g h`:
the map that `TopPair.toOfSubset` gives is unique. -/
theorem eq_toOfSubset (φ : P ⟶ ofSubset B') (hφ : Hom.fst φ = g) : φ = toOfSubset g h :=
  hom_ext_of_fst _ (hφ.trans (toOfSubset_fst g h).symm)

/-- Precomposing `TopPair.toOfSubset g h` with a map of pairs `φ : P' ⟶ P` gives the map that
`TopPair.toOfSubset` builds from the composite of the map of ambient spaces of `φ` with `g`. -/
@[reassoc]
theorem comp_toOfSubset {P' : TopPair.{w}} (φ : P' ⟶ P) :
    φ ≫ toOfSubset g h = toOfSubset (Hom.fst φ ≫ g) (h.comp (mapsTo_range_map φ)) :=
  eq_toOfSubset _ _ _ (by rw [Hom.fst_comp, toOfSubset_fst])

/-- Postcomposing `TopPair.toOfSubset g h` with the map of pairs `(Y, B') ⟶ (Z, C)` that a map
`k : Y ⟶ Z` sending `B'` into `C` induces gives the map that `TopPair.toOfSubset` builds from the
composite `g ≫ k`. -/
@[reassoc]
theorem toOfSubset_comp_ofSubsetMap {Z : TopCat.{w}} {C : Set Z} (k : Y ⟶ Z)
    (hk : Set.MapsTo k B' C) :
    toOfSubset g h ≫ ofSubsetMap k hk = toOfSubset (g ≫ k) (hk.comp h) :=
  eq_toOfSubset _ _ _ (by
    rw [Hom.fst_comp, toOfSubset_fst]
    -- Not a `rw`: as in `TopPair.toOfSubset_fst`, the source of `Hom.fst (ofSubsetMap k hk)` is
    -- `(ofSubset B').fst`, which is `Y` only after unfolding `TopPair.ofSubset`.
    exact congrArg (g ≫ ·) (ofSubsetMap_fst k hk))

end toOfSubset

section ofSubsetEmpty

variable (T : Type w) [TopologicalSpace T]

/-- The pair `(T, ∅)` of a topological space `T` and its empty subset. Its subset is typed
`∅ : Set T`, not `∅ : Set (TopCat.of T)`: `simp` rewrites the type `Set ↑(TopCat.of T)` to
`Set T`, so with the second spelling a point lemma about a map of pairs out of or into the pair
would not match its own left-hand side after `simp`. -/
abbrev ofSubsetEmpty : TopPair.{w} :=
  ofSubset (X := TopCat.of T) (∅ : Set T)

/-- The ambient space of the pair `(T, ∅)` is `T`. -/
@[simp]
theorem ofSubsetEmpty_fst : (ofSubsetEmpty T).fst = TopCat.of T := (rfl)

/-- The subspace of the pair `(T, ∅)` is empty. -/
instance isEmpty_ofSubsetEmpty_snd : IsEmpty (ofSubsetEmpty T).snd :=
  inferInstanceAs (IsEmpty (∅ : Set T))

variable {T} {T' T'' : Type w} [TopologicalSpace T'] [TopologicalSpace T'']

/-- The map of pairs `(T, ∅) ⟶ (T', ∅)` given by a continuous map `f : T → T'`. It is an
abbreviation of `TopPair.ofSubsetMap`, like `TopPair.ofSubsetEmpty` of `TopPair.ofSubset`, so that
the maps and homotopies of pairs built from subsets, such as `TopPair.ofSubsetHomotopy`, apply to
it. -/
noncomputable abbrev ofSubsetEmptyMap (f : C(T, T')) : ofSubsetEmpty T ⟶ ofSubsetEmpty T' :=
  ofSubsetMap (TopCat.ofHom f) (Set.mapsTo_empty _ _)

/-- On ambient spaces, `TopPair.ofSubsetEmptyMap f` is `f`. -/
theorem ofSubsetEmptyMap_fst (f : C(T, T')) : Hom.fst (ofSubsetEmptyMap f) = TopCat.ofHom f :=
  ofSubsetMap_fst _ _

/-- On ambient spaces, `TopPair.ofSubsetEmptyMap f` is `f`, at a point. Not `@[simp]`: `simp` sees
through the abbreviation and proves it with `TopPair.ofSubsetMap_fst_apply`. -/
theorem ofSubsetEmptyMap_fst_apply (f : C(T, T')) (x : T) :
    Hom.fst (ofSubsetEmptyMap f) x = f x := by
  rw [ofSubsetEmptyMap_fst]
  exact TopCat.ofHom_apply _ _

/-- The map of pairs of the identity of `T` is the identity of `(T, ∅)`. -/
@[simp]
theorem ofSubsetEmptyMap_id : ofSubsetEmptyMap (ContinuousMap.id T) = 𝟙 _ :=
  hom_ext_of_fst _ (by ext; simp)

/-- The map of pairs of a composite `g ∘ f` of continuous maps is the composite of the maps of
pairs of `f` and `g`. -/
@[reassoc (attr := simp)]
theorem ofSubsetEmptyMap_comp (f : C(T, T')) (g : C(T', T'')) :
    ofSubsetEmptyMap f ≫ ofSubsetEmptyMap g = ofSubsetEmptyMap (g.comp f) :=
  hom_ext_of_fst _ (by ext; simp)

end ofSubsetEmpty

section ofSubsetEmptyProd

variable (X V : Type w) [TopologicalSpace X] [TopologicalSpace V]

/-- The first projection `X × V → X`, as a map of pairs with empty subspaces. -/
noncomputable def ofSubsetEmptyFst : ofSubsetEmpty (X × V) ⟶ ofSubsetEmpty X :=
  ofSubsetEmptyMap ContinuousMap.fst

/-- On ambient spaces, `TopPair.ofSubsetEmptyFst` is the first projection. -/
theorem ofSubsetEmptyFst_fst :
    Hom.fst (ofSubsetEmptyFst X V) = TopCat.ofHom (ContinuousMap.fst : C(X × V, X)) :=
  ofSubsetEmptyMap_fst _

variable {X V} in
/-- On ambient spaces, `TopPair.ofSubsetEmptyFst` is the first projection, at a point. -/
@[simp]
theorem ofSubsetEmptyFst_fst_apply (x : X × V) : Hom.fst (ofSubsetEmptyFst X V) x = x.1 :=
  ofSubsetEmptyMap_fst_apply _ x

/-- The zero section `x ↦ (x, 0)` of `X × V`, as a map of pairs with empty subspaces. -/
noncomputable def ofSubsetEmptyZeroSection [Zero V] : ofSubsetEmpty X ⟶ ofSubsetEmpty (X × V) :=
  ofSubsetEmptyMap ((ContinuousMap.id X).prodMk (ContinuousMap.const X (0 : V)))

/-- On ambient spaces, `TopPair.ofSubsetEmptyZeroSection` is `x ↦ (x, 0)`. -/
theorem ofSubsetEmptyZeroSection_fst [Zero V] :
    Hom.fst (ofSubsetEmptyZeroSection X V) =
      TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.const X (0 : V))) :=
  ofSubsetEmptyMap_fst _

variable {X} in
/-- On ambient spaces, `TopPair.ofSubsetEmptyZeroSection` is `x ↦ (x, 0)`, at a point. -/
@[simp]
theorem ofSubsetEmptyZeroSection_fst_apply [Zero V] (x : X) :
    Hom.fst (ofSubsetEmptyZeroSection X V) x = (x, 0) :=
  (ofSubsetEmptyMap_fst_apply _ x).trans (ContinuousMap.prod_eval _ _ _)

/-- The zero section followed by the first projection is the identity of `(X, ∅)`. -/
@[reassoc (attr := simp)]
theorem ofSubsetEmptyZeroSection_comp_ofSubsetEmptyFst [Zero V] :
    ofSubsetEmptyZeroSection X V ≫ ofSubsetEmptyFst X V = 𝟙 _ :=
  hom_ext_of_fst _ (by ext; simp)

end ofSubsetEmptyProd

/-- The isomorphism `TopPair.isoOfSubsetRange` of a pair with the pair of its ambient space and the
range of its embedding is natural: it carries a map of pairs `f : P ⟶ Q` to the map of pairs
`TopPair.toOfSubset` that the map of ambient spaces of `f` gives. -/
@[reassoc]
theorem isoOfSubsetRange_hom_naturality {P Q : TopPair.{w}} (f : P ⟶ Q) :
    f ≫ (isoOfSubsetRange Q).hom = toOfSubset (Hom.fst f) (mapsTo_range_map f) :=
  eq_toOfSubset _ _ _ (by rw [Hom.fst_comp, isoOfSubsetRange_hom_fst, Category.comp_id])

variable {P : TopPair.{w}}

/-- A homotopy `F` of the maps of ambient spaces of two maps of pairs `φ ψ : P ⟶ Q`, together with
a lift `G` of its restriction to the subspace of `P` through the embedding of `Q`, is a homotopy of
maps of pairs, which is `F` on ambient spaces and `G` on subspaces. -/
def Homotopy.ofHomotopyFstOfLift {Q : TopPair.{w}} {φ ψ : P ⟶ Q}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom) (G : unitInterval × P.snd → Q.snd)
    (hG : ∀ p, Q.map (G p) = F (p.1, P.map p.2)) : Homotopy φ ψ where
  fst := F
  snd :=
    { toFun := G
      continuous_toFun := by
        rw [Q.isEmbedding_map.isInducing.continuous_iff, Function.comp_def, funext hG]
        fun_prop
      map_zero_left p := Q.isEmbedding_map.injective <| (hG _).trans
        ((F.apply_zero _).trans (Hom.w_apply φ p).symm)
      map_one_left p := Q.isEmbedding_map.injective <| (hG _).trans
        ((F.apply_one _).trans (Hom.w_apply ψ p).symm) }
  w := by
    ext ⟨x, τ⟩
    exact (hG (τ.down, x)).symm

/-- On ambient spaces, `TopPair.Homotopy.ofHomotopyFstOfLift F G hG` is `F`. -/
@[simp]
theorem Homotopy.ofHomotopyFstOfLift_fst {Q : TopPair.{w}} {φ ψ : P ⟶ Q}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom) (G : unitInterval × P.snd → Q.snd)
    (hG : ∀ p, Q.map (G p) = F (p.1, P.map p.2)) :
    (Homotopy.ofHomotopyFstOfLift F G hG).fst = F :=
  (rfl)

/-- At a point, `TopPair.Homotopy.ofHomotopyFstOfLift F G hG` is `F` on ambient spaces. -/
theorem Homotopy.ofHomotopyFstOfLift_fst_apply {Q : TopPair.{w}} {φ ψ : P ⟶ Q}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom) (G : unitInterval × P.snd → Q.snd)
    (hG : ∀ p, Q.map (G p) = F (p.1, P.map p.2)) (p : unitInterval × P.fst) :
    (Homotopy.ofHomotopyFstOfLift F G hG).fst p = F p :=
  (rfl)

/-- At a point, `TopPair.Homotopy.ofHomotopyFstOfLift F G hG` is `G` on subspaces. -/
@[simp]
theorem Homotopy.ofHomotopyFstOfLift_snd_apply {Q : TopPair.{w}} {φ ψ : P ⟶ Q}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom) (G : unitInterval × P.snd → Q.snd)
    (hG : ∀ p, Q.map (G p) = F (p.1, P.map p.2)) (p : unitInterval × P.snd) :
    (Homotopy.ofHomotopyFstOfLift F G hG).snd p = G p :=
  (rfl)

variable {X : TopCat.{w}} {A : Set X}

/-- A homotopy `F` of the maps of ambient spaces of two maps of pairs `φ ψ : P ⟶ (X, A)` that
keeps the subspace of `P` inside `A` at every time is a homotopy of maps of pairs; on the
subspace of `P` it is `F` restricted. -/
def Homotopy.ofHomotopyFst {φ ψ : P ⟶ ofSubset A}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (t : unitInterval) (s : P.snd), F (t, P.map s) ∈ A) : Homotopy φ ψ :=
  -- The embedding of `(X, A)` is `Subtype.val`, so the lift is `F` with its value in `A`.
  ofHomotopyFstOfLift F (fun p ↦ ⟨_, hF p.1 p.2⟩) fun _ ↦ rfl

/-- On ambient spaces, `TopPair.Homotopy.ofHomotopyFst F hF` is `F`. -/
@[simp]
theorem Homotopy.ofHomotopyFst_fst {φ ψ : P ⟶ ofSubset A}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (t : unitInterval) (s : P.snd), F (t, P.map s) ∈ A) :
    (Homotopy.ofHomotopyFst F hF).fst = F :=
  (rfl)

/-- At a point, `TopPair.Homotopy.ofHomotopyFst F hF` is `F` on ambient spaces. -/
theorem Homotopy.ofHomotopyFst_fst_apply {φ ψ : P ⟶ ofSubset A}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (t : unitInterval) (s : P.snd), F (t, P.map s) ∈ A) (p : unitInterval × P.fst) :
    (Homotopy.ofHomotopyFst F hF).fst p = F p :=
  (rfl)

/-- On the subspace of `P`, `TopPair.Homotopy.ofHomotopyFst F hF` sends `(τ, p)` to the point
of `A` that is `F (τ, P.map p)` in `X`. -/
-- The codomain of the coercion is spelled `TopCat.of A`, the form to which `simp` rewrites
-- `(ofSubset A).snd`; with the latter, `simp` could never use the lemma.
@[simp]
theorem Homotopy.ofHomotopyFst_snd_apply {φ ψ : P ⟶ ofSubset A}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (t : unitInterval) (s : P.snd), F (t, P.map s) ∈ A) (p : unitInterval × P.snd) :
    (DFunLike.coe (F := @TopCat.Homotopy P.snd (TopCat.of A) (Hom.snd φ) (Hom.snd ψ))
      (Homotopy.ofHomotopyFst F hF).snd p).val = F (p.1, P.map p.2) :=
  (rfl)

/-- Two maps of pairs `φ ψ : P ⟶ (X, A)` are homotopic as maps of pairs as soon as their maps of
ambient spaces are homotopic through maps which send the subspace of `P` into `A`. -/
theorem homotopic_of_homotopy_fst {φ ψ : P ⟶ ofSubset A}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (t : unitInterval) (x : P.fst), x ∈ Set.range P.map → F (t, x) ∈ A) :
    Homotopic φ ψ :=
  ⟨Homotopy.ofHomotopyFst F fun t s ↦ hF t _ ⟨s, rfl⟩⟩

section ofInclusion

variable {s t : Set X} {hst : s ⊆ t}

/-- Two maps of pairs `f g : P ⟶ (t, s)`, for nested subsets `s ⊆ t` of `X`, are equal when the
images of each point of the ambient space of `P` under their maps of ambient spaces agree as
points of `X`. -/
theorem ofInclusion_hom_ext {f g : P ⟶ ofInclusion hst}
    (h : ∀ x, (Hom.fst f x).val = (Hom.fst g x).val) : f = g :=
  hom_ext_of_fst _ <| TopCat.ext fun x ↦ Subtype.ext (h x)

/-- A homotopy `F` of the maps of ambient spaces of two maps of pairs `φ ψ : P ⟶ (t, s)`, for
nested subsets `s ⊆ t` of `X`, that keeps the subspace of `P` inside `s` at every time is a
homotopy of maps of pairs; on the subspace of `P` it is `F` restricted. -/
def Homotopy.ofHomotopyFstOfInclusion {φ ψ : P ⟶ ofInclusion hst}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (τ : unitInterval) (p : P.snd), (F (τ, P.map p)).val ∈ s) : Homotopy φ ψ :=
  -- The embedding of `(t, s)` is `Set.inclusion`, so the lift is `F` with its value in `s`.
  ofHomotopyFstOfLift F (fun p ↦ ⟨_, hF p.1 p.2⟩) fun _ ↦ rfl

/-- On ambient spaces, `TopPair.Homotopy.ofHomotopyFstOfInclusion F hF` is `F`. -/
@[simp]
theorem Homotopy.ofHomotopyFstOfInclusion_fst {φ ψ : P ⟶ ofInclusion hst}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (τ : unitInterval) (p : P.snd), (F (τ, P.map p)).val ∈ s) :
    (Homotopy.ofHomotopyFstOfInclusion F hF).fst = F :=
  (rfl)

/-- At a point, `TopPair.Homotopy.ofHomotopyFstOfInclusion F hF` is `F` on ambient spaces. -/
theorem Homotopy.ofHomotopyFstOfInclusion_fst_apply {φ ψ : P ⟶ ofInclusion hst}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (τ : unitInterval) (p : P.snd), (F (τ, P.map p)).val ∈ s)
    (p : unitInterval × P.fst) :
    (Homotopy.ofHomotopyFstOfInclusion F hF).fst p = F p :=
  (rfl)

/-- On the subspace of `P`, `TopPair.Homotopy.ofHomotopyFstOfInclusion F hF` sends `(τ, p)` to
the point of `s` that is `F (τ, P.map p)` in `X`. -/
@[simp]
theorem Homotopy.ofHomotopyFstOfInclusion_snd_apply {φ ψ : P ⟶ ofInclusion hst}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (τ : unitInterval) (p : P.snd), (F (τ, P.map p)).val ∈ s)
    (p : unitInterval × P.snd) :
    ((Homotopy.ofHomotopyFstOfInclusion F hF).snd p).val = (F (p.1, P.map p.2)).val :=
  (rfl)

/-- Two maps of pairs `φ ψ : P ⟶ (t, s)`, for nested subsets `s ⊆ t` of `X`, are homotopic as maps
of pairs as soon as their maps of ambient spaces are homotopic through maps which send the
subspace of `P` into `s`. -/
theorem homotopic_of_homotopy_fst_ofInclusion {φ ψ : P ⟶ ofInclusion hst}
    (F : (Hom.fst φ).hom.Homotopy (Hom.fst ψ).hom)
    (hF : ∀ (τ : unitInterval) (x : P.fst), x ∈ Set.range P.map → (F (τ, x)).val ∈ s) :
    Homotopic φ ψ :=
  ⟨Homotopy.ofHomotopyFstOfInclusion F fun τ p ↦ hF τ _ ⟨p, rfl⟩⟩

end ofInclusion

section ofEq

variable {Q : TopPair.{w}} {f g : P ⟶ Q}

/-- The homotopy of maps of pairs between two equal maps `f = g`: the constant homotopy of `f`,
on ambient spaces and on subspaces, with its end read as `g`. -/
def Homotopy.ofEq (h : f = g) : Homotopy f g where
  fst := (ContinuousMap.Homotopy.refl (Hom.fst f).hom).cast rfl (by rw [h])
  snd := (ContinuousMap.Homotopy.refl (Hom.snd f).hom).cast rfl (by rw [h])
  -- `ContinuousMap.Homotopy.cast` keeps the underlying maps, so the square is that of `refl f`.
  w := (Homotopy.refl f).w

@[simp]
theorem Homotopy.ofEq_fst_apply (h : f = g) (p : unitInterval × P.fst) :
    (Homotopy.ofEq h).fst p = Hom.fst f p.2 :=
  (rfl)

@[simp]
theorem Homotopy.ofEq_snd_apply (h : f = g) (p : unitInterval × P.snd) :
    (Homotopy.ofEq h).snd p = Hom.snd f p.2 :=
  (rfl)

@[simp]
theorem Homotopy.ofEq_rfl (f : P ⟶ Q) : Homotopy.ofEq (rfl : f = f) = Homotopy.refl f := by
  ext <;> rfl

end ofEq

section prodRight

variable (P) (Y : TopCat.{w})

/-- The projection `(X × Y, A × Y) ⟶ (X, A)` from the product `P.prodRight Y` of a pair
`P = (X, A)` with a space `Y` to `P`. -/
def prodRightFst : P.prodRight Y ⟶ P :=
  ofHom (CartesianMonoidalCategory.fst P.fst Y) (CartesianMonoidalCategory.fst P.snd Y)
    (CartesianMonoidalCategory.whiskerRight_fst P.map Y).symm

@[simp]
theorem prodRightFst_fst_apply (x : (P.prodRight Y).fst) : Hom.fst (P.prodRightFst Y) x = x.1 :=
  (rfl)

@[simp]
theorem prodRightFst_snd_apply (a : (P.prodRight Y).snd) : Hom.snd (P.prodRightFst Y) a = a.1 :=
  (rfl)

/-- The section `x ↦ (x, y)` of the projection `(X × Y, A × Y) ⟶ (X, A)`, at a point `y` of
`Y`. -/
def prodRightSection (y : Y) : P ⟶ P.prodRight Y :=
  ofHom (CartesianMonoidalCategory.lift (𝟙 P.fst) (TopCat.ofHom (ContinuousMap.const _ y)))
    (CartesianMonoidalCategory.lift (𝟙 P.snd) (TopCat.ofHom (ContinuousMap.const _ y)))
    (by ext; rfl)

/-- An equation between points of `P.fst × Y`, read in the ambient space of `P.prodRight Y`, is
one in `P.fst × Y`. As a `simp` lemma it retypes such an equation, so that `simp` closes it once
its two sides agree. -/
@[simp]
theorem prodRight_fst_eq_iff (a b : P.fst × Y) : Eq (α := (P.prodRight Y).fst) a b ↔ a = b :=
  Iff.rfl

/-- An equation between points of `P.snd × Y`, read in the subspace of `P.prodRight Y`, is one in
`P.snd × Y`, as in `prodRight_fst_eq_iff`. -/
@[simp]
theorem prodRight_snd_eq_iff (a b : P.snd × Y) : Eq (α := (P.prodRight Y).snd) a b ↔ a = b :=
  Iff.rfl

-- These two are stated in `P.fst × Y` and `P.snd × Y`, the types of their right sides: the
-- spaces of `P.prodRight Y` agree with them only after unfolding the product `⊗` of `TopCat`,
-- whose carrier is `X × Y` only through the plain definition `TopCat.prodBinaryFan`, and `simp`
-- closes a goal `a = a` only when the type of the equation is that of `a` without unfolding
-- plain (semireducible) definitions. `prodRight_fst_eq_iff` and `prodRight_snd_eq_iff` retype a
-- goal stated in the spaces of `P.prodRight Y`, so that `simp` closes it too.
@[simp]
theorem prodRightSection_fst_apply (y : Y) (x : P.fst) :
    Eq (α := P.fst × Y) (Hom.fst (P.prodRightSection Y y) x) (x, y) :=
  (rfl)

@[simp]
theorem prodRightSection_snd_apply (y : Y) (a : P.snd) :
    Eq (α := P.snd × Y) (Hom.snd (P.prodRightSection Y y) a) (a, y) :=
  (rfl)

/-- The section at `y` followed by the projection is the identity of `P`. -/
@[reassoc (attr := simp)]
theorem prodRightSection_comp_prodRightFst (y : Y) :
    P.prodRightSection Y y ≫ P.prodRightFst Y = 𝟙 P :=
  hom_ext_of_fst _ (by ext; rfl)

/-- **The product of a pair with a contractible space deforms onto a slice.** For a contractible
space `Y` and a point `y` of `Y`, this is a homotopy of maps of pairs from the projection
`(X × Y, A × Y) ⟶ (X, A)` followed by the section `x ↦ (x, y)` to the identity of
`(X × Y, A × Y)`. It is the product of the constant homotopy of `X`, and of `A`, with a
homotopy on `Y` from the constant map at `y` to the identity, so it does not move the first
coordinate (`TopPair.prodRightHomotopy_fst_apply_fst`). -/
noncomputable def prodRightHomotopy [ContractibleSpace Y] (y : Y) :
    Homotopy (P.prodRightFst Y ≫ P.prodRightSection Y y) (𝟙 (P.prodRight Y)) :=
  let F := (ContinuousMap.homotopic_of_contractibleSpace (.const Y y) (.id Y)).some
  -- The endpoints of the products are `id × const y` and `id × id`, which are the maps of
  -- ambient spaces and of subspaces of the two maps of pairs by definition.
  { fst := ((ContinuousMap.Homotopy.refl (ContinuousMap.id P.fst)).prodMap F).cast rfl rfl
    snd := ((ContinuousMap.Homotopy.refl (ContinuousMap.id P.snd)).prodMap F).cast rfl rfl
    w := by ext; rfl }

/-- On ambient spaces, the homotopy `P.prodRightHomotopy Y y` does not move the first
coordinate. -/
@[simp]
theorem prodRightHomotopy_fst_apply_fst [ContractibleSpace Y] (y : Y)
    (p : unitInterval × (P.prodRight Y).fst) :
    ((P.prodRightHomotopy Y y).fst p).1 = p.2.1 :=
  (rfl)

/-- On subspaces, the homotopy `P.prodRightHomotopy Y y` does not move the first coordinate. -/
@[simp]
theorem prodRightHomotopy_snd_apply_fst [ContractibleSpace Y] (y : Y)
    (p : unitInterval × (P.prodRight Y).snd) :
    ((P.prodRightHomotopy Y y).snd p).1 = p.2.1 :=
  (rfl)

end prodRight

section ofInclusionInclusion

variable {s t s' t' : Set X}

/-- The inclusion `(t, s) ⟶ (t', s')` of pairs of nested subsets of `X`, for `s ⊆ s'` and
`t ⊆ t'`. -/
def ofInclusionInclusion (h : s ⊆ t) (h' : s' ⊆ t') (hs : s ⊆ s') (ht : t ⊆ t') :
    ofInclusion h ⟶ ofInclusion h' :=
  ofInclusionMap h h' (ContinuousMap.inclusion ht) fun _ hx ↦ hs hx

theorem ofInclusionInclusion_def (h : s ⊆ t) (h' : s' ⊆ t') (hs : s ⊆ s') (ht : t ⊆ t') :
    ofInclusionInclusion h h' hs ht =
      ofInclusionMap h h' (ContinuousMap.inclusion ht) fun _ hx ↦ hs hx :=
  (rfl)

/-- On ambient spaces, the inclusion of pairs `TopPair.ofInclusionInclusion` is the inclusion
`t ⊆ t'`. -/
theorem ofInclusionInclusion_fst (h : s ⊆ t) (h' : s' ⊆ t') (hs : s ⊆ s') (ht : t ⊆ t') :
    Hom.fst (ofInclusionInclusion h h' hs ht) = TopCat.ofHom (ContinuousMap.inclusion ht) :=
  ofInclusionMap_fst _ _

/-- The inclusion of pairs `TopPair.ofInclusionInclusion` fixes every point of the ambient
space. -/
@[simp]
theorem ofInclusionInclusion_fst_apply (h : s ⊆ t) (h' : s' ⊆ t') (hs : s ⊆ s') (ht : t ⊆ t')
    (x : t) : (Hom.fst (ofInclusionInclusion h h' hs ht) x).val = x.val := by
  rw [ofInclusionInclusion, ofInclusionMap_fst_apply]; rfl

/-- The inclusion of pairs `TopPair.ofInclusionInclusion` fixes every point of the subspace. -/
@[simp]
theorem ofInclusionInclusion_snd_apply (h : s ⊆ t) (h' : s' ⊆ t') (hs : s ⊆ s') (ht : t ⊆ t')
    (x : s) : (Hom.snd (ofInclusionInclusion h h' hs ht) x).val = x.val := by
  rw [ofInclusionInclusion, ofInclusionMap_snd_apply]; rfl

/-- The inclusion of a pair `(t, s)` of nested subsets into itself is the identity. -/
@[simp]
theorem ofInclusionInclusion_id (h : s ⊆ t) :
    ofInclusionInclusion h h subset_rfl subset_rfl = 𝟙 (ofInclusion h) :=
  ofInclusionMap_id

/-- The composite of two inclusions of pairs of nested subsets is the inclusion. -/
@[reassoc (attr := simp)]
theorem ofInclusionInclusion_comp {s'' t'' : Set X} (h : s ⊆ t) (h' : s' ⊆ t')
    (h'' : s'' ⊆ t'') (hs : s ⊆ s') (ht : t ⊆ t') (hs' : s' ⊆ s'') (ht' : t' ⊆ t'') :
    ofInclusionInclusion h h' hs ht ≫ ofInclusionInclusion h' h'' hs' ht' =
      ofInclusionInclusion h h'' (hs.trans hs') (ht.trans ht') :=
  (ofInclusionMap_comp ..).symm

/-- A map of pairs `(t, s) ⟶ (t', s')` of nested subsets of `X` that fixes every point is the
inclusion `TopPair.ofInclusionInclusion`. -/
theorem eq_ofInclusionInclusion {h : s ⊆ t} {h' : s' ⊆ t'} (hs : s ⊆ s') (ht : t ⊆ t')
    (f : ofInclusion h ⟶ ofInclusion h') (hf : ∀ x, (Hom.fst f x).val = x.val) :
    f = ofInclusionInclusion h h' hs ht :=
  ofInclusion_hom_ext fun x ↦ (hf x).trans (ofInclusionInclusion_fst_apply ..).symm

end ofInclusionInclusion

/-- An isomorphism of pairs `e : (X, A) ≅ (Y, B)` maps the complement of `A` into the
complement of `B`, since its inverse maps `B` into `A`. -/
theorem iso_ofSubset_hom_fst_mapsTo_compl {X Y : TopCat.{w}} {A : Set X} {B : Set Y}
    (e : ofSubset A ≅ ofSubset B) : Set.MapsTo (Hom.fst e.hom) Aᶜ Bᶜ := by
  intro x hx hy
  have hmaps := mapsTo_range_map_of_hom (P := ofSubset B) e.inv
  rw [range_ofSubset_map] at hmaps
  exact hx (Hom.fst_hom_inv_id_apply e x ▸ hmaps hy)

/-- An isomorphism of pairs `(M, M ∖ {x}) ≅ (N, N ∖ {y})` sends `x` to `y`. -/
theorem iso_ofSubset_compl_singleton_hom_fst_apply {M N : Type w}
    [TopologicalSpace M] [TopologicalSpace N] {x : M} {y : N}
    (e : ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅ ofSubset ({y}ᶜ : Set (TopCat.of N))) :
    Hom.fst e.hom x = y := by
  by_contra h
  exact iso_ofSubset_hom_fst_mapsTo_compl e (fun h => h rfl) h

section ComplSingleton

variable {Y : Set X} {y : X}

/-- For `y ∈ Y ⊆ X`, the pair of the space `Y` and the complement of `y` in it is the pair
`(Y, Y ∩ {y}ᶜ)` of subsets of `X`. -/
noncomputable def ofSubsetComplSingletonIso (hy : y ∈ Y) :
    ofSubset ({⟨y, hy⟩}ᶜ : Set (TopCat.of Y)) ≅
      ofInclusion (Set.inter_subset_left : Y ∩ {y}ᶜ ⊆ Y) :=
  ofSubsetIsoOfEq (Set.ext fun z ↦ by simp [Subtype.ext_iff]) ≪≫
    ofSubsetPreimageValIso _

/-- The map of spaces of `ofSubsetComplSingletonIso` is the identity of `Y`. -/
@[simp]
lemma ofSubsetComplSingletonIso_hom_fst (hy : y ∈ Y) :
    Hom.fst (ofSubsetComplSingletonIso hy).hom = 𝟙 _ := by
  ext x
  rw [ofSubsetComplSingletonIso, Iso.trans_hom, Hom.fst_comp, ConcreteCategory.comp_apply,
    ofSubsetPreimageValIso_hom_fst_apply, ofSubsetIsoOfEq_hom_fst_apply, TopCat.id_app]

/-- `ofSubsetComplSingletonIso` is the identity on the points of `Y`. -/
lemma ofSubsetComplSingletonIso_hom_fst_apply (hy : y ∈ Y) (x : Y) :
    Hom.fst (ofSubsetComplSingletonIso hy).hom x = x := by
  rw [ofSubsetComplSingletonIso_hom_fst, TopCat.id_app]

/-- `ofSubsetComplSingletonIso` sends a point of `Y ∖ {y}` to the same point of `Y ∩ {y}ᶜ`. -/
lemma ofSubsetComplSingletonIso_hom_snd_apply (hy : y ∈ Y)
    (x : (ofSubset ({⟨y, hy⟩}ᶜ : Set (TopCat.of Y))).snd) :
    (Hom.snd (ofSubsetComplSingletonIso hy).hom x).val = x.val.val := by
  rw [ofSubsetComplSingletonIso, Iso.trans_hom, ofSubsetIsoOfEq_hom]
  exact (ofSubsetPreimageValIso_hom_snd_apply _).trans
    ((congrArg Subtype.val (ofSubsetMap_snd_apply _ _ x)).trans (by simp))

/-- The map of spaces of the inverse of `ofSubsetComplSingletonIso` is the identity of `Y`. -/
@[simp]
lemma ofSubsetComplSingletonIso_inv_fst (hy : y ∈ Y) :
    Hom.fst (ofSubsetComplSingletonIso hy).inv = 𝟙 _ := by
  ext x
  rw [ofSubsetComplSingletonIso, Iso.trans_inv, Hom.fst_comp, ConcreteCategory.comp_apply,
    ofSubsetPreimageValIso_inv_fst_apply, ofSubsetIsoOfEq_inv_fst_apply, TopCat.id_app]

/-- The inverse of `ofSubsetComplSingletonIso` is the identity on the points of `Y`. -/
lemma ofSubsetComplSingletonIso_inv_fst_apply (hy : y ∈ Y) (x : Y) :
    Hom.fst (ofSubsetComplSingletonIso hy).inv x = x := by
  rw [ofSubsetComplSingletonIso_inv_fst, TopCat.id_app]

/-- The inverse of `ofSubsetComplSingletonIso` sends a point of `Y ∩ {y}ᶜ` to the same point
of `Y ∖ {y}`. -/
lemma ofSubsetComplSingletonIso_inv_snd_apply (hy : y ∈ Y)
    (x : (ofInclusion (Set.inter_subset_left : Y ∩ {y}ᶜ ⊆ Y)).snd) :
    (Hom.snd (ofSubsetComplSingletonIso hy).inv x).val = ⟨x.val, x.property.1⟩ := by
  rw [ofSubsetComplSingletonIso, Iso.trans_inv, ofSubsetIsoOfEq_inv]
  refine (ofSubsetMap_snd_apply _ _ _).trans ?_
  rw [TopCat.id_app]
  exact ofSubsetPreimageValIso_inv_snd_apply x

/-- For `y ∈ Y` and a subset `B = Y` of `X`, the pair of the space `Y` and the complement of `y`
in it is the pair `(B, B ∩ {y}ᶜ)` of subsets of `X`. It is built as
`TopPair.ofSubsetComplSingletonIso` is, with Tau Ceti's `Homeomorph.setCongr` in place of the
identity. -/
noncomputable def ofSubsetComplSingletonIsoOfEq {B : Set X} (hYB : Y = B) (hy : y ∈ Y) :
    ofSubset ({⟨y, hy⟩}ᶜ : Set (TopCat.of Y)) ≅
      ofInclusion (Set.inter_subset_left : B ∩ {y}ᶜ ⊆ B) :=
  ofSubsetIso (Homeomorph.setCongr hYB) (fun z ↦ by simp [Subtype.ext_iff]) ≪≫
    ofSubsetPreimageValIso _

/-- `ofSubsetComplSingletonIsoOfEq` is the identity on points. -/
lemma ofSubsetComplSingletonIsoOfEq_hom_fst_apply {B : Set X} (hYB : Y = B) (hy : y ∈ Y)
    (x : Y) : (Hom.fst (ofSubsetComplSingletonIsoOfEq hYB hy).hom x).val = x.val := by
  rw [ofSubsetComplSingletonIsoOfEq, Iso.trans_hom, Hom.fst_comp, ConcreteCategory.comp_apply,
    ofSubsetPreimageValIso_hom_fst_apply, ofSubsetIso_hom_fst_apply, Homeomorph.setCongr_apply]

/-- The map of spaces of `ofSubsetComplSingletonIsoOfEq` is the inclusion of `Y` in `B`. -/
@[simp]
lemma ofSubsetComplSingletonIsoOfEq_hom_fst {B : Set X} (hYB : Y = B) (hy : y ∈ Y) :
    Hom.fst (ofSubsetComplSingletonIsoOfEq hYB hy).hom =
      TopCat.ofHom (ContinuousMap.inclusion hYB.le) := by
  ext x
  rw [TopCat.ofHom_apply, ContinuousMap.inclusion_apply]
  exact Subtype.ext (ofSubsetComplSingletonIsoOfEq_hom_fst_apply hYB hy x)

/-- The inverse of `ofSubsetComplSingletonIsoOfEq` is the identity on points. -/
lemma ofSubsetComplSingletonIsoOfEq_inv_fst_apply {B : Set X} (hYB : Y = B) (hy : y ∈ Y)
    (x : B) : (Hom.fst (ofSubsetComplSingletonIsoOfEq hYB hy).inv x).val = x.val := by
  rw [ofSubsetComplSingletonIsoOfEq, Iso.trans_inv, Hom.fst_comp, ConcreteCategory.comp_apply,
    ofSubsetPreimageValIso_inv_fst_apply, ofSubsetIso_inv_fst_apply,
    Homeomorph.setCongr_symm_apply]

/-- The map of spaces of the inverse of `ofSubsetComplSingletonIsoOfEq` is the inclusion of `B`
in `Y`. -/
@[simp]
lemma ofSubsetComplSingletonIsoOfEq_inv_fst {B : Set X} (hYB : Y = B) (hy : y ∈ Y) :
    Hom.fst (ofSubsetComplSingletonIsoOfEq hYB hy).inv =
      TopCat.ofHom (ContinuousMap.inclusion hYB.ge) := by
  ext x
  rw [TopCat.ofHom_apply, ContinuousMap.inclusion_apply]
  exact Subtype.ext (ofSubsetComplSingletonIsoOfEq_inv_fst_apply hYB hy x)

variable {W : Set X}

/-- For `y ∈ Y ⊆ W ⊆ X`, the pair of the space `Y` and the complement of `y` in it is the pair of
the preimage of `Y` in `W` and its complement of `y`, as subsets of `W`. -/
noncomputable def ofSubsetComplSingletonPreimageValIso (hYW : Y ⊆ W) (hy : y ∈ Y) :
    ofSubset ({⟨y, hy⟩}ᶜ : Set (TopCat.of Y)) ≅
      ofInclusion (X := TopCat.of W)
        (Set.inter_subset_left :
          ((↑) : W → X) ⁻¹' Y ∩ {⟨y, Set.mem_of_subset_of_mem hYW hy⟩}ᶜ ⊆ (↑) ⁻¹' Y) :=
  ofSubsetIso (Homeomorph.Set.preimageVal hYW).symm (fun z ↦ by simp [Subtype.ext_iff]) ≪≫
    ofSubsetPreimageValIso _

/-- The map of spaces of `ofSubsetComplSingletonPreimageValIso` is the inclusion of `Y` into the
preimage of `Y` in `W`. -/
@[simp]
lemma ofSubsetComplSingletonPreimageValIso_hom_fst (hYW : Y ⊆ W) (hy : y ∈ Y) :
    Hom.fst (ofSubsetComplSingletonPreimageValIso hYW hy).hom =
      TopCat.ofHom ⟨fun x ↦ ⟨⟨x.val, hYW x.property⟩, x.property⟩, by fun_prop⟩ := by
  ext x
  rw [ofSubsetComplSingletonPreimageValIso, Iso.trans_hom, Hom.fst_comp,
    ConcreteCategory.comp_apply, ofSubsetPreimageValIso_hom_fst_apply, ofSubsetIso_hom_fst_apply,
    Homeomorph.Set.preimageVal_symm_apply, TopCat.ofHom_apply, ContinuousMap.coe_mk]

/-- The map of spaces of the inverse of `ofSubsetComplSingletonPreimageValIso` sends a point of
the preimage of `Y` in `W` to the same point of `Y`. -/
@[simp]
lemma ofSubsetComplSingletonPreimageValIso_inv_fst (hYW : Y ⊆ W) (hy : y ∈ Y) :
    Hom.fst (ofSubsetComplSingletonPreimageValIso hYW hy).inv =
      TopCat.ofHom ⟨fun x ↦ ⟨x.val.val, x.property⟩, by fun_prop⟩ := by
  ext x
  rw [ofSubsetComplSingletonPreimageValIso, Iso.trans_inv, Hom.fst_comp,
    ConcreteCategory.comp_apply, ofSubsetPreimageValIso_inv_fst_apply, ofSubsetIso_inv_fst_apply,
    Homeomorph.symm_symm, Homeomorph.Set.preimageVal_apply, TopCat.ofHom_apply,
    ContinuousMap.coe_mk]

/-- `ofSubsetComplSingletonPreimageValIso` is the identity on points. -/
lemma ofSubsetComplSingletonPreimageValIso_hom_fst_apply (hYW : Y ⊆ W) (hy : y ∈ Y) (x : Y) :
    (Hom.fst (ofSubsetComplSingletonPreimageValIso hYW hy).hom x).val.val = x.val := by
  rw [ofSubsetComplSingletonPreimageValIso_hom_fst, TopCat.ofHom_apply, ContinuousMap.coe_mk]

/-- The inverse of `ofSubsetComplSingletonPreimageValIso` is the identity on points. -/
lemma ofSubsetComplSingletonPreimageValIso_inv_fst_apply (hYW : Y ⊆ W) (hy : y ∈ Y)
    (x : ((↑) : W → X) ⁻¹' Y) :
    (Hom.fst (ofSubsetComplSingletonPreimageValIso hYW hy).inv x).val = x.val.val := by
  rw [ofSubsetComplSingletonPreimageValIso_inv_fst, TopCat.ofHom_apply, ContinuousMap.coe_mk]

end ComplSingleton

section ComplSingletonSubtypeVal

variable {M : Type w} [TopologicalSpace M] {A : Set M}

/-- For a subset `A` of a space `M` and a point `p` of `A`, the inclusion of the pair
`(A, A ∖ {p})` into the pair `(M, M ∖ {p})`. -/
def ofSubsetComplSingletonSubtypeValMap (p : A) :
    ofSubset (X := TopCat.of A) ({p}ᶜ : Set A) ⟶ ofSubset (X := TopCat.of M) ({p.val}ᶜ : Set M) :=
  ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal A))
    (ContinuousMap.mapsTo_subtypeVal_compl_singleton A p)

/-- The map of ambient spaces of `ofSubsetComplSingletonSubtypeValMap` is the inclusion of `A`
into `M`. -/
theorem ofSubsetComplSingletonSubtypeValMap_fst (p : A) :
    Hom.fst (ofSubsetComplSingletonSubtypeValMap p) = TopCat.ofHom (ContinuousMap.subtypeVal A) :=
  ofSubsetMap_fst _ _

@[simp]
theorem ofSubsetComplSingletonSubtypeValMap_fst_apply (p x : A) :
    Hom.fst (ofSubsetComplSingletonSubtypeValMap p) x = x.val := by
  rw [ofSubsetComplSingletonSubtypeValMap_fst, TopCat.ofHom_apply, ContinuousMap.subtypeVal_apply]

end ComplSingletonSubtypeVal

section InclusionToCompl

variable {M : Type w} [TopologicalSpace M] {B K A : Set M}

open Set

/-- For subsets `B`, `K` and `A` of a space `M` with `B ∩ A ⊆ K`, the inclusion of pairs
`(B, B ∖ K) ⟶ (M, M ∖ A)`: the identity of `B`, as a map of pairs onto `(B, B ∖ A)`, followed by
Tau Ceti's `TopCat.restrictPreimagePairMap` for the identity of `M`. -/
def inclusionToCompl (hA : B ∩ A ⊆ K) :
    ofInclusion (X := TopCat.of M) (inter_subset_left : B ∩ Kᶜ ⊆ B) ⟶
      ofSubset (Aᶜ : Set (TopCat.of M)) :=
  ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M) inter_subset_left
      (inter_subset_left : id ⁻¹' B ∩ Aᶜ ⊆ id ⁻¹' B) (ContinuousMap.id B)
      (fun x hx ↦ mem_inter x.property fun hxA ↦ hx.2 (hA ⟨x.property, hxA⟩)) ≫
    TopCat.restrictPreimagePairMap (X := TopCat.of M) (id : M → M) (Aᶜ : Set M) B

theorem inclusionToCompl_def (hA : B ∩ A ⊆ K) :
    inclusionToCompl hA =
      ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M) inter_subset_left
          (inter_subset_left : id ⁻¹' B ∩ Aᶜ ⊆ id ⁻¹' B) (ContinuousMap.id B)
          (fun (x : B) (hx : (x : M) ∈ B ∩ Kᶜ) ↦
            mem_inter x.property fun hxA ↦ hx.2 (hA ⟨x.property, hxA⟩)) ≫
        TopCat.restrictPreimagePairMap (X := TopCat.of M) (id : M → M) (Aᶜ : Set M) B :=
  (rfl)

/-- The map of ambient spaces of `inclusionToCompl` is the inclusion `B ⊆ M`. -/
theorem inclusionToCompl_fst (hA : B ∩ A ⊆ K) :
    Hom.fst (inclusionToCompl hA) = TopCat.ofHom (ContinuousMap.subtypeVal B) := by
  rw [inclusionToCompl_def, Hom.fst_comp, ofInclusionMap_fst, TopCat.restrictPreimagePairMap_fst,
    TopCat.ofHom_id]
  exact Category.id_comp _

/-- The map of ambient spaces of `inclusionToCompl` sends a point of `B` to itself in `M`. -/
theorem inclusionToCompl_fst_apply (hA : B ∩ A ⊆ K) (x : B) :
    Hom.fst (inclusionToCompl hA) x = x.val := by
  rw [inclusionToCompl_fst, TopCat.ofHom_apply, ContinuousMap.subtypeVal_apply]

/-- A map of pairs `(B, B ∖ K) ⟶ (M, M ∖ A)` whose map of ambient spaces is the inclusion
`B ⊆ M` is `inclusionToCompl`. -/
theorem eq_inclusionToCompl (hA : B ∩ A ⊆ K)
    (g : ofInclusion (X := TopCat.of M) (inter_subset_left : B ∩ Kᶜ ⊆ B) ⟶
      ofSubset (Aᶜ : Set (TopCat.of M)))
    (hg : Hom.fst g = TopCat.ofHom (ContinuousMap.subtypeVal B)) :
    g = inclusionToCompl hA :=
  hom_ext_of_fst _ (hg.trans (inclusionToCompl_fst hA).symm)

/-- For `K = A` and `B` the preimage of a set `S` under a map `π`, the inclusion of pairs
`(π⁻¹ S, π⁻¹ S ∖ A) ⟶ (M, M ∖ A)` is Tau Ceti's `TopCat.restrictPreimagePairMap`. -/
theorem inclusionToCompl_eq_restrictPreimagePairMap {Y : Type*} (π : M → Y) (S : Set Y) :
    inclusionToCompl (inter_subset_right : π ⁻¹' S ∩ A ⊆ A) =
      TopCat.restrictPreimagePairMap (X := TopCat.of M) π (Aᶜ : Set M) S :=
  (eq_inclusionToCompl _ _ (TopCat.restrictPreimagePairMap_fst _ _ _)).symm

/-- For `M ∖ A ⊆ M ∖ A'`, the inclusion of pairs `(B, B ∖ K) ⟶ (M, M ∖ A)` followed by the
inclusion `(M, M ∖ A) ⟶ (M, M ∖ A')` is the inclusion `(B, B ∖ K) ⟶ (M, M ∖ A')`. -/
@[reassoc (attr := simp)]
theorem inclusionToCompl_comp_ofSubsetMap {A' : Set M} (hA : B ∩ A ⊆ K)
    (h : (Aᶜ : Set (TopCat.of M)) ⊆ A'ᶜ) :
    inclusionToCompl hA ≫ ofSubsetMap (𝟙 (TopCat.of M)) h =
      inclusionToCompl ((inter_subset_inter_right _ (compl_subset_compl.1 h)).trans hA) :=
  eq_inclusionToCompl _ _ (by
    rw [Hom.fst_comp, inclusionToCompl_fst]
    exact (congrArg (_ ≫ ·) (ofSubsetMap_fst _ _)).trans (Category.comp_id _))

/-- For a point `p` of a subset `A'` of `M`, the inclusion of pairs
`ofSubsetComplSingletonSubtypeValMap p : (A', A' ∖ {p}) ⟶ (M, M ∖ {p})` is `inclusionToCompl` for
`B = A'` and `K = A = {p}`, up to `TopPair.ofSubsetComplSingletonIso`. -/
theorem ofSubsetComplSingletonSubtypeValMap_eq_inclusionToCompl {A' : Set M} (p : A') :
    ofSubsetComplSingletonSubtypeValMap p =
      (ofSubsetComplSingletonIso p.property).hom ≫
        inclusionToCompl (inter_subset_right : A' ∩ {p.val} ⊆ {p.val}) :=
  hom_ext_of_fst _ (by
    rw [ofSubsetComplSingletonSubtypeValMap_fst, Hom.fst_comp, ofSubsetComplSingletonIso_hom_fst,
      inclusionToCompl_fst, Category.id_comp])

end InclusionToCompl

end TopPair

namespace TopCat

open MonoidalCategory CartesianMonoidalCategory

/-- The associator `(X × Y) × Z ≅ X × (Y × Z)` of `TopCat` identifies the subspaces of the two
iterated products of three pairs: the preimage of `A × (Y × Z) ∪ X × (B × Z ∪ Y × D)` under it is
`(A × Y ∪ X × B) × Z ∪ (X × Y) × D`. -/
lemma preimage_associator_hom_preimage_union (X Y Z : TopCat.{w}) (A : Set X) (B : Set Y)
    (D : Set Z) :
    (α_ X Y Z).hom ⁻¹' (fst X (Y ⊗ Z) ⁻¹' A ∪ snd X (Y ⊗ Z) ⁻¹' (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D)) =
      fst (X ⊗ Y) Z ⁻¹' (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) ∪ snd (X ⊗ Y) Z ⁻¹' D := by
  ext ⟨⟨x, y⟩, z⟩
  exact or_assoc.symm

/-- The associator `(X × Y) × Z ≅ X × (Y × Z)` carries the subspace
`((A × Y ∪ X × B) × Z) ∪ (X × Y) × D` of the product of three pairs to
`A × (Y × Z) ∪ X × (B × Z ∪ Y × D)`. -/
theorem mapsTo_associator_hom_preimage_union (X Y Z : TopCat.{w}) (A : Set X) (B : Set Y)
    (D : Set Z) :
    Set.MapsTo (α_ X Y Z).hom
      (fst (X ⊗ Y) Z ⁻¹' (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) ∪ snd (X ⊗ Y) Z ⁻¹' D)
      (fst X (Y ⊗ Z) ⁻¹' A ∪ snd X (Y ⊗ Z) ⁻¹' (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D)) :=
  Set.mapsTo_iff_subset_preimage.2 (preimage_associator_hom_preimage_union X Y Z A B D).ge

end TopCat

namespace TopPair

open MonoidalCategory CartesianMonoidalCategory

/-- Moving the inverses across a square of isomorphisms of pairs with the associator of `TopCat`.
Let `e : (X₁, A₁) ≅ (X × Y, B)` be an isomorphism of pairs whose map of ambient spaces is `φ`,
and let `e₂ : P₂ ≅ (X₁ × Q'.fst, A₁ × Q'.fst ∪ X₁ × Q'.sub)` and `e₃ : P₃ ≅ (X × (Y × Q'.fst), C)`
be isomorphisms of pairs. If a map of pairs `g : P₂ ⟶ P₃` satisfies
`e₂.hom ≫ (φ × 𝟙) ≫ α = g ≫ e₃.hom`, then `(e.inv × 𝟙) ≫ e₂.inv ≫ g = α ≫ e₃.inv`. -/
theorem ofSubsetMap_inv_tensorHom_comp_inv_comp_eq {X X₁ Y : TopCat.{w}} {A₁ : Set X₁}
    {B : Set (X ⊗ Y : TopCat.{w})} {Q' : TopPair.{w}} {C : Set (X ⊗ (Y ⊗ Q'.fst) : TopCat.{w})}
    {P₂ P₃ : TopPair.{w}} (e : ofSubset A₁ ≅ ofSubset B)
    {e₂ : P₂ ≅ ofSubset (CartesianMonoidalCategory.fst X₁ Q'.fst ⁻¹' A₁ ∪
      CartesianMonoidalCategory.snd X₁ Q'.fst ⁻¹' Set.range Q'.map)}
    {e₃ : P₃ ≅ ofSubset C} {g : P₂ ⟶ P₃} {φ : X₁ ⟶ X ⊗ Y} (hφ : Hom.fst e.hom = φ)
    (hα : Set.MapsTo (α_ X Y Q'.fst).hom
      (CartesianMonoidalCategory.fst (X ⊗ Y) Q'.fst ⁻¹' B ∪
        CartesianMonoidalCategory.snd (X ⊗ Y) Q'.fst ⁻¹' Set.range Q'.map) C)
    (h : e₂.hom ≫ ofSubsetMap (φ ⊗ₘ 𝟙 Q'.fst)
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (hφ ▸ mapsTo_fst_of_hom e.hom)
          (Set.mapsTo_id _)) ≫
        ofSubsetMap (α_ X Y Q'.fst).hom hα = g ≫ e₃.hom) :
    ofSubsetMap (Y := X₁ ⊗ Q'.fst) (Hom.fst e.inv ⊗ₘ Hom.fst (𝟙 Q'))
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_fst_of_hom e.inv)
          (mapsTo_range_map (𝟙 Q'))) ≫ e₂.inv ≫ g =
      ofSubsetMap (α_ X Y Q'.fst).hom hα ≫ e₃.inv := by
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc]
  rw [← h, Iso.inv_hom_id_assoc]
  refine hom_ext_of_fst _ ?_
  subst hφ
  rw [Hom.fst_comp, Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst, ofSubsetMap_fst,
    ← Category.assoc, tensorHom_comp_tensorHom, Hom.fst_inv_hom_id, Hom.fst_id, Category.comp_id,
    id_tensorHom_id]
  exact Category.id_comp _

/-- The pair `(X × Y, (X ∖ S) × Y ∪ X × (Y ∖ T))`, the product of the pairs `(X, X ∖ S)` and
`(Y, Y ∖ T)` written through the projections of `TopCat.of X ⊗ TopCat.of Y`, is the pair
`(X × Y, X × Y ∖ S × T)`, by the identity of `X × Y`. -/
def prodComplIso {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (S : Set X)
    (T : Set Y) :
    ofSubset (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y) ⁻¹'
        (Sᶜ : Set (TopCat.of X)) ∪
        CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y) ⁻¹' (Tᶜ : Set (TopCat.of Y))) ≅
      ofSubset ((S ×ˢ T)ᶜ : Set (TopCat.of (X × Y))) :=
  ofSubsetIso (TopCat.prodHomeomorphTensorObj X Y).symm fun _ ↦ by
    rw [TopCat.prodHomeomorphTensorObj_symm_apply]
    -- The projections of `TopCat.of X ⊗ TopCat.of Y` are those of `X × Y`, by definition
    -- (`TopCat.fst_apply`, `TopCat.snd_apply`), which `rw` does not see through the coercion.
    exact ⟨fun hp hST ↦ hp.elim (· hST.1) (· hST.2), fun hp ↦ (not_and_or.1 hp).imp id id⟩

/-- The isomorphism `TopPair.prodComplIso` is the map of pairs of `TopCat.tensorObjIsoProd X Y`. -/
theorem prodComplIso_hom {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (S : Set X)
    (T : Set Y) :
    (prodComplIso S T).hom =
      ofSubsetMap _ (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod S T) := by
  refine hom_ext_of_fst _ ?_
  rw [prodComplIso, ofSubsetIso_hom_fst, ofSubsetMap_fst, TopCat.tensorObjIsoProd_def,
    TopCat.isoOfHomeo_hom]

/-- The inverse of the isomorphism `TopPair.prodComplIso` is the map of pairs of the inverse of
`TopCat.tensorObjIsoProd X Y`. -/
theorem prodComplIso_inv {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (S : Set X)
    (T : Set Y) :
    (prodComplIso S T).inv =
      ofSubsetMap _ (TopCat.mapsTo_compl_prod_preimage_fst_compl_union_preimage_snd_compl S T) := by
  refine hom_ext_of_fst _ ?_
  rw [prodComplIso, ofSubsetIso_inv_fst, ofSubsetMap_fst, TopCat.tensorObjIsoProd_def,
    TopCat.isoOfHomeo_inv]

/-- The pair `(X × Y, (X ∖ {x}) × Y ∪ X × (Y ∖ {y}))`, the product of the pairs `(X, X ∖ {x})`
and `(Y, Y ∖ {y})`, is the pair `(X × Y, X × Y ∖ {(x, y)})`, by the identity of `X × Y`: the
isomorphism `TopPair.prodComplIso` for `S = {x}` and `T = {y}`, read along
`{x} × {y} = {(x, y)}`. -/
def prodComplSingletonIso {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (x : X)
    (y : Y) :
    ofSubset (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y) ⁻¹'
        ({x}ᶜ : Set (TopCat.of X)) ∪
        CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y) ⁻¹'
          ({y}ᶜ : Set (TopCat.of Y))) ≅
      ofSubset ({(x, y)}ᶜ : Set (TopCat.of (X × Y))) :=
  prodComplIso {x} {y} ≪≫ ofSubsetIsoOfEq (by rw [Set.singleton_prod_singleton])

/-- The isomorphism `TopPair.prodComplSingletonIso` is the map of pairs of
`TopCat.tensorObjIsoProd X Y`. -/
theorem prodComplSingletonIso_hom {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    (prodComplSingletonIso x y).hom =
      ofSubsetMap _ (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl x y) := by
  refine hom_ext_of_fst _ ?_
  rw [prodComplSingletonIso, Iso.trans_hom, prodComplIso_hom, ofSubsetIsoOfEq_hom,
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)]

/-- The inverse of the isomorphism `TopPair.prodComplSingletonIso` is the map of pairs of the
inverse of `TopCat.tensorObjIsoProd X Y`. -/
theorem prodComplSingletonIso_inv {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    (prodComplSingletonIso x y).inv =
      ofSubsetMap _
        (TopCat.mapsTo_compl_singleton_preimage_fst_compl_union_preimage_snd_compl x y) := by
  refine hom_ext_of_fst _ ?_
  rw [prodComplSingletonIso, Iso.trans_inv, prodComplIso_inv, ofSubsetIsoOfEq_inv,
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)]

section prodOfInclusionIso

variable {X Y Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S A : Set X} {T B : Set Y} {U V : Set Z}

/-- **A product of pairs as a pair of nested subsets.** Let `e : X × Y ≃ₜ Z` be a homeomorphism
that carries `S × T` onto `U`, and let `V ⊆ U` be such that a point `(x, y)` of `S × T` lands in
`V` exactly when `x ∈ A` or `y ∈ B`. Then the product of the spaces `S` and `T`, with the
subspace `(S ∩ A) × T ∪ S × (T ∩ B)`, is isomorphic to the pair `(U, V)`; on ambient spaces it
is `(x, y) ↦ e (x, y)` (`TopPair.coe_prodOfInclusionIso_hom_fst_apply`). The source is the
target of `TopCat.singularHomologyCrossRelPair` for the pairs `ofSubset (Subtype.val ⁻¹' A)` and
`ofSubset (Subtype.val ⁻¹' B)` of subsets of `S` and `T`. -/
def prodOfInclusionIso (e : X × Y ≃ₜ Z) (hVU : V ⊆ U) (hU : e ⁻¹' U = S ×ˢ T)
    (hV : ∀ x ∈ S, ∀ y ∈ T, e (x, y) ∈ V ↔ x ∈ A ∨ y ∈ B) :
    ofSubset (CartesianMonoidalCategory.fst (TopCat.of S) (TopCat.of T) ⁻¹'
          (Subtype.val ⁻¹' A) ∪
        CartesianMonoidalCategory.snd (TopCat.of S) (TopCat.of T) ⁻¹' (Subtype.val ⁻¹' B)) ≅
      ofInclusion (X := TopCat.of Z) hVU :=
  ofSubsetIso
      ((TopCat.prodHomeomorphTensorObj S T).symm.trans <|
        (Homeomorph.Set.prod S T).symm.trans (e.sets hU.symm))
      (fun p ↦ by
        rw [Set.mem_preimage, Homeomorph.trans_apply, Homeomorph.trans_apply,
          Homeomorph.subtype_apply_coe, Homeomorph.Set.prod_symm_apply_coe,
          TopCat.prodHomeomorphTensorObj_symm_apply, hV _ p.1.property _ p.2.property]
        simp only [Set.mem_union, Set.mem_preimage]
        rw [TopCat.fst_apply, TopCat.snd_apply]) ≪≫
    ofSubsetPreimageValIso hVU


variable (e : X × Y ≃ₜ Z) (hVU : V ⊆ U) (hU : e ⁻¹' U = S ×ˢ T)
  (hV : ∀ x ∈ S, ∀ y ∈ T, e (x, y) ∈ V ↔ x ∈ A ∨ y ∈ B)

/-- On ambient spaces, `TopPair.prodOfInclusionIso` sends `(x, y)` to `e (x, y)`. -/
-- The type of `Subtype.val` is given, and the point is `no_index`, so that `simp` uses this
-- lemma: `simp` reduces `↑(TopCat.of T)` to `T` in the goal but not in the types of the
-- continuous map that its index records for the lemma's left side.
@[simp]
theorem coe_prodOfInclusionIso_hom_fst_apply (p : ↑(TopCat.of S ⊗ TopCat.of T)) :
    Subtype.val (α := Z) (no_index (Hom.fst (prodOfInclusionIso e hVU hU hV).hom p)) =
      e (p.1.val, p.2.val) := by
  rw [prodOfInclusionIso, Iso.trans_hom, Hom.fst_comp, ConcreteCategory.comp_apply,
    ofSubsetPreimageValIso_hom_fst_apply, ofSubsetIso_hom_fst_apply, Homeomorph.trans_apply,
    Homeomorph.trans_apply, Homeomorph.subtype_apply_coe, Homeomorph.Set.prod_symm_apply_coe,
    TopCat.prodHomeomorphTensorObj_symm_apply]

/-- On ambient spaces, the first coordinate of the inverse of `TopPair.prodOfInclusionIso` at a
point `q` of `U` is the first coordinate of `e.symm q`. -/
-- The types of `Prod.fst` are given, and the point is `no_index`, so that `simp` uses this
-- lemma, as for `TopPair.coe_prodOfInclusionIso_hom_fst_apply`.
@[simp]
theorem fst_prodOfInclusionIso_inv_fst_apply (q : (ofInclusion (X := TopCat.of Z) hVU).fst) :
    (Prod.fst (α := S) (β := T)
        (no_index (Hom.fst (prodOfInclusionIso e hVU hU hV).inv q))).val =
      (e.symm q.val).1 := by
  rw [prodOfInclusionIso, Iso.trans_inv, Hom.fst_comp, ConcreteCategory.comp_apply,
    ofSubsetPreimageValIso_inv_fst_apply, ofSubsetIso_inv_fst_apply,
    Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.symm_symm, TopCat.fst_prodHomeomorphTensorObj]
  exact (congrArg (fun p ↦ p.1.val) (Homeomorph.Set.prod_apply S T _)).trans
    (congrArg Prod.fst (e.subtype_symm_apply_coe _ _))

/-- On ambient spaces, the second coordinate of the inverse of `TopPair.prodOfInclusionIso` at a
point `q` of `U` is the second coordinate of `e.symm q`. -/
-- The types of `Prod.snd` are given, and the point is `no_index`, so that `simp` uses this
-- lemma, as for `TopPair.coe_prodOfInclusionIso_hom_fst_apply`.
@[simp]
theorem snd_prodOfInclusionIso_inv_fst_apply (q : (ofInclusion (X := TopCat.of Z) hVU).fst) :
    (Prod.snd (α := S) (β := T)
        (no_index (Hom.fst (prodOfInclusionIso e hVU hU hV).inv q))).val =
      (e.symm q.val).2 := by
  rw [prodOfInclusionIso, Iso.trans_inv, Hom.fst_comp, ConcreteCategory.comp_apply,
    ofSubsetPreimageValIso_inv_fst_apply, ofSubsetIso_inv_fst_apply,
    Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.symm_symm, TopCat.snd_prodHomeomorphTensorObj]
  exact (congrArg (fun p ↦ p.2.val) (Homeomorph.Set.prod_apply S T _)).trans
    (congrArg Prod.snd (e.subtype_symm_apply_coe _ _))

end prodOfInclusionIso

end TopPair

end
