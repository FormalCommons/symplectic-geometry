/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.CirclePair
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

/-!
# The circle pairs along a family of supports, read as pairs

`SymplecticGeometry.CirclePair.supportPairPresheaf` gives, for a monotone family `K ↦ Z_K` of
subsets of a space `Y` with a jointly continuous action of `Circle` and a commuting action of
`Γ_B`, the circle pairs `(Y, Y ∖ Z_K)` with the action of `Γ_B`, contravariant in `K`. Tau Ceti's
`TauCeti.ImplicitAtlas.supportPairPresheaf` gives the same pairs without the action of `Circle`,
for families indexed by the compact sets of a space `X`. This file compares the two, for a family
`Z` that is `K ↦ Z'_(f K)` for a family `Z'` on the compact sets of `X` and a monotone map `f`:
the circle pairs of `Z`, read as pairs, are Tau Ceti's pairs of `Z'` composed with `f`.

The equality `Z'_(f K) = Z_K` is a hypothesis, which need not hold by definition, so the
components are the isomorphisms of pairs `TopPair.ofSubsetIso` of the identity of `Y`, not
identities.

## Main definitions and results

* `SymplecticGeometry.CirclePair.supportPairPresheafForgetIso`: the isomorphism
  `supportPairPresheaf Y Z hZ hGZ ⋙ (whiskeringRight _ _ _).obj forget ≅
  hf.functor.op ⋙ TauCeti.ImplicitAtlas.supportPairPresheaf Y Z' hZ'`.
* `SymplecticGeometry.CirclePair.supportPairPresheafObjForgetIso`: its component at one `K`
  (`SymplecticGeometry.CirclePair.supportPairPresheafForgetIso_hom_app` and
  `SymplecticGeometry.CirclePair.supportPairPresheafForgetIso_inv_app`).
* `SymplecticGeometry.CirclePair.supportPairPresheafObjForgetIso_hom_app` and
  `SymplecticGeometry.CirclePair.supportPairPresheafObjForgetIso_inv_app`: the components of that
  isomorphism and their inverses, which are the identity of `Y` on ambient spaces
  (`SymplecticGeometry.CirclePair.supportPairPresheafObjForgetIso_hom_app_fst` and
  `SymplecticGeometry.CirclePair.supportPairPresheafObjForgetIso_inv_app_fst`).
* `SymplecticGeometry.CirclePair.supportPairPresheafObjForgetIso_hom_naturality`: the components
  commute with the restrictions of the two families of pairs.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace SymplecticGeometry

namespace CirclePair

section

variable {Y : Type*} [TopologicalSpace Y] {ι κ : Type*} {Z : ι → Set Y} {Z' : κ → Set Y} {f : ι → κ}

/-- When `Z'_(f K) = Z_K`, a point lies outside `Z_K` if and only if it lies outside `Z'_(f K)`:
the condition under which the identity of `Y` is an isomorphism of pairs
`(Y, Y ∖ Z_K) ≅ (Y, Y ∖ Z'_(f K))`. -/
lemma supportPairPresheafObjForgetIso_mem_compl_iff (h : ∀ K, Z' (f K) = Z K) (K : ι) (p : Y) :
    p ∈ (Z K)ᶜ ↔ Homeomorph.refl Y p ∈ (Z' (f K))ᶜ := by
  rw [Homeomorph.refl_apply, id_eq, h]

end

variable {A : Type u} {Γ : A → Type u} [∀ α, Group (Γ α)] {B : Finset A}
  (Y : TopCat.{u}) [MulAction Circle Y] [ContinuousSMul Circle Y] [MulAction ((α : B) → Γ α) Y]
  [ContinuousConstSMul ((α : B) → Γ α) Y] [SMulCommClass ((α : B) → Γ α) Circle Y]
  {ι : Type*} [Preorder ι] (Z : ι →o Set Y)
  (hZ : ∀ (g : Circle) (K : ι), Set.MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)
  (hGZ : ∀ (g : (α : B) → Γ α) (K : ι), Set.MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)
  {X : Type u} [TopologicalSpace X] {f : ι → Compacts (TopCat.of X)} (hf : Monotone f)
  (Z' : Compacts (TopCat.of X) →o Set Y)
  (hZ' : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), Set.MapsTo (g • ·) (Z' K)ᶜ (Z' K)ᶜ)
  (h : ∀ K, Z' (f K) = Z K)

/-- **The circle pairs of `Z_K` are Tau Ceti's pairs of `Z'_(f K)`.** For `K : ι` with
`Z'_(f K) = Z_K`, the circle pairs `(Y, Y ∖ Z_K)` with the action of `Γ_B`, read as pairs through
`forget`, are isomorphic to Tau Ceti's pairs `(Y, Y ∖ Z'_(f K))` with the action of `Γ_B`, by the
isomorphism of pairs induced by the identity of `Y`. These are the components of
`supportPairPresheafForgetIso`. -/
def supportPairPresheafObjForgetIso (K : ι) :
    (supportPairPresheaf Y Z hZ hGZ).obj (Opposite.op K) ⋙ forget.{u} ≅
      (TauCeti.ImplicitAtlas.supportPairPresheaf Y Z' hZ').obj (Opposite.op (f K)) :=
  NatIso.ofComponents
    (fun _ ↦ TopPair.ofSubsetIso (Homeomorph.refl Y)
      (supportPairPresheafObjForgetIso_mem_compl_iff h K))
    fun {x y} g ↦ by
      obtain rfl : x = SingleObj.star _ := rfl
      obtain rfl : y = SingleObj.star _ := rfl
      rw [TopPair.ofSubsetIso_hom]
      -- Both composites are induced by `g • ·` on `Y`; the action of `g` on the circle pairs is
      -- `TopPair.ofSubsetMap` by `forget_map_ofActionFunctor_map`, and on Tau Ceti's pairs by
      -- definition.
      exact (congrArg (· ≫ _)
        (forget_map_ofActionFunctor_map (G := (α : B) → Γ α) Y _ _ _ g)).trans
          (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
            (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))

/-- The components of `supportPairPresheafObjForgetIso` are the isomorphisms of pairs
`(Y, Y ∖ Z_K) ≅ (Y, Y ∖ Z'_(f K))` induced by the identity of `Y`. -/
lemma supportPairPresheafObjForgetIso_hom_app (K : ι) (P : SingleObj ((α : B) → Γ α)) :
    (supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h K).hom.app P =
      (TopPair.ofSubsetIso (Homeomorph.refl Y)
        (supportPairPresheafObjForgetIso_mem_compl_iff h K)).hom :=
  (rfl)

/-- The inverses of the components of `supportPairPresheafObjForgetIso` are the isomorphisms of
pairs `(Y, Y ∖ Z'_(f K)) ≅ (Y, Y ∖ Z_K)` induced by the identity of `Y`. -/
lemma supportPairPresheafObjForgetIso_inv_app (K : ι) (P : SingleObj ((α : B) → Γ α)) :
    (supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h K).inv.app P =
      (TopPair.ofSubsetIso (Homeomorph.refl Y)
        (supportPairPresheafObjForgetIso_mem_compl_iff h K)).inv :=
  (rfl)

-- Not `@[simp]`: rewriting the map of ambient spaces to `𝟙 (TopCat.of Y)` inside a composite
-- leaves the composite's objects as the ambient spaces of the two pairs, which agree with
-- `TopCat.of Y` only after unfolding the definitions of the pairs, so `Category.id_comp` and
-- `Category.comp_id` no longer match, and `simp` would stop at `𝟙 (TopCat.of Y) ≫ g`. Untagged,
-- a composite of a component and its inverse still cancels by
-- `rw [← TopPair.Hom.fst_comp, Iso.hom_inv_id_app, TopPair.Hom.fst_id]`.
/-- On ambient spaces, the components of `supportPairPresheafObjForgetIso` are the identity of
`Y`. -/
lemma supportPairPresheafObjForgetIso_hom_app_fst (K : ι) (P : SingleObj ((α : B) → Γ α)) :
    Eq (α := TopCat.of Y ⟶ TopCat.of Y)
      (TopPair.Hom.fst ((supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h K).hom.app P))
      (𝟙 (TopCat.of Y)) := by
  rw [supportPairPresheafObjForgetIso_hom_app, TopPair.ofSubsetIso_hom_fst]
  -- `Homeomorph.refl Y`, as a morphism of `TopCat`, is `𝟙 Y` by definition.
  rfl

-- Not `@[simp]`, for the reason given at `supportPairPresheafObjForgetIso_hom_app_fst`.
/-- On ambient spaces, the inverses of the components of `supportPairPresheafObjForgetIso` are
the identity of `Y`. -/
lemma supportPairPresheafObjForgetIso_inv_app_fst (K : ι) (P : SingleObj ((α : B) → Γ α)) :
    Eq (α := TopCat.of Y ⟶ TopCat.of Y)
      (TopPair.Hom.fst ((supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h K).inv.app P))
      (𝟙 (TopCat.of Y)) := by
  rw [supportPairPresheafObjForgetIso_inv_app, TopPair.ofSubsetIso_inv_fst]
  -- As in `supportPairPresheafObjForgetIso_hom_app_fst`.
  rfl

/-- **The circle pairs along a family of supports are Tau Ceti's pairs along it.** For a family
`K ↦ Z_K` of subsets of `Y`, indexed by a preorder, and a family `Z'` indexed by the compact sets
of `X`, with `Z'_(f K) = Z_K` for a monotone map `f`, the circle pairs `(Y, Y ∖ Z_K)` with the
action of `Γ_B`, read as pairs through `forget`, are isomorphic to Tau Ceti's pairs
`(Y, Y ∖ Z'_(f K))` with the action of `Γ_B`, naturally in `K`, by the isomorphisms of pairs
induced by the identity of `Y` (`supportPairPresheafObjForgetIso`). -/
def supportPairPresheafForgetIso :
    supportPairPresheaf Y Z hZ hGZ ⋙ (Functor.whiskeringRight _ _ _).obj forget.{u} ≅
      hf.functor.op ⋙ TauCeti.ImplicitAtlas.supportPairPresheaf Y Z' hZ' :=
  NatIso.ofComponents (fun K ↦ supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h K.unop)
    fun {K L} k ↦ by
      ext P : 2
      rw [NatTrans.comp_app, NatTrans.comp_app, supportPairPresheafObjForgetIso_hom_app,
        supportPairPresheafObjForgetIso_hom_app, TopPair.ofSubsetIso_hom, TopPair.ofSubsetIso_hom]
      -- Both composites are induced by the identity of `Y`: the restrictions are
      -- `TopPair.ofSubsetMap (𝟙 Y)`, by `forget_map_ofActionFunctorMap_app` for the circle pairs
      -- and by definition for Tau Ceti's pairs.
      exact (congrArg (· ≫ _) (forget_map_ofActionFunctorMap_app (G := (α : B) → Γ α) Y _ _ _ _
        _ P)).trans (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
          (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))

/-- The component of `supportPairPresheafForgetIso` at `K` is
`supportPairPresheafObjForgetIso` at `K`. -/
@[simp]
lemma supportPairPresheafForgetIso_hom_app (K : ιᵒᵖ) :
    (supportPairPresheafForgetIso Y Z hZ hGZ hf Z' hZ' h).hom.app K =
      (supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h K.unop).hom :=
  (rfl)

/-- The inverse of the component of `supportPairPresheafForgetIso` at `K` is the inverse of
`supportPairPresheafObjForgetIso` at `K`. -/
@[simp]
lemma supportPairPresheafForgetIso_inv_app (K : ιᵒᵖ) :
    (supportPairPresheafForgetIso Y Z hZ hGZ hf Z' hZ' h).inv.app K =
      (supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h K.unop).inv :=
  (rfl)

/-- `supportPairPresheafObjForgetIso` commutes with the restrictions: those of the circle pairs,
read as maps of pairs, and Tau Ceti's restrictions along `f`. This is the naturality of
`supportPairPresheafForgetIso`. -/
@[reassoc]
lemma supportPairPresheafObjForgetIso_hom_naturality {K L : ιᵒᵖ} (k : K ⟶ L) :
    Functor.whiskerRight ((supportPairPresheaf Y Z hZ hGZ).map k) forget ≫
        (supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h L.unop).hom =
      (supportPairPresheafObjForgetIso Y Z hZ hGZ Z' hZ' h K.unop).hom ≫
        (TauCeti.ImplicitAtlas.supportPairPresheaf Y Z' hZ').map (hf.functor.op.map k) :=
  (supportPairPresheafForgetIso Y Z hZ hGZ hf Z' hZ' h).hom.naturality k

end CirclePair

end SymplecticGeometry

end

end
