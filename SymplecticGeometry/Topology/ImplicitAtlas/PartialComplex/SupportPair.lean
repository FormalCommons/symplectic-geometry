/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

/-!
# Maps of the pairs along equivariant families of supports

Tau Ceti's `TauCeti.ImplicitAtlas.supportPairPresheaf Y Z hZ` is the K-presheaf of pairs
`(Y, Y ∖ Z_K)` with an action of `Γ_B`, for a space `Y` with a continuous action of `Γ_B` and a
monotone family of supports `K ↦ Z_K ⊆ Y` with invariant complements. This file builds the map of
such K-presheaves induced by an equivariant continuous map `f : Y → Y'` that maps each
`Y ∖ Z_K` into `Y' ∖ Z'_K` (`TauCeti.ImplicitAtlas.supportPairPresheafHom`): on the pair of `K`,
it is the map of pairs induced by `f`.

The construction and its proof of naturality follow those of Tau Ceti's maps of pairs
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairInclusion` and
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairArrow`
(`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`), for any equivariant map in place of
the inclusion of the physical boundary and of the comparison map of physical boundary pieces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5
  (the deformation pairs behind the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Set

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} {Γ : A → Type u} [∀ α, Group (Γ α)] {X : Type u} [TopologicalSpace X]
  {B : Finset A} {Y Y' : Type u} [TopologicalSpace Y] [MulAction ((α : B) → Γ α) Y]
  [ContinuousConstSMul ((α : B) → Γ α) Y] [TopologicalSpace Y'] [MulAction ((α : B) → Γ α) Y']
  [ContinuousConstSMul ((α : B) → Γ α) Y'] {Z : Compacts (TopCat.of X) →o Set Y}
  {hZ : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ}
  {Z' : Compacts (TopCat.of X) →o Set Y'}
  {hZ' : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), MapsTo (g • ·) (Z' K)ᶜ (Z' K)ᶜ}

/-- **The map of pairs along supports induced by an equivariant map.** A `Γ_B`-equivariant
continuous map `f : Y → Y'` that maps `Y ∖ Z_K` into `Y' ∖ Z'_K` for every compact set `K ⊆ X`
induces a map of K-presheaves of pairs with actions of `Γ_B`,
`(Y, Y ∖ Z_K) ⟶ (Y', Y' ∖ Z'_K)`, natural in `K`. -/
def supportPairPresheafHom (f : C(Y, Y')) (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) :
    supportPairPresheaf Y Z hZ ⟶ supportPairPresheaf Y' Z' hZ' where
  app K := SingleObj.natTrans (TopPair.ofSubsetMap (TopCat.ofHom f) (hfZ K.unop)) fun g ↦
    -- Both composites send `y` to `g • f y = f (g • y)`.
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq
      (h := ConcreteCategory.hom_ext _ _ fun y ↦ hf g y) ..
  naturality K L h := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    -- Both composites are the map of pairs induced by `f`, as the restrictions are identities.
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The components of the map of pairs along supports induced by `f` are the maps of pairs
induced by `f`. -/
theorem supportPairPresheafHom_app_app (f : C(Y, Y'))
    (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (W : SingleObj ((α : B) → Γ α)) :
    ((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K).app W =
      TopPair.ofSubsetMap (TopCat.ofHom f) (hfZ K.unop) :=
  (rfl)

/-- The map of pairs along supports induced by `f` is `f`. -/
@[simp]
theorem supportPairPresheafHom_app_app_fst_apply (f : C(Y, Y'))
    (hf : ∀ (g : (α : B) → Γ α) (y : Y), f (g • y) = g • f y)
    (hfZ : ∀ K, MapsTo f (Z K)ᶜ (Z' K)ᶜ) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (W : SingleObj ((α : B) → Γ α)) (y : Y) :
    TopPair.Hom.fst (((supportPairPresheafHom (hZ := hZ) (hZ' := hZ') f hf hfZ).app K).app W) y =
      f y := by
  rw [supportPairPresheafHom_app_app]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of Y) _ _ y

end TauCeti.ImplicitAtlas

end
