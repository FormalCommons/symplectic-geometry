/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Naturality of composites through `X ⊗ M ⟶ G X ⊗ N`

Let `G` be an endofunctor of a monoidal category and `e : tensorRight M ⟶ G ⋙ tensorRight N` a
natural transformation `X ⊗ M ⟶ G X ⊗ N`. Morphisms `φ : T ⟶ Y ⊗ N` are often built from such an
`e`: a map `γ : T ⟶ H ⊗ M`, then `e`, then an inverse of `c ▷ N` for a map `c : Y ⟶ G H`; so that
`φ ≫ (c ▷ N) = γ ≫ e`. This file proves that two such morphisms, for `e` and for
`e' : tensorRight M' ⟶ G' ⋙ tensorRight N'`, are compatible with maps `T ⟶ T'` and
`g ⊗ v : Y ⊗ N ⟶ Y' ⊗ N'` once the pieces are: `c` and `c'` with `g` and a map `f : H ⟶ H'`
up to a natural transformation `α : G ⟶ G'`, `γ` and `γ'` with `f` and a map `u : M ⟶ M'`, and
`e`, `e'` with `u`, `v` and `α`
(`CategoryTheory.MonoidalCategory.comp_tensorHom_eq_comp_of_tensorRight_naturality`). The argument
cancels the monomorphism `c' ▷ N'` and uses the naturality of `e`.
-/

public section

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Let `e : X ⊗ M ⟶ G X ⊗ N` and `e' : X ⊗ M' ⟶ G' X ⊗ N'` be natural transformations that
intertwine `X ◁ u` with `α ⊗ v`, for maps `u : M ⟶ M'`, `v : N ⟶ N'` and a natural
transformation `α : G ⟶ G'`. Let `φ : T ⟶ Y ⊗ N` and `φ' : T' ⟶ Y' ⊗ N'` satisfy
`φ ≫ (c ▷ N) = γ ≫ e` and `φ' ≫ (c' ▷ N') = γ' ≫ e'` for maps `γ : T ⟶ H ⊗ M`,
`γ' : T' ⟶ H' ⊗ M'`, `c : Y ⟶ G H` and `c' : Y' ⟶ G' H'` with `c' ▷ N'` a monomorphism. If
`g ≫ c' = c ≫ G f ≫ α` and `γ ≫ (f ▷ M) ≫ (H' ◁ u) = t ≫ γ'` for maps `g : Y ⟶ Y'`,
`f : H ⟶ H'` and `t : T ⟶ T'`, then `φ ≫ (g ⊗ v) = t ≫ φ'`. -/
theorem comp_tensorHom_eq_comp_of_tensorRight_naturality {G G' : C ⥤ C} {α : G ⟶ G'}
    {M M' N N' : C} {u : M ⟶ M'} {v : N ⟶ N'} {e : tensorRight M ⟶ G ⋙ tensorRight N}
    {e' : tensorRight M' ⟶ G' ⋙ tensorRight N'}
    (he : ∀ X : C, X ◁ u ≫ e'.app X = e.app X ≫ (α.app X ⊗ₘ v))
    {T T' Y Y' H H' : C} {φ : T ⟶ Y ⊗ N} {φ' : T' ⟶ Y' ⊗ N'} {γ : T ⟶ H ⊗ M}
    {γ' : T' ⟶ H' ⊗ M'} {c : Y ⟶ G.obj H} {c' : Y' ⟶ G'.obj H'}
    [hc' : Mono (c' ▷ N')] {f : H ⟶ H'} {g : Y ⟶ Y'} {t : T ⟶ T'}
    (hφ : φ ≫ (c ▷ N) = γ ≫ e.app H) (hφ' : φ' ≫ (c' ▷ N') = γ' ≫ e'.app H')
    (hc : g ≫ c' = c ≫ G.map f ≫ α.app H')
    (hγ : γ ≫ (f ▷ M) ≫ (H' ◁ u) = t ≫ γ') :
    φ ≫ (g ⊗ₘ v) = t ≫ φ' := by
  have hE : (f ▷ M) ≫ e.app H' = e.app H ≫ (G.map f ▷ N) :=
    e.naturality f
  refine (cancel_mono (c' ▷ N')).1 ?_
  rw [Category.assoc, tensorHom_comp_whiskerRight, hc, ← whiskerRight_comp_tensorHom,
    reassoc_of% hφ, ← whiskerRight_comp_tensorHom, ← reassoc_of% hE, ← he, reassoc_of% hγ,
    Category.assoc, hφ']

end CategoryTheory.MonoidalCategory
