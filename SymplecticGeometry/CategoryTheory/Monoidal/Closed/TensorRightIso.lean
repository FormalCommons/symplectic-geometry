/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Naturality of composites through `X ⊗ M ≅ Hom(A, X) ⊗ N`

Let `A` be a closed object of a monoidal category, and
`e : tensorRight M ≅ ihom A ⋙ tensorRight N` a natural isomorphism `X ⊗ M ≅ Hom(A, X) ⊗ N`.
Isomorphisms `φ : T ≅ Y ⊗ N` are often built from such an `e`: a map `γ : T ⟶ H ⊗ M`, then `e`,
then the inverse of `c ▷ N` for a map `c : Y ⟶ Hom(A, H)`; so that `φ ≫ (c ▷ N) = γ ≫ e`.
This file proves that two such composites, for `e` and `e'`, are compatible with maps
`T ⟶ T'` and `g ⊗ v : Y ⊗ N ⟶ Y' ⊗ N'` once the pieces are: `c` and `c'` with `g` and a map
`f : H ⟶ H'` up to precomposition `pre λ` with an endomorphism `λ` of `A`, `γ` and `γ'` with
`f` and a map `u : M ⟶ M'`, and `e`, `e'` with `u`, `v` and `pre λ`
(`CategoryTheory.MonoidalClosed.comp_tensorHom_eq_comp_of_tensorRight_iso`). The argument
cancels the monomorphism `c' ▷ N'` and uses the naturality of `e`.

In this library it is the common last step of the naturality of the isomorphisms of local
homology and of relative cones through the orientation line,
`SymplecticGeometry.orientationLineCrossTensorIso_hom_app_naturality` and
`SymplecticGeometry.relativeConeOrientationLineCrossTensorIso_hom_app_naturality`.
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [Closed A]

/-- Let `e : X ⊗ M ≅ Hom(A, X) ⊗ N` and `e' : X ⊗ M' ≅ Hom(A, X) ⊗ N'` be natural isomorphisms
that intertwine `X ◁ u` with `pre λ ⊗ v`, for maps `u : M ⟶ M'`, `v : N ⟶ N'` and an
endomorphism `λ` of `A`. Let `φ : T ⟶ Y ⊗ N` and `φ' : T' ⟶ Y' ⊗ N'` satisfy
`φ ≫ (c ▷ N) = γ ≫ e` and `φ' ≫ (c' ▷ N') = γ' ≫ e'` for maps `γ : T ⟶ H ⊗ M`,
`γ' : T' ⟶ H' ⊗ M'`, `c : Y ⟶ Hom(A, H)` and `c' : Y' ⟶ Hom(A, H')` with `c' ▷ N'` a
monomorphism. If `g ≫ c' = c ≫ Hom(A, f) ≫ pre λ` and `γ ≫ (f ▷ M) ≫ (H' ◁ u) = t ≫ γ'` for
maps `g : Y ⟶ Y'`, `f : H ⟶ H'` and `t : T ⟶ T'`, then `φ ≫ (g ⊗ v) = t ≫ φ'`. -/
theorem comp_tensorHom_eq_comp_of_tensorRight_iso (lam : A ⟶ A) {M M' N N' : C} (u : M ⟶ M')
    (v : N ⟶ N') (e : tensorRight M ≅ ihom A ⋙ tensorRight N)
    (e' : tensorRight M' ≅ ihom A ⋙ tensorRight N')
    (he : ∀ X : C, X ◁ u ≫ e'.hom.app X = e.hom.app X ≫ ((pre lam).app X ⊗ₘ v))
    {T T' Y Y' H H' : C} (φ : T ⟶ Y ⊗ N) (φ' : T' ⟶ Y' ⊗ N') (γ : T ⟶ H ⊗ M)
    (γ' : T' ⟶ H' ⊗ M') (c : Y ⟶ (ihom A).obj H) (c' : Y' ⟶ (ihom A).obj H')
    [hc' : Mono (c' ▷ N')] (f : H ⟶ H') (g : Y ⟶ Y') (t : T ⟶ T')
    (hφ : φ ≫ (c ▷ N) = γ ≫ e.hom.app H) (hφ' : φ' ≫ (c' ▷ N') = γ' ≫ e'.hom.app H')
    (hc : g ≫ c' = c ≫ (ihom A).map f ≫ (pre lam).app H')
    (hγ : γ ≫ (f ▷ M) ≫ (H' ◁ u) = t ≫ γ') :
    φ ≫ (g ⊗ₘ v) = t ≫ φ' := by
  have hE : (f ▷ M) ≫ e.hom.app H' = e.hom.app H ≫ ((ihom A).map f ▷ N) :=
    e.hom.naturality f
  refine (cancel_mono (c' ▷ N')).1 ?_
  rw [Category.assoc, tensorHom_comp_whiskerRight, hc, ← whiskerRight_comp_tensorHom,
    reassoc_of% hφ, ← whiskerRight_comp_tensorHom, ← reassoc_of% hE, ← he, reassoc_of% hγ,
    Category.assoc, hφ']

end CategoryTheory.MonoidalClosed
