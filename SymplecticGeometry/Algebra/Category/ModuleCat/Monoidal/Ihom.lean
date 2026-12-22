/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# The internal hom of modules on elements

For a commutative ring `R` and `R`-modules `M`, `N`, `P`, the internal hom functor `ihom M` of
`ModuleCat R` sends `f : N ⟶ P` to postcomposition with `f`. Mathlib states this as
`ModuleCat.ihom_map_apply`, with the element typed as a term of `ModuleCat.of R (M ⟶ N)`, so that
`rw` finds it only where that element is given. This file states it for a term of
`(ihom M).obj N`, applied to an element of `M`, as a `@[simp]` lemma, and states in the same way
that `MonoidalClosed.pre f` is precomposition with `f`, and what the currying isomorphism
`MonoidalClosed.ihomCurryIso M N P : (ihom (M ⊗ N)).obj P ≅ (ihom N).obj ((ihom M).obj P)` does
to elements.

The statements fix the domain of each linear map, such as `M` for `g : (ihom M).obj N`. Elaborated
without it, that domain is `Opposite.unop (Opposite.op M)`, which `simp` reduces to `M` in the
goal before it looks up its lemmas, so a lemma stated that way never matches the terms that `simp`
sees.

It needs only Mathlib's closed monoidal structure on `ModuleCat R`, and not the filtered colimits
of `SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed`.

## Main declarations

* `ModuleCat.ihom_map_hom_apply`: `(ihom M).map f` sends `g : M ⟶ N` to `x ↦ f (g x)`.
* `ModuleCat.pre_app_hom_apply`: `(MonoidalClosed.pre f).app N` sends `g : M' ⟶ N` to
  `x ↦ g (f x)`.
* `ModuleCat.ihomCurry_hom_apply_hom_apply`: `MonoidalClosed.ihomCurry M N P` sends
  `f : M ⊗ N ⟶ P` to `n ↦ (m ↦ f (m ⊗ₜ n))`.
* `ModuleCat.ihomUncurry_hom_tmul`: `MonoidalClosed.ihomUncurry M N P` sends `g : N ⟶ (M ⟶ P)`
  to the map `m ⊗ₜ n ↦ g n m`.

These two are stated for `ihomCurry` and `ihomUncurry`, which Mathlib's `@[simps]` lemmas put in
place of `(MonoidalClosed.ihomCurryIso M N P).hom` and `.inv`, so that `simp` evaluates either
direction of the isomorphism on elements.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The internal hom functor `ihom M` maps `f : N ⟶ P` to postcomposition with `f`: the image of
`g : M ⟶ N` sends `x` to `f (g x)`. This is `ModuleCat.ihom_map_apply` applied to `x`, with `g`
an element of `(ihom M).obj N`. -/
@[simp]
theorem ihom_map_hom_apply {M N P : ModuleCat.{u} R} (f : N ⟶ P) (g : (ihom M).obj N) (x : M) :
    Hom.hom (A := M) ((ihom M).map f g) x = f (Hom.hom (A := M) g x) :=
  (rfl)

/-- Precomposition `MonoidalClosed.pre f` with `f : M ⟶ M'`, at `N`, maps `g : M' ⟶ N` to
`g ∘ f`: the image of `g` sends `x` to `g (f x)`. -/
@[simp]
theorem pre_app_hom_apply {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R)
    (g : (ihom M').obj N) (x : M) :
    Hom.hom (A := M) ((MonoidalClosed.pre f).app N g) x = Hom.hom (A := M') g (f x) :=
  (rfl)

/-- Internal currying `MonoidalClosed.ihomCurry M N P`, the forward map of
`MonoidalClosed.ihomCurryIso M N P`, sends `f : M ⊗ N ⟶ P` to the map that takes `n : N` to the
linear map `m ↦ f (m ⊗ₜ n)`. -/
@[simp]
theorem ihomCurry_hom_apply_hom_apply {M N P : ModuleCat.{u} R} (f : (ihom (M ⊗ N)).obj P)
    (n : N) (m : M) :
    Hom.hom (A := M) (Hom.hom (A := N) (MonoidalClosed.ihomCurry M N P f) n) m =
      Hom.hom (A := M ⊗ N) f (m ⊗ₜ n) :=
  (rfl)

/-- Internal uncurrying `MonoidalClosed.ihomUncurry M N P`, the inverse map of
`MonoidalClosed.ihomCurryIso M N P`, sends `g : N ⟶ (M ⟶ P)` to the linear map on `M ⊗ N` that
takes `m ⊗ₜ n` to `g n m`. -/
@[simp]
theorem ihomUncurry_hom_tmul {M N P : ModuleCat.{u} R} (g : (ihom N).obj ((ihom M).obj P))
    (m : M) (n : N) :
    Hom.hom (A := M ⊗ N) (MonoidalClosed.ihomUncurry M N P g) (m ⊗ₜ n) =
      Hom.hom (A := M) (Hom.hom (A := N) g n) m :=
  (rfl)

end ModuleCat

end
