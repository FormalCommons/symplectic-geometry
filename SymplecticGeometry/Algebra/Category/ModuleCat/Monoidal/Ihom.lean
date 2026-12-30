/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

import SymplecticGeometry.CategoryTheory.Monoidal.Closed.InternalCurrying
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# The internal hom of modules on elements

For a commutative ring `R` and `R`-modules `M`, `N`, `P`, the internal hom functor `ihom M` of
`ModuleCat R` sends `f : N ⟶ P` to postcomposition with `f`. Mathlib states this as
`ModuleCat.ihom_map_apply`, with the element typed as a term of `ModuleCat.of R (M ⟶ N)`, so that
`rw` finds it only where that element is given. This file states it for a term `g` of
`(ihom M).obj N`, and states that `MonoidalClosed.pre f` is precomposition with `f`. It also
evaluates sums, negations, differences and scalar multiples of elements of `(ihom M).obj N`, and
the zero element, at a point, and says what the currying isomorphism
`MonoidalClosed.ihomCurryIso M N P : (ihom (M ⊗ N)).obj P ≅ (ihom N).obj ((ihom M).obj P)` does
on elements, as well as Tau Ceti's exchange of internal homs
`MonoidalClosed.ihomCompIhomIso M N : ihom M ⋙ ihom N ≅ ihom N ⋙ ihom M`, and that the inverse of
`MonoidalClosed.unitNatIso` evaluates at `1`. Every `@[simp]` lemma
of the file is stated on elements. The equalities of linear maps `ModuleCat.ihom_map_hom` and
`ModuleCat.pre_app_hom` are not `@[simp]`. A bare `rw [ihom_map_hom]` or `rw [pre_app_hom]` finds
only an element `g` typed as a term of an internal hom such as `(ihom M).obj N`. For a morphism
`g`, give `g` explicitly, as in `rw [ihom_map_hom f g]` or `rw [pre_app_hom f N g]`, or use `ext`
and `simp`.

The statements fix the domain of each linear map, such as `M` for `g : (ihom M).obj N`. Elaborated
without it, that domain is `Opposite.unop (Opposite.op M)`, which `simp` reduces to `M` in the
goal before it looks up its lemmas, so a lemma stated that way never matches the terms that `simp`
sees.

The `@[simp]` lemmas apply linear maps to elements of `M`, `N` and `M ⊗ N`. Where `M` is
`ModuleCat.of R X`, `simp` reduces `↑M` to `X` in the goal but not in the key of a lemma, so a
lemma stated plainly, like Mathlib's `ModuleCat.MonoidalCategory.tensorHom_tmul`, does not match
there. These lemmas therefore mark the types of each coercion `DFunLike.coe` and of `m ⊗ₜ n` with
`no_index`, so that `simp` looks them up by the maps alone and uses them on `ModuleCat.of` objects
too. An element of `(ihom M).obj N` and a morphism `M ⟶ N` are the same term with two types, and a
lemma stated for one does not match the other, so the `@[simp]` lemmas for `ihom M`,
`MonoidalClosed.pre`, `ihomCurry`, `ihomUncurry`, `MonoidalClosed.ihomCompIhomIso` and
`MonoidalClosed.unitNatIso` have primed forms for an element typed as a morphism. For a morphism,
Mathlib's `ModuleCat.hom_add`, `ModuleCat.hom_smul` and their neighbours already evaluate
sums and scalar multiples.

It needs only Mathlib's closed monoidal structure on `ModuleCat R`, and not the filtered colimits
of `SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed`.

## Main declarations

* `ModuleCat.ihom_map_hom`, `ModuleCat.ihom_map_hom_apply`, `ModuleCat.ihom_map_hom_apply'`:
  `(ihom M).map f` sends `g : M ⟶ N` to `f ∘ₗ g`, that is, to `x ↦ f (g x)`.
* `ModuleCat.pre_app_hom`, `ModuleCat.pre_app_hom_apply`, `ModuleCat.pre_app_hom_apply'`:
  `(MonoidalClosed.pre f).app N` sends `g : M' ⟶ N` to `g ∘ₗ f`, that is, to `x ↦ g (f x)`.
* `ModuleCat.pre_zsmul_app`: precomposition with `n • f` is `n` times precomposition with `f`.
* `ModuleCat.ihom_hom_add_apply`, `ModuleCat.ihom_hom_zero_apply`, `ModuleCat.ihom_hom_neg_apply`,
  `ModuleCat.ihom_hom_sub_apply`, `ModuleCat.ihom_hom_smul_apply`: the module operations of
  `(ihom M).obj N` are pointwise.
* `ModuleCat.ihomCurry_hom_apply_hom_apply`, `ModuleCat.ihomCurry_hom_apply_hom_apply'`:
  `MonoidalClosed.ihomCurry M N P` sends `f : M ⊗ N ⟶ P` to `n ↦ (m ↦ f (m ⊗ₜ n))`.
* `ModuleCat.ihomUncurry_hom_tmul`, `ModuleCat.ihomUncurry_hom_tmul'`:
  `MonoidalClosed.ihomUncurry M N P` sends `g : N ⟶ (M ⟶ P)` to the map `m ⊗ₜ n ↦ g n m`.
* `ModuleCat.ihomCompIhomIso_hom_app_hom_apply_hom_apply`,
  `ModuleCat.ihomCompIhomIso_hom_app_hom_apply_hom_apply'`: Tau Ceti's exchange of internal homs
  `MonoidalClosed.ihomCompIhomIso M N` sends `g : N ⟶ (M ⟶ P)` to `m ↦ (n ↦ g n m)`.
* `ModuleCat.unitNatIso_inv_app_hom_apply`, `ModuleCat.unitNatIso_inv_app_hom_apply'`: the inverse
  of `MonoidalClosed.unitNatIso` evaluates a linear map `R ⟶ M` at `1`.

In every item but the third, the primed lemma is the form for an element typed as a
morphism.

The items for `ihomCurry` and `ihomUncurry` are stated for these two maps, which Mathlib's
`@[simps]` lemmas put in place of `(MonoidalClosed.ihomCurryIso M N P).hom` and `.inv`, so that
`simp` evaluates either direction of the isomorphism on elements.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The internal hom functor `ihom M` maps `f : N ⟶ P` to postcomposition with `f`: the image of
`g : M ⟶ N`, an element of `(ihom M).obj N`, is the linear map `f ∘ₗ g`. -/
theorem ihom_map_hom {M N P : ModuleCat.{u} R} (f : N ⟶ P) (g : (ihom M).obj N) :
    Hom.hom (A := M) ((ihom M).map f g) = f.hom ∘ₗ Hom.hom (A := M) g :=
  (rfl)

/-- The internal hom functor `ihom M` maps `f : N ⟶ P` to postcomposition with `f`: the image of
`g : M ⟶ N` sends `x` to `f (g x)`. This is `ModuleCat.ihom_map_apply` applied to `x`, with `g`
an element of `(ihom M).obj N`. -/
@[simp]
theorem ihom_map_hom_apply {M N P : ModuleCat.{u} R} (f : N ⟶ P) (g : (ihom M).obj N) (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M) ((ihom M).map f g)) x =
      f (Hom.hom (A := M) g x) :=
  (rfl)

/-- The internal hom functor `ihom M` maps `f : N ⟶ P` to postcomposition with `f`: the image of
a morphism `g : M ⟶ N` sends `x` to `f (g x)`. This is `ModuleCat.ihom_map_hom_apply` for `g`
typed as a morphism rather than as an element of `(ihom M).obj N`. -/
@[simp]
theorem ihom_map_hom_apply' {M N P : ModuleCat.{u} R} (f : N ⟶ P) (g : M ⟶ N) (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M) ((ihom M).map f g)) x =
      f (g x) :=
  (rfl)

/-- Precomposition `MonoidalClosed.pre f` with `f : M ⟶ M'`, at `N`, maps `g : M' ⟶ N`, an element
of `(ihom M').obj N`, to the linear map `g ∘ₗ f`. -/
theorem pre_app_hom {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R)
    (g : (ihom M').obj N) :
    Hom.hom (A := M) ((MonoidalClosed.pre f).app N g) = Hom.hom (A := M') g ∘ₗ f.hom :=
  (rfl)

/-- Precomposition `MonoidalClosed.pre f` with `f : M ⟶ M'`, at `N`, maps `g : M' ⟶ N`, an element
of `(ihom M').obj N`, to `g ∘ f`: the image of `g` sends `x` to `g (f x)`. -/
@[simp]
theorem pre_app_hom_apply {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R)
    (g : (ihom M').obj N) (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (Hom.hom (A := M) ((MonoidalClosed.pre f).app N g)) x = Hom.hom (A := M') g (f x) :=
  (rfl)

/-- Precomposition `MonoidalClosed.pre f` with `f : M ⟶ M'`, at `N`, maps a morphism `g : M' ⟶ N`
to `g ∘ f`: the image of `g` sends `x` to `g (f x)`. This is `ModuleCat.pre_app_hom_apply` for `g`
typed as a morphism rather than as an element of `(ihom M').obj N`. -/
@[simp]
theorem pre_app_hom_apply' {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R)
    (g : M' ⟶ N) (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (Hom.hom (A := M) ((MonoidalClosed.pre f).app N g)) x = g (f x) :=
  (rfl)

/-- Precomposition with an integer multiple `n • f` is `n` times precomposition with `f`. -/
theorem pre_zsmul_app {M M' : ModuleCat.{u} R} (n : ℤ) (f : M ⟶ M') (N : ModuleCat.{u} R) :
    (MonoidalClosed.pre (n • f)).app N = n • (MonoidalClosed.pre f).app N := by
  ext g
  refine hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [pre_app_hom_apply, hom_zsmul, LinearMap.smul_apply, map_zsmul]
  -- `n • g` in `(ihom M).obj N` is the multiple of `g` as a morphism, whose maps are pointwise.
  rfl

/-- Sums in `(ihom M).obj N` are pointwise: `(g + h) x = g x + h x`. -/
@[simp]
theorem ihom_hom_add_apply {M N : ModuleCat.{u} R} (g h : (ihom M).obj N) (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M) (g + h)) x =
      Hom.hom (A := M) g x + Hom.hom (A := M) h x :=
  (rfl)

/-- The zero element of `(ihom M).obj N` is the zero map: it sends every `x` to `0`. -/
@[simp]
theorem ihom_hom_zero_apply {M N : ModuleCat.{u} R} (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M) (0 : (ihom M).obj N)) x =
      0 :=
  (rfl)

/-- Negation in `(ihom M).obj N` is pointwise: `(-g) x = -g x`. -/
@[simp]
theorem ihom_hom_neg_apply {M N : ModuleCat.{u} R} (g : (ihom M).obj N) (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M) (-g)) x =
      -Hom.hom (A := M) g x :=
  (rfl)

/-- Differences in `(ihom M).obj N` are pointwise: `(g - h) x = g x - h x`. -/
@[simp]
theorem ihom_hom_sub_apply {M N : ModuleCat.{u} R} (g h : (ihom M).obj N) (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M) (g - h)) x =
      Hom.hom (A := M) g x - Hom.hom (A := M) h x :=
  (rfl)

/-- Scalar multiplication in `(ihom M).obj N` is pointwise: `(c • g) x = c • g x`. -/
@[simp]
theorem ihom_hom_smul_apply {M N : ModuleCat.{u} R} (c : R) (g : (ihom M).obj N) (x : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M) (c • g)) x =
      c • Hom.hom (A := M) g x :=
  (rfl)

/-- Internal currying `MonoidalClosed.ihomCurry M N P`, the forward map of
`MonoidalClosed.ihomCurryIso M N P`, sends `f : M ⊗ N ⟶ P` to the map that takes `n : N` to the
linear map `m ↦ f (m ⊗ₜ n)`. -/
@[simp]
theorem ihomCurry_hom_apply_hom_apply {M N P : ModuleCat.{u} R} (f : (ihom (M ⊗ N)).obj P)
    (n : N) (m : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M)
      (DFunLike.coe (F := no_index _) (α := no_index _)
        (Hom.hom (A := N) (MonoidalClosed.ihomCurry M N P f)) n)) m =
      Hom.hom (A := M ⊗ N) f (m ⊗ₜ n) :=
  (rfl)

/-- Internal currying `MonoidalClosed.ihomCurry M N P` sends a morphism `f : M ⊗ N ⟶ P` to the map
that takes `n : N` to the linear map `m ↦ f (m ⊗ₜ n)`. This is
`ModuleCat.ihomCurry_hom_apply_hom_apply` for `f` typed as a morphism rather than as an element of
`(ihom (M ⊗ N)).obj P`. -/
@[simp]
theorem ihomCurry_hom_apply_hom_apply' {M N P : ModuleCat.{u} R} (f : M ⊗ N ⟶ P) (n : N) (m : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := M)
      (DFunLike.coe (F := no_index _) (α := no_index _)
        (Hom.hom (A := N) (MonoidalClosed.ihomCurry M N P f)) n)) m = f.hom (m ⊗ₜ n) :=
  (rfl)

/-- Internal uncurrying `MonoidalClosed.ihomUncurry M N P`, the inverse map of
`MonoidalClosed.ihomCurryIso M N P`, sends `g : N ⟶ (M ⟶ P)` to the linear map on `M ⊗ N` that
takes `m ⊗ₜ n` to `g n m`. -/
@[simp]
theorem ihomUncurry_hom_tmul {M N P : ModuleCat.{u} R} (g : (ihom N).obj ((ihom M).obj P))
    (m : M) (n : N) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (Hom.hom (A := M ⊗ N) (MonoidalClosed.ihomUncurry M N P g))
      (TensorProduct.tmul R (M := no_index _) (N := no_index _) m n) =
      Hom.hom (A := M) (Hom.hom (A := N) g n) m :=
  (rfl)

/-- Internal uncurrying `MonoidalClosed.ihomUncurry M N P` sends a morphism `g : N ⟶ (M ⟶ P)` to
the linear map on `M ⊗ N` that takes `m ⊗ₜ n` to `g n m`. This is `ModuleCat.ihomUncurry_hom_tmul`
for `g` typed as a morphism rather than as an element of `(ihom N).obj ((ihom M).obj P)`. -/
@[simp]
theorem ihomUncurry_hom_tmul' {M N P : ModuleCat.{u} R} (g : N ⟶ (ihom M).obj P) (m : M) (n : N) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (Hom.hom (A := M ⊗ N) (MonoidalClosed.ihomUncurry M N P g))
      (TensorProduct.tmul R (M := no_index _) (N := no_index _) m n) =
      Hom.hom (A := M) (g.hom n) m :=
  (rfl)

/-- Tau Ceti's exchange of internal homs `MonoidalClosed.ihomCompIhomIso M N`, at `P`, sends
`g : N ⟶ (M ⟶ P)` to the map that takes `m : M` to the linear map `n ↦ g n m`. -/
@[simp]
theorem ihomCompIhomIso_hom_app_hom_apply_hom_apply {M N P : ModuleCat.{u} R}
    (g : (ihom N).obj ((ihom M).obj P)) (m : M) (n : N) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := N)
      (DFunLike.coe (F := no_index _) (α := no_index _)
        (Hom.hom (A := M) (DFunLike.coe (F := no_index _) (α := no_index _)
          (ConcreteCategory.hom ((MonoidalClosed.ihomCompIhomIso M N).hom.app P)) g)) m)) n =
      Hom.hom (A := M) (Hom.hom (A := N) g n) m := by
  rw [← MonoidalClosed.ihomUncurry_comp_pre_app_comp_ihomCurry]
  simp

/-- Tau Ceti's exchange of internal homs `MonoidalClosed.ihomCompIhomIso M N`, at `P`, sends a
morphism `g : N ⟶ (M ⟶ P)` to the map that takes `m : M` to the linear map `n ↦ g n m`. This is
`ModuleCat.ihomCompIhomIso_hom_app_hom_apply_hom_apply` for `g` typed as a morphism rather than as
an element of `(ihom N).obj ((ihom M).obj P)`. -/
@[simp]
theorem ihomCompIhomIso_hom_app_hom_apply_hom_apply' {M N P : ModuleCat.{u} R}
    (g : N ⟶ (ihom M).obj P) (m : M) (n : N) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Hom.hom (A := N)
      (DFunLike.coe (F := no_index _) (α := no_index _)
        -- `α` is the source of the map: left to elaboration, it would be the type of `g`, which
        -- `simp` cannot match with the source of the map in a goal.
        (Hom.hom (A := M)
          (DFunLike.coe (F := no_index _) (α := no_index ((ihom M ⋙ ihom N).obj P).carrier)
            (ConcreteCategory.hom ((MonoidalClosed.ihomCompIhomIso M N).hom.app P)) g)) m)) n =
      Hom.hom (A := M) (g.hom n) m :=
  ihomCompIhomIso_hom_app_hom_apply_hom_apply g m n

/-- The inverse of Mathlib's `MonoidalClosed.unitNatIso : 𝟭 _ ≅ ihom (𝟙_ _)`, at `M`, evaluates a
linear map `φ : R ⟶ M`, an element of `(ihom (𝟙_ _)).obj M`, at `1`. -/
@[simp]
theorem unitNatIso_inv_app_hom_apply (M : ModuleCat.{u} R)
    (φ : (ihom (𝟙_ (ModuleCat.{u} R))).obj M) :
    DFunLike.coe (F := no_index _) (α := no_index _)
        (ConcreteCategory.hom (MonoidalClosed.unitNatIso.inv.app M)) φ =
      Hom.hom (A := 𝟙_ (ModuleCat.{u} R)) φ (1 : R) := by
  rw [MonoidalClosed.unitNatIso_inv_app, ← MonoidalClosed.uncurry_id_eq_ev,
    ConcreteCategory.comp_apply, MonoidalCategory.leftUnitor_inv_apply,
    monoidalClosed_uncurry, id_apply]

/-- The inverse of Mathlib's `MonoidalClosed.unitNatIso : 𝟭 _ ≅ ihom (𝟙_ _)`, at `M`, evaluates a
morphism `φ : R ⟶ M` at `1`. This is `ModuleCat.unitNatIso_inv_app_hom_apply` for `φ` typed as a
morphism rather than as an element of `(ihom (𝟙_ _)).obj M`. -/
@[simp]
theorem unitNatIso_inv_app_hom_apply' (M : ModuleCat.{u} R) (φ : 𝟙_ (ModuleCat.{u} R) ⟶ M) :
    DFunLike.coe (F := no_index _)
        (α := no_index ((ihom (𝟙_ (ModuleCat.{u} R))).obj M).carrier)
        (ConcreteCategory.hom (MonoidalClosed.unitNatIso.inv.app M)) φ =
      φ.hom (1 : R) :=
  unitNatIso_inv_app_hom_apply M φ

section Tests

variable {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

example (f : of R Y ⟶ of R Z) (g : (ihom (of R X)).obj (of R Y)) (x : X) :
    ((ihom (of R X)).map f g).hom x = f (g.hom x) := by
  simp

example {M N P : ModuleCat.{u} R} (f : N ⟶ P) (g : M ⟶ N) (x : M) :
    ((ihom M).map f g).hom x = f (g x) := by
  simp

example (f : of R X ⟶ of R Y) (g : (ihom (of R Y)).obj (of R Z)) (x : X) :
    ((MonoidalClosed.pre f).app (of R Z) g).hom x = g.hom (f x) := by
  simp

example {M M' N : ModuleCat.{u} R} (f : M ⟶ M') (g : M' ⟶ N) (x : M) :
    ((MonoidalClosed.pre f).app N g).hom x = g (f x) := by
  simp

example {M N P : ModuleCat.{u} R} (f : M ⊗ N ⟶ P) (n : N) (m : M) :
    ((MonoidalClosed.ihomCurry M N P f).hom n).hom m = f (m ⊗ₜ n) := by
  simp

example {M N P : ModuleCat.{u} R} (g : N ⟶ (ihom M).obj P) (m : M) (n : N) :
    (MonoidalClosed.ihomUncurry M N P g).hom (m ⊗ₜ n) = (g n).hom m := by
  simp

example (f : (ihom (of R X ⊗ of R Y)).obj (of R Z)) (x : X) (y : Y) :
    ((MonoidalClosed.ihomCurry (of R X) (of R Y) (of R Z) f).hom y).hom x = f.hom (x ⊗ₜ y) := by
  simp

example (f : of R X ⊗ of R Y ⟶ of R Z) (x : X) (y : Y) :
    ((MonoidalClosed.ihomCurry (of R X) (of R Y) (of R Z) f).hom y).hom x = f (x ⊗ₜ y) := by
  simp

example (g : (ihom (of R Y)).obj ((ihom (of R X)).obj (of R Z))) (x : X) (y : Y) :
    (MonoidalClosed.ihomUncurry (of R X) (of R Y) (of R Z) g).hom (x ⊗ₜ y) = (g.hom y).hom x := by
  simp

example (g : of R Y ⟶ (ihom (of R X)).obj (of R Z)) (x : X) (y : Y) :
    (MonoidalClosed.ihomUncurry (of R X) (of R Y) (of R Z) g).hom (x ⊗ₜ y) = (g y).hom x := by
  simp

example (f : (ihom (of R X ⊗ of R Y)).obj (of R Z)) (x : X) (y : Y) :
    (((MonoidalClosed.ihomCurryIso (of R X) (of R Y) (of R Z)).hom f).hom y).hom x =
      f.hom (x ⊗ₜ y) := by
  simp

example (g : (ihom (of R Y)).obj ((ihom (of R X)).obj (of R Z))) (x : X) (y : Y) :
    ((MonoidalClosed.ihomCurryIso (of R X) (of R Y) (of R Z)).inv g).hom (x ⊗ₜ y) =
      (g.hom y).hom x := by
  simp

example {M : ModuleCat.{u} R} (f : (ihom (M ⊗ of R Y)).obj (of R Z)) (m : M) (y : Y) :
    ((MonoidalClosed.ihomCurry M (of R Y) (of R Z) f).hom y).hom m = f.hom (m ⊗ₜ y) := by
  simp

example (f : of R Y ⟶ of R Z) (g : of R X ⟶ of R Y) (x : X) :
    ((ihom (of R X)).map f g).hom x = f (g x) := by
  simp

example (f : of R X ⟶ of R Y) (g : of R Y ⟶ of R Z) (x : X) :
    ((MonoidalClosed.pre f).app (of R Z) g).hom x = g (f x) := by
  simp

example (f : (ihom (of R X ⊗ of R Y)).obj (of R Z)) (x : X) (y : Y) (c : R) :
    ((MonoidalClosed.ihomCurry (of R X) (of R Y) (of R Z) f).hom (c • y)).hom x =
      c • f.hom (x ⊗ₜ y) := by
  simp

example (f : (ihom (of R X ⊗ of R Y)).obj (of R Z)) (x : X) (y y' : Y) :
    ((MonoidalClosed.ihomCurry (of R X) (of R Y) (of R Z) f).hom (y - y')).hom x =
      f.hom (x ⊗ₜ y) - f.hom (x ⊗ₜ y') := by
  simp

example (f : (ihom (of R X ⊗ of R Y)).obj (of R Z)) (x : X) (y y' : Y) :
    ((MonoidalClosed.ihomCurry (of R X) (of R Y) (of R Z) f).hom (y + -y')).hom x =
      f.hom (x ⊗ₜ y) + -f.hom (x ⊗ₜ y') := by
  simp

example (f : (ihom (of R X ⊗ of R Y)).obj (of R Z)) (x : X) :
    ((MonoidalClosed.ihomCurry (of R X) (of R Y) (of R Z) f).hom 0).hom x = 0 := by
  simp

example {M N : ModuleCat.{u} R} (c : R) (g h : (ihom M).obj N) (x : M) :
    (c • g - h + 0).hom x = c • g.hom x - h.hom x := by
  simp

example (c : R) (g h : (ihom (of R X)).obj (of R Y)) (x : X) :
    (c • g + -h).hom x = c • g.hom x + -h.hom x := by
  simp

example (f : of R Y ⟶ of R Z) (c : R) (g : (ihom (of R X)).obj (of R Y)) (x : X) :
    ((ihom (of R X)).map f (c • g)).hom x = c • f (g.hom x) := by
  simp

example {M N P : ModuleCat.{u} R} (g : (ihom N).obj ((ihom M).obj P)) (m : M) (n : N) :
    (((MonoidalClosed.ihomCompIhomIso M N).hom.app P g).hom m).hom n = (g.hom n).hom m := by
  simp

example {M N P : ModuleCat.{u} R} (g : N ⟶ (ihom M).obj P) (m : M) (n : N) :
    (((MonoidalClosed.ihomCompIhomIso M N).hom.app P g).hom m).hom n = (g n).hom m := by
  simp

example {M : ModuleCat.{u} R} (φ : (ihom (𝟙_ (ModuleCat.{u} R))).obj M) :
    (MonoidalClosed.unitNatIso.inv.app M).hom φ = φ.hom (1 : R) := by
  simp

example (φ : (ihom (𝟙_ (ModuleCat.{u} R))).obj (of R X)) :
    (MonoidalClosed.unitNatIso.inv.app (of R X)).hom φ = φ.hom (1 : R) := by
  simp

example {M : ModuleCat.{u} R} (φ : of R R ⟶ M) :
    (MonoidalClosed.unitNatIso.inv.app M).hom φ = φ (1 : R) := by
  simp

end Tests

end ModuleCat

end
