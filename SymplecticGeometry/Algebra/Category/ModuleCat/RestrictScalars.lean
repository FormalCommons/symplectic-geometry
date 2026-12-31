/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import SymplecticGeometry.Algebra.Ring.ULift
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# The unit map into a restriction of scalars, across universes

For a ring homomorphism `f : R →+* S`, `ModuleCat.uliftUnitToRestrictScalarsMax f` is the
`R`-linear map `ULift R → S`, `x ↦ f x.down`, into the restriction of scalars of `S` along `f`,
where `S` may live in a larger universe than `R`. Tau Ceti's
`ModuleCat.uliftUnitToRestrictScalars` is the case of rings in one universe
(`ModuleCat.uliftUnitToRestrictScalarsMax_eq_uliftUnitToRestrictScalars`), and the definition
here follows it. The typical case is `ℤ → k` for a ring `k` in any universe, which casts the
coefficients `ULift ℤ` of integral chains to `k`. It is an isomorphism when `f` is bijective
(`ModuleCat.isIso_uliftUnitToRestrictScalarsMax`), as for the cast `ℤ → ULift ℤ`. A map `φ` into
the restriction of scalars along `ℤ → k`, read through maps to the coefficients that make a
square with this cast commute, sends `z` to an integer cast to `k`
(`ModuleCat.apply_eq_intCast_of_comp_eq`).

For integral chains that also change universe, `ModuleCat.uliftIntCastToRestrictScalars R` is the
case of the cast `ULift.intCastRingHom R : ULift ℤ →+* R`, with its source written as the universe
lift `ModuleCat.uliftFunctor` of the `ULift ℤ`-module `ULift ℤ`; it sends `x` to `x.down.down`
(`ModuleCat.uliftIntCastToRestrictScalars_apply`).

The file also reads Mathlib's `ModuleCat.semilinearMapAddEquiv` on elements
(`ModuleCat.hom_semilinearMapAddEquiv_apply`): the morphism given by a semilinear map is that map.
-/

public section

noncomputable section

universe u v w

namespace ModuleCat

/-- The `R`-linear map `ULift R → S`, `x ↦ f x.down`, as a morphism to the restriction of scalars
of `S` along `f : R →+* S`, for a ring `S` in the universe `max u v` and `R` in `u`. -/
def uliftUnitToRestrictScalarsMax {R : Type u} {S : Type max u v} [Ring R] [Ring S]
    (f : R →+* S) :
    of R (ULift.{v} R) ⟶ (restrictScalars.{max u v} f).obj (of S S) :=
  ofHom (Y := (restrictScalars f).obj (of S S))
    { toFun x := (f x.down : S)
      -- Addition and the `R`-action on the restriction of scalars are those of `S`.
      map_add' x y := by simp; rfl
      map_smul' r x := by simp; rfl }

/-- `ModuleCat.uliftUnitToRestrictScalarsMax f` sends `x` to `f x.down`. -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `ModuleCat.of` objects that elaboration gives, the lemma would never fire. The
-- equation is at the reduced type, so that `simp` closes it once both sides agree.
@[simp]
lemma uliftUnitToRestrictScalarsMax_apply {R : Type u} {S : Type max u v} [Ring R] [Ring S]
    (f : R →+* S) (x : ULift.{v} R) :
    @Eq S (DFunLike.coe (F := ULift.{v} R →ₗ[R] (restrictScalars.{max u v} f).obj (of S S))
      (uliftUnitToRestrictScalarsMax f).hom x) (f x.down) :=
  (rfl)

/-- For rings in one universe, `ModuleCat.uliftUnitToRestrictScalarsMax` is Tau Ceti's
`ModuleCat.uliftUnitToRestrictScalars`. -/
lemma uliftUnitToRestrictScalarsMax_eq_uliftUnitToRestrictScalars {R S : Type u} [Ring R]
    [Ring S] (f : R →+* S) :
    uliftUnitToRestrictScalarsMax.{u, u} f = uliftUnitToRestrictScalars f := by
  ext x
  rw [uliftUnitToRestrictScalarsMax_apply, uliftUnitToRestrictScalars_apply]

/-- The map `ModuleCat.uliftUnitToRestrictScalarsMax f`, `x ↦ f x.down`, is an isomorphism when
`f` is bijective. -/
lemma isIso_uliftUnitToRestrictScalarsMax {R : Type u} {S : Type max u v} [Ring R] [Ring S]
    {f : R →+* S} (hf : Function.Bijective f) :
    CategoryTheory.IsIso (uliftUnitToRestrictScalarsMax.{u, v} f) := by
  have h : ⇑(uliftUnitToRestrictScalarsMax.{u, v} f) = f ∘ Equiv.ulift :=
    funext (uliftUnitToRestrictScalarsMax_apply f)
  rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective, h]
  exact hf.comp Equiv.ulift.bijective

/-- The cast of integers into `ULift ℤ`, as the map `ULift ℤ → ULift ℤ` into the restriction of
scalars of the ring `ULift ℤ` to `ℤ`, is an isomorphism. -/
instance isIso_uliftUnitToRestrictScalarsMax_algebraMap_int :
    CategoryTheory.IsIso (uliftUnitToRestrictScalarsMax.{0, w} (algebraMap ℤ (ULift.{w} ℤ))) :=
  isIso_uliftUnitToRestrictScalarsMax
    ⟨fun a b h ↦ by simpa using congrArg ULift.down h, fun b ↦ ⟨b.down, ULift.ext (by simp)⟩⟩

open CategoryTheory in
/-- **Reading a map into a restriction of scalars along `ℤ → k` through maps to the
coefficients.** Let `φ : A ⟶ k^* B` be a morphism of abelian groups into the restriction of
scalars of a `k`-module `B`, and let `eℤ : A ⟶ ULift ℤ` and `ek : B ⟶ k` be morphisms such that
`φ` followed by the restriction of scalars of `ek` is `eℤ` followed by the cast
`ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`. Then `ek (φ z)` is the integer
`eℤ z` cast to `k`. -/
theorem apply_eq_intCast_of_comp_eq {k : Type w} [Ring k] {A : ModuleCat.{w} ℤ}
    {B : ModuleCat.{w} k} {φ : A ⟶ (restrictScalars.{w} (algebraMap ℤ k)).obj B}
    {eℤ : A ⟶ of ℤ (ULift.{w} ℤ)} {ek : B ⟶ of k k}
    (h : φ ≫ (restrictScalars (algebraMap ℤ k)).map ek =
      eℤ ≫ uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) (z : A) :
    ek (φ z) = ((eℤ z).down : k) := by
  refine ((ConcreteCategory.comp_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom h z)).trans
    ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  -- The goal is an equation in the carrier of the restriction of scalars, which has no `Ring`
  -- instance: elaborate the two lemmas without the goal as expected type, so that the cast in
  -- `eq_intCast` is the one of `k`.
  exact ((uliftUnitToRestrictScalarsMax_apply _ _).trans (eq_intCast (algebraMap ℤ k) _) :)

/-- The morphism into a restriction of scalars given by an `f`-semilinear map `g` sends `x` to
`g x`.

It is a simp lemma applied before `simp` visits subterms, since otherwise Mathlib's
`ModuleCat.semilinearMapAddEquiv_apply` rewrites the morphism first, to an `ofHom` from which
`simp` cannot go on. -/
-- On a goal `(semilinearMapAddEquiv f M N g).hom x = g x`, `simp` rewrites with this lemma but
-- leaves `g x = g x` open: the type of that equation comes from the goal, the carrier of
-- `(restrictScalars f).obj N`, which `simp` does not identify with `↑N`. Stating the lemma's
-- equation at `↑N` does not change this. A `rw` with the lemma closes such a goal by `rfl`.
@[simp↓]
lemma hom_semilinearMapAddEquiv_apply {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S)
    {M : ModuleCat.{w} R} {N : ModuleCat.{w} S} (g : M →ₛₗ[f] N) (x : M) :
    (semilinearMapAddEquiv f M N g).hom x = g x :=
  (rfl)

/-- The cast `x ↦ (x.down.down : R)` from the universe lift of the `ULift ℤ`-module `ULift ℤ` to
a ring `R` of the larger universe, with scalars restricted along the cast `ULift ℤ →+* R`. -/
def uliftIntCastToRestrictScalars (R : Type (max u v)) [Ring R] :
    (uliftFunctor.{v} (ULift.{u} ℤ)).obj (of (ULift.{u} ℤ) (ULift.{u} ℤ)) ⟶
      (restrictScalars (ULift.intCastRingHom R)).obj (of R R) :=
  uliftUnitToRestrictScalarsMax.{u, v} (ULift.intCastRingHom R)

/-- `ModuleCat.uliftIntCastToRestrictScalars R` sends `x` to `(x.down.down : R)`. -/
-- The equation is at `R`, not at the carrier of the restriction of scalars, which `simp` does
-- not reduce: at that carrier, `simp` would rewrite the left side but not close `a = a`.
@[simp]
lemma uliftIntCastToRestrictScalars_apply (R : Type (max u v)) [Ring R]
    (x : ULift.{v} (ULift.{u} ℤ)) :
    @Eq R (uliftIntCastToRestrictScalars R x) (x.down.down : R) :=
  -- `ModuleCat.uliftIntCastToRestrictScalars R` is `ModuleCat.uliftUnitToRestrictScalarsMax` with
  -- its source written as the universe lift of `ULift ℤ`, whose carrier is `ULift (ULift ℤ)`.
  (uliftUnitToRestrictScalarsMax_apply (ULift.intCastRingHom R) x).trans (by simp)

end ModuleCat

end
