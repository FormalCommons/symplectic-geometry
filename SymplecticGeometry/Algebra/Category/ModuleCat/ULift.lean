/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Universe lifts of modules: colimits, and the cast of `ULift ℤ`

The universe lift `ModuleCat.uliftFunctor R : ModuleCat.{v} R ⥤ ModuleCat.{max v u} R` preserves
colimits indexed in the universe `v` of its source
(`ModuleCat.uliftFunctor_preservesColimitsOfSize`). The forgetful functor to abelian groups
reflects them and carries the universe lift of modules to that of abelian groups, which preserves
them (Mathlib's instance on `AddCommGrpCat.uliftFunctor`). This is the colimit counterpart of
Tau Ceti's `ModuleCat.uliftFunctor_preservesLimitsOfSize` and
`ModuleCat.uliftFunctor_preservesFilteredColimitsOfSize`.

Lifting the module `ULift.{v} R` by the universe `u` gives `ULift.{max v u} R`, by unwrapping
twice and wrapping once: `ModuleCat.uliftFunctorObjULiftIso`, which sends
`ULift.up (ULift.up r)` to `ULift.up r`. With `R = ℤ`, it changes the coefficients of a homology
group computed in a lower universe to the coefficients `ULift ℤ` of the larger one.

For a ring `K : Type w`, `ModuleCat.uliftIntCastHom K` is the cast `ULift.{w} ℤ → K` of
integers, as a morphism of abelian groups: the coefficient map that carries a class with values in
`ULift ℤ` to one with values in `K`. It generalizes Tau Ceti's `TauCeti.intToRealCoeff`, which
is the case `K = ℝ` in universe `0`.
-/

public section

open CategoryTheory Limits

universe w v u

namespace ModuleCat

variable (R : Type w) [Ring R]

/-- The universe lift of modules preserves colimits indexed in the universe of its source. -/
instance uliftFunctor_preservesColimitsOfSize :
    PreservesColimitsOfSize.{v, v} (uliftFunctor.{u, v} R) where
  preservesColimitsOfShape {J} _ :=
    have : PreservesColimitsOfShape J (uliftFunctor.{u, v} R ⋙ forget₂ _ AddCommGrpCat) :=
      inferInstanceAs (PreservesColimitsOfShape J
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{u}))
    preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat)

/-- The universe lift of the module `ULift.{v} R` is the module `ULift.{max v u} R`: the
isomorphism that unwraps twice and wraps once. -/
def uliftFunctorObjULiftIso :
    (uliftFunctor.{u} R).obj (of R (ULift.{v} R)) ≅ of R (ULift.{max v u} R) :=
  ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans ULift.moduleEquiv.symm).toModuleIso

/-- The definition of `ModuleCat.uliftFunctorObjULiftIso`. -/
lemma uliftFunctorObjULiftIso_def :
    uliftFunctorObjULiftIso.{w, v, u} R =
      ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans ULift.moduleEquiv.symm).toModuleIso :=
  (rfl)

/-- `ModuleCat.uliftFunctorObjULiftIso` sends `ULift.up (ULift.up r)` to `ULift.up r`. -/
@[simp]
lemma uliftFunctorObjULiftIso_hom_apply (r : R) :
    (uliftFunctorObjULiftIso.{w, v, u} R).hom (ULift.up (ULift.up r)) = ULift.up r :=
  (rfl)

/-- The inverse of `ModuleCat.uliftFunctorObjULiftIso` sends `ULift.up r` to
`ULift.up (ULift.up r)`. -/
@[simp]
lemma uliftFunctorObjULiftIso_inv_apply (r : R) :
    (uliftFunctorObjULiftIso.{w, v, u} R).inv (ULift.up r) = ULift.up (ULift.up r) :=
  (rfl)

section IntCast

variable (K : Type w) [Ring K]

/-- The cast `ULift ℤ → K` of integers into a ring, as a morphism of abelian groups. -/
def uliftIntCastHom : of ℤ (ULift.{w} ℤ) ⟶ of ℤ K :=
  ofHom ((Int.castAddHom K).toIntLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap)

/-- The linear map underlying `ModuleCat.uliftIntCastHom K`: unwrap, then cast. -/
@[simp]
theorem uliftIntCastHom_hom :
    (uliftIntCastHom K).hom = (Int.castAddHom K).toIntLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap :=
  (rfl)

variable {K} in
/-- The morphism `ModuleCat.uliftIntCastHom K` sends `m` to the cast of `m.down` in `K`. -/
theorem uliftIntCastHom_apply (m : ULift.{w} ℤ) : uliftIntCastHom K m = (m.down : K) :=
  (rfl)

end IntCast

end ModuleCat

end
