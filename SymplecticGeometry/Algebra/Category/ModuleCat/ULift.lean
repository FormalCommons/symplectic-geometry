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
# The universe lift of modules preserves colimits

The universe lift `ModuleCat.uliftFunctor R : ModuleCat.{v} R ⥤ ModuleCat.{max v u} R` preserves
colimits indexed in the universe `v` of its source
(`ModuleCat.uliftFunctor_preservesColimitsOfSize`). The forgetful functor to abelian groups
reflects them and carries the universe lift of modules to that of abelian groups, which preserves
them (Mathlib's instance on `AddCommGrpCat.uliftFunctor`). This is the colimit counterpart of
Tau Ceti's `ModuleCat.uliftFunctor_preservesLimitsOfSize` and
`ModuleCat.uliftFunctor_preservesFilteredColimitsOfSize`.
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

end ModuleCat

end
