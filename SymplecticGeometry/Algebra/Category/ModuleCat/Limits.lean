/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.SingleObj

/-!
# Limits of modules over a monoid viewed as a category

A functor `SingleObj G ⥤ ModuleCat.{w} R` is an `R`-module with an action of the monoid `G` by
linear maps, and its limit is the submodule of fixed points. Mathlib's `ModuleCat.hasLimitsOfShape`
gives limits of shape `J` only for `w`-small `J`, and `SingleObj G` is not `w`-small when `G` lives
in a larger universe. These limits exist all the same: Mathlib's instance `ModuleCat.hasLimit`
applies to each such functor, since its sections, functions on the one object of `SingleObj G`,
form a `w`-small type.

## Main results

* `ModuleCat.hasLimitsOfShape_singleObj`: `ModuleCat.{w} R` has limits of shape `SingleObj G` for
  every monoid `G`, in any universe.
-/

public section

open CategoryTheory

universe w

namespace ModuleCat

/-- `ModuleCat.{w} R` has limits of shape `SingleObj G` for every monoid `G`, in any universe:
the limit of a module with an action of `G` is its submodule of fixed points. -/
instance hasLimitsOfShape_singleObj {R : Type*} [Ring R] {G : Type*} [Monoid G] :
    Limits.HasLimitsOfShape (SingleObj G) (ModuleCat.{w} R) where
  has_limit _ := inferInstance

end ModuleCat

end
