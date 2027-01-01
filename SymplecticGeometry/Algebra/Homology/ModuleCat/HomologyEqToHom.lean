/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Changing the degree of a homology class of a complex of modules

For a homological complex `K` of modules and an equality of indices `m = n`, the homology
objects `K.homology m` and `K.homology n` are identified by `eqToHom`. This file computes that
identification on the class of a cycle built by Tau Ceti's
`HomologicalComplex.moduleCatCyclesMk`: it is the class of the same element, moved to the degree
`n` along `HomologicalComplex.XIsoOfEq`.

## Main results

* `HomologicalComplex.eqToHom_homologyπ_moduleCatCyclesMk`: the change of degree of homology on
  the class of a cycle.
-/

public section

open CategoryTheory

universe u v

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c)

/-- Along an equality of indices `m = n`, the identification of `K.homology m` with
`K.homology n` sends the class of a cycle `x` of degree `m` to the class of `x` moved to degree
`n` by `K.XIsoOfEq`. -/
theorem eqToHom_homologyπ_moduleCatCyclesMk {m n : ι} (h : m = n) (x : K.X m)
    (hx : K.d m (c.next m) x = 0) :
    (eqToHom (congrArg (fun i ↦ K.homology i) h) : K.homology m ⟶ K.homology n).hom
        ((K.homologyπ m).hom (K.moduleCatCyclesMk x _ rfl hx)) =
      (K.homologyπ n).hom
        (K.moduleCatCyclesMk ((K.XIsoOfEq h).hom.hom x) _ rfl (by subst h; simpa using hx)) := by
  subst h
  simp

end HomologicalComplex
