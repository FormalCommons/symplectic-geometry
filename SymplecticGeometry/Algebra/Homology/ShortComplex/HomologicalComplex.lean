/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Cycles of a homological complex

Facts about the cycles `HomologicalComplex.cycles` of a homological complex that complement
Mathlib's file of the same name.

## Main results

* `HomologicalComplex.liftCycles_comp_iCycles`: a morphism `a` into the cycles `K.cycles i` is
  the lift through `K.liftCycles` of its composite `a ≫ K.iCycles i` with the inclusion.
* `HomologicalComplex.liftCycles_iCycles`: lifting the inclusion `K.iCycles i` of the cycles
  back through `K.liftCycles` gives the identity of `K.cycles i`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

/-- A morphism `a` into the cycles of a complex `K` in degree `i` is the lift, through
`K.liftCycles`, of its composite with the inclusion `K.iCycles i`. -/
@[simp]
theorem liftCycles_comp_iCycles {C ι : Type*} [Category* C] [HasZeroMorphisms C]
    {c : ComplexShape ι} (K : HomologicalComplex C c) {i : ι} [K.HasHomology i] {A : C}
    (a : A ⟶ K.cycles i) (j : ι) (hj : c.next i = j) (hz : (a ≫ K.iCycles i) ≫ K.d i j = 0) :
    K.liftCycles (a ≫ K.iCycles i) j hj hz = a := by
  rw [← cancel_mono (K.iCycles i), liftCycles_i]

/-- Lifting the inclusion `K.iCycles i` of the cycles of a complex `K` in degree `i` back to the
cycles gives the identity of `K.cycles i`. -/
@[simp]
theorem liftCycles_iCycles {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}
    (K : HomologicalComplex C c) (i j : ι) [K.HasHomology i] (hj : c.next i = j) :
    K.liftCycles (K.iCycles i) j hj (K.iCycles_d i j) = 𝟙 _ := by
  simpa using K.liftCycles_comp_iCycles (𝟙 _) j hj (by simp)

end HomologicalComplex

end
