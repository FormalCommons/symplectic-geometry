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

* `HomologicalComplex.liftCycles_iCycles`: lifting the inclusion `K.iCycles i` of the cycles
  back through `K.liftCycles` gives the identity of `K.cycles i`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

/-- Lifting the inclusion `K.iCycles i` of the cycles of a complex `K` in degree `i` back to the
cycles gives the identity of `K.cycles i`. -/
@[simp]
theorem liftCycles_iCycles {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}
    (K : HomologicalComplex C c) (i j : ι) [K.HasHomology i] (hj : c.next i = j) :
    K.liftCycles (K.iCycles i) j hj (K.iCycles_d i j) = 𝟙 _ := by
  rw [← cancel_mono (K.iCycles i), liftCycles_i, Category.id_comp]

end HomologicalComplex

end
