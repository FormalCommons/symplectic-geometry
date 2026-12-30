/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Retract

/-!
# Exactness of retracts of homological complexes

A retract of a homological complex that is exact in some degree is exact in that degree
(`HomologicalComplex.ExactAt.of_retract`): its homology there is a retract of a zero object.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- A retract `K` of a homological complex `L` that is exact in degree `i` is exact in degree
`i`. -/
theorem ExactAt.of_retract (h : Retract K L) {i : ι} [K.HasHomology i] [L.HasHomology i]
    (hL : L.ExactAt i) : K.ExactAt i := by
  rw [exactAt_iff_isZero_homology] at hL ⊢
  -- `homologyMap h.r i` is a left inverse of `homologyMap h.i i`
  have : Mono (homologyMap h.i i) := ⟨fun f g e => by
    simpa [← homologyMap_comp] using congrArg (· ≫ homologyMap h.r i) e⟩
  exact IsZero.of_mono (homologyMap h.i i) hL

end HomologicalComplex

end
