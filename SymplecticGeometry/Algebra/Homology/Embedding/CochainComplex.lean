/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Canonical truncations of cochain complexes bounded above in cohomology

The canonical truncation `K.truncGE a` of a cochain complex `K` indexed by `ℤ` has the cohomology
of `K` in degrees `≥ a` and none below. So if the cohomology of `K` vanishes above `b`, so does
that of `K.truncGE a` (`CochainComplex.isLE_truncGE`). This is the counterpart, for cohomology,
of Tau Ceti's `CochainComplex.isStrictlyLE_truncGE`, which is about the terms of the complex.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The canonical truncation `K.truncGE a` of a complex whose cohomology vanishes above `b` has no
cohomology above `b` either. -/
instance isLE_truncGE (K : CochainComplex C ℤ) [∀ i, K.HasHomology i] (a b : ℤ) [K.IsLE b] :
    (K.truncGE a).IsLE b := by
  rw [isLE_iff]
  intro i hi
  rcases le_or_gt a i with h | h
  · have := K.quasiIsoAt_πTruncGE a i h
    exact (exactAt_iff_of_quasiIsoAt (K.πTruncGE a) i).1
      (K.exactAt_of_isLE b i hi)
  · exact (K.truncGE a).exactAt_of_isGE a i h

end CochainComplex

end
