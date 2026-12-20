/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# The inverse of the projection onto the stupid truncation

For an embedding `e : c.Embedding c'` of complex shapes that is truncation-compatible from above
(`ComplexShape.Embedding.IsTruncLE`), Mathlib's `HomologicalComplex.πStupidTrunc` projects a complex
onto its stupid truncation, and is an isomorphism when the complex is strictly supported on the
image of `e`. This file states the naturality of its inverse
(`HomologicalComplex.inv_πStupidTrunc_naturality`): it follows from Mathlib's
`HomologicalComplex.πStupidTrunc_naturality`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} {C : Type*} [Category* C]
  [HasZeroMorphisms C] [HasZeroObject C] {K L : HomologicalComplex C c'} (φ : K ⟶ L)
  (e : c.Embedding c') [e.IsTruncLE] [K.IsStrictlySupported e] [L.IsStrictlySupported e]

/-- The inverse of the projection onto the stupid truncation is natural: for complexes `K` and `L`
strictly supported on the image of `e`, a map `φ : K ⟶ L` read through the inverses of
`πStupidTrunc` is the induced map of stupid truncations `stupidTruncMap φ e`. -/
@[reassoc]
lemma inv_πStupidTrunc_naturality :
    inv (K.πStupidTrunc e) ≫ φ = stupidTruncMap φ e ≫ inv (L.πStupidTrunc e) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, πStupidTrunc_naturality]

end HomologicalComplex

end
