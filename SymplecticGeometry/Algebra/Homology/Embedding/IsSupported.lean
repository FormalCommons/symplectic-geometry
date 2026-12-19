/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.IsSupported

/-!
# Chain maps into strictly supported complexes

A complex `N` that is strictly supported on an embedding of complex shapes `e`, in the sense of
Mathlib's `HomologicalComplex.IsStrictlySupported`, is zero outside the degrees `e.f i`. So a chain
map into `N` is determined by its components in those degrees
(`HomologicalComplex.hom_ext_of_isStrictlySupported`). The extension `L.extend e` of a complex
along `e` is such a complex, by Mathlib's instance.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- Two chain maps into a complex that is strictly supported on an embedding of complex shapes `e`
are equal if they agree in every degree `e.f i`: the other degrees of the target are zero. -/
lemma hom_ext_of_isStrictlySupported {M N : HomologicalComplex C c'} [N.IsStrictlySupported e]
    {α β : M ⟶ N} (h : ∀ i, α.f (e.f i) = β.f (e.f i)) : α = β := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    exact h i
  · simp only [not_exists] at hi'
    exact (N.isZero_X_of_isStrictlySupported e i' hi').eq_of_tgt _ _

end HomologicalComplex

end
