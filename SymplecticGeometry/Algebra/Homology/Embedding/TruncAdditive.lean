/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.TruncLE
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The canonical truncation functors are additive

For an embedding `e` of complex shapes, Mathlib's canonical truncation functors
`e.truncGEFunctor C` and `e.truncLEFunctor C` on homological complexes in an abelian category are
additive. This follows from the naturality of the epimorphism `K ⟶ K.truncGE e` and of the
monomorphism `K.truncLE e ⟶ K`. In particular they preserve zero morphisms, so that they can be
applied to the columns of a double complex with `CategoryTheory.Functor.mapHomologicalComplex`.
-/

public section

open CategoryTheory Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [Abelian C]

instance [e.IsTruncGE] : (e.truncGEFunctor C).Additive where
  map_add {K L f g} := by
    rw [← cancel_epi (K.πTruncGE e)]
    simp [Preadditive.comp_add]

instance [e.IsTruncLE] : (e.truncLEFunctor C).Additive where
  map_add {K L f g} := by
    rw [← cancel_mono (L.ιTruncLE e)]
    simp [Preadditive.add_comp]

end ComplexShape.Embedding

end
