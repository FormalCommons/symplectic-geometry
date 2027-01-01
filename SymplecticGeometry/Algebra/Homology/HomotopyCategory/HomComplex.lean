/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# The cochain complex of morphisms: the zero cochain

A complement to Mathlib's `CochainComplex.HomComplex`:

* `CochainComplex.HomComplex.δ_zero_eq_ofHom`: for a morphism `f` of cochain complexes with
  `f = 0`, the differential of the zero cochain of any degree `n` is the cochain of degree `0`
  given by `f`.

This is the condition that `CochainComplex.mappingCone.desc φ 0 β` asks for when `φ ≫ β = 0`:
the map out of the mapping cone of `φ` that is zero on the first term and `β` on the second.
-/

public section

namespace CochainComplex.HomComplex

open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {F G : CochainComplex C ℤ}

/-- For a morphism `f` of cochain complexes with `f = 0`, the differential of the zero cochain of
degree `n` is the cochain of degree `0` given by `f`. -/
lemma δ_zero_eq_ofHom {f : F ⟶ G} (hf : f = 0) (n : ℤ) :
    δ n 0 (0 : Cochain F G n) = Cochain.ofHom f := by
  rw [δ_zero, hf, Cochain.ofHom_zero]

end CochainComplex.HomComplex

end
