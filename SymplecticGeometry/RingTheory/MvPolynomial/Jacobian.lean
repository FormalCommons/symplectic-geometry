/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Jacobian matrices of an empty family of polynomials

Complements to Tau Ceti's `TauCeti.jacobiMatrixAt`.

## Main results

* `TauCeti.mulVec_surjective_jacobiMatrixAt_of_isEmpty`: the Jacobian matrix of an empty family
  has full rank at every point, its target `ι → R` being trivial.
-/

public section

namespace TauCeti

variable {R σ ι : Type*} [CommSemiring R] [Fintype σ] [IsEmpty ι]

/-- The Jacobian matrix of an empty family of polynomials is onto at every point, since its
target `ι → R` has a single element. -/
theorem mulVec_surjective_jacobiMatrixAt_of_isEmpty (p : ι → MvPolynomial σ R) (v : σ → R) :
    Function.Surjective (jacobiMatrixAt p v).mulVec :=
  fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

end TauCeti

end
