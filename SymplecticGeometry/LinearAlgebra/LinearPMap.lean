/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Partially defined linear maps and finite sums

Complements to Mathlib's `Mathlib/LinearAlgebra/LinearPMap.lean`.

* `LinearPMap.map_sum`: a partially defined linear map sends a finite sum of elements of its
  domain to the sum of their images.
-/

public section

namespace LinearPMap

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S} {E : Type*} [AddCommGroup E]
  [Module R E] {F : Type*} [AddCommGroup F] [Module S F]

/-- A partially defined linear map sends a finite sum of elements of its domain to the sum of
their images. -/
theorem map_sum (f : E →ₛₗ.[σ] F) {ι : Type*} (s : Finset ι) {x : ι → E}
    (hx : ∀ i, x i ∈ f.domain) :
    f ⟨∑ i ∈ s, x i, Submodule.sum_mem _ fun i _ ↦ hx i⟩ = ∑ i ∈ s, f ⟨x i, hx i⟩ := by
  simp_rw [← toFun_eq_coe]
  rw [← _root_.map_sum]
  exact congrArg f.toFun (Subtype.ext (by simp))

end LinearPMap

end
