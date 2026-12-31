/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The scalar extension of a module with a basis indexed by `Unit`

For a basis `b` of an `R`-module `M` indexed by `Unit`, that is a generator `b ()` of a free
module of rank one, and an `R`-algebra `S`, the scalar extension `S ⊗[R] M` is identified with
`S` by the coordinate in its basis `1 ⊗ b ()`, Mathlib's `Module.Basis.baseChange`.

## Main declarations

* `Module.Basis.baseChangeEquivSelf`: the `S`-linear equivalence `S ⊗[R] M ≃ S`, which sends
  `c ⊗ b ()` to `c` (`Module.Basis.baseChangeEquivSelf_apply_tmul`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace Module.Basis

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (S : Type*) [Semiring S] [Algebra R S]

/-- For a basis `b` of `M` indexed by `Unit`, the identification of the scalar extension
`S ⊗[R] M` with `S` by the coordinate in the basis `1 ⊗ b ()` (`Module.Basis.baseChange`). -/
def baseChangeEquivSelf (b : Basis Unit R M) : S ⊗[R] M ≃ₗ[S] S :=
  (b.baseChange S).equivFun.trans (LinearEquiv.funUnique Unit S S)

/-- `Module.Basis.baseChangeEquivSelf` sends `c ⊗ b ()` to `c`. -/
@[simp]
theorem baseChangeEquivSelf_apply_tmul (b : Basis Unit R M) (c : S) :
    b.baseChangeEquivSelf S (c ⊗ₜ b ()) = c := by
  simp [baseChangeEquivSelf]

/-- The inverse of `Module.Basis.baseChangeEquivSelf` sends `c` to `c ⊗ b ()`. -/
@[simp]
theorem baseChangeEquivSelf_symm_apply (b : Basis Unit R M) (c : S) :
    (b.baseChangeEquivSelf S).symm c = c ⊗ₜ b () := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquivSelf_apply_tmul]

end Module.Basis
