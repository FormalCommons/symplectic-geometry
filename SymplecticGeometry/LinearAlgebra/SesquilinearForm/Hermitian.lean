/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# Hermitian forms are determined by their real diagonal

A Hermitian sesquilinear form `B` on a complex vector space, conjugate-linear in its first
argument, has a real diagonal, since `B(v, v)` is its own conjugate. So two such forms whose
diagonals have the same real parts have the same diagonal, and their difference, a sesquilinear
form that vanishes on the diagonal, is zero by polarization (Tau Ceti's
`LinearMap.eq_zero_of_forall_apply_self_eq_zero`, with the scalar `i`).

## Main results

* `LinearMap.IsSymm.ext_of_re_apply_self`: two Hermitian forms whose diagonals have the same real
  parts are equal.
-/

public section

open Complex ComplexConjugate

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Polarization for Hermitian forms.** Two Hermitian sesquilinear forms on a complex vector
space whose diagonals have the same real parts are equal. -/
theorem IsSymm.ext_of_re_apply_self {B B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    (hB' : B'.IsSymm) (h : ∀ v, (B v v).re = (B' v v).re) : B = B' := by
  refine sub_eq_zero.1 (LinearMap.eq_zero_of_forall_apply_self_eq_zero (z := I)
    (by simp) fun v ↦ Complex.ext (by simp [h v]) ?_)
  -- A Hermitian form has a real diagonal.
  have h₁ := congrArg im (hB.eq v v)
  have h₂ := congrArg im (hB'.eq v v)
  simp at h₁ h₂ ⊢
  linarith

end LinearMap

end
