/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Hermitian forms are determined by their real diagonal

A Hermitian sesquilinear form `B` on a complex vector space, conjugate-linear in its first
argument, is fixed by the real parts `Re B(v, v)`: by polarization,
`2 Re B(v, w) = Re B(v + w, v + w) - Re B(v, v) - Re B(w, w)`, and
`Im B(v, w) = -Re B(v, i w)`.

## Main results

* `LinearMap.IsSymm.ext_of_re_apply_self`: two Hermitian forms whose diagonals have the same real
  parts are equal.
-/

public section

open Complex ComplexConjugate

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The real part of a Hermitian form at `(v, w)` is half the defect of additivity of its real
diagonal: `2 Re B(v, w) = Re B(v + w, v + w) - Re B(v, v) - Re B(w, w)`. -/
theorem IsSymm.two_mul_re_apply {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm) (v w : V) :
    2 * (B v w).re = (B (v + w) (v + w)).re - (B v v).re - (B w w).re := by
  have h : (B w v).re = (B v w).re := by
    rw [← isSymm_def.1 hB v w, conj_re]
  simp only [map_add, LinearMap.add_apply, add_re]
  linarith

/-- **Polarization for Hermitian forms.** Two Hermitian sesquilinear forms on a complex vector
space whose diagonals have the same real parts are equal. -/
theorem IsSymm.ext_of_re_apply_self {B B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    (hB' : B'.IsSymm) (h : ∀ v, (B v v).re = (B' v v).re) : B = B' := by
  have hre (v w : V) : (B v w).re = (B' v w).re := by
    have h₁ := hB.two_mul_re_apply v w
    have h₂ := hB'.two_mul_re_apply v w
    rw [h, h v, h w] at h₁
    linarith
  ext v w
  refine Complex.ext (hre v w) ?_
  have h₁ := hre v (I • w)
  simp only [map_smul, smul_eq_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at h₁
  linarith

end LinearMap

end
