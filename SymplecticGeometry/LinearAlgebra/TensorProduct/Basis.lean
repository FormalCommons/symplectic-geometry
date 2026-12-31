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

The construction adapts Tau Ceti's `TauCeti.dualOrientationModuleEquiv`, which applies
`equivFun.trans (LinearEquiv.funUnique Unit _ _)` to the dual basis of the scalar extension
`k ⊗[ℤ] o_E` of the orientation module; here the same composite is applied to `b.baseChange S`,
for any basis `b` indexed by `Unit`. The proofs of `Module.Basis.baseChangeEquivSelf_apply_tmul`
and `Module.Basis.baseChangeEquivSelf_symm_apply` follow those of
`TauCeti.dualOrientationModuleEquiv_apply` and
`TauCeti.dualOrientationModuleEquiv_symm_apply_tmul`.

## Main declarations

* `Module.Basis.baseChangeEquivSelf`: the `S`-linear equivalence `S ⊗[R] M ≃ S`, which sends
  `c ⊗ b ()` to `c` (`Module.Basis.baseChangeEquivSelf_apply_tmul`).
* `Module.Basis.toSpanSingleton_comp_baseChangeEquivSelf`: an `S`-linear map `f` out of
  `S ⊗[R] M` is this coordinate followed by `c ↦ c • f (1 ⊗ b ())`.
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

/-- Every element `x` of `S ⊗[R] M` is its coordinate `Module.Basis.baseChangeEquivSelf` times
`1 ⊗ b ()`. -/
theorem baseChangeEquivSelf_smul_one_tmul (b : Basis Unit R M) (x : S ⊗[R] M) :
    b.baseChangeEquivSelf S x • ((1 : S) ⊗ₜ[R] b ()) = x := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← baseChangeEquivSelf_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- An `S`-linear map `f` out of `S ⊗[R] M` sends `x` to its coordinate
`Module.Basis.baseChangeEquivSelf` times `f (1 ⊗ b ())`. -/
theorem baseChangeEquivSelf_smul_map_one_tmul {N G : Type*} [AddCommMonoid N] [Module S N]
    [FunLike G (S ⊗[R] M) N] [LinearMapClass G S (S ⊗[R] M) N] (b : Basis Unit R M) (f : G)
    (x : S ⊗[R] M) : b.baseChangeEquivSelf S x • f ((1 : S) ⊗ₜ[R] b ()) = f x := by
  rw [← map_smul, baseChangeEquivSelf_smul_one_tmul]

/-- An `S`-linear map `f` out of `S ⊗[R] M` is the coordinate `Module.Basis.baseChangeEquivSelf`
followed by `c ↦ c • f (1 ⊗ b ())`. -/
theorem toSpanSingleton_comp_baseChangeEquivSelf {N : Type*} [AddCommMonoid N] [Module S N]
    (b : Basis Unit R M) (f : S ⊗[R] M →ₗ[S] N) :
    LinearMap.toSpanSingleton S N (f ((1 : S) ⊗ₜ[R] b ())) ∘ₗ
        (b.baseChangeEquivSelf S).toLinearMap = f :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply,
      baseChangeEquivSelf_smul_map_one_tmul]

end Module.Basis
