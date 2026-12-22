/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# Basic facts about continuous linear equivalences

General lemmas about `ContinuousLinearEquiv` that Mathlib does not state at the pinned version,
kept in its namespace so that they can move upstream unchanged.

## Main results

* `ContinuousLinearEquiv.smulLeft_symm`: the inverse of scalar multiplication by a group element
  `g` is scalar multiplication by `g⁻¹`, from Tau Ceti's
  `ContinuousLinearEquiv.smulLeft_symm_apply`.
* `ContinuousLinearEquiv.coe_toUnit`, `ContinuousLinearEquiv.coe_toUnit_inv`,
  `ContinuousLinearEquiv.unitsEquiv_symm_apply`: the unit of the ring of continuous endomorphisms
  given by an automorphism `e` is `e`, with inverse `e.symm`, and it is the image of `e` under the
  inverse of `ContinuousLinearEquiv.unitsEquiv`.
* `ContinuousLinearEquiv.preimage_ofClass_zero`: a continuous linear equivalence, seen as a
  bundled continuous map, sends only `0` to `0`.
-/

public section

namespace ContinuousLinearEquiv

section Zero

variable {R : Type*} [Semiring R] {M M₂ : Type*} [TopologicalSpace M] [AddCommMonoid M]
  [Module R M] [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]

/-- A continuous linear equivalence `e`, seen as a bundled continuous map, sends only `0` to
`0`. -/
theorem preimage_ofClass_zero (e : M ≃L[R] M₂) :
    ⇑(ContinuousMap.ofClass (e : M →L[R] M₂)) ⁻¹' {0} = {0} := by
  ext v
  simp

end Zero

section DistribMulAction

variable {R : Type*} [Semiring R] {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  {G : Type*} [Group G] [DistribMulAction G M] [ContinuousConstSMul G M] [SMulCommClass G R M]

/-- The inverse of scalar multiplication by a group element `g` is scalar multiplication by
`g⁻¹`, as continuous linear equivalences. -/
theorem smulLeft_symm (g : G) : (smulLeft g : M ≃L[R] M).symm = smulLeft g⁻¹ :=
  ext <| funext fun x ↦ by rw [smulLeft_symm_apply, smulLeft_apply_apply]

end DistribMulAction

section Aut

variable {R : Type*} [Semiring R] {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [Module R M]

/-- The unit of the ring of continuous endomorphisms given by an automorphism `e` is `e`. -/
@[simp]
theorem coe_toUnit (e : M ≃L[R] M) : (e.toUnit : M →L[R] M) = e :=
  rfl

/-- The inverse of the unit given by an automorphism `e` is `e.symm`. -/
@[simp]
theorem coe_toUnit_inv (e : M ≃L[R] M) : ((e.toUnit⁻¹ : (M →L[R] M)ˣ) : M →L[R] M) = e.symm :=
  rfl

variable (R M) in
/-- The inverse of `ContinuousLinearEquiv.unitsEquiv` sends an automorphism to the unit of the
ring of continuous endomorphisms that it gives. -/
@[simp]
theorem unitsEquiv_symm_apply (e : M ≃L[R] M) : (unitsEquiv R M).symm e = e.toUnit :=
  rfl

end Aut

end ContinuousLinearEquiv

end
