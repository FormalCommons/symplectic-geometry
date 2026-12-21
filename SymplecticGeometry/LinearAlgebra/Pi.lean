/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Pi
public import Mathlib.LinearAlgebra.Pi

/-!
# Splitting a family over a finite set along a subset

For finite sets `I ⊆ J` of indices, `LinearEquiv.piFinsetSdiff` is the linear equivalence
`(∀ i : J, M i) ≃ (∀ i : I, M i) × (∀ i : J ∖ I, M i)` that takes the restrictions of a family to
`I` and to `J ∖ I`; its inverse glues the two families. Tau Ceti's `LinearEquiv.piFinsetUnion`
glues over `I ∪ (J ∖ I)`, a finite set equal to `J` but not by definition, so the splitting is
written for `J` directly.

The lemmas `LinearEquiv.piFinsetSdiff_symm_apply_of_mem` and
`LinearEquiv.piFinsetSdiff_symm_apply_of_notMem` evaluate the gluing at an index of `I` and of
`J ∖ I` without a `dite`, as Tau Ceti's `Representation.externalPiExtend_apply_of_mem` and
`Representation.externalPiExtend_apply_of_notMem` do. They are not `@[simp]`, since `simp`
proves them from `LinearEquiv.piFinsetSdiff_symm_apply`.
-/

public section

namespace LinearEquiv

variable (R : Type*) [Semiring R] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {I J : Finset ι}

/-- **The splitting of a family over `J` along `I ⊆ J`**: the linear equivalence
`(∀ i : J, M i) ≃ (∀ i : I, M i) × (∀ i : J ∖ I, M i)` that takes the restrictions to `I` and
to `J ∖ I` (`LinearEquiv.piFinsetSdiff_apply`). -/
def piFinsetSdiff (h : I ⊆ J) :
    (∀ i : J, M i) ≃ₗ[R] (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i where
  toFun x := (Finset.restrict₂ h x, Finset.restrict₂ Finset.sdiff_subset x)
  invFun p j :=
    if hj : (j : ι) ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_sdiff.2 ⟨j.property, hj⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun j ↦ by by_cases hj : (j : ι) ∈ I <;> simp [hj]
  right_inv p := by
    ext i
    · simp [i.property]
    · simp [(Finset.mem_sdiff.1 i.property).2]

/-- The splitting of a family over `J` along `I ⊆ J` takes its restrictions to `I` and to
`J ∖ I`. -/
@[simp]
theorem piFinsetSdiff_apply (h : I ⊆ J) (x : ∀ i : J, M i) :
    piFinsetSdiff R M h x =
      (Finset.restrict₂ h x, Finset.restrict₂ Finset.sdiff_subset x) :=
  (rfl)

/-- The inverse of the splitting of a family over `J` along `I ⊆ J` glues a family on `I` and a
family on `J ∖ I`. -/
@[simp]
theorem piFinsetSdiff_symm_apply (h : I ⊆ J) (p : (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i)
    (j : J) : (piFinsetSdiff R M h).symm p j =
      if hj : (j : ι) ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_sdiff.2 ⟨j.property, hj⟩⟩ :=
  (rfl)

/-- At an index of `I`, the gluing of a family on `I` and a family on `J ∖ I` takes the value of
the first. -/
theorem piFinsetSdiff_symm_apply_of_mem (h : I ⊆ J)
    (p : (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i) {j : J} (hj : (j : ι) ∈ I) :
    (piFinsetSdiff R M h).symm p j = p.1 ⟨j, hj⟩ := by
  simp [hj]

/-- At an index of `J` outside `I`, the gluing of a family on `I` and a family on `J ∖ I` takes
the value of the second. -/
theorem piFinsetSdiff_symm_apply_of_notMem (h : I ⊆ J)
    (p : (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i) {j : J} (hj : (j : ι) ∉ I) :
    (piFinsetSdiff R M h).symm p j = p.2 ⟨j, Finset.mem_sdiff.2 ⟨j.property, hj⟩⟩ := by
  simp [hj]

end LinearEquiv

end
