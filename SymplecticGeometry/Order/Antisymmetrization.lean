/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card

/-!
# The antisymmetrization of a preorder

Supplements to `Mathlib/Order/Antisymmetrization.lean`.

* `preimage_toAntisymmetrization_Iic`, `preimage_toAntisymmetrization_Iio`: the preimages of the
  intervals `Iic a` and `Iio a` of the antisymmetrization under `toAntisymmetrization` are the
  intervals `Iic` and `Iio` of a representative of `a`.
* The antisymmetrization of a finite preorder is finite.
* `antisymmRel_or_antisymmRel_of_ncard_eq_two`: if a set of two classes contains the classes of
  `t` and `t'` with `¬ t ≤ t'`, every element of the set is the class of `t` or of `t'`.
-/

public section

open Set

variable {α : Type*} [Preorder α]

/-- The preimage of `Iic a` in the antisymmetrization is `Iic` of any representative of `a`. -/
theorem preimage_toAntisymmetrization_Iic (a : Antisymmetrization α (· ≤ ·)) :
    toAntisymmetrization (· ≤ ·) ⁻¹' Iic a = Iic (ofAntisymmetrization (· ≤ ·) a) := by
  ext r
  simpa using toAntisymmetrization_le_toAntisymmetrization_iff (a := r)
    (b := ofAntisymmetrization (· ≤ ·) a)

/-- The preimage of `Iio a` in the antisymmetrization is `Iio` of any representative of `a`. -/
theorem preimage_toAntisymmetrization_Iio (a : Antisymmetrization α (· ≤ ·)) :
    toAntisymmetrization (· ≤ ·) ⁻¹' Iio a = Iio (ofAntisymmetrization (· ≤ ·) a) := by
  ext r
  simpa using toAntisymmetrization_lt_toAntisymmetrization_iff (a := r)
    (b := ofAntisymmetrization (· ≤ ·) a)

/-- If a set `A` of classes of the antisymmetrization has two elements, among them the classes of
`t` and `t'` with `¬ t ≤ t'`, then every `r` whose class lies in `A` is equivalent to `t` or
to `t'`. -/
theorem antisymmRel_or_antisymmRel_of_ncard_eq_two {A : Set (Antisymmetrization α (· ≤ ·))}
    (hA : A.ncard = 2) {t t' r : α} (ht : toAntisymmetrization (· ≤ ·) t ∈ A)
    (ht' : toAntisymmetrization (· ≤ ·) t' ∈ A) (htt' : ¬t ≤ t')
    (hr : toAntisymmetrization (· ≤ ·) r ∈ A) :
    AntisymmRel (· ≤ ·) r t ∨ AntisymmRel (· ≤ ·) r t' := by
  have hne : toAntisymmetrization (· ≤ ·) t ≠ toAntisymmetrization (· ≤ ·) t' :=
    fun he ↦ htt' ((toAntisymmetrization_eq _ _ _).1 he).le
  -- The two classes of `t` and `t'` fill `A`, which has two elements.
  have hA' : ({toAntisymmetrization (· ≤ ·) t, toAntisymmetrization (· ≤ ·) t'} : Set _) = A :=
    eq_of_subset_of_ncard_le (insert_subset ht (singleton_subset_iff.2 ht'))
      (by rw [hA, ncard_pair hne]) (finite_of_ncard_pos (by omega))
  rw [← hA', mem_insert_iff, mem_singleton_iff] at hr
  exact hr.imp (toAntisymmetrization_eq _ _ _).1 (toAntisymmetrization_eq _ _ _).1

/-- The antisymmetrization of a finite preorder is finite. -/
instance [Finite α] : Finite (Antisymmetrization α (· ≤ ·)) :=
  Quotient.finite _

end
