/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.Matrix.Mul

/-!
# Dot products of vectors with inserted entries

* `Fin.star_insertNth`: the star of a tuple with an entry inserted at `j` is the star of the
  tuple with the star of the entry inserted at `j`.
* `Matrix.insertNth_dotProduct_insertNth`: the dot product of two vectors with an entry inserted
  at the same position `j` splits off the product of these entries. It is the analogue for
  `Fin.insertNth` of Mathlib's `Matrix.cons_dotProduct_cons`, and its proof splits the sum with
  `Fin.sum_univ_succAbove`.
-/

public section

namespace Fin

/-- The star of a tuple with an entry inserted at `j` is the star of the tuple with the star of
the entry inserted at `j`. -/
@[simp]
theorem star_insertNth {R : Type*} [Star R] {m : ℕ} (j : Fin (m + 1)) (c : R) (x : Fin m → R) :
    star (Fin.insertNth (α := fun _ ↦ R) j c x) =
      Fin.insertNth (α := fun _ ↦ R) j (star c) (star x) := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩ <;> simp

end Fin

namespace Matrix

/-- The dot product of two vectors with an entry inserted at the same position `j` is the
product of these entries plus the dot product of the remaining vectors. -/
@[simp]
theorem insertNth_dotProduct_insertNth {R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ}
    (j : Fin (n + 1)) (a b : R) (x y : Fin n → R) :
    Fin.insertNth (α := fun _ ↦ R) j a x ⬝ᵥ Fin.insertNth (α := fun _ ↦ R) j b y =
      a * b + x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succAbove _ j]

end Matrix

end
