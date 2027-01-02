/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.Ring

/-!
# Cochain complexes with the differential twisted by `(-1) ^ n`

For a cochain complex over `ℤ` in a preadditive category, given by objects `X n` and
differentials `d n : X n ⟶ X (n + 1)` (`CochainComplex.of`), multiplying the differential out of
degree `n` by `(-1) ^ n` gives again a cochain complex, and the two complexes are isomorphic: the
isomorphism multiplies degree `n` by `(-1) ^ (n (n - 1) / 2)`, whose ratio between consecutive
degrees is `(-1) ^ n`.

* `Int.negOnePow_triangle_add_one`: `(-1) ^ ((n + 1) n / 2) = (-1) ^ n (-1) ^ (n (n - 1) / 2)`.
* `CochainComplex.negOnePowSmulD_comp`: the twisted differentials square to zero.
* `CochainComplex.ofNegOnePowSmulIso`: the isomorphism from `CochainComplex.of X d` to the
  complex with the twisted differential, with its components
  `CochainComplex.ofNegOnePowSmulIso_hom_f` and `CochainComplex.ofNegOnePowSmulIso_inv_f`.
-/

public section

open CategoryTheory

namespace Int

/-- The sign `(-1) ^ (n (n - 1) / 2)` of degree `n + 1` is `(-1) ^ n` times that of degree `n`,
since `(n + 1) n / 2 = n (n - 1) / 2 + n`. -/
theorem negOnePow_triangle_add_one (n : ℤ) :
    ((n + 1) * (n + 1 - 1) / 2).negOnePow = n.negOnePow * (n * (n - 1) / 2).negOnePow := by
  have h : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
    rw [show (n + 1) * (n + 1 - 1) = n * (n - 1) + n * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  rw [h, negOnePow_add, mul_comm]

end Int

namespace CochainComplex

variable {V : Type*} [Category* V] [Preadditive V] (X : ℤ → V) (d : ∀ n, X n ⟶ X (n + 1))

/-- The differentials `d n` multiplied by `(-1) ^ n` still square to zero. -/
theorem negOnePowSmulD_comp (sq : ∀ n, d n ≫ d (n + 1) = 0) (n : ℤ) :
    (n.negOnePow • d n) ≫ ((n + 1).negOnePow • d (n + 1)) = 0 := by
  rw [Linear.units_smul_comp, Linear.comp_units_smul, sq, smul_zero, smul_zero]

variable (sq : ∀ n, d n ≫ d (n + 1) = 0)

/-- **Twisting the differential by `(-1) ^ n`.** The cochain complex `CochainComplex.of X d` is
isomorphic to the one whose differential out of degree `n` is `(-1) ^ n • d n`: the isomorphism
is, in degree `n`, the multiplication by `(-1) ^ (n (n - 1) / 2)`. -/
def ofNegOnePowSmulIso :
    of X d sq ≅ of X (fun n ↦ n.negOnePow • d n) (negOnePowSmulD_comp X d sq) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := (n * (n - 1) / 2).negOnePow • 𝟙 (X n)
        inv := (n * (n - 1) / 2).negOnePow • 𝟙 (X n)
        hom_inv_id := by
          rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, smul_smul,
            Int.units_mul_self, one_smul]
        inv_hom_id := by
          rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, smul_smul,
            Int.units_mul_self, one_smul] })
    (by
      rintro n _ rfl
      simp only [of_d, Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp,
        Category.comp_id, smul_smul, Int.negOnePow_triangle_add_one])

/-- In degree `n`, the isomorphism `ofNegOnePowSmulIso` is the multiplication by
`(-1) ^ (n (n - 1) / 2)`. -/
@[simp]
theorem ofNegOnePowSmulIso_hom_f (n : ℤ) :
    (ofNegOnePowSmulIso X d sq).hom.f n = (n * (n - 1) / 2).negOnePow • 𝟙 (X n) :=
  (rfl)

/-- In degree `n`, the inverse of `ofNegOnePowSmulIso` is the multiplication by
`(-1) ^ (n (n - 1) / 2)`. -/
@[simp]
theorem ofNegOnePowSmulIso_inv_f (n : ℤ) :
    (ofNegOnePowSmulIso X d sq).inv.f n = (n * (n - 1) / 2).negOnePow • 𝟙 (X n) :=
  (rfl)

end CochainComplex

end
