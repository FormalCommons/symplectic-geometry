/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
import SymplecticGeometry.Analysis.InnerProductSpace.Basic

/-!
# The quotient of the two components of a pair

A pair `s = (s⁰, s¹)` of sections of the same line bundle `PowerBundle P k` has a quotient
`s¹ / s⁰`, which is a complex function on the base: where `s⁰ y ≠ 0`, it is the scalar `c` with
`c • s⁰ y = s¹ y`, since the fibre is a complex line. Here a pair is a section `s` with fibres
`PowerBundle P k y × PowerBundle P k y`, as in `Lefschetz/Transversality/Pair/Basic.lean`.

The **pencil quotient** `SymplecticGeometry.pencilQuotient k s : M → ℂ` is
`y ↦ ⟪(s y).1, (s y).2⟫ / ‖(s y).1‖ ^ 2`, which is `0` where `(s y).1 = 0`. It needs no
connection and no frame. In the affine chart of `ℂP¹` where the first coordinate is nonzero,
the map `y ↦ [s⁰ y : s¹ y]` of Donaldson's pencil is this quotient.

## Main results

* `SymplecticGeometry.pencilQuotient_smul_fst`: where `(s y).1 ≠ 0`,
  `pencilQuotient k s y • (s y).1 = (s y).2`.
* `SymplecticGeometry.pencilQuotient_swap`: the quotient of the swapped pair is the inverse of
  the quotient.
* `SymplecticGeometry.norm_pencilQuotient`: the norm of the quotient is `‖(s y).2‖ / ‖(s y).1‖`.

They follow from the facts on inner product spaces of dimension one
`inner_div_norm_sq_smul_of_finrank_eq_one`, `inner_div_norm_sq_eq_inv_of_finrank_eq_one` and
`norm_inner_div_norm_sq_of_finrank_eq_one` (`Analysis/InnerProductSpace/Basic.lean`), applied
to the fibres, which are complex lines (`SymplecticGeometry.PowerBundle.finrank_eq_one`).

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] {P : M → Type*}
  [TopologicalSpace (TotalSpace Circle P)] [∀ y, TopologicalSpace (P y)] [FiberBundle Circle P]
  [∀ y, MulAction Circleᵐᵒᵖ (P y)] [PrincipalBundle Circle P]

/-- The **pencil quotient** of a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`: the
complex function `y ↦ ⟪s⁰ y, s¹ y⟫ / ‖s⁰ y‖ ^ 2`, which is the quotient `s¹ y / s⁰ y` where
`s⁰ y ≠ 0` and `0` where `s⁰ y = 0`. -/
noncomputable def pencilQuotient (k : ℤ) (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    M → ℂ :=
  fun y ↦ inner ℂ (s y).1 (s y).2 / (‖(s y).1‖ ^ 2 : ℂ)

theorem pencilQuotient_def (k : ℤ) (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    pencilQuotient k s = fun y ↦ inner ℂ (s y).1 (s y).2 / (‖(s y).1‖ ^ 2 : ℂ) :=
  (rfl)

variable {k : ℤ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M}

/-- The pencil quotient vanishes where the first component of the pair does. -/
theorem pencilQuotient_eq_zero_of_fst_eq_zero (h : (s y).1 = 0) : pencilQuotient k s y = 0 := by
  simp [pencilQuotient_def, h]

/-- Where the first component of the pair is nonzero, the pencil quotient is the scalar that
carries it to the second component. -/
theorem pencilQuotient_smul_fst (h : (s y).1 ≠ 0) : pencilQuotient k s y • (s y).1 = (s y).2 :=
  inner_div_norm_sq_smul_of_finrank_eq_one (PowerBundle.finrank_eq_one P k y) h _

/-- The pencil quotient of the swapped pair `(s¹, s⁰)` is the inverse of that of `(s⁰, s¹)`.
Where either component vanishes, both are `0`. -/
@[simp]
theorem pencilQuotient_swap (y : M) :
    pencilQuotient k (fun y ↦ (s y).swap) y = (pencilQuotient k s y)⁻¹ :=
  inner_div_norm_sq_eq_inv_of_finrank_eq_one (PowerBundle.finrank_eq_one P k y) _ _

/-- The norm of the pencil quotient is the quotient `‖s¹ y‖ / ‖s⁰ y‖` of the norms of the
components (both are `0` where `s⁰ y = 0`). -/
@[simp]
theorem norm_pencilQuotient (y : M) : ‖pencilQuotient k s y‖ = ‖(s y).2‖ / ‖(s y).1‖ :=
  norm_inner_div_norm_sq_of_finrank_eq_one (PowerBundle.finrank_eq_one P k y) _ _

end SymplecticGeometry

end
