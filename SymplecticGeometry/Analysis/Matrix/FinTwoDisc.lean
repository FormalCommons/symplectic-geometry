/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# Discs in homogeneous coordinates

A point of the projective line over a normed field `K`, given by a nonzero vector `![a, b]` of
homogeneous coordinates, lies in the closed disc of radius `ρ` around `0` when
`‖a‖ ≤ ρ * ‖b‖`, and in the open disc when `‖a‖ < ρ * ‖b‖`. Written this way, the discs need no
case distinction at the point `∞ = ![1, 0]`. This file states the estimates on such discs, with
coordinates taken through a `2 × 2` matrix `A`, as `A *ᵥ v`:

* a vector in an open disc is nonzero (`Matrix.ne_zero_of_norm_mulVec_lt`);
* a vector outside a closed disc and one inside the open disc of the same radius are independent
  (`mul_sub_mul_ne_zero_of_norm_lt_of_norm_lt`, `Matrix.det_ne_zero_of_norm_mulVec_lt`), and so
  are a vector outside a closed disc and one inside it with nonzero second coordinate
  (`mul_sub_mul_ne_zero_of_norm_lt_of_norm_le`, `Matrix.det_ne_zero_of_norm_mulVec_lt_of_le`);
* the bounds `‖N 0 1‖ * ‖X 1‖ - ‖N 0 0‖ * ‖X 0‖ ≤ ‖(N *ᵥ X) 0‖`
  (`Matrix.norm_mul_sub_norm_mul_le_norm_mulVec_zero`) and
  `‖(N *ᵥ X) 1‖ ≤ ‖N 1 0‖ * ‖X 0‖ + ‖N 1 1‖ * ‖X 1‖` (`Matrix.norm_mulVec_one_le`) on the
  entries of `N *ᵥ X`;
* a matrix `N` whose entry `N 0 1` is large compared with its other entries sends the finite
  points of a small closed disc outside that disc (`Matrix.lt_norm_mulVec_of_norm_le`).
-/

public section

open scoped Matrix

/-- A vector whose coordinates `![a, b]` under a matrix `A` satisfy `‖a‖ < ρ * ‖b‖` is nonzero:
a point of an open disc. -/
theorem Matrix.ne_zero_of_norm_mulVec_lt {K : Type*} [NormedRing K]
    {A : Matrix (Fin 2) (Fin 2) K} {ρ : ℝ}
    {v : Fin 2 → K} (h : ‖(A *ᵥ v) 0‖ < ρ * ‖(A *ᵥ v) 1‖) : v ≠ 0 := by
  rintro rfl
  simp at h

/-- **A point outside a core and a point in it are distinct.** For `c * ‖b‖ < d * ‖a‖`,
`d * ‖x‖ ≤ c * ‖w‖` and `w ≠ 0`, the homogeneous vectors `![a, b]` and `![x, w]` are
independent: the first point lies outside the closed disc of radius `c / d` around `0`, the
second in it. -/
theorem mul_sub_mul_ne_zero_of_norm_lt_of_norm_le {K : Type*} [NormedField K] {c d : ℝ}
    {a b x w : K} (h₁ : c * ‖b‖ < d * ‖a‖) (h₂ : d * ‖x‖ ≤ c * ‖w‖) (hw : w ≠ 0) :
    a * w - b * x ≠ 0 := by
  intro h
  have hn : d * (‖a‖ * ‖w‖) = d * (‖b‖ * ‖x‖) := by
    rw [← norm_mul, ← norm_mul, sub_eq_zero.1 h]
  nlinarith [mul_lt_mul_of_pos_right h₁ (norm_pos_iff.2 hw),
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg b)]

/-- A vector whose coordinates under a matrix `A` lie outside the closed disc of radius `c / d`
and one whose coordinates lie in it, with nonzero second coordinate, are independent. -/
theorem Matrix.det_ne_zero_of_norm_mulVec_lt_of_le {K : Type*} [NormedField K]
    {A : Matrix (Fin 2) (Fin 2) K} {c d : ℝ} {v w : Fin 2 → K}
    (hv : c * ‖(A *ᵥ v) 1‖ < d * ‖(A *ᵥ v) 0‖) (hw : d * ‖(A *ᵥ w) 0‖ ≤ c * ‖(A *ᵥ w) 1‖)
    (hw₁ : (A *ᵥ w) 1 ≠ 0) :
    (Matrix.of ![v, w]).det ≠ 0 := by
  have hvw : (Matrix.of ![A *ᵥ v, A *ᵥ w]).det ≠ 0 := by
    simpa [Matrix.det_fin_two] using mul_sub_mul_ne_zero_of_norm_lt_of_norm_le hv hw hw₁
  rw [Matrix.det_of_mulVec_mulVec] at hvw
  exact right_ne_zero_of_mul hvw

/-- **A point outside a closed disc and a point inside the open disc are distinct.** For
`ρ * ‖b‖ < ‖a‖` and `‖c‖ < ρ * ‖d‖`, the homogeneous vectors `![a, b]` and `![c, d]` are
independent. -/
theorem mul_sub_mul_ne_zero_of_norm_lt_of_norm_lt {K : Type*} [NormedField K] {ρ : ℝ}
    {a b c d : K}
    (h₁ : ρ * ‖b‖ < ‖a‖) (h₂ : ‖c‖ < ρ * ‖d‖) : a * d - b * c ≠ 0 := by
  refine mul_sub_mul_ne_zero_of_norm_lt_of_norm_le (c := ρ) (d := 1) (by rwa [one_mul])
    (by rw [one_mul]; exact h₂.le) ?_
  rintro rfl
  simp only [norm_zero, mul_zero] at h₂
  exact (norm_nonneg c).not_gt h₂

/-- A vector whose coordinates under a matrix `A` lie outside a closed disc and one whose
coordinates lie in the open disc of the same radius are independent. -/
theorem Matrix.det_ne_zero_of_norm_mulVec_lt {K : Type*} [NormedField K]
    {A : Matrix (Fin 2) (Fin 2) K} {ρ : ℝ}
    {v w : Fin 2 → K} (hv : ρ * ‖(A *ᵥ v) 1‖ < ‖(A *ᵥ v) 0‖)
    (hw : ‖(A *ᵥ w) 0‖ < ρ * ‖(A *ᵥ w) 1‖) :
    (Matrix.of ![v, w]).det ≠ 0 ∧ (Matrix.of ![w, v]).det ≠ 0 := by
  have h := Matrix.det_ne_zero_of_norm_mulVec_lt_of_le (c := ρ) (d := 1) (by rwa [one_mul])
    (by rw [one_mul]; exact hw.le) (fun h ↦ by
      rw [h, norm_zero, mul_zero] at hw; exact (norm_nonneg _).not_gt hw)
  exact ⟨h, by rwa [Matrix.det_of_swap, neg_ne_zero]⟩

/-- A lower bound on the first entry of `N *ᵥ X` for a `2 × 2` matrix `N`:
`‖N 0 1‖ * ‖X 1‖ - ‖N 0 0‖ * ‖X 0‖ ≤ ‖(N *ᵥ X) 0‖`. -/
theorem Matrix.norm_mul_sub_norm_mul_le_norm_mulVec_zero {K : Type*} [NormedDivisionRing K]
    (N : Matrix (Fin 2) (Fin 2) K) (X : Fin 2 → K) :
    ‖N 0 1‖ * ‖X 1‖ - ‖N 0 0‖ * ‖X 0‖ ≤ ‖(N *ᵥ X) 0‖ := by
  have e : N 0 1 * X 1 = (N *ᵥ X) 0 - N 0 0 * X 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have := norm_sub_le ((N *ᵥ X) 0) (N 0 0 * X 0)
  rw [← e, norm_mul, norm_mul] at this
  linarith

/-- An upper bound on the second entry of `N *ᵥ X` for a `2 × 2` matrix `N`:
`‖(N *ᵥ X) 1‖ ≤ ‖N 1 0‖ * ‖X 0‖ + ‖N 1 1‖ * ‖X 1‖`. -/
theorem Matrix.norm_mulVec_one_le {K : Type*} [SeminormedRing K]
    (N : Matrix (Fin 2) (Fin 2) K) (X : Fin 2 → K) :
    ‖(N *ᵥ X) 1‖ ≤ ‖N 1 0‖ * ‖X 0‖ + ‖N 1 1‖ * ‖X 1‖ := by
  have e : (N *ᵥ X) 1 = N 1 0 * X 0 + N 1 1 * X 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- **A matrix with a large corner entry moves a small disc off itself.** If the entries of a
`2 × 2` matrix `N` satisfy `ρ * (‖N 1 0‖ * ρ + (‖N 1 1‖ + ‖N 0 0‖)) < ‖N 0 1‖`, then `N` sends
each vector `X` with `X 1 ≠ 0` in the closed disc of radius `ρ`, `‖X 0‖ ≤ ρ * ‖X 1‖`, outside
that closed disc. -/
theorem Matrix.lt_norm_mulVec_of_norm_le {K : Type*} [NormedDivisionRing K]
    {N : Matrix (Fin 2) (Fin 2) K} {X : Fin 2 → K} {ρ : ℝ}
    (hN : ρ * (‖N 1 0‖ * ρ + (‖N 1 1‖ + ‖N 0 0‖)) < ‖N 0 1‖)
    (hX : ‖X 0‖ ≤ ρ * ‖X 1‖) (hX1 : X 1 ≠ 0) :
    ρ * ‖(N *ᵥ X) 1‖ < ‖(N *ᵥ X) 0‖ := by
  have hX1 := norm_pos_iff.2 hX1
  have hρ : 0 ≤ ρ := by
    by_contra hρ
    nlinarith [norm_nonneg (X 0)]
  have hN0 := N.norm_mul_sub_norm_mul_le_norm_mulVec_zero X
  have hN1 := N.norm_mulVec_one_le X
  nlinarith [mul_le_mul_of_nonneg_left hX (norm_nonneg (N 1 0)),
    mul_le_mul_of_nonneg_left hX (norm_nonneg (N 0 0)),
    mul_le_mul_of_nonneg_left hN1 hρ, mul_lt_mul_of_pos_right hN hX1,
    mul_nonneg (mul_nonneg hρ (norm_nonneg (N 1 0))) (norm_nonneg (X 0))]

end
