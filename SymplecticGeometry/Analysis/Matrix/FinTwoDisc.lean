/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Ring.Lemmas
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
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
  points of a small closed disc outside that disc (`Matrix.lt_norm_mulVec_of_norm_le`);
* a vector whose coordinate under `A * !![1, σ; 0, 1]` lies in the closed disc of radius `ρ` is
  dependent on `A *ᵥ ![u, 1]` for some `u` with `‖u - σ‖ ≤ ρ`
  (`Matrix.exists_det_of_mulVec_eq_zero_of_norm_le`); so a vector independent of every
  `A *ᵥ ![u, 1]` with `‖u‖ ≤ R` lies outside each closed disc of radius `ρ` about a point `A • σ`
  with `‖σ‖ + ρ ≤ R` (`Matrix.lt_norm_adjugate_mul_mulVec_of_det_ne_zero`);
* for invertible `A` and `p ≠ 0`, with `a = adjugate (A * !![1, σ; 0, 1]) *ᵥ p`, the point of
  `p` lies in the closed disc of radius `ρ` about `A • σ` exactly when `‖a 0‖ ≤ ρ * ‖a 1‖`
  (`Matrix.exists_norm_sub_le_det_eq_zero_iff`), and in the open disc exactly when
  `‖a 0‖ < ρ * ‖a 1‖` (`Matrix.exists_norm_sub_lt_det_eq_zero_iff`);
* a matrix `N` close to a nonzero multiple of the identity sends a closed disc of radius `ρ`
  into the open disc of a radius `ρ' > ρ` (`Matrix.norm_mulVec_lt_of_norm_le`); so for `A` near
  an invertible `A₀`, a nonzero vector whose coordinates under `A` lie in the closed disc of
  radius `ρ` has coordinates under `A₀` in the open disc of radius `ρ'`
  (`Matrix.eventually_norm_mulVec_lt_of_norm_le`).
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

open Matrix in
/-- **A point of a closed disc in an affine coordinate.** If the coordinates
`a = adjugate (A * !![1, σ; 0, 1]) *ᵥ p` of a vector `p` satisfy `‖a 0‖ ≤ ρ * ‖a 1‖`, with
`0 ≤ ρ`, then `p` is dependent on `A *ᵥ ![u, 1]` for some `u` with `‖u - σ‖ ≤ ρ`: the point of
`p` lies in the closed disc of radius `ρ` about the point `A • σ`. -/
theorem Matrix.exists_det_of_mulVec_eq_zero_of_norm_le {K : Type*} [NormedField K]
    (A : Matrix (Fin 2) (Fin 2) K) {σ : K} {ρ : ℝ} (hρ : 0 ≤ ρ) {p : Fin 2 → K}
    (hp : ‖(adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 0‖ ≤
      ρ * ‖(adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 1‖) :
    ∃ u : K, ‖u - σ‖ ≤ ρ ∧ (of ![A *ᵥ ![u, 1], p]).det = 0 := by
  set a := adjugate (A * !![1, σ; 0, 1]) *ᵥ p
  refine ⟨σ + a 0 / a 1, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_div]
    rcases eq_or_ne (a 1) 0 with h1 | -
    · simpa [h1] using hρ
    · exact div_le_of_le_mul₀ (norm_nonneg _) hρ hp
  · rw [det_of_mulVec_eq_sub_mul_adjugate_mul_mulVec A σ, add_sub_cancel_left]
    rcases eq_or_ne (a 1) 0 with h1 | h1
    · have h0 : a 0 = 0 := by simpa [h1] using hp
      simp [a, h0, h1]
    · rw [div_mul_cancel₀ _ h1, sub_self]

open Matrix in
/-- **A point off a closed disc in an affine coordinate.** If a vector `p` is independent of
`A *ᵥ ![u, 1]` for every `u` with `‖u‖ ≤ R`, and `‖σ‖ + ρ ≤ R` with `0 ≤ ρ`, then the
coordinates `a = adjugate (A * !![1, σ; 0, 1]) *ᵥ p` satisfy `ρ * ‖a 1‖ < ‖a 0‖`: the point of
`p` lies outside the closed disc of radius `ρ` about the point `A • σ`. -/
theorem Matrix.lt_norm_adjugate_mul_mulVec_of_det_ne_zero {K : Type*} [NormedField K]
    (A : Matrix (Fin 2) (Fin 2) K) {σ : K} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hσ : ‖σ‖ + ρ ≤ R)
    {p : Fin 2 → K} (hp : ∀ u : K, ‖u‖ ≤ R → (of ![A *ᵥ ![u, 1], p]).det ≠ 0) :
    ρ * ‖(adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 1‖ < ‖(adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 0‖ := by
  by_contra h
  obtain ⟨u, hu, h0⟩ := A.exists_det_of_mulVec_eq_zero_of_norm_le hρ (not_lt.1 h)
  exact hp u ((norm_le_norm_add_norm_sub' u σ).trans (by linarith)) h0

open Matrix in
/-- **The closed disc of radius `ρ` about `A • σ` in an affine coordinate.** For an invertible
`A` and `p ≠ 0`, the vector `p` is dependent on `A *ᵥ ![u, 1]` for some `u` with `‖u - σ‖ ≤ ρ`
exactly when `a = adjugate (A * !![1, σ; 0, 1]) *ᵥ p` satisfies `‖a 0‖ ≤ ρ * ‖a 1‖`. -/
theorem Matrix.exists_norm_sub_le_det_eq_zero_iff {K : Type*} [NormedField K]
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) (σ : K) (ρ : ℝ) {p : Fin 2 → K}
    (hp : p ≠ 0) :
    (∃ u : K, ‖u - σ‖ ≤ ρ ∧ (of ![A *ᵥ ![u, 1], p]).det = 0) ↔
      ‖(adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 0‖ ≤ ρ * ‖(adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 1‖ := by
  simp only [det_of_mulVec_eq_zero_iff hA σ _ hp]
  set a := adjugate (A * !![1, σ; 0, 1]) *ᵥ p
  constructor
  · rintro ⟨u, hu, h1, rfl⟩
    rwa [add_sub_cancel_left, norm_div, div_le_iff₀ (norm_pos_iff.2 h1)] at hu
  · intro h
    have h1 : a 1 ≠ 0 := by
      intro h1
      have h0 : a 0 = 0 := by simpa [h1] using h
      exact adjugate_mulVec_ne_zero (by rwa [det_mul_fin_two_of_one_zero_one]) hp
        (funext fun i ↦ by fin_cases i <;> assumption)
    exact ⟨_, by rwa [add_sub_cancel_left, norm_div, div_le_iff₀ (norm_pos_iff.2 h1)], h1, rfl⟩

open Matrix in
/-- **The open disc of radius `ρ` about `A • σ` in an affine coordinate.** For an invertible
`A` and `p ≠ 0`, the vector `p` is dependent on `A *ᵥ ![u, 1]` for some `u` with `‖u - σ‖ < ρ`
exactly when `a = adjugate (A * !![1, σ; 0, 1]) *ᵥ p` satisfies `‖a 0‖ < ρ * ‖a 1‖`. -/
theorem Matrix.exists_norm_sub_lt_det_eq_zero_iff {K : Type*} [NormedField K]
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) (σ : K) (ρ : ℝ) {p : Fin 2 → K}
    (hp : p ≠ 0) :
    (∃ u : K, ‖u - σ‖ < ρ ∧ (of ![A *ᵥ ![u, 1], p]).det = 0) ↔
      ‖(adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 0‖ < ρ * ‖(adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 1‖ := by
  simp only [det_of_mulVec_eq_zero_iff hA σ _ hp]
  set a := adjugate (A * !![1, σ; 0, 1]) *ᵥ p
  constructor
  · rintro ⟨u, hu, h1, rfl⟩
    rwa [add_sub_cancel_left, norm_div, div_lt_iff₀ (norm_pos_iff.2 h1)] at hu
  · intro h
    have h1 : a 1 ≠ 0 := fun h1 ↦ by
      simp only [h1, norm_zero, mul_zero] at h
      exact (norm_nonneg _).not_gt h
    exact ⟨_, by rwa [add_sub_cancel_left, norm_div, div_lt_iff₀ (norm_pos_iff.2 h1)], h1, rfl⟩

/-- **A matrix near a multiple of the identity sends a closed disc into a larger open disc.**
If the entries of a `2 × 2` matrix `N` satisfy
`‖N 0 0‖ * ρ + ‖N 0 1‖ < ρ' * (‖N 1 1‖ - ‖N 1 0‖ * ρ)` with `0 ≤ ρ'`, then `N` sends each vector
`X` with `X 1 ≠ 0` in the closed disc of radius `ρ`, `‖X 0‖ ≤ ρ * ‖X 1‖`, into the open disc of
radius `ρ'`. -/
theorem Matrix.norm_mulVec_lt_of_norm_le {K : Type*} [NormedDivisionRing K]
    {N : Matrix (Fin 2) (Fin 2) K} {X : Fin 2 → K} {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ')
    (hN : ‖N 0 0‖ * ρ + ‖N 0 1‖ < ρ' * (‖N 1 1‖ - ‖N 1 0‖ * ρ))
    (hX : ‖X 0‖ ≤ ρ * ‖X 1‖) (hX1 : X 1 ≠ 0) :
    ‖(N *ᵥ X) 0‖ < ρ' * ‖(N *ᵥ X) 1‖ := by
  have hX1 := norm_pos_iff.2 hX1
  have e : ∀ i, (N *ᵥ X) i = N i 0 * X 0 + N i 1 * X 1 := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : ‖(N *ᵥ X) 0‖ ≤ ‖N 0 0‖ * ‖X 0‖ + ‖N 0 1‖ * ‖X 1‖ := by
    rw [e, ← norm_mul, ← norm_mul]
    exact norm_add_le _ _
  have h1 : ‖N 1 1‖ * ‖X 1‖ - ‖N 1 0‖ * ‖X 0‖ ≤ ‖(N *ᵥ X) 1‖ := by
    rw [e, ← norm_mul, ← norm_mul, add_comm]
    exact norm_sub_le_norm_add _ _
  nlinarith [mul_le_mul_of_nonneg_left hX (norm_nonneg (N 0 0)),
    mul_le_mul_of_nonneg_left hX (norm_nonneg (N 1 0)), mul_lt_mul_of_pos_right hN hX1,
    mul_le_mul_of_nonneg_left h1 hρ']

open Filter Topology Matrix in
/-- **A closed disc in nearby coordinates lies in a larger open disc.** Let `A₀` be an
invertible `2 × 2` matrix and `0 ≤ ρ < ρ'`. For every matrix `A` near `A₀` and every nonzero
vector `v`, if the coordinates `A *ᵥ v` lie in the closed disc of radius `ρ`, then the
coordinates `A₀ *ᵥ v` lie in the open disc of radius `ρ'`. -/
theorem Matrix.eventually_norm_mulVec_lt_of_norm_le {K : Type*} [NormedField K]
    {A₀ : Matrix (Fin 2) (Fin 2) K} (hA₀ : A₀.det ≠ 0) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρρ' : ρ < ρ') :
    ∀ᶠ A in 𝓝 A₀, ∀ v : Fin 2 → K, v ≠ 0 → ‖(A *ᵥ v) 0‖ ≤ ρ * ‖(A *ᵥ v) 1‖ →
      ‖(A₀ *ᵥ v) 0‖ < ρ' * ‖(A₀ *ᵥ v) 1‖ := by
  -- `N = A₀ * adjugate A` carries the coordinates under `A` to `det A` times those under `A₀`,
  -- and `A₀ * adjugate A₀ = det A₀ • 1`.
  have hN : Continuous fun A : Matrix (Fin 2) (Fin 2) K ↦ A₀ * A.adjugate :=
    continuous_const.mul continuous_id.matrix_adjugate
  have hg : Continuous fun A : Matrix (Fin 2) (Fin 2) K ↦
      ‖(A₀ * A.adjugate) 0 0‖ * ρ + ‖(A₀ * A.adjugate) 0 1‖ -
        ρ' * (‖(A₀ * A.adjugate) 1 1‖ - ‖(A₀ * A.adjugate) 1 0‖ * ρ) := by
    have := fun i j ↦ (hN.matrix_elem i j).norm
    fun_prop
  have hg₀ : ‖(A₀ * A₀.adjugate) 0 0‖ * ρ + ‖(A₀ * A₀.adjugate) 0 1‖ -
      ρ' * (‖(A₀ * A₀.adjugate) 1 1‖ - ‖(A₀ * A₀.adjugate) 1 0‖ * ρ) < 0 := by
    have := norm_pos_iff.2 hA₀
    simp only [mul_adjugate, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      mul_zero, norm_zero]
    nlinarith
  filter_upwards [(hg.tendsto A₀).eventually_lt_const hg₀,
    (continuous_id.matrix_det.tendsto A₀).eventually_ne hA₀] with A hA hdet v hv hle
  set X := A *ᵥ v
  have hX : X ≠ 0 := fun hX ↦ hdet (exists_mulVec_eq_zero_iff.1 ⟨v, hv, hX⟩)
  have hX1 : X 1 ≠ 0 := fun h1 ↦ hX <| by
    have h0 : X 0 = 0 := by simpa [h1] using hle
    ext i
    fin_cases i <;> assumption
  have key := norm_mulVec_lt_of_norm_le (hρ.trans hρρ'.le) (by linarith) hle hX1
  have hNX : (A₀ * A.adjugate) *ᵥ X = A.det • (A₀ *ᵥ v) := by
    rw [mulVec_mulVec, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_mulVec]
  rw [hNX, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
    mul_left_comm] at key
  exact lt_of_mul_lt_mul_left key (norm_nonneg _)

end
