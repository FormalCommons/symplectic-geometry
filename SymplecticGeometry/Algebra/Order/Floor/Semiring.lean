/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Floor.Semifield

/-!
# The cells of a uniform mesh

A supplement to `Mathlib.Algebra.Order.Floor.Semiring`: in a linearly ordered field with a floor,
the closed intervals `[a + j h, a + (j + 1) h]`, `j < N`, of the mesh of step `h > 0` cover
`[a, a + N h]` (`SymplecticGeometry.exists_lt_mem_Icc_add_mul`): this is Tau Ceti's
`TauCeti.mem_Icc_min_sub_one_natFloor_div`, applied to `x - a` on `[0, N h]` with `N` cells, and
the cell has index `min (N - 1) ⌊(x - a) / h⌋₊`. For `a < b`, `[a, b]`
has such a mesh with cells as small as wanted (`SymplecticGeometry.exists_mesh_Icc`).
Its number of cells and its step come from Tau Ceti's `TauCeti.exists_eq_natCast_mul_of_pos`,
which writes `(b - a) / h₀` as `N τ` with `0 < τ < 1`.
-/

public section

namespace SymplecticGeometry

open Set

/-- A point `x` of `[a, a + N h]`, for `h > 0` and `N > 0`, lies in one of the intervals
`[a + j h, a + (j + 1) h]` of the mesh with `j < N`. -/
theorem exists_lt_mem_Icc_add_mul {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] {a h x : K} {N : ℕ} (hh : 0 < h) (hN : 0 < N)
    (hx : x ∈ Icc a (a + N * h)) : ∃ j < N, x ∈ Icc (a + j * h) (a + (j + 1) * h) := by
  have hxa := TauCeti.mem_Icc_min_sub_one_natFloor_div
    (mul_nonneg (Nat.cast_nonneg N) hh.le) hN (x := x - a)
    ⟨sub_nonneg.2 hx.1, sub_le_iff_le_add'.2 hx.2⟩
  rw [mul_div_cancel_left₀ h (Nat.cast_ne_zero.2 hN.ne')] at hxa
  exact ⟨_, (min_le_left _ _).trans_lt (Nat.sub_lt hN one_pos),
    by linarith [hxa.1], by linarith [hxa.2]⟩

/-- For `a < b` and `h₀ > 0`, `[a, b]` has a uniform mesh of `N > 0` cells of size `h < h₀`,
`N h = b - a`, with a sequence `t` that runs through its points, `t i = a + i h` for `i ≤ N`,
and stays in `[a, b]`. -/
theorem exists_mesh_Icc {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] {a b h₀ : K} (hab : a < b) (hh₀ : 0 < h₀) :
    ∃ N : ℕ, 0 < N ∧ ∃ h : K, 0 < h ∧ h < h₀ ∧ N * h = b - a ∧ ∃ t : ℕ → K,
      (∀ i ≤ N, t i = a + i * h) ∧ ∀ i, t i ∈ Icc a b := by
  obtain ⟨N, τ, hτ, hτ₁, hN⟩ :=
    TauCeti.exists_eq_natCast_mul_of_pos (div_pos (sub_pos.2 hab) hh₀)
  have hNτ : (N : K) * (h₀ * τ) = b - a := by
    rw [mul_left_comm, ← hN, mul_div_cancel₀ _ hh₀.ne']
  have hh : 0 < h₀ * τ := mul_pos hh₀ hτ
  have hN₀ : 0 < N := Nat.pos_of_ne_zero fun h ↦ by
    simp only [h, Nat.cast_zero, zero_mul] at hNτ
    linarith
  refine ⟨N, hN₀, h₀ * τ, hh, mul_lt_of_lt_one_right hh₀ hτ₁, hNτ,
    fun i ↦ a + (min i N : ℕ) * (h₀ * τ), fun i hi ↦ by simp only [min_eq_left hi], fun i ↦ ?_⟩
  have h₁ : ((min i N : ℕ) : K) ≤ N := Nat.cast_le.2 (min_le_right i N)
  have h₂ : (0 : K) ≤ (min i N : ℕ) := Nat.cast_nonneg _
  exact ⟨le_add_of_nonneg_right (mul_nonneg h₂ hh.le),
    by nlinarith [mul_le_mul_of_nonneg_right h₁ hh.le]⟩

end SymplecticGeometry

end
