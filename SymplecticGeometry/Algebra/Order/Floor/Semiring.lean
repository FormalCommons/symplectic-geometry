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
# The cells of a uniform mesh, and induction in steps of bounded length

A supplement to `Mathlib.Algebra.Order.Floor.Semiring`: in a linearly ordered field with a floor,
the closed intervals `[a + j h, a + (j + 1) h]`, `j < N`, of the mesh of step `h > 0` cover
`[a, a + N h]` (`SymplecticGeometry.exists_lt_mem_Icc_add_mul`): this is Tau Ceti's
`TauCeti.mem_Icc_min_sub_one_natFloor_div`, applied to `x - a` on `[0, N h]` with `N` cells, and
the cell has index `min (N - 1) ⌊(x - a) / h⌋₊`. For `a < b`, `[a, b]`
has such a mesh with cells as small as wanted (`SymplecticGeometry.exists_mesh_Icc`).
Its number of cells and its step come from Tau Ceti's `TauCeti.exists_eq_natCast_mul_of_pos`,
which writes `(b - a) / h₀` as `N τ` with `0 < τ < 1`.

In the same setting, for `h > 0`, a property that holds at `0`, and passes from `u ≥ 0` to
`v + u` for each `v ∈ (0, h]` with `u + v ≤ t`, holds on all of `[0, t]`
(`SymplecticGeometry.forall_mem_Icc_of_step`). The proof is an induction on `⌈u / h⌉₊`, and all
it uses of the ceiling is an `n : ℕ` with `u ≤ n h`: the order needs only to be archimedean. A
floor on an ordered ring does not make it so, since steps of an infinitesimal length never reach
`1` in a non-archimedean ring with a floor; in a field, the ceiling of `u / h` gives such an `n`
(compare Mathlib's `FloorRing.archimedean`).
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

/-- **Induction on `[0, t]` in steps of length at most `h`.** In a linearly ordered field with a
floor, let `h > 0`. If `P 0` holds, and `P u` implies `P (v + u)` whenever `0 ≤ u`, `0 < v ≤ h`
and `u + v ≤ t`, then `P u` holds for every `u ∈ [0, t]`. -/
theorem forall_mem_Icc_of_step {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] {t h : K} {P : K → Prop} (hh : 0 < h) (h0 : P 0)
    (hstep : ∀ u ≥ (0 : K), ∀ v ∈ Ioc (0 : K) h, u + v ≤ t → P u → P (v + u)) :
    ∀ u ∈ Icc 0 t, P u := by
  -- By induction on `n`, `P u` holds at every `u ∈ [0, t]` with `u ≤ n h`.
  suffices H : ∀ n : ℕ, ∀ u ∈ Icc 0 t, u ≤ n * h → P u from
    fun u hu ↦ H ⌈u / h⌉₊ u hu ((div_le_iff₀ hh).1 (Nat.le_ceil _))
  intro n
  induction n with
  | zero =>
    rintro u ⟨hu0, -⟩ hu
    obtain rfl : u = 0 := le_antisymm (by simpa using hu) hu0
    exact h0
  | succ n ih =>
    rintro u ⟨hu0, hut⟩ hu
    rcases le_or_gt u (n * h) with hun | hnu
    · exact ih u ⟨hu0, hut⟩ hun
    · have hnh : (0 : K) ≤ n * h := mul_nonneg n.cast_nonneg hh.le
      have hv : u - n * h ∈ Ioc (0 : K) h :=
        ⟨sub_pos.2 hnu, sub_le_iff_le_add'.2 (by push_cast at hu; linarith)⟩
      have := hstep _ hnh (u - n * h) hv (by rwa [add_sub_cancel])
        (ih _ ⟨hnh, hnu.le.trans hut⟩ le_rfl)
      rwa [sub_add_cancel] at this

end SymplecticGeometry

end
