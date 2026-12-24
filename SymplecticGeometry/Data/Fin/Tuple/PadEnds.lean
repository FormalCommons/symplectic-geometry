/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Topology.Constructions

/-!
# Padding a tuple with zeros

`Fin.padEnds m τ : Fin n → α` is the `k`-tuple `τ` shifted by `m` places and padded with zeros:
its entry at `m + j` is `τ j`, and its other entries are `0`. For booleans `bs` and `be` with
`n = bs.toNat + k + be.toNat`, `Fin.padEnds bs.toNat τ` is `τ` with a `0` put first if `bs` and a
`0` put last if `be`.

The gluing of Morse trajectories through `n` boxes uses it to describe the box parameters of
the chains of a face of a corner cube: a box at an end of the trajectory has box parameter `0`.

## Main definitions

* `Fin.padEnds`: the `k`-tuple `τ` shifted by `m` places and padded with zeros.

## Main results

* `Fin.padEnds_natAdd`, `Fin.padEnds_zero`, `Fin.padEnds_last`: the coordinates of
  `Fin.padEnds bs.toNat τ`.
* `Fin.padEnds_injective`, `Fin.continuous_padEnds`.
* `Fin.padEnds_image_univ_pi`: for `n + 1 = bs.toNat + k + be.toNat`, the image under
  `Fin.padEnds bs.toNat` of the box `univ.pi fun _ ↦ s`, with `0 ∈ s`, is the set of tuples of
  that box whose first entry vanishes if `bs` and whose last entry vanishes if `be`.
-/

public section

open Set

namespace Fin

variable {α : Type*} [Zero α] {n k : ℕ}

/-- The `k`-tuple `τ` shifted by `m` places and padded with zeros: the `n`-tuple whose entry at
`m + j` is `τ j`, for `j < k`, and whose other entries are `0`. For
`n = bs.toNat + k + be.toNat` and `m = bs.toNat`, this is `τ` with a `0` put first if `bs` and a
`0` put last if `be`. -/
def padEnds (m : ℕ) (τ : Fin k → α) : Fin n → α :=
  fun i ↦ if hi : m ≤ i ∧ (i : ℕ) < m + k then τ ⟨i - m, by omega⟩ else 0

theorem padEnds_def (m : ℕ) (τ : Fin k → α) (i : Fin n) :
    padEnds m τ i = if hi : m ≤ i ∧ (i : ℕ) < m + k then τ ⟨i - m, by omega⟩ else 0 :=
  (rfl)

/-- The entry of `Fin.padEnds m τ` at `m + j` is `τ j`. -/
@[simp]
theorem padEnds_natAdd (m : ℕ) (τ : Fin k → α) (j : Fin k) (h : m + k ≤ n) :
    padEnds m τ (⟨m + j, by omega⟩ : Fin n) = τ j := by
  simp [padEnds_def]

/-- The entries of `Fin.padEnds m τ` before `m` vanish. -/
theorem padEnds_of_lt (m : ℕ) (τ : Fin k → α) {i : Fin n} (hi : (i : ℕ) < m) :
    padEnds m τ i = 0 := by
  rw [padEnds_def, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- The entries of `Fin.padEnds m τ` from `m + k` on vanish. -/
theorem padEnds_of_le (m : ℕ) (τ : Fin k → α) {i : Fin n} (hi : m + k ≤ i) :
    padEnds m τ i = 0 := by
  rw [padEnds_def, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- The first entry of `Fin.padEnds bs.toNat τ` vanishes if `bs`. -/
theorem padEnds_zero {bs : Bool} (hbs : bs = true) (τ : Fin k → α) :
    padEnds bs.toNat τ (0 : Fin (n + 1)) = 0 :=
  padEnds_of_lt _ τ (by simp [hbs])

/-- The last entry of `Fin.padEnds bs.toNat τ` vanishes if `be` and
`n + 1 = bs.toNat + k + be.toNat`. -/
theorem padEnds_last (bs : Bool) {be : Bool} (hbe : be = true)
    (h : n + 1 = bs.toNat + k + be.toNat) (τ : Fin k → α) :
    padEnds bs.toNat τ (Fin.last n) = 0 :=
  padEnds_of_le _ τ (by simp only [hbe, Bool.toNat_true, val_last] at h ⊢; omega)

/-- For `n + 1 = bs.toNat + k + be.toNat`, an index `i : Fin (n + 1)` is `bs.toNat + j` for some
`j : Fin k`, or the first index when `bs`, or the last index when `be`. -/
theorem eq_natAdd_or_eq_zero_or_eq_last (bs be : Bool) (h : n + 1 = bs.toNat + k + be.toNat)
    (i : Fin (n + 1)) :
    (∃ j : Fin k, i = ⟨bs.toNat + j, by omega⟩) ∨ (bs = true ∧ i = 0) ∨
      (be = true ∧ i = Fin.last n) := by
  by_cases hi : bs.toNat ≤ i ∧ (i : ℕ) < bs.toNat + k
  · exact Or.inl ⟨⟨i - bs.toNat, by omega⟩, Fin.ext (by simp only; omega)⟩
  · right
    have hi' : (bs = true ∧ (i : ℕ) = 0) ∨ (be = true ∧ (i : ℕ) = n) := by
      have := i.isLt
      cases bs <;> cases be <;> simp only [Bool.toNat_false, Bool.toNat_true] at h hi
      · omega
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · by_cases hi0 : (i : ℕ) = 0
        · exact Or.inl ⟨rfl, hi0⟩
        · exact Or.inr ⟨rfl, by omega⟩
    rcases hi' with ⟨hb, hi0⟩ | ⟨hb, hil⟩
    · exact Or.inl ⟨hb, Fin.ext hi0⟩
    · exact Or.inr ⟨hb, Fin.ext hil⟩

theorem padEnds_injective (m : ℕ) (h : m + k ≤ n) :
    Function.Injective (padEnds (α := α) (n := n) m : (Fin k → α) → Fin n → α) :=
  fun τ τ' hττ' ↦ funext fun j ↦ by
    simpa [padEnds_natAdd _ _ _ h] using congrFun hττ' ⟨m + j, by omega⟩

theorem continuous_padEnds [TopologicalSpace α] (m : ℕ) :
    Continuous (padEnds (α := α) (n := n) m : (Fin k → α) → Fin n → α) := by
  refine continuous_pi fun i ↦ ?_
  simp only [padEnds_def]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- **The image of a box under `Fin.padEnds`.** For `n + 1 = bs.toNat + k + be.toNat` and a set
`s ∋ 0`, the tuples `Fin.padEnds bs.toNat τ` with `τ` in the box `univ.pi fun _ ↦ s` are the
tuples of the box `univ.pi fun _ ↦ s` whose first entry vanishes if `bs` and whose last entry
vanishes if `be`. -/
theorem padEnds_image_univ_pi (bs be : Bool) (h : n + 1 = bs.toNat + k + be.toNat) {s : Set α}
    (hs : 0 ∈ s) :
    padEnds bs.toNat '' univ.pi (fun _ : Fin k ↦ s) =
      {τ : Fin (n + 1) → α | τ ∈ univ.pi (fun _ ↦ s) ∧ (bs = true → τ 0 = 0) ∧
        (be = true → τ (Fin.last n) = 0)} := by
  have hk : bs.toNat + k ≤ n + 1 := by omega
  ext τ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨fun i _ ↦ ?_, fun hbs ↦ padEnds_zero hbs τ, fun hbe ↦ padEnds_last bs hbe h τ⟩
    rcases eq_natAdd_or_eq_zero_or_eq_last bs be h i with ⟨j, rfl⟩ | ⟨hbs, rfl⟩ | ⟨hbe, rfl⟩
    · rw [padEnds_natAdd _ _ _ hk]
      exact hτ j (mem_univ j)
    · rwa [padEnds_zero hbs]
    · rwa [padEnds_last bs hbe h]
  · rintro ⟨hτ, hτ0, hτl⟩
    refine ⟨fun j ↦ τ ⟨bs.toNat + j, by omega⟩, fun j _ ↦ hτ _ (mem_univ _), funext fun i ↦ ?_⟩
    rcases eq_natAdd_or_eq_zero_or_eq_last bs be h i with ⟨j, rfl⟩ | ⟨hbs, rfl⟩ | ⟨hbe, rfl⟩
    · rw [padEnds_natAdd _ _ _ hk]
    · rw [padEnds_zero hbs, hτ0 hbs]
    · rw [padEnds_last bs hbe h, hτl hbe]

end Fin

end
