/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Constructions
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Padding a tuple with zeros

For `h : m + k ≤ n`, `Fin.padEnds h τ : Fin n → α` is the `k`-tuple `τ` shifted by `m` places
and padded with zeros: it is `Function.extend` of `τ` by `0` along the shift
`j ↦ Fin.castLE h (Fin.natAdd m j)`, so its entry at `m + j` is `τ j` and its other entries
are `0`. For booleans `bs` and `be` with `n = bs.toNat + k + be.toNat` and `m = bs.toNat`, it is
`τ` with a `0` put first if `bs` and a `0` put last if `be`.

The gluing of Morse trajectories through `n` boxes uses it to describe the box parameters of
the chains of a face of a corner cube: a box at an end of the trajectory has box parameter `0`.

## Main definitions

* `Fin.padEnds`: the `k`-tuple `τ` shifted by `m` places and padded with zeros.

## Main results

* `Fin.padEnds_natAdd`, `Fin.padEnds_apply_zero`, `Fin.padEnds_apply_last`: the coordinates of
  `Fin.padEnds h τ`.
* `Fin.padEnds_zero`, `Fin.padEnds_injective`, `Fin.continuous_padEnds`.
* `Fin.padEnds_mem_univ_pi`: padding keeps the box `univ.pi fun _ ↦ s` when `0 ∈ s`.
* `Fin.padEnds_image_univ_pi`: for `n + 1 = bs.toNat + k + be.toNat`, the image under
  `Fin.padEnds` of the box `univ.pi fun _ ↦ s`, with `0 ∈ s`, is the set of tuples of that box
  whose first entry vanishes if `bs` and whose last entry vanishes if `be`.
-/

public section

open Set Function

namespace Fin

variable {α : Type*} [Zero α] {m n k : ℕ}

/-- The `k`-tuple `τ` shifted by `m` places and padded with zeros: `Function.extend` of `τ` by
`0` along the shift `j ↦ Fin.castLE h (Fin.natAdd m j)` of `Fin k` into `Fin n`. For
`n = bs.toNat + k + be.toNat` and `m = bs.toNat`, this is `τ` with a `0` put first if `bs` and a
`0` put last if `be`. -/
noncomputable def padEnds (h : m + k ≤ n) (τ : Fin k → α) : Fin n → α :=
  extend ((natAddEmb m).trans (castLEEmb h)) τ 0

theorem padEnds_def (h : m + k ≤ n) (τ : Fin k → α) :
    padEnds h τ = extend ((natAddEmb m).trans (castLEEmb h)) τ 0 :=
  (rfl)

/-- The entry of `Fin.padEnds h τ` at `m + j` is `τ j`. -/
@[simp]
theorem padEnds_natAdd (h : m + k ≤ n) (τ : Fin k → α) (j : Fin k) :
    padEnds h τ (castLE h (natAdd m j)) = τ j := by
  rw [padEnds_def]
  exact ((natAddEmb m).trans (castLEEmb h)).injective.extend_apply τ 0 j

/-- The entries of `Fin.padEnds h τ` at indices outside `[m, m + k)` vanish. -/
theorem padEnds_apply_of_notMem_Ico {h : m + k ≤ n} (τ : Fin k → α) {i : Fin n}
    (hi : (i : ℕ) ∉ Ico m (m + k)) : padEnds h τ i = 0 := by
  rw [padEnds_def, extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hi (by simp [← hj]),
    Pi.zero_apply]

/-- Padding the zero tuple gives the zero tuple. -/
@[simp]
theorem padEnds_zero (h : m + k ≤ n) : padEnds h (0 : Fin k → α) = 0 := by
  rw [padEnds_def, extend_zero]

/-- The first entry of `Fin.padEnds h τ` vanishes if `0 < m`. -/
theorem padEnds_apply_zero {h : m + k ≤ n + 1} (hm : 0 < m) (τ : Fin k → α) :
    padEnds h τ 0 = 0 :=
  padEnds_apply_of_notMem_Ico τ (by simp only [val_zero, mem_Ico]; omega)

/-- The last entry of `Fin.padEnds h τ` vanishes if `m + k ≤ n`. -/
theorem padEnds_apply_last {h : m + k ≤ n + 1} (hn : m + k ≤ n) (τ : Fin k → α) :
    padEnds h τ (last n) = 0 :=
  padEnds_apply_of_notMem_Ico τ (by simp only [val_last, mem_Ico]; omega)

/-- For `n + 1 = bs.toNat + k + be.toNat`, an index `i : Fin (n + 1)` is `bs.toNat + j` for some
`j : Fin k`, or the first index when `bs`, or the last index when `be`. -/
theorem eq_natAdd_or_eq_zero_or_eq_last {bs be : Bool} (h : n + 1 = bs.toNat + k + be.toNat)
    (i : Fin (n + 1)) :
    (∃ j : Fin k, i = castLE (Nat.le.intro h.symm) (natAdd bs.toNat j)) ∨ (bs = true ∧ i = 0) ∨
      (be = true ∧ i = last n) := by
  by_cases hi : bs.toNat ≤ i ∧ (i : ℕ) < bs.toNat + k
  · exact Or.inl ⟨⟨i - bs.toNat, by omega⟩, Fin.ext (by simp only [val_castLE, val_natAdd]; omega)⟩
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

/-- Padding is injective: `τ` is read off at the shifted indices. -/
theorem padEnds_injective (h : m + k ≤ n) :
    Injective (padEnds (α := α) h) := fun τ τ' hττ' ↦
  extend_injective ((natAddEmb m).trans (castLEEmb h)).injective (0 : Fin n → α)
    (by simpa only [padEnds_def] using hττ')

/-- Padding is continuous: each entry is an entry of `τ` or the constant `0`. -/
theorem continuous_padEnds [TopologicalSpace α] (h : m + k ≤ n) :
    Continuous (padEnds (α := α) h) := by
  refine continuous_pi fun i ↦ ?_
  simp only [padEnds_def, extend_def]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- Padding keeps a box that contains `0`: if `0 ∈ s` and every entry of `τ` lies in `s`, then
every entry of `Fin.padEnds h τ` lies in `s`. -/
theorem padEnds_mem_univ_pi (h : m + k ≤ n) {s : Set α} (hs : 0 ∈ s) {τ : Fin k → α}
    (hτ : τ ∈ univ.pi fun _ ↦ s) : padEnds h τ ∈ univ.pi fun _ ↦ s := by
  intro i _
  simp only [padEnds_def, extend_def]
  split_ifs
  · exact hτ _ (mem_univ _)
  · exact hs

/-- **The image of a box under `Fin.padEnds`.** For `n + 1 = bs.toNat + k + be.toNat` and a set
`s ∋ 0`, the tuples `Fin.padEnds _ τ` with `τ` in the box `univ.pi fun _ ↦ s` are the tuples of
the box `univ.pi fun _ ↦ s` whose first entry vanishes if `bs` and whose last entry vanishes if
`be`. -/
theorem padEnds_image_univ_pi {bs be : Bool} (h : n + 1 = bs.toNat + k + be.toNat) {s : Set α}
    (hs : 0 ∈ s) :
    padEnds (Nat.le.intro h.symm) '' univ.pi (fun _ : Fin k ↦ s) =
      {τ : Fin (n + 1) → α | τ ∈ univ.pi (fun _ ↦ s) ∧ (bs = true → τ 0 = 0) ∧
        (be = true → τ (last n) = 0)} := by
  have hz : bs = true → ∀ τ : Fin k → α, padEnds (Nat.le.intro h.symm) τ 0 = 0 := fun hbs τ ↦
    padEnds_apply_zero (by simp [hbs]) τ
  have hl : be = true → ∀ τ : Fin k → α, padEnds (Nat.le.intro h.symm) τ (last n) = 0 :=
    fun hbe τ ↦ padEnds_apply_last (by simp only [hbe, Bool.toNat_true] at h; omega) τ
  ext τ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨padEnds_mem_univ_pi _ hs hτ, fun hbs ↦ hz hbs τ, fun hbe ↦ hl hbe τ⟩
  · rintro ⟨hτ, hτ0, hτl⟩
    refine ⟨fun j ↦ τ (castLE (Nat.le.intro h.symm) (natAdd bs.toNat j)),
      fun j _ ↦ hτ _ (mem_univ _), funext fun i ↦ ?_⟩
    rcases eq_natAdd_or_eq_zero_or_eq_last h i with ⟨j, rfl⟩ | ⟨hbs, rfl⟩ | ⟨hbe, rfl⟩
    · rw [padEnds_natAdd]
    · rw [hz hbs, hτ0 hbs]
    · rw [hl hbe, hτl hbe]

end Fin

end
