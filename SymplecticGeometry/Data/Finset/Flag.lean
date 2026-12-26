/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max

/-!
# Strictly decreasing sequences of finite sets as flags of final segments

On a finite type with `n + 1` elements, a strictly decreasing sequence of `n + 1` finite sets
whose last term is nonempty drops exactly one element at each step, so it is the sequence of the
images of the final segments `{k, …, n}` of `Fin (n + 1)` under an equivalence.

## Main results

* `Finset.exists_equiv_map_Ici_eq_of_strictAnti`: such a sequence is
  `k ↦ (Finset.Ici k).map e` for an equivalence `e : Fin (n + 1) ≃ α`.
-/

public section

namespace Finset

/-- **A strictly decreasing sequence of subsets is a flag of final segments.** On a finite type
`α` with `n + 1` elements, a strictly decreasing sequence `F 0 ⊃ F 1 ⊃ ⋯ ⊃ F n` of finite sets
whose last term is nonempty is the sequence of the images of the final segments `{k, …, n}` of
`Fin (n + 1)` under an equivalence `e : Fin (n + 1) ≃ α`. -/
theorem exists_equiv_map_Ici_eq_of_strictAnti {α : Type*} [Fintype α] {n : ℕ}
    (hα : Fintype.card α = n + 1) {F : Fin (n + 1) → Finset α} (hF : StrictAnti F)
    (hne : (F (Fin.last n)).Nonempty) :
    ∃ e : Fin (n + 1) ≃ α, ∀ k, F k = (Ici k).map e.toEmbedding := by
  classical
  -- The cardinalities are strictly decreasing, so the first set has all `n + 1` elements.
  have hc : StrictAnti fun k => (F k).card := card_strictMono.comp_strictAnti hF
  have hlast := card_pos.mpr hne
  have hle : n + 1 ≤ (F 0).card + 1 - (F (Fin.last n)).card := by
    have := card_le_card_of_injOn (fun k => (F k).card) (s := univ)
      (t := Icc (F (Fin.last n)).card (F 0).card)
      (fun k _ => mem_Icc.mpr ⟨hc.antitone (Fin.le_last k), hc.antitone (Fin.zero_le k)⟩)
      hc.injective.injOn
    rwa [card_univ, Fintype.card_fin, Nat.card_Icc] at this
  have h0 : F 0 = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (by omega))
  -- Each element lies in the sets of an initial segment of indices, ending at `g a`.
  have hne' : ∀ a, (univ.filter fun k : Fin (n + 1) => a ∈ F k).Nonempty := fun a =>
    ⟨0, mem_filter.mpr ⟨mem_univ _, h0 ▸ mem_univ a⟩⟩
  let g : α → Fin (n + 1) := fun a => (univ.filter fun k : Fin (n + 1) => a ∈ F k).max' (hne' a)
  have hg : ∀ a k, a ∈ F k ↔ k ≤ g a := fun a k =>
    ⟨fun h => le_max' (univ.filter fun k : Fin (n + 1) => a ∈ F k) k
      (mem_filter.mpr ⟨mem_univ _, h⟩), fun h =>
      hF.antitone h (mem_filter.mp (max'_mem _ (hne' a))).2⟩
  have hsurj : Function.Surjective g := by
    intro m
    rcases eq_or_ne m (Fin.last n) with rfl | hm
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a, le_antisymm (Fin.le_last _) ((hg a _).mp ha)⟩
    · have hm' : m.val + 1 < n + 1 := by
        have := Fin.val_lt_last hm
        omega
      obtain ⟨a, ha, ha'⟩ := exists_of_ssubset (hF (show m < ⟨m.val + 1, hm'⟩ from
        Fin.lt_def.mpr (Nat.lt_succ_self _)))
      refine ⟨a, le_antisymm ?_ ((hg a m).mp ha)⟩
      by_contra h
      have := Fin.lt_def.mp (not_le.mp h)
      exact ha' ((hg a _).mpr (Fin.le_def.mpr (show m.val + 1 ≤ (g a).val by omega)))
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp [hα]⟩
  refine ⟨(Equiv.ofBijective g hbij).symm, fun k => ext fun a => ?_⟩
  rw [mem_map_equiv, Equiv.symm_symm, Equiv.ofBijective_apply, mem_Ici, hg]

end Finset

end
