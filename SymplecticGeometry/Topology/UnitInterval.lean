/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Order.Interval.Set.Union

/-!
# Cutting an arc into short arcs subordinate to an open cover

Let `γ : unitInterval → X` be continuous and injective, and let open sets `O i` cover its range.
This file shows that the range of `γ` is the union of finitely many compact connected sets, each
inside some `O i`, any two distinct ones meeting in a finite set
(`exists_finite_cover_range_unitInterval`).

The pieces are the images under `γ` of the intervals of a subdivision of `[0, 1]` subordinate to
the cover, which Mathlib's `exists_monotone_Icc_subset_open_cover_unitInterval` gives. Two of
them meet at most in the image of a common endpoint, since `γ` is injective.

The file also splits a point of `[0, 1]` into the two endpoints and the open interval
(`unitInterval.eq_zero_or_eq_one_or_mem_Ioo`).
-/

public section

open Set unitInterval

/-- A point of the unit interval is `0`, `1`, or lies in the open interval `(0, 1)`. -/
theorem unitInterval.eq_zero_or_eq_one_or_mem_Ioo (r : I) :
    r = 0 ∨ r = 1 ∨ (r : ℝ) ∈ Ioo 0 1 := by
  rcases eq_or_ne r 0 with h₀ | h₀
  · exact .inl h₀
  rcases eq_or_ne r 1 with h₁ | h₁
  · exact .inr (.inl h₁)
  exact .inr (.inr ⟨lt_of_le_of_ne r.property.1 fun h ↦ h₀ (Subtype.ext h.symm),
    lt_of_le_of_ne r.property.2 fun h ↦ h₁ (Subtype.ext h)⟩)

/-- **An arc cut into short arcs subordinate to an open cover**: if `γ : unitInterval → X` is
continuous and injective and open sets `O i` cover its range, that range is the union of a finite
set `P` of compact connected sets, each contained in some `O i`, any two distinct members of
which meet in a finite set. -/
theorem exists_finite_cover_range_unitInterval {X : Type*} [TopologicalSpace X]
    {γ : I → X} (hγ : Continuous γ) (hγ' : Function.Injective γ) {κ : Type*}
    {O : κ → Set X} (hO : ∀ i, IsOpen (O i)) (hγO : range γ ⊆ ⋃ i, O i) :
    ∃ P : Finset (Set X), (∀ A ∈ P, IsCompact A ∧ IsConnected A ∧ ∃ i, A ⊆ O i) ∧
      (P : Set (Set X)).Pairwise (fun A B ↦ (A ∩ B).Finite) ∧ ⋃₀ (P : Set (Set X)) = range γ := by
  classical
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i ↦ (hO i).preimage hγ) (fun s _ ↦ by simpa using hγO (mem_range_self s))
  let piece (k : Fin (N + 1)) : Set X := γ '' Icc (t k) (t (k + 1))
  have key {a b : ℕ} (hab : a < b) : Icc (t a) (t (a + 1)) ∩ Icc (t b) (t (b + 1)) ⊆ {t b} :=
    fun x hx ↦ le_antisymm (hx.1.2.trans (htm hab)) hx.2.1
  refine ⟨(finite_range piece).toFinset, ?_, ?_, ?_⟩
  · simp only [Finite.mem_toFinset, forall_mem_range]
    intro k
    obtain ⟨i, hi⟩ := hsub k
    exact ⟨isCompact_Icc.image hγ, (isConnected_Icc (htm (Nat.le_succ k))).image _
      hγ.continuousOn, i, image_subset_iff.2 hi⟩
  · rw [Finite.coe_toFinset]
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
    have hk : (k : ℕ) ≠ k' := fun h ↦ hne (by rw [Fin.ext h])
    dsimp only [piece]
    rw [← image_inter hγ']
    rcases lt_or_gt_of_ne hk with h | h
    · exact ((finite_singleton _).subset (key h)).image _
    · exact ((finite_singleton _).subset ((inter_comm _ _).subset.trans (key h))).image _
  · rw [Finite.coe_toFinset, sUnion_range]
    refine (iUnion_subset fun k ↦ image_subset_range _ _).antisymm ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨k, hk, hsk⟩ : ∃ k < N + 1, s ∈ Icc (t k) (t (k + 1)) := by
      rcases (le_one' : s ≤ 1).lt_or_eq with hs1 | rfl
      · obtain ⟨k, hk, hsk⟩ := mem_iUnion₂.1 (Ico_subset_biUnion_Ico N t
          (show s ∈ Ico (t 0) (t N) from ⟨ht0 ▸ nonneg', (hN N le_rfl).symm ▸ hs1⟩))
        exact ⟨k, by simp at hk; omega, Ico_subset_Icc_self hsk⟩
      · exact ⟨N, by omega, by rw [hN N le_rfl, hN (N + 1) N.le_succ]; exact ⟨le_rfl, le_rfl⟩⟩
    exact mem_iUnion.2 ⟨⟨k, hk⟩, s, by simpa [Nat.mod_eq_of_lt hk] using hsk, rfl⟩

end
