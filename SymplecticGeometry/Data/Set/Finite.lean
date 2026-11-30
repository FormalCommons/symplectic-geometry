/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Choosing parameters that give pairwise distinct values off a finite set

Supplements to `Mathlib/Data/Set/Finite/Basic.lean`.

## Main results

* `Set.Infinite.exists_injOn_apply_notMem`: given finitely many maps `g a`, each injective on an
  infinite set `T`, and a finite set `F`, one can choose a parameter `c a ∈ T` for each `a` so
  that the values `g a (c a)` avoid `F` and are pairwise distinct. The parameters are chosen one
  after another, by induction on the finite index set: at each step only finitely many points of
  `T` are excluded.
-/

public section

namespace Set

/-- For finitely many maps `g a`, `a ∈ S`, each injective on an infinite set `T`, and a finite set
`F`, there are parameters `c a ∈ T` such that the values `g a (c a)` lie outside `F` and are
pairwise distinct. -/
theorem Infinite.exists_injOn_apply_notMem {κ α β : Type*} {T : Set α} (hT : T.Infinite)
    (S : Finset κ) {g : κ → α → β} (hg : ∀ a ∈ S, InjOn (g a) T) {F : Set β} (hF : F.Finite) :
    ∃ c : κ → α, (∀ a ∈ S, c a ∈ T) ∧ (∀ a ∈ S, g a (c a) ∉ F) ∧
      InjOn (fun a ↦ g a (c a)) S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x, -⟩ := hT.nonempty
    exact ⟨fun _ ↦ x, by simp, by simp, by simp⟩
  | insert b S hb ih =>
    obtain ⟨c, hcT, hcF, hcinj⟩ := ih fun a ha ↦ hg a (Finset.mem_insert_of_mem ha)
    set G := F ∪ (fun a ↦ g a (c a)) '' S
    have hG : {x ∈ T | g b x ∈ G}.Finite :=
      Finite.of_finite_image ((hF.union ((S.finite_toSet).image _)).subset
        (image_subset_iff.2 fun _ hx ↦ hx.2))
        ((hg b (Finset.mem_insert_self b S)).mono fun _ hx ↦ hx.1)
    obtain ⟨x, hxT, hxG⟩ := hT.exists_notMem_finite hG
    have hxG' : g b x ∉ G := fun h ↦ hxG ⟨hxT, h⟩
    have hS : ∀ a ∈ S, Function.update c b x a = c a := fun a ha ↦
      Function.update_of_ne (ne_of_mem_of_not_mem ha hb) _ _
    refine ⟨Function.update c b x, fun a ha ↦ ?_, fun a ha ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · simpa using hxT
      · simpa [hS a ha] using hcT a ha
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · simpa using fun h ↦ hxG' (Or.inl h)
      · simpa [hS a ha] using hcF a ha
    · rw [Finset.coe_insert, injOn_insert (by exact_mod_cast hb)]
      refine ⟨hcinj.congr fun a ha ↦ by simp only [hS a ha], ?_⟩
      rintro ⟨a, ha, h⟩
      refine hxG' (Or.inr ⟨a, ha, ?_⟩)
      simpa [hS a ha] using h

end Set

end
