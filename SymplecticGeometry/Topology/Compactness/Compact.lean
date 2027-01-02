/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Topology.Compactness.Compact

/-!
# Compact subsets: the tube lemma, the gluing of local bounds, and counting along a cover

For an open set `W ⊆ Λ × X` and a compact set `T ⊆ X`, the parameters `l` with
`(l, x) ∈ W` for every `x ∈ T` form an open subset of `Λ`
(`IsCompact.isOpen_setOfPred_forall_prodMk_mem`). This is Mathlib's
`IsCompact.eventually_forall_of_forall_eventually` applied to the membership in `W`.

Tau Ceti's `TauCeti.isOpen_forall_prodMk_mem` proves the same statement with the points `x`
ranging over a continuous image of a compact space. The lemma here restates it for a compact
subset, and its proof follows the proof of that lemma.

Suppose that near each point of a compact set `K` some bound `ε > 0` works for a family of
pointwise conditions that get weaker as `ε` grows. Then one open `V ⊇ K` and one `ε > 0` work on
all of `V` (`IsCompact.exists_isOpen_forall_of_forall_exists_isOpen`). The proof applies Tau
Ceti's `IsCompact.exists_forall_of_forall_exists_eventually` to the bounds `ε > 0`, ordered by
`≥`, and takes for `V` the union of the neighbourhoods it gives.

A finite subset of a compact set `K` that has at most `B` points in each of a family of
neighbourhoods `U x` of the points `x ∈ K` has at most `N * B` points, where `N` depends only on
`K` and `U` (`IsCompact.exists_forall_card_le_mul`): `N` is the size of a finite subcover.

## Main results

* `IsCompact.isOpen_setOfPred_forall_prodMk_mem`: the set of parameters whose slice over a
  compact set lies in a given open set of the product is open.
* `IsCompact.exists_isOpen_forall_of_forall_exists_isOpen`: local uniform bounds near the points
  of a compact set glue to a uniform bound on an open neighbourhood of it.
* `IsCompact.exists_forall_card_le_mul`: a bound on the number of points of a finite set in each
  neighbourhood of a family along a compact set gives a bound on its size.
-/

public section

open Set Topology

variable {Λ X : Type*} [TopologicalSpace Λ] [TopologicalSpace X]

/-- For a compact `T ⊆ X` and an open `W ⊆ Λ × X`, the set of `l : Λ` with `(l, x) ∈ W` for
every `x ∈ T` is open. -/
theorem IsCompact.isOpen_setOfPred_forall_prodMk_mem {T : Set X} (hT : IsCompact T)
    {W : Set (Λ × X)} (hW : IsOpen W) : IsOpen {l | ∀ x ∈ T, (l, x) ∈ W} :=
  isOpen_iff_eventually.2 fun _ hl ↦ hT.eventually_forall_of_forall_eventually
    (P := fun l x ↦ (l, x) ∈ W) fun x hx ↦ hW.mem_nhds (hl x hx)

/-- **Gluing local uniform bounds along a compact set.** Let `A x ε i` be a condition on an index
`i` at a point `x` that gets weaker as `ε` grows, and `C x i` a conclusion at `x`. Suppose each
point of a compact set `K` has an open neighbourhood `W` and some `ε > 0` such that every `i`
satisfying `A · ε i` on `W` satisfies `C · i` on `W`. Then there are one open `V ⊇ K` and one
`ε > 0` such that every `i` satisfying `A · ε i` on `V` satisfies `C · i` on `V`. -/
theorem IsCompact.exists_isOpen_forall_of_forall_exists_isOpen {α ι : Type*} [LinearOrder α]
    [Zero α] [NoMaxOrder α] {K : Set X} (hK : IsCompact K) {A : X → α → ι → Prop}
    {C : X → ι → Prop} (hA : ∀ x i ⦃ε ε' : α⦄, ε ≤ ε' → A x ε i → A x ε' i)
    (h : ∀ y ∈ K, ∃ W, IsOpen W ∧ y ∈ W ∧ ∃ ε > 0,
      ∀ i, (∀ x ∈ W, A x ε i) → ∀ x ∈ W, C x i) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ ε > 0, ∀ i, (∀ x ∈ V, A x ε i) → ∀ x ∈ V, C x i := by
  have : Nonempty (Ioi (0 : α)) := (exists_gt (0 : α)).elim fun ε hε ↦ ⟨⟨ε, hε⟩⟩
  obtain ⟨⟨ε, hε⟩, H⟩ := hK.exists_forall_of_forall_exists_eventually
    (α := Ioi (0 : α)) (r := (· ≥ ·))
    (p := fun ε y ↦ ∃ W, IsOpen W ∧ y ∈ W ∧ ∀ i, (∀ x ∈ W, A x (ε : α) i) → ∀ x ∈ W, C x i)
    (fun _ _ hab _ ⟨W, hW, hyW, H⟩ ↦
      ⟨W, hW, hyW, fun i hi ↦ H i fun x hx ↦ hA x i hab (hi x hx)⟩)
    fun y hy ↦ by
      obtain ⟨W, hW, hyW, ε, hε, H⟩ := h y hy
      exact ⟨⟨ε, hε⟩, Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hyW))
        fun _ hz ↦ ⟨W, hW, hz, H⟩⟩
  choose! W hW hyW HW using H
  refine ⟨⋃ y ∈ K, W y, isOpen_biUnion hW, fun y hy ↦ mem_biUnion hy (hyW y hy), ε, hε,
    fun i hi x hx ↦ ?_⟩
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 hx
  exact HW y hy i (fun z hz ↦ hi z (mem_biUnion hy hz)) x hx

/-- **Counting the points of a finite set along a compact set.** Let `U x` be a neighbourhood of
each point `x` of a compact set `K`. There is `N : ℕ` such that every finite subset `S` of `K`
with at most `B` points in each `U x`, `x ∈ K`, has at most `N * B` points. -/
theorem IsCompact.exists_forall_card_le_mul {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {K : Set X} (hK : IsCompact K) {U : X → Set X}
    [∀ x, DecidablePred (· ∈ U x)] (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ (S : Finset X) (B : R), (S : Set X) ⊆ K →
      (∀ x ∈ K, ((S.filter (· ∈ U x)).card : R) ≤ B) → (S.card : R) ≤ N * B := by
  classical
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover U hU
  refine ⟨t.card, fun S B hSK hB ↦ ?_⟩
  have hS : S ⊆ t.biUnion fun x ↦ S.filter (· ∈ U x) := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKt (hSK hy))
    exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨hy, hyx⟩⟩
  calc (S.card : R) ≤ ∑ x ∈ t, ((S.filter (· ∈ U x)).card : R) := by
        rw [← Nat.cast_sum]
        exact Nat.mono_cast ((Finset.card_le_card hS).trans Finset.card_biUnion_le)
    _ ≤ ∑ _x ∈ t, B := Finset.sum_le_sum fun x hx ↦ hB x (htK x hx)
    _ = t.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

end
