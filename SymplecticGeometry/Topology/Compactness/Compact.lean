/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.Compactness.Compact

/-!
# Compact subsets: the tube lemma and the gluing of local bounds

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

A compact set `s` that is Hausdorff in the subspace topology is a compact Hausdorff space, so
it is locally compact: every neighbourhood of a point `x ∈ s` within `s` contains a compact
neighbourhood of `x` within `s` (`IsCompact.exists_isCompact_mem_nhdsWithin_subset`). The ambient
space need not be Hausdorff.

## Main results

* `IsCompact.isOpen_setOfPred_forall_prodMk_mem`: the set of parameters whose slice over a
  compact set lies in a given open set of the product is open.
* `IsCompact.exists_isOpen_forall_of_forall_exists_isOpen`: local uniform bounds near the points
  of a compact set glue to a uniform bound on an open neighbourhood of it.
* `IsCompact.exists_isCompact_mem_nhdsWithin_subset`: in a compact set that is Hausdorff as a
  subspace, every neighbourhood within it of a point contains a compact one.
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

/-- **Compact neighbourhoods within a compact Hausdorff subspace.** Let `s` be a compact set that
is Hausdorff in the subspace topology, and `U` a neighbourhood of `x ∈ s` within `s`. Then `U`
contains a compact set `W ⊆ s` that is a neighbourhood of `x` within `s`. -/
theorem IsCompact.exists_isCompact_mem_nhdsWithin_subset {s U : Set X} (hs : IsCompact s)
    [T2Space s] {x : X} (hx : x ∈ s) (hU : U ∈ 𝓝[s] x) :
    ∃ W ⊆ U, IsCompact W ∧ W ⊆ s ∧ W ∈ 𝓝[s] x := by
  have := isCompact_iff_compactSpace.1 hs
  obtain ⟨W, hW, hWU, hWc⟩ :=
    local_compact_nhds (x := (⟨x, hx⟩ : s)) (preimage_coe_mem_nhds_subtype.2 hU)
  exact ⟨Subtype.val '' W, image_subset_iff.2 hWU, hWc.image continuous_subtypeVal,
    Subtype.coe_image_subset _ _, mem_nhds_subtype_iff_nhdsWithin.1 hW⟩

end
