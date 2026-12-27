/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Separation.Regular

/-!
# Neighbourhoods in regular spaces

In a regular `T₁` space, a family `p : ι → X` of distinct points, indexed by a finite type,
has open neighbourhoods `N k` of the points `p k` whose closures contain no other point of the
family and lie in given neighbourhoods `P k` of the points, and whose product lies in a given
neighbourhood of `p` in `ι → X`.

For a continuous section `s` of a continuous map `π : X → B` to a regular space, the points near
the image of `s` that lie over points near `b` are near `s b`.

## Main results

* `exists_isOpen_nhds_pi_separating`: such neighbourhoods exist.
* `nhdsSet_range_inf_comap_nhds_le`: the statement on sections.
-/

public section

open Filter Set Topology

/-- In a regular `T₁` space, for a family `p` of distinct points indexed by a finite type, a
neighbourhood `S` of `p` in the product and neighbourhoods `P k` of the points `p k`, there are
open sets `N k` containing `p k`, whose closures lie in `P k` and contain no `p j` with `j ≠ k`,
such that the product of the sets `N k` lies in `S`. -/
theorem exists_isOpen_nhds_pi_separating {ι X : Type*} [Finite ι] [TopologicalSpace X]
    [RegularSpace X] [T1Space X] {p : ι → X} (hp : Function.Injective p)
    {S : Set (ι → X)} (hS : S ∈ 𝓝 p) {P : ι → Set X} (hP : ∀ k, P k ∈ 𝓝 (p k)) :
    ∃ N : ι → Set X, (∀ k, IsOpen (N k)) ∧ (∀ k, p k ∈ N k) ∧
      (∀ j k, j ≠ k → p j ∉ closure (N k)) ∧ (∀ k, closure (N k) ⊆ P k) ∧
      univ.pi N ⊆ S := by
  rw [nhds_pi, mem_pi'] at hS
  obtain ⟨_, t, ht, hst⟩ := hS
  have hO (k : ι) : (t k ∩ {z | ∀ j, j ≠ k → z ≠ p j}) ∩ P k ∈ 𝓝 (p k) := by
    refine inter_mem (inter_mem (ht k) (eventually_all.2 fun j ↦ ?_)) (hP k)
    by_cases hjk : j = k
    · exact .of_forall fun _ h ↦ (h hjk).elim
    · filter_upwards [compl_singleton_mem_nhds fun h ↦ hjk (hp h).symm] with z hz _
      exact hz
  choose C hC hCc hCs using fun k ↦ exists_mem_nhds_isClosed_subset (hO k)
  have hcl (k : ι) : closure (interior (C k)) ⊆ C k := closure_minimal interior_subset (hCc k)
  exact ⟨fun k ↦ interior (C k), fun k ↦ isOpen_interior,
    fun k ↦ mem_interior_iff_mem_nhds.mpr (hC k),
    fun j k hjk h ↦ (hCs k (hcl k h)).1.2 j hjk rfl,
    fun k z hz ↦ (hCs k (hcl k hz)).2,
    fun y hy ↦ hst fun k _ ↦ (hCs k (interior_subset (hy k trivial))).1.1⟩

/-- Let `s` be a continuous section of a continuous map `π : X → B` to a regular space. A point
that is close to the image of `s` and lies over a point close to `b` is close to `s b`: the
filter of neighbourhoods of the image of `s`, restricted to the preimage of the neighbourhoods of
`b`, is finer than the neighbourhoods of `s b`. -/
theorem nhdsSet_range_inf_comap_nhds_le {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [RegularSpace B] {π : X → B} {s : B → X} (hπ : Continuous π) (hs : Continuous s)
    (hπs : ∀ b, π (s b) = b) (b : B) : 𝓝ˢ (range s) ⊓ comap π (𝓝 b) ≤ 𝓝 (s b) := by
  refine (nhds_basis_opens (s b)).ge_iff.2 fun U ⟨hbU, hU⟩ ↦ ?_
  obtain ⟨C, hC, hCc, hCU⟩ :=
    exists_mem_nhds_isClosed_subset (hs.continuousAt.preimage_mem_nhds (hU.mem_nhds hbU))
  refine mem_inf_of_inter ((hU.union (hCc.isOpen_compl.preimage hπ)).mem_nhdsSet.2 ?_)
    (preimage_mem_comap hC) fun y ⟨hy, hyC⟩ ↦ hy.resolve_right (notMem_compl_iff.2 hyC)
  rintro _ ⟨c, rfl⟩
  by_cases hc : c ∈ C
  · exact Or.inl (hCU hc)
  · exact Or.inr (by simpa [hπs] using hc)

end
