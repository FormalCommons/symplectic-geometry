/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyFinite

/-!
# Locally finite families of disjoint closed sets

A locally finite family of pairwise disjoint closed sets is discrete: every point has a
neighbourhood that meets at most one member of the family. So a function that is glued from
functions, each differing from a fixed one only on one member, agrees near each point with one of
them or with the fixed one.

## Main results

* `LocallyFinite.exists_mem_nhds_subsingleton`: each point of the space has a neighbourhood
  meeting at most one member of a locally finite family of pairwise disjoint closed sets.
* `LocallyFinite.eventually_eq_or_exists_eventually_eq`: a function glued from functions that
  each differ from a fixed one only on one member of such a family agrees near each point with
  the fixed one or with one of them.
* `LocallyFinite.eventually_eq_of_mem`: such a function agrees with `f i` near each point of
  `R i`.
* `LocallyFinite.eventually_eq_of_notMem_iUnion`: a function that equals a fixed one off the
  union of a locally finite family of closed sets agrees with it near each point off the union.

## References

* R. Engelking, *General Topology*, Section 5.1 (discrete families of sets)
-/

public section

open Set Function Topology

variable {ι X : Type*} [TopologicalSpace X]

/-- If `R` is a locally finite family of pairwise disjoint closed sets, then every point `x` has a
neighbourhood `U` that meets `R i` for at most one index `i`. -/
theorem LocallyFinite.exists_mem_nhds_subsingleton {R : ι → Set X} (hlf : LocallyFinite R)
    (hR : ∀ i, IsClosed (R i)) (hdisj : Pairwise (Disjoint on R)) (x : X) :
    ∃ U ∈ 𝓝 x, {i | (U ∩ R i).Nonempty}.Subsingleton := by
  obtain ⟨U, hU, hUs⟩ := (hlf.eventually_subset hR x).exists_mem
  refine ⟨U, hU, fun i ⟨y, hyU, hyi⟩ j ⟨z, hzU, hzj⟩ ↦ ?_⟩
  by_contra hij
  exact (hdisj hij).notMem_of_mem_left (hUs y hyU hyi) (hUs z hzU hzj)

/-- Let `R` be a locally finite family of pairwise disjoint closed sets, and `f i` functions that
equal `f₀` off `R i`. If `g` equals `f i` on each `R i` and `f₀` off `⋃ i, R i`, then `g` equals
`f i` near each point of `R i`. The functions may be dependent. -/
theorem LocallyFinite.eventually_eq_of_mem {β : X → Type*} {R : ι → Set X}
    (hlf : LocallyFinite R) (hR : ∀ i, IsClosed (R i)) (hdisj : Pairwise (Disjoint on R))
    {f₀ g : (x : X) → β x} {f : ι → (x : X) → β x} (hf : ∀ i, ∀ x ∉ R i, f i x = f₀ x)
    (hg : ∀ i, ∀ x ∈ R i, g x = f i x) (hg₀ : ∀ x ∉ ⋃ i, R i, g x = f₀ x) {i : ι} {x : X}
    (hx : x ∈ R i) : ∀ᶠ y in 𝓝 x, g y = f i y := by
  obtain ⟨U, hU, hUs⟩ := hlf.exists_mem_nhds_subsingleton hR hdisj x
  refine Filter.eventually_of_mem hU fun y hy ↦ ?_
  by_cases hyi : y ∈ R i
  · exact hg i y hyi
  · rw [hf i y hyi]
    exact hg₀ y <| mem_iUnion.not.2 fun ⟨j, hj⟩ ↦
      hyi (hUs ⟨y, hy, hj⟩ ⟨x, mem_of_mem_nhds hU, hx⟩ ▸ hj)

/-- Let `R` be a locally finite family of closed sets. If `g` equals `f₀` off `⋃ i, R i`, then `g`
equals `f₀` near each point off `⋃ i, R i`. The functions may be dependent. -/
theorem LocallyFinite.eventually_eq_of_notMem_iUnion {β : X → Type*} {R : ι → Set X}
    (hlf : LocallyFinite R) (hR : ∀ i, IsClosed (R i)) {f₀ g : (x : X) → β x}
    (hg₀ : ∀ x ∉ ⋃ i, R i, g x = f₀ x) {x : X} (hx : x ∉ ⋃ i, R i) :
    ∀ᶠ y in 𝓝 x, g y = f₀ y :=
  Filter.eventually_of_mem ((hlf.isClosed_iUnion hR).isOpen_compl.mem_nhds hx) hg₀

/-- Let `R` be a locally finite family of pairwise disjoint closed sets, and `f i` functions that
equal `f₀` off `R i`. If `g` equals `f i` on each `R i` and `f₀` off `⋃ i, R i`, then near each
point `g` equals `f₀` or one of the `f i`. The functions may be dependent. -/
theorem LocallyFinite.eventually_eq_or_exists_eventually_eq {β : X → Type*} {R : ι → Set X}
    (hlf : LocallyFinite R) (hR : ∀ i, IsClosed (R i)) (hdisj : Pairwise (Disjoint on R))
    {f₀ g : (x : X) → β x} {f : ι → (x : X) → β x} (hf : ∀ i, ∀ x ∉ R i, f i x = f₀ x)
    (hg : ∀ i, ∀ x ∈ R i, g x = f i x) (hg₀ : ∀ x ∉ ⋃ i, R i, g x = f₀ x) (x : X) :
    (∀ᶠ y in 𝓝 x, g y = f₀ y) ∨ ∃ i, ∀ᶠ y in 𝓝 x, g y = f i y := by
  by_cases hx : x ∈ ⋃ i, R i
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact .inr ⟨i, hlf.eventually_eq_of_mem hR hdisj hf hg hg₀ hi⟩
  · exact .inl <| hlf.eventually_eq_of_notMem_iUnion hR hg₀ hx

end
