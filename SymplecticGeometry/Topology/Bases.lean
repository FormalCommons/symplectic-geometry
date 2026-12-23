/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Bases
import Mathlib.Topology.LocalAtTarget

/-!
# Countability axioms that hold locally

In a space where every point of a Lindelöf set `s` has a second countable open neighbourhood, `s`
has, inside each open set `O` that contains it, an open neighbourhood that is second countable
(`IsLindelof.exists_opens_secondCountableTopology`): countably many of those neighbourhoods,
cut down to `O`, cover `s`, and a countable union of open second countable sets is second
countable (Mathlib's `TopologicalSpace.secondCountableTopology_of_countable_cover`).

First countability is local: a space is first countable when each of its points lies in the range
of an open embedding of a first countable space
(`FirstCountableTopology.of_forall_exists_isOpenEmbedding`), and also when each point has a
first countable neighbourhood (`FirstCountableTopology.of_forall_exists_mem_nhds`), since the
neighbourhood filter of a point within one of its neighbourhoods is its neighbourhood filter. An
open embedding `f` maps the neighbourhood filter of `y` onto that of `f y` (Mathlib's
`Topology.IsOpenEmbedding.map_nhds_eq`), and the image of a countably generated filter is
countably generated. Mathlib's `Topology.IsInducing.firstCountableTopology` goes the other way:
the domain of an inducing map into a first countable space is first countable.
-/

public section

open Set TopologicalSpace Topology

/-- If every point of a Lindelöf set `s` has a second countable open neighbourhood, then `s` has,
inside each open set `O ⊇ s`, an open neighbourhood `U ⊆ O` that is second countable. -/
theorem IsLindelof.exists_opens_secondCountableTopology {X : Type*} [TopologicalSpace X]
    {s O : Set X} (hs : IsLindelof s) (hO : IsOpen O) (hsO : s ⊆ O)
    (h : ∀ x ∈ s, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ SecondCountableTopology V) :
    ∃ U : Opens X, s ⊆ U ∧ (U : Set X) ⊆ O ∧ SecondCountableTopology U := by
  choose V hVo hxV hV using h
  obtain ⟨t, htc, hst⟩ := hs.elim_nhds_subcover' (fun x hx ↦ V x hx ∩ O)
    fun x hx ↦ Filter.inter_mem ((hVo x hx).mem_nhds (hxV x hx)) (hO.mem_nhds (hsO hx))
  let U : Opens X := ⟨⋃ x ∈ t, V x x.property ∩ O,
    isOpen_biUnion fun x _ ↦ (hVo x x.property).inter hO⟩
  refine ⟨U, hst, iUnion₂_subset fun _ _ ↦ inter_subset_right, ?_⟩
  have := htc.to_subtype
  have (x : t) : SecondCountableTopology (((↑) : U → X) ⁻¹' V x x.val.property) := by
    have := hV x x.val.property
    exact (Topology.IsInducing.subtypeVal.restrictPreimage _).secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (fun x : t ↦ (hVo x x.val.property).preimage continuous_subtypeVal) ?_
  refine eq_univ_of_forall fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion.2 ⟨⟨x, hx⟩, hy.1⟩

namespace FirstCountableTopology

universe u v

/-- **First countability is local.** A space `X` is first countable if each point of `X` lies in
the range of an open embedding `f : Y → X` of a first countable space `Y`. -/
theorem of_forall_exists_isOpenEmbedding {X : Type u} [TopologicalSpace X]
    (h : ∀ x : X, ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : FirstCountableTopology Y)
      (f : Y → X), Topology.IsOpenEmbedding f ∧ x ∈ range f) :
    FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨Y, _, _, f, hf, y, rfl⟩ := h x
  rw [← hf.map_nhds_eq]
  infer_instance

/-- A space `X` is first countable if each point `x` of `X` has a neighbourhood `U` that is first
countable. -/
theorem of_forall_exists_mem_nhds {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, FirstCountableTopology U) :
    FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, _⟩ := h x
  rw [← nhdsWithin_eq_nhds.2 hU, ← map_nhds_subtypeVal ⟨x, mem_of_mem_nhds hU⟩]
  infer_instance

end FirstCountableTopology

end
