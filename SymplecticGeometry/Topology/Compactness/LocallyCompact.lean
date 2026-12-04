/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Maps injective near a compact set

Let `X` be locally compact, `Y` Hausdorff, and `φ : X → Y` continuous and injective on an open
set `U` containing a compact set `K`. Then `φ` is a topological embedding on some open
neighbourhood `W ⊆ U` of `K` (`ContinuousOn.exists_isOpen_isEmbedding_domRestrict`): choose a
compact neighbourhood `L ⊆ U` of `K`; on `L`, `φ` is a continuous injection from a compact space
into a Hausdorff one, hence a closed embedding, and `W` is the interior of `L`.

Equivalently, every open subset of `W` is cut out of `W` by the preimage of an open subset of `Y`
(`ContinuousOn.exists_isOpen_forall_isOpen_exists_inter_preimage_eq`). This is the form used to
localize along `φ`: a set `O ⊆ Y` with `W ∩ φ ⁻¹' O = W ∩ A` contains `φ '' (W ∩ A)`, while a point
`x ∈ W` with `φ x ∈ O` lies in `A`.

The proof adapts Tau Ceti's `Continuous.exists_opens_isEmbedding_restrict`, which treats a map
that is continuous and injective on all of `X`, to a map that is only continuous and injective on
`U`.
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
  [T2Space Y] {φ : X → Y} {U K : Set X}

/-- A map from a locally compact space to a Hausdorff space that is continuous and injective on
an open set `U` is a topological embedding on some open set `W` with `K ⊆ W ⊆ U`, for each
compact `K ⊆ U`. -/
theorem ContinuousOn.exists_isOpen_isEmbedding_domRestrict (hφ : ContinuousOn φ U)
    (hinj : InjOn φ U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ IsEmbedding (W.domRestrict φ) := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have h : IsEmbedding (L.domRestrict φ) :=
    ((hφ.mono hLU).domRestrict.isClosedEmbedding
      ((injOn_iff_injective.1 (hinj.mono hLU)))).isEmbedding
  exact ⟨interior L, isOpen_interior, hKL, interior_subset.trans hLU,
    h.comp (IsEmbedding.inclusion interior_subset)⟩

/-- A map from a locally compact space to a Hausdorff space that is continuous and injective on
an open set `U` containing a compact set `K` localizes near `K`: there is an open `W` with
`K ⊆ W ⊆ U` such that for every open `A ⊆ X` some open `O ⊆ Y` satisfies `W ∩ φ ⁻¹' O = W ∩ A`.
In particular `φ '' (W ∩ A) ⊆ O`, and `x ∈ A` for each `x ∈ W` with `φ x ∈ O`. -/
theorem ContinuousOn.exists_isOpen_forall_isOpen_exists_inter_preimage_eq
    (hφ : ContinuousOn φ U) (hinj : InjOn φ U) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ∀ A : Set X, IsOpen A → ∃ O : Set Y, IsOpen O ∧ W ∩ φ ⁻¹' O = W ∩ A := by
  obtain ⟨W, hW, hKW, hWU, he⟩ := hφ.exists_isOpen_isEmbedding_domRestrict hinj hU hK hKU
  refine ⟨W, hW, hKW, hWU, fun A hA ↦ ?_⟩
  obtain ⟨O, hO, hOA⟩ := he.isInducing.isOpen_iff.1 (hA.preimage continuous_subtypeVal)
  rw [domRestrict_eq, preimage_comp] at hOA
  exact ⟨O, hO, Subtype.preimage_coe_eq_preimage_coe_iff.1 hOA⟩

end
