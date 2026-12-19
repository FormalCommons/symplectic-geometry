/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Restricting an open partial homeomorphism to a subspace carried to a subspace

Let `e : X → Y` be an open partial homeomorphism and `ι : Z → X` an embedding whose range `e`
carries to `t ⊆ Y` (`e.IsImage (range ι) t`). Then `e ∘ ι` restricts to an open partial
homeomorphism from `Z` to the subspace `t`, with source `ι ⁻¹' e.source`
(`OpenPartialHomeomorph.IsImage.exists_openPartialHomeomorph_subtype`). This is how a chart of a
space restricts to a chart of a subspace that it carries to a model subspace, such as a closed
half-space. The proof goes through the homeomorphism between `ι ⁻¹' e.source` and
`e.target ∩ t`, and extends it to `Z` by Tau Ceti's
`OpenPartialHomeomorph.exists_source_eq_of_isOpenEmbedding`.
-/

public section

open Set Topology

namespace OpenPartialHomeomorph.IsImage

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {e : OpenPartialHomeomorph X Y} {ι : Z → X} {t : Set Y}

/-- If an open partial homeomorphism `e : X → Y` carries the range of an embedding `ι : Z → X` to
`t ⊆ Y`, and some `ι z` lies in its source, then `e ∘ ι` is, on `ι ⁻¹' e.source`, an open partial
homeomorphism from `Z` to the subspace `t`. -/
theorem exists_openPartialHomeomorph_subtype (h : e.IsImage (range ι) t) (hι : IsEmbedding ι)
    {z : Z} (hz : ι z ∈ e.source) :
    ∃ φ : OpenPartialHomeomorph Z t, φ.source = ι ⁻¹' e.source ∧
      ∀ z ∈ φ.source, (φ z : Y) = e (ι z) := by
  have hS : ι ⁻¹' (e.source ∩ range ι) = ι ⁻¹' e.source := by
    rw [preimage_inter, preimage_range, inter_univ]
  set S := ι ⁻¹' (e.source ∩ range ι)
  have hSo : IsOpen S := hS ▸ e.open_source.preimage hι.continuous
  -- `S ≃ₜ e.source ∩ range ι ≃ₜ e.target ∩ t`, followed by the inclusion into `t`.
  let H : S ≃ₜ (e.target ∩ t : Set Y) :=
    (hι.homeomorphOfSubsetRange inter_subset_right).trans <|
      e.homeomorphOfImageSubsetSource inter_subset_left h.image_eq
  have hH (x : S) : (H x : Y) = e (ι x) := by
    simp only [H, Homeomorph.trans_apply, homeomorphOfImageSubsetSource_apply_coe]
    exact congrArg e (hι.homeomorphOfSubsetRange_apply_coe _ x)
  have hg : IsOpenEmbedding (inclusion inter_subset_right ∘ H) :=
    (IsOpenEmbedding.inclusion inter_subset_right (by
      rw [Subtype.preimage_coe_inter_self]
      exact e.open_target.preimage continuous_subtypeVal)).comp H.isOpenEmbedding
  obtain ⟨φ, hφ, hφg⟩ := exists_source_eq_of_isOpenEmbedding hSo hg ⟨z, hS ▸ hz⟩
  refine ⟨φ, hφ.trans hS, fun x hx ↦ ?_⟩
  rw [hφ] at hx
  rw [show x = ((⟨x, hx⟩ : S) : Z) from rfl, hφg, Function.comp_apply, coe_inclusion, hH]

end OpenPartialHomeomorph.IsImage

end
