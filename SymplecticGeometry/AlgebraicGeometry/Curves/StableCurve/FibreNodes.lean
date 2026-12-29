/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Basic
import SymplecticGeometry.Topology.Perfect

/-!
# The universal curve is proper, with connected fibres and finitely many nodes in each

This file proves the topological properties of the universal curve
`proj h : Moduli (Option L) → Moduli L` and its node locus `nodeLocus L` that a family of nodal
curves (`SymplecticGeometry.NodalCurveFamily`) asks of its projection and of the inclusion of its
smooth locus, here the inclusion `Subtype.val` of the complement of `nodeLocus L`, which is the
type `curveSmoothLocus L` of `Smooth/UniversalCurve/Basic.lean`. They are stated in the form of the
fields of that structure.

The projection is proper since `Moduli (Option L)` is compact and `Moduli L` is Hausdorff, and
surjective since forgetting marks is (`surjective_forget`). The complement of the node locus is
open, since the node locus is closed (`isClosed_nodeLocus`). The fibre over the point of a stable
tree `C` is the image of its glued curve under `TreeCurve.fiberHomeomorph`, which sends exactly the
nodes of `C` into `nodeLocus L` (`TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff`). So the fibre
meets the node locus in the image of the finite set of nodes, and its points off the node locus are
dense in it, since the glued curve has no isolated points and the complement of its finite node set
is dense there. The fibre is connected, since the glued curve of a tree is.

## Main results

* `SymplecticGeometry.StableCurve.isProperMap_proj`,
  `SymplecticGeometry.StableCurve.surjective_proj`: the projection of the universal curve is proper
  and surjective.
* `SymplecticGeometry.StableCurve.isOpenEmbedding_subtypeVal_compl_nodeLocus`: the complement of
  the node locus is an open subspace.
* `SymplecticGeometry.StableCurve.finite_compl_range_subtypeVal_inter_preimage_proj`: each fibre
  meets the node locus in a finite set.
* `SymplecticGeometry.StableCurve.preimage_proj_subset_closure_range_subtypeVal_inter`: each fibre
  lies in the closure of its points off the node locus.
* `SymplecticGeometry.StableCurve.isConnected_preimage_proj`: each fibre is connected.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

variable {L : Type*} [Fintype L]

/-- **The projection of the universal curve is proper**: `Moduli (Option L)` is compact and
`Moduli L` is Hausdorff. -/
theorem isProperMap_proj (h : 3 ≤ Fintype.card L) : IsProperMap (proj h) :=
  (continuous_proj h).isProperMap

/-- **The projection of the universal curve is surjective**: every stable curve is obtained by
forgetting the mark `none` of a stable curve with one more mark. -/
theorem surjective_proj (h : 3 ≤ Fintype.card L) : Function.Surjective (proj h) := by
  rw [proj_def]
  exact surjective_forget _ h

variable (L) in
/-- **The complement of the node locus is an open subspace** of the universal curve: its inclusion
is an open embedding, since the node locus is closed. -/
theorem isOpenEmbedding_subtypeVal_compl_nodeLocus :
    Topology.IsOpenEmbedding (Subtype.val : ↥(nodeLocus L)ᶜ → Moduli (Option L)) :=
  isClosed_nodeLocus.isOpen_compl.isOpenEmbedding_subtypeVal

/-- **Each fibre of the universal curve has finitely many points in the node locus.** Over the
point of a stable tree, these are the images of its nodes under `TreeCurve.fiberHomeomorph`. The
set is written as the complement of the range of the inclusion of the complement of
`nodeLocus L`. -/
theorem finite_compl_range_subtypeVal_inter_preimage_proj (h : 3 ≤ Fintype.card L)
    (b : Moduli L) :
    ((Set.range (Subtype.val : ↥(nodeLocus L)ᶜ → Moduli (Option L)))ᶜ ∩
      proj h ⁻¹' {b}).Finite := by
  classical
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq b
  refine ((nodeSet_finite (d := C.data)).image
    fun x ↦ (TreeCurve.fiberHomeomorph hC x : Moduli (Option L))).subset ?_
  rintro w ⟨hwn, hw⟩
  obtain ⟨x, hx⟩ := (TreeCurve.fiberHomeomorph hC).surjective ⟨w, hw⟩
  obtain rfl : (TreeCurve.fiberHomeomorph hC x : Moduli (Option L)) = w := congrArg _ hx
  rw [Subtype.range_coe, Set.mem_compl_iff, Set.notMem_compl_iff,
    TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff] at hwn
  exact ⟨x, hwn, rfl⟩

/-- **The points of each fibre of the universal curve off the node locus are dense in it.** Over
the point of a stable tree, `TreeCurve.fiberHomeomorph` sends the complement of the finite set of
nodes, which is dense in the glued curve, onto these points. The points off the node locus are
written as the range of the inclusion of the complement of `nodeLocus L`. -/
theorem preimage_proj_subset_closure_range_subtypeVal_inter (h : 3 ≤ Fintype.card L)
    (b : Moduli L) :
    proj h ⁻¹' {b} ⊆
      closure (Set.range (Subtype.val : ↥(nodeLocus L)ᶜ → Moduli (Option L)) ∩ proj h ⁻¹' {b}) := by
  classical
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq b
  intro w hw
  obtain ⟨x, hx⟩ := (TreeCurve.fiberHomeomorph hC).surjective ⟨w, hw⟩
  obtain rfl : (TreeCurve.fiberHomeomorph hC x : Moduli (Option L)) = w := congrArg _ hx
  have hf : Continuous fun x ↦ (TreeCurve.fiberHomeomorph hC x : Moduli (Option L)) :=
    continuous_subtypeVal.comp (TreeCurve.fiberHomeomorph hC).continuous
  refine closure_mono ?_
    (image_closure_subset_closure_image (s := (nodeSet C.data)ᶜ) hf ⟨x, ?_, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, (TreeCurve.fiberHomeomorph hC x).property⟩
    rw [Subtype.range_coe]
    exact (TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff hC x).not.2 hx
  · rw [(nodeSet_finite (d := C.data)).dense_compl.closure_eq]
    exact Set.mem_univ x

/-- **Each fibre of the universal curve is connected.** The fibre over the point of a stable tree
is the image of its glued curve, which is connected, under `TreeCurve.fiberHomeomorph`. -/
theorem isConnected_preimage_proj (h : 3 ≤ Fintype.card L) (b : Moduli L) :
    IsConnected (proj h ⁻¹' {b}) := by
  classical
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq b
  rw [isConnected_iff_connectedSpace]
  exact (TreeCurve.fiberHomeomorph hC).surjective.connectedSpace
    (TreeCurve.fiberHomeomorph hC).continuous

end SymplecticGeometry.StableCurve

end
