/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
public import Mathlib.Topology.LocallyClosed
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import TauCeti.Topology.Stratification.Dimension

/-!
# Two faces meeting along a corner of codimension two

Let `B` be a topological manifold of dimension `d` without boundary inside a space `X`, and let
`(F, bF)` and `(F', bF')` be manifolds with boundary of the same dimension `d` contained in `B`:
the two faces at a corner `C ⊆ bF ∩ bF'`. Suppose that near a point `y` the two faces cover `B`
and meet only in `C`.

If `F'` is locally closed at `y`, then near `y` every boundary point of `F` lies in `F'`
(`TauCeti.IsManifoldBoundaryPair.eventually_mem_of_mem_boundary`). Indeed, a boundary point `x`
of `F` near `y` outside `F'` lies outside the closure of `F'`, so a whole neighbourhood of `x` in
`B` lies in `F`; then invariance of domain
(`TauCeti.IsManifoldBoundaryPair.notMem_and_diff_mem_nhdsWithin`, applied to `B` and `F`) says
that `x` is not a boundary point of `F`.

In a Hausdorff space both faces are locally closed
(`TauCeti.IsManifoldBoundaryPair.isLocallyClosed`). So when `y ∈ C`, the point `y` has open
neighbourhoods `U`, inside any given neighbourhood, on which `bF`, `C` and `bF'` agree, on which
`F ∩ F'` lies in `C`, and in which `F` and `F'` are closed
(`TauCeti.IsManifoldBoundaryPair.exists_isOpen_boundary_inter_eq`). These properties pass to every
subset of `U`, in particular to the neighbourhood `U ∩ B` of `y` in `B`. Nothing depends on the
dimension: for `d = 0` the boundaries `bF`, `bF'`, and so `C`, are empty.

## References

* [A. Hatcher, *Algebraic Topology*, Theorem 2B.3 (invariance of domain)][Hatcher2002]
-/

public section

open Set Topology Filter
open scoped Set.Notation

namespace TauCeti

namespace IsManifoldBoundaryPair

variable {X : Type*} [TopologicalSpace X] {B F bF F' bF' C : Set X} {d : ℤ} {y : X}

/-- **Boundary points of one face lie in the other face.** Let `B` be a manifold of dimension `d`
without boundary and `(F, bF)` a manifold with boundary of dimension `d` with `F ⊆ B`. If near `y`
every point of `B` lies in `F` or in a set `F'` that is locally closed at `y`, then near `y` every
point of `bF` lies in `F'`. -/
theorem eventually_mem_of_mem_boundary (hB : IsManifoldBoundaryPair B ∅ d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B) (hF' : IsLocallyClosedAt F' y)
    (hcover : ∀ᶠ x in 𝓝 y, x ∈ B → x ∈ F ∪ F') :
    ∀ᶠ x in 𝓝 y, x ∈ bF → x ∈ F' := by
  filter_upwards [isLocallyClosedAt_iff_coborder_mem_nhds.1 hF', hcover.eventually_nhds]
    with x hxF' hx hxbF
  by_contra hxF
  -- Near `x`, the points of `B` avoid the closure of `F'`, so they lie in `F`.
  have hx' : x ∉ closure F' := by
    rw [coborder_eq_union_closure_compl] at hxF'
    exact hxF'.resolve_left hxF
  have hFx : F ∈ 𝓝[B] x := by
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hx, isClosed_closure.isOpen_compl.mem_nhds hx'] with z hz hzF' hzB
    exact (hz hzB).resolve_right fun h ↦ hzF' (subset_closure h)
  exact (hB.notMem_and_diff_mem_nhdsWithin hF (hFB (hF.subset hxbF)) (notMem_empty x) hFx).1 hxbF

/-- **Near a corner of codimension two, the boundaries of the two faces agree and the faces are
closed.** In a Hausdorff space, let `B` be a manifold of dimension `d` without boundary, and
`(F, bF)`, `(F', bF')` manifolds with boundary of dimension `d` contained in `B`, with
`C ⊆ bF ∩ bF'`. Let `y ∈ C` have a neighbourhood `W` with `W ∩ B ⊆ F ∪ F'` and
`W ∩ F ∩ F' ⊆ C`. Then inside every neighbourhood `N` of `y` there is an open neighbourhood `U` of
`y` such that `bF ∩ U = C ∩ U = bF' ∩ U`, `U ∩ F ∩ F' ⊆ C`, and `F` and `F'` are closed in `U`. -/
theorem exists_isOpen_boundary_inter_eq [T2Space X] (hB : IsManifoldBoundaryPair B ∅ d)
    (hF : IsManifoldBoundaryPair F bF d) (hF' : IsManifoldBoundaryPair F' bF' d) (hFB : F ⊆ B)
    (hF'B : F' ⊆ B) (hCF : C ⊆ bF) (hCF' : C ⊆ bF') (hy : y ∈ C) {W : Set X} (hW : W ∈ 𝓝 y)
    (hWB : W ∩ B ⊆ F ∪ F') (hWC : W ∩ F ∩ F' ⊆ C) {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ N ∧ bF ∩ U = C ∩ U ∧ bF' ∩ U = C ∩ U ∧ U ∩ F ∩ F' ⊆ C ∧
      IsClosed (U ↓∩ F) ∧ IsClosed (U ↓∩ F') := by
  have hyF : y ∈ F := hF.subset (hCF hy)
  have hyF' : y ∈ F' := hF'.subset (hCF' hy)
  have hcover : ∀ᶠ x in 𝓝 y, x ∈ B → x ∈ F ∪ F' :=
    mem_of_superset hW fun x hxW hxB ↦ hWB ⟨hxW, hxB⟩
  have h₁ := hB.eventually_mem_of_mem_boundary hF hFB (hF'.isLocallyClosed.isLocallyClosedAt hyF')
    hcover
  have h₂ := hB.eventually_mem_of_mem_boundary hF' hF'B (hF.isLocallyClosed.isLocallyClosedAt hyF)
    (by simpa only [union_comm] using hcover)
  obtain ⟨V₁, hV₁, hV₁F'⟩ := h₁.exists_mem
  obtain ⟨V₂, hV₂, hV₂F⟩ := h₂.exists_mem
  have hcobF : coborder F ∈ 𝓝 y :=
    hF.isLocallyClosed.isOpen_coborder.mem_nhds (subset_coborder hyF)
  have hcobF' : coborder F' ∈ 𝓝 y :=
    hF'.isLocallyClosed.isOpen_coborder.mem_nhds (subset_coborder hyF')
  obtain ⟨U, hUsub, hUo, hyU⟩ := mem_nhds_iff.1 <|
    inter_mem (inter_mem (inter_mem hV₁ hV₂) (inter_mem hW hN)) (inter_mem hcobF hcobF')
  simp only [subset_inter_iff] at hUsub
  obtain ⟨⟨⟨hUV₁, hUV₂⟩, hUW, hUN⟩, hUcobF, hUcobF'⟩ := hUsub
  refine ⟨U, hUo, hyU, hUN, ?_, ?_, fun x hx ↦ hWC ⟨⟨hUW hx.1.1, hx.1.2⟩, hx.2⟩,
    isClosed_preimage_val_coborder.preimage (continuous_inclusion hUcobF),
    isClosed_preimage_val_coborder.preimage (continuous_inclusion hUcobF')⟩
  · ext x
    refine ⟨fun ⟨hx, hxU⟩ ↦ ⟨?_, hxU⟩, fun ⟨hx, hxU⟩ ↦ ⟨hCF hx, hxU⟩⟩
    exact hWC ⟨⟨hUW hxU, hF.subset hx⟩, hV₁F' x (hUV₁ hxU) hx⟩
  · ext x
    refine ⟨fun ⟨hx, hxU⟩ ↦ ⟨?_, hxU⟩, fun ⟨hx, hxU⟩ ↦ ⟨hCF' hx, hxU⟩⟩
    exact hWC ⟨⟨hUW hxU, hV₂F x (hUV₂ hxU) hx⟩, hF'.subset hx⟩

end IsManifoldBoundaryPair

end TauCeti

end
