/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Chart
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.BoundarylessChart
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts

/-!
# The charts of the atlas of a section in the interior

Let `B` be a manifold modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a vector bundle with
finite-dimensional model fibre `F`, and `s` a section of `V`. For `I ⊆ J` and a point `x = (b, v)`
of `Z_IJ` over an interior point of `B` whose footprint is a regular point of `X_I`, this file
builds a chart of the thickening `X_J` near `x` with values in `ℝ^n × E_(J \ I)`,
`n = (d + 1) - dim F + dim E_I`, whose source misses `∂X_J` and whose second component is the
extra obstruction. This is the first alternative of the local product model
`TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph` for the atlas of `s`.

## Main results

* `SectionThickeningIndex.exists_openPartialHomeomorph_of_mem_interior`: the chart at a point
  over the interior of `B`.

In the extended chart `φ` of `B` at `b`, the point `φ b` lies in the open half-space
`W = {(y, v) | 0 < y₀}` (`TauCeti.extChartAt_self_apply_pos`), an open subset of
`range (𝓡∂ (d + 1)) ×ˢ univ`. The model-general chart
`SectionThickeningIndex.exists_openPartialHomeomorph_of_isOpen_subset_range`, for this `W`, gives
a chart of `X_J` near `x` whose points are read by `φ` in `W`; a regular point is transverse
(`SectionThickeningIndex.regLocus_subset_transverseLocus`). A point read in `W` lies over the
interior of `B` (`TauCeti.extChartAt_symm_mem_interior`), so the source misses `∂X_J`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Proposition 5.3.4.
-/

public section

open Set Function Topology Bundle Module
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace SectionThickeningIndex

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] {s : (b : B) → V b}
  {J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)}
  [DecidableEq (SectionThickeningIndex (𝓡∂ (d + 1)) F V)]

/-- **The charts of the atlas of a section in the interior.** Let `F` be finite-dimensional,
`I ⊆ J`, and let `x = (b, v)` be a point of `Z_IJ` whose footprint is a regular point of `X_I`,
with `b` an interior point of `B` and `s` `C¹` at `b`. Then, for some `n` with
`n = (d + 1) - dim F + dim E_I`, there is an open partial homeomorphism from `X_J` to
`ℝ^n × E_(J \ I)` whose source contains `x` and is disjoint from `∂X_J`, and whose second
component is the extra obstruction `s_(J \ I)` on its source. -/
theorem exists_openPartialHomeomorph_of_mem_interior [VectorBundle ℝ F V]
    [FiniteDimensional ℝ F]
    {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) (hx : footprintMap s h x ∈ regLocus s I)
    (hs : ContMDiffAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b' ↦ TotalSpace.mk' F b' (s b')) x.val.val.1)
    (hb : x.val.val.1 ∈ (𝓡∂ (d + 1)).interior B) :
    ∃ n : ℕ, (n : ℤ) =
        ((d + 1 : ℕ) : ℤ) - finrank ℝ F + ∑ α ∈ I, (finrank ℝ (Obstruction α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickening s J)
          (EuclideanSpace ℝ (Fin n) × ((α : ↥(J \ I)) → Obstruction α.val)),
        x.val ∈ e.source ∧ Disjoint e.source (boundary s J) ∧
          ∀ y ∈ e.source, (e y).2 = TauCeti.kuranishiSdiff (kuranishi s) I J y := by
  -- The open half-space `W` lies in `range (𝓡∂ (d + 1)) ×ˢ univ` and contains `(φ b, v)`.
  set W : Set (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) :=
    {p | 0 < p.1 0}
  have hW : IsOpen W :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
  have hWR : W ⊆ range (𝓡∂ (d + 1)) ×ˢ univ := fun p hp ↦
    ⟨by simpa [range_modelWithCornersEuclideanHalfSpace] using le_of_lt hp, mem_univ _⟩
  obtain ⟨n, hdim, e, hxe, heW, he⟩ := exists_openPartialHomeomorph_of_isOpen_subset_range h x
    (regLocus_subset_transverseLocus I hx) hs hW hWR (TauCeti.extChartAt_self_apply_pos hb)
  rw [finrank_euclideanSpace_fin] at hdim
  refine ⟨n, hdim, e, hxe, disjoint_left.2 fun y hy hbd ↦ ?_, he⟩
  -- A point of the source is read by the chart of `B` at `b` in `W`, so it lies over the interior.
  obtain ⟨hy₁, hy₂⟩ := heW y hy
  have hint := TauCeti.extChartAt_symm_mem_interior ((extChartAt _ x.val.val.1).map_source hy₁) hy₂
  rw [(extChartAt _ x.val.val.1).left_inv hy₁, ← ModelWithCorners.compl_boundary] at hint
  exact hint (mem_boundary.1 hbd)

end SectionThickeningIndex

end SymplecticGeometry

end
