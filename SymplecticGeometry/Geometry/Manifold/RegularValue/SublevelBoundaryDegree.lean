/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.BoundaryDegree
public import TauCeti.Geometry.Manifold.Morse.Deformation.Collar
public import SymplecticGeometry.Topology.Order.Sublevel

/-!
# The boundary degree on a regular sublevel set

Let `M` be a closed smooth surface oriented by `oM`, and let `g : M → ℝ` be smooth with regular
value `0`. The sublevel set `{g ≤ 0}` is then a compact surface with boundary: it is compact
(`SymplecticGeometry.compactSpace_setOf_le`), its interior `{g < 0}` is open in `M`
(`SymplecticGeometry.isOpenEmbedding_inclusion_preimage_Iio`), and its boundary
`SymplecticGeometry.sublevelBoundary`, the level set `g⁻¹(0)`
(`SymplecticGeometry.sublevelBoundary_eq_range_levelInclusion`), is collared by Tau Ceti's
`TauCeti.isCollared_levelInclusion_of_compactSpace`.

This file defines the boundary degree of a circle-valued map on `sublevelBoundary`, taken on the
surface `{g ≤ 0}` whose interior carries the orientation restricted from `oM`
(`TauCeti.HomologicalOrientation.sublevelBoundaryDegree`), as an instance of
`TauCeti.HomologicalOrientation.boundaryDegree`, and gives its product formula, its homotopy
invariance and its vanishing for maps that extend over `{g ≤ 0}`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.47 (regular sublevel sets are regular domains, with boundary the
  level).
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7: degrees
  of circle-valued maps on the boundary of a surface.
-/

public section

open Set TauCeti Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- The boundary `sublevelBoundary hg` of `{g ≤ 0}` is the range of the inclusion
`TauCeti.levelInclusion g 0` of the level set `g⁻¹(0)`. -/
theorem sublevelBoundary_eq_range_levelInclusion {M α : Type*} [TopologicalSpace M]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [Zero α] {g : M → α}
    (hg : Continuous g) : sublevelBoundary hg = range (levelInclusion g 0) := by
  rw [sublevelBoundary, range_inclusion_eq_compl_range_levelInclusion
    (fun _ ↦ hg.mem_sublevelOpens) fun _ hx ↦ (hg.mem_sublevelOpens.1 hx).le, compl_compl]

end SymplecticGeometry

namespace TauCeti.HomologicalOrientation

open SymplecticGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {g : M → ℝ}

variable (oM : HomologicalOrientation M E 2) (hn : Module.finrank ℝ E = 2)
  (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g) (h0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g 0)

/-- **The boundary degree on a sublevel set.** Let `M` be a closed smooth surface oriented by
`oM`, and `g : M → ℝ` smooth with regular value `0`. For a continuous `u` from the boundary
`sublevelBoundary` of `{g ≤ 0}` to the circle, this is the boundary degree of `u` on the compact
surface `{g ≤ 0}`, whose interior `{g < 0}` carries the orientation restricted from `oM` and
whose boundary is collared by `TauCeti.isCollared_levelInclusion_of_compactSpace`. -/
noncomputable def sublevelBoundaryDegree (u : C(↥(sublevelBoundary hg.continuous), Circle)) :
    ℤ :=
  haveI := compactSpace_setOf_le hg.continuous
  (oM.comap (TopologicalSpace.Opens.isOpenEmbedding' _)).boundaryDegree hn
    (isOpenEmbedding_inclusion_preimage_Iio hg.continuous)
    (range_inclusion_eq_compl_range_levelInclusion (fun _ ↦ hg.continuous.mem_sublevelOpens) _)
    (isCollared_levelInclusion_of_compactSpace hg h0) u

theorem sublevelBoundaryDegree_def (u : C(↥(sublevelBoundary hg.continuous), Circle)) :
    haveI := compactSpace_setOf_le hg.continuous
    oM.sublevelBoundaryDegree hn hg h0 u =
      (oM.comap (TopologicalSpace.Opens.isOpenEmbedding' _)).boundaryDegree hn
        (isOpenEmbedding_inclusion_preimage_Iio hg.continuous)
        (range_inclusion_eq_compl_range_levelInclusion (fun _ ↦ hg.continuous.mem_sublevelOpens) _)
        (isCollared_levelInclusion_of_compactSpace hg h0) u :=
  (rfl)

/-- The pointwise product of two circle maps on the boundary of `{g ≤ 0}` has the sum of their
boundary degrees on `{g ≤ 0}`. -/
theorem sublevelBoundaryDegree_mul (u v : C(↥(sublevelBoundary hg.continuous), Circle)) :
    oM.sublevelBoundaryDegree hn hg h0 (u * v) =
      oM.sublevelBoundaryDegree hn hg h0 u + oM.sublevelBoundaryDegree hn hg h0 v := by
  have := compactSpace_setOf_le hg.continuous
  simp only [sublevelBoundaryDegree_def, boundaryDegree_mul]

/-- Homotopic circle maps on the boundary of `{g ≤ 0}` have the same boundary degree on
`{g ≤ 0}`. -/
theorem sublevelBoundaryDegree_eq_of_homotopy
    {u v : C(↥(sublevelBoundary hg.continuous), Circle)} (F : u.Homotopy v) :
    oM.sublevelBoundaryDegree hn hg h0 u = oM.sublevelBoundaryDegree hn hg h0 v := by
  have := compactSpace_setOf_le hg.continuous
  rw [sublevelBoundaryDegree_def, sublevelBoundaryDegree_def]
  exact boundaryDegree_eq_of_homotopy _ _ _ _ _ F

/-- A circle map on the boundary of `{g ≤ 0}` that is the restriction of a continuous map
`v : {g ≤ 0} → S¹` has boundary degree `0` on `{g ≤ 0}`. -/
theorem sublevelBoundaryDegree_eq_zero_of_extend_Iic
    {u : C(↥(sublevelBoundary hg.continuous), Circle)} (v : C({x | g x ≤ 0}, Circle))
    (hv : ∀ z : ↥(sublevelBoundary hg.continuous), v z = u z) :
    oM.sublevelBoundaryDegree hn hg h0 u = 0 := by
  have := compactSpace_setOf_le hg.continuous
  rw [sublevelBoundaryDegree_def]
  exact boundaryDegree_eq_zero_of_extend _ _ _ _ _ v hv

end TauCeti.HomologicalOrientation

end
