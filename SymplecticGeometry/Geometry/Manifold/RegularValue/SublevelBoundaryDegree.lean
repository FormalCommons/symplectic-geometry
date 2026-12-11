/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.BoundaryDegree
public import TauCeti.Geometry.Manifold.Morse.Deformation.Collar
public import SymplecticGeometry.Topology.Order.Sublevel
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

/-!
# The boundary degree on a regular sublevel set

Let `M` be a closed smooth surface oriented by `oM`, and let `g : M → ℝ` be smooth with regular
value `0`. The sublevel set `{g ≤ 0}` is then a compact surface with boundary: it is compact
(`Continuous.compactSpace_setOf_le`), the inclusion of its interior `{g < 0}` into it is an open
embedding (`Continuous.isOpenEmbedding_inclusion_preimage_Iio`), and its boundary
`Continuous.sublevelBoundary`, the level set `g⁻¹(0)`
(`Continuous.sublevelBoundary_eq_range_levelInclusion`), is collared by Tau Ceti's
`TauCeti.isCollared_levelInclusion_of_compactSpace`. For Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace` of `{g ≤ 0}`, the manifold boundary is
`Continuous.sublevelBoundary` (`TauCeti.boundary_scalarRegularSublevel_eq_sublevelBoundary`) and
the manifold interior is the range of the inclusion of `{g < 0}`
(`TauCeti.interior_scalarRegularSublevel_eq_range_inclusion`).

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

namespace Continuous

/-- The boundary `hg.sublevelBoundary c` of `{g ≤ c}` is the range of the inclusion
`TauCeti.levelInclusion g c` of the level set `g⁻¹(c)`. -/
theorem sublevelBoundary_eq_range_levelInclusion {M α : Type*} [TopologicalSpace M]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] {g : M → α}
    (hg : Continuous g) (c : α) : hg.sublevelBoundary c = range (levelInclusion g c) := by
  rw [sublevelBoundary, range_inclusion_eq_compl_range_levelInclusion
    (fun _ ↦ hg.mem_sublevelOpens) fun _ hx ↦ (hg.mem_sublevelOpens.1 hx).le, compl_compl]

end Continuous

/-! ### Tau Ceti's atlas of a regular sublevel -/

namespace TauCeti

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {a : ℝ}
  [I.Boundaryless] [FiniteDimensional ℝ E] (hreg : IsRegularValue I 𝓘(ℝ) f a)
  (hn : Module.finrank ℝ E = n + 1) {m : ℕ∞ω} [IsManifold I m M] (hm : 1 ≤ m)
  (hfm : ContMDiff I 𝓘(ℝ) m f)

/-- For Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace` of the sublevel `{f ≤ a}` at
a regular value `a` of a `C^m` function, `1 ≤ m`, the manifold boundary of `{f ≤ a}` is the set
`Continuous.sublevelBoundary` of its points outside the open sublevel `{f < a}`. -/
theorem boundary_scalarRegularSublevel_eq_sublevelBoundary :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    (𝓡∂ (n + 1)).boundary {x | f x ≤ a} = hfm.continuous.sublevelBoundary a := by
  rw [boundary_scalarRegularSublevel hreg hn hm hfm]
  ext x
  exact hfm.continuous.mem_sublevelBoundary_iff_eq.symm

/-- For Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace` of the sublevel `{f ≤ a}` at
a regular value `a` of a `C^m` function, `1 ≤ m`, the manifold interior of `{f ≤ a}` is the range
of the inclusion of the open sublevel `{f < a}`. -/
theorem interior_scalarRegularSublevel_eq_range_inclusion :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    (𝓡∂ (n + 1)).interior {x | f x ≤ a} =
      range (inclusion (s := (hfm.continuous.sublevelOpens a : Set M)) (t := {x | f x ≤ a})
        fun _ hx ↦ (hfm.continuous.mem_sublevelOpens.1 hx).le) := by
  rw [interior_scalarRegularSublevel hreg hn hm hfm]
  ext x
  simp [Subtype.ext_iff]

end TauCeti

namespace TauCeti.HomologicalOrientation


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
noncomputable def sublevelBoundaryDegree (u : C(↥(hg.continuous.sublevelBoundary 0), Circle)) :
    ℤ :=
  haveI := hg.continuous.compactSpace_setOf_le 0
  (oM.comap (TopologicalSpace.Opens.isOpenEmbedding' _)).boundaryDegree hn
    (hg.continuous.isOpenEmbedding_inclusion_preimage_Iio 0)
    (range_inclusion_eq_compl_range_levelInclusion (fun _ ↦ hg.continuous.mem_sublevelOpens) _)
    (isCollared_levelInclusion_of_compactSpace hg h0) u

theorem sublevelBoundaryDegree_def (u : C(↥(hg.continuous.sublevelBoundary 0), Circle)) :
    haveI := hg.continuous.compactSpace_setOf_le 0
    oM.sublevelBoundaryDegree hn hg h0 u =
      (oM.comap (TopologicalSpace.Opens.isOpenEmbedding' _)).boundaryDegree hn
        (hg.continuous.isOpenEmbedding_inclusion_preimage_Iio 0)
        (range_inclusion_eq_compl_range_levelInclusion (fun _ ↦ hg.continuous.mem_sublevelOpens) _)
        (isCollared_levelInclusion_of_compactSpace hg h0) u :=
  (rfl)

/-- The pointwise product of two circle maps on the boundary of `{g ≤ 0}` has the sum of their
boundary degrees on `{g ≤ 0}`. -/
theorem sublevelBoundaryDegree_mul (u v : C(↥(hg.continuous.sublevelBoundary 0), Circle)) :
    oM.sublevelBoundaryDegree hn hg h0 (u * v) =
      oM.sublevelBoundaryDegree hn hg h0 u + oM.sublevelBoundaryDegree hn hg h0 v := by
  have := hg.continuous.compactSpace_setOf_le 0
  simp only [sublevelBoundaryDegree_def, boundaryDegree_mul]

/-- Homotopic circle maps on the boundary of `{g ≤ 0}` have the same boundary degree on
`{g ≤ 0}`. -/
theorem sublevelBoundaryDegree_eq_of_homotopy
    {u v : C(↥(hg.continuous.sublevelBoundary 0), Circle)} (F : u.Homotopy v) :
    oM.sublevelBoundaryDegree hn hg h0 u = oM.sublevelBoundaryDegree hn hg h0 v := by
  have := hg.continuous.compactSpace_setOf_le 0
  rw [sublevelBoundaryDegree_def, sublevelBoundaryDegree_def]
  exact boundaryDegree_eq_of_homotopy _ _ _ _ _ F

/-- A circle map on the boundary of `{g ≤ 0}` that is the restriction of a continuous map
`v : {g ≤ 0} → S¹` has boundary degree `0` on `{g ≤ 0}`. -/
theorem sublevelBoundaryDegree_eq_zero_of_extend_Iic
    {u : C(↥(hg.continuous.sublevelBoundary 0), Circle)} (v : C({x | g x ≤ 0}, Circle))
    (hv : ∀ z : ↥(hg.continuous.sublevelBoundary 0), v z = u z) :
    oM.sublevelBoundaryDegree hn hg h0 u = 0 := by
  have := hg.continuous.compactSpace_setOf_le 0
  rw [sublevelBoundaryDegree_def]
  exact boundaryDegree_eq_zero_of_extend _ _ _ _ _ v hv

end TauCeti.HomologicalOrientation

end
