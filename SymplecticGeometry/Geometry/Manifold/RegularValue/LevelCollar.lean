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
# The boundary of a regular sublevel set

Let `g : M → ℝ` be a smooth function on a compact boundaryless manifold, with `0` a regular value.
Then the level set `g⁻¹(0)` is collared in the sublevel set `{g ≤ 0}`: the inclusion
`TauCeti.levelInclusion g 0` is `TauCeti.IsCollared`, by Tau Ceti's
`TauCeti.isCollared_levelInclusion_of_compactSpace`. This file names the other data with which
`{g ≤ 0}` is a compact space with collared boundary in the form that
`TauCeti.HomologicalOrientation.boundaryDegree` takes.

For a continuous `g`, `SymplecticGeometry.sublevelBoundary` is the complement in `{g ≤ 0}` of
the image of the open set `{g < 0}`. Its points are those with `g x = 0`
(`SymplecticGeometry.mem_sublevelBoundary_iff_eq_zero`), and they lie in `{g ≥ 0}`
(`SymplecticGeometry.mem_preimage_Ici_of_mem_sublevelBoundary`). On a compact `M` the sublevel
set is compact (`SymplecticGeometry.compactSpace_setOf_le`), and the inclusion of `{g < 0}` into
it is an open embedding (`SymplecticGeometry.isOpenEmbedding_inclusion_preimage_Iio`), whose image
is the complement of that of `g⁻¹(0)` by Tau Ceti's
`TauCeti.range_inclusion_eq_compl_range_levelInclusion`. With the collar, on a closed surface `M`
oriented by `oM` and for a smooth `g`, they give the boundary degree of a circle-valued map on
`sublevelBoundary`, taken on the surface `{g ≤ 0}` whose interior `{g < 0}` is oriented by the
restriction of `oM` (`TauCeti.HomologicalOrientation.sublevelBoundaryDegree`), with its product
formula, its homotopy invariance and its vanishing for maps that extend over `{g ≤ 0}`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1 (the product structure of a band without critical points).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.25 (collars).
-/

public section
public section

open Set TauCeti Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] {g : M → ℝ}

/-- For a continuous `g : M → ℝ`, the points of the sublevel set `{g ≤ 0}` outside the image of
the open set `{g < 0}`, taken as a `TopologicalSpace.Opens M`; these are the points with
`g x = 0`. When `0` is a regular value of a smooth `g`, this is the boundary of `{g ≤ 0}`, in the
form that the boundary degree (`TauCeti.HomologicalOrientation.boundaryDegree`) takes. For
other `g` it need not be the frontier of `{g ≤ 0}`: for `g = 0` it is all of `M`. -/
noncomputable abbrev sublevelBoundary (hg : Continuous g) : Set {x | g x ≤ 0} :=
  (range (inclusion (s := (hg.sublevelOpens 0 : Set M)) (t := {x | g x ≤ 0})
    fun _ hx ↦ (hg.mem_sublevelOpens.1 hx).le))ᶜ

/-- A point `x` of `{g ≤ 0}` lies on the boundary `sublevelBoundary hg` if and only if
`0 ≤ g x`. -/
theorem mem_sublevelBoundary_iff {hg : Continuous g} {x : {x | g x ≤ 0}} :
    x ∈ sublevelBoundary hg ↔ 0 ≤ g x := by
  simp [Subtype.ext_iff]

/-- A point `x` of `{g ≤ 0}` lies in `sublevelBoundary hg` if and only if `g x = 0`. -/
theorem mem_sublevelBoundary_iff_eq_zero {hg : Continuous g} {x : {x | g x ≤ 0}} :
    x ∈ sublevelBoundary hg ↔ g x = 0 :=
  mem_sublevelBoundary_iff.trans ⟨x.property.out.antisymm, ge_of_eq⟩

/-- The inclusion of the open set `{g < 0}` into `{g ≤ 0}` is an open embedding. -/
theorem isOpenEmbedding_inclusion_preimage_Iio (hg : Continuous g) :
    IsOpenEmbedding (inclusion (s := (hg.sublevelOpens 0 : Set M)) (t := {x | g x ≤ 0})
      fun _ hx ↦ (hg.mem_sublevelOpens.1 hx).le) :=
  IsOpenEmbedding.inclusion _ ((hg.sublevelOpens 0).isOpen.preimage continuous_subtypeVal)

/-- On a compact space, the sublevel set `{g ≤ 0}` of a continuous `g` is compact. -/
theorem compactSpace_setOf_le [CompactSpace M] (hg : Continuous g) :
    CompactSpace {x | g x ≤ 0} :=
  isCompact_iff_compactSpace.1 (isClosed_le hg continuous_const).isCompact

/-- A point of `sublevelBoundary hg` lies in `{g ≥ 0}`. -/
theorem mem_preimage_Ici_of_mem_sublevelBoundary {hg : Continuous g} {x : {x | g x ≤ 0}}
    (hx : x ∈ sublevelBoundary hg) : (x : M) ∈ g ⁻¹' Ici 0 :=
  mem_preimage.2 (mem_Ici.2 (mem_sublevelBoundary_iff.1 hx))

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
