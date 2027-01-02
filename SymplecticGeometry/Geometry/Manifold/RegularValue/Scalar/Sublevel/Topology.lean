/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Topology

/-!
# A local lemma on the topology of sublevels at a regular point

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Manifold/RegularValue/Scalar/Sublevel/Topology.lean`, as of the commit
`cfcbe3fbcc` of Tau Ceti, from which it was copied. It contains only
`TauCeti.exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt`: an interior `C¹` regular point
`x` of `f : M → ℝ` has arbitrarily small open neighbourhoods `U` in which both `U ∩ {f ≤ f x}` and
`U ∩ {f < f x}` are path-connected. Tau Ceti pulls these neighbourhoods back along `extChartAt` from
`HasStrictFDerivAt.exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt`.

The declaration keeps its Tau Ceti name, namespace, statement, proof and docstring. It differs
from Tau Ceti's in two ways: it is public, where Tau Ceti's is `private`, since
`SymplecticGeometry.IsDomainWithBoundary.eventually_mem_iff_le_zero` uses it; and this file leaves
out the imports of Tau Ceti's file that the declaration does not need. Because it is public, a move
of Tau Ceti past this commit keeps this file: it can be deleted only once Tau Ceti makes this
declaration public.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.47 (regular sublevel sets are regular domains).
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section Topology

variable {f : M → ℝ}

/-- Pull back the normed-space path-connectedness neighbourhoods along `extChartAt I x` at an
interior `C¹` regular point `x` of `f`. -/
theorem exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt {x : M}
    (hxreg : IsRegularPoint I 𝓘(ℝ) f x) (hfx : ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hxI : I.IsInteriorPoint x) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧
      IsPathConnected (U ∩ {y | f y ≤ f x}) ∧ IsPathConnected (U ∩ {y | f y < f x}) := by
  set e := extChartAt I x
  have htgt : e.target ∈ 𝓝 (e x) :=
    nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hxI) ▸ extChartAt_target_mem_nhdsWithin x
  have hsymm : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm (I := I) x
  have hexx : e.symm (e x) = x := extChartAt_to_inv (I := I) x
  have hW : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e x) :=
    inter_mem htgt (hsymm.preimage_mem_nhds (hexx.symm ▸ hN))
  have hg1 : ContDiffAt ℝ 1 (f ∘ e.symm) (e x) :=
    hfx.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hxI
  have hg : HasStrictFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) :=
    hg1.hasStrictFDerivAt_fderiv one_ne_zero
  have hD : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := by
    rw [ne_eq, ← mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt
      hg.differentiableAt]
    exact isRegularPoint_iff_notMem_criticalPoints.1 hxreg
  obtain ⟨V, hVopen, hpV, hVW, hVle, hVlt⟩ :=
    hg.exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt hD hW
  set U := e.source ∩ e ⁻¹' V
  have hUopen : IsOpen U := isOpen_extChartAt_preimage' x hVopen
  have hcont : ContinuousOn e.symm V :=
    (continuousOn_extChartAt_symm x).mono (hVW.trans inter_subset_left)
  have hfe : (f ∘ e.symm) (e x) = f x := congrArg f hexx
  have himage : ∀ {P : ℝ → Prop},
      e.symm '' (V ∩ {z | P ((f ∘ e.symm) z)}) = U ∩ {y | P (f y)} := fun {P} ↦ by
    have hV : V ∩ {z | P ((f ∘ e.symm) z)} = e.target ∩ (V ∩ e.symm ⁻¹' {y | P (f y)}) := by
      rw [← inter_assoc, inter_eq_right.2 (hVW.trans inter_subset_left)]
      rfl
    rw [hV, e.symm_image_target_inter_eq', preimage_inter, inter_left_comm,
      e.source_inter_preimage_inv_preimage, inter_left_comm, ← inter_assoc]
  refine ⟨U, hUopen, ⟨mem_extChartAt_source x, hpV⟩, fun y ⟨hys, hyV⟩ ↦ ?_, ?_, ?_⟩
  · simpa only [mem_preimage, e.left_inv hys] using (hVW hyV).2
  · rw [← himage (P := (· ≤ f x))]
    exact (hfe ▸ hVle).image' (hcont.mono inter_subset_left)
  · rw [← himage (P := (· < f x))]
    exact (hfe ▸ hVlt).image' (hcont.mono inter_subset_left)

end Topology

end TauCeti

end
