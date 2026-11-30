/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior

/-!
# The strict sublevel in the sublevel manifold

Let `f : M → ℝ` be a `C^m` function, `1 ≤ m`, on a boundaryless manifold modelled on a real space
of dimension `n + 1`, and let `a` be a regular value of `f`. Tau Ceti gives the sublevel
`{x | f x ≤ a}` the atlas `TauCeti.scalarRegularSublevelChartedSpace`, modelled on
`EuclideanHalfSpace (n + 1)`, and proves that the inclusion of the sublevel into `M` is `C^m`
(`TauCeti.contMDiff_subtypeVal_scalarRegularSublevel`).

This file goes the other way on the strict sublevel: for an open set `U` of `M` contained in
`{x | f x < a}`, with its open-subset manifold structure, the inclusion of `U` into the sublevel
manifold is `C^m` (`TauCeti.contMDiff_codRestrict_scalarRegularSublevel`). Taking
`U = {x | f x < a}` gives the smoothness of the inclusion of the strict sublevel.

The proof reads the inclusion in the preferred chart of the sublevel at a point `x` of `U`. By
`TauCeti.exists_scalarRegularSublevelChartAt_of_lt`, near `x` this chart is the extended chart
of `M` at `x`, followed by a fixed linear equivalence and a translation, so the inclusion is
`C^m` at `x`.

On the strict sublevel, the inclusion of the sublevel into `M` is moreover a `C^m` local
diffeomorphism (`TauCeti.isLocalDiffeomorphAt_subtypeVal_scalarRegularSublevel`): these are the
interior points of the sublevel (`TauCeti.interior_scalarRegularSublevel`), and there the
differential of the inclusion is invertible
(`TauCeti.isInvertible_mfderiv_subtypeVal_scalarRegularSublevel`), so Tau Ceti's inverse function
theorem `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv` applies. So the inclusion into `M` of
Tau Ceti's charted interior of the sublevel, modelled on `ℝⁿ⁺¹`, is a `C^m` local diffeomorphism
(`TauCeti.isLocalDiffeomorph_coe_interior_scalarRegularSublevel`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.47.
-/

public section

open Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {a : ℝ}
  {n : ℕ} [I.Boundaryless] [FiniteDimensional ℝ E]

/-- Let `a` be a regular value of a `C^m` function `f : M → ℝ`, `1 ≤ m`. The inclusion of an open
set `U ⊆ {x | f x < a}` of `M`, with its open-subset manifold structure, into the sublevel
`{x | f x ≤ a}`, with its preferred atlas modelled on `EuclideanHalfSpace (n + 1)`, is `C^m`. -/
theorem contMDiff_codRestrict_scalarRegularSublevel {m : ℕ∞ω} [IsManifold I m M]
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hfm : ContMDiff I 𝓘(ℝ) m f) {U : Opens M} (hU : (U : Set M) ⊆ f ⁻¹' Iio a) :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    ContMDiff I (𝓡∂ (n + 1)) m
      (codRestrict (Subtype.val : U → M) {x | f x ≤ a} fun x ↦ (hU x.property).le) := by
  let := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
  intro x
  have hcont : Continuous (codRestrict (Subtype.val : U → M) {x | f x ≤ a}
      fun x ↦ (hU x.property).le) := continuous_subtypeVal.codRestrict _
  rw [contMDiffAt_iff_target]
  refine ⟨hcont.continuousAt, ?_⟩
  obtain ⟨r, -, -, happly⟩ := exists_scalarRegularSublevelChartAt_of_lt (hfm.of_le hm) hreg hn
    (x := ⟨x, (hU x.property).le⟩) (hU x.property)
  set T := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
    (F := EuclideanSpace ℝ (Fin (n + 1))) (by rw [hn, finrank_euclideanSpace_fin])
  have hsmooth : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) m
      (fun w : U ↦ T (extChartAt I (x : M) w - extChartAt I (x : M) x) +
        EuclideanSpace.single 0 (2 * r)) x :=
    ((T : E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).contMDiff.contMDiffAt.comp x
      ((contMDiffAt_extChartAt.comp x contMDiff_subtypeVal.contMDiffAt).sub
        contMDiffAt_const)).add contMDiffAt_const
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    ((scalarRegularSublevelChartAt (hfm.of_le hm) hreg hn _).open_source.mem_nhds
      (mem_scalarRegularSublevelChartAt_source (hfm.of_le hm) hreg hn _))] with w hw
  rw [Function.comp_apply, extChartAt_coe, Function.comp_apply,
    scalarRegularSublevelChartedSpace_chartAt, modelWithCornersEuclideanHalfSpace_apply]
  exact (happly _ hw).2

/-- Let `a` be a regular value of a `C^m` function `f : M → ℝ`, `1 ≤ m`. At each point `x` of the
sublevel `{x | f x ≤ a}`, with its preferred atlas, at which `f x < a`, the inclusion of the
sublevel into `M` is a `C^m` local diffeomorphism. -/
theorem isLocalDiffeomorphAt_subtypeVal_scalarRegularSublevel {m : ℕ∞ω} [IsManifold I m M]
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hfm : ContMDiff I 𝓘(ℝ) m f) {x : {x | f x ≤ a}} (hx : f x < a) :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I m (Subtype.val : {x | f x ≤ a} → M) x := by
  let := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn hm hfm
  have : IsManifold I 1 M := IsManifold.of_le hm
  have hint : x ∈ (𝓡∂ (n + 1)).interior {x | f x ≤ a} := by
    rw [interior_scalarRegularSublevel hreg hn hm hfm]
    exact hx
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiff_subtypeVal_scalarRegularSublevel hreg hn hm hfm).contMDiffOn isOpen_univ
    (mem_univ x) hint hm
    (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hfm.of_le hm) hreg hn x).injective
    (by rw [hn, finrank_euclideanSpace_fin])

/-- Let `a` be a regular value of a `C^m` function `f : M → ℝ`, `1 ≤ m`. The inclusion into `M` of
Tau Ceti's charted interior of the sublevel `{x | f x ≤ a}`, with its preferred atlas, is a `C^m`
local diffeomorphism from a manifold modelled on `ℝⁿ⁺¹`. -/
theorem isLocalDiffeomorph_coe_interior_scalarRegularSublevel {m : ℕ∞ω} [IsManifold I m M]
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hfm : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I m
      (fun x : (𝓡∂ (n + 1)).interior {x | f x ≤ a} ↦ ((x : {x | f x ≤ a}) : M)) := by
  let := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn hm hfm
  have : IsManifold (𝓡∂ (n + 1)) 1 {x | f x ≤ a} := IsManifold.of_le hm
  intro x
  have hx : f (x : {x | f x ≤ a}) < a :=
    (interior_scalarRegularSublevel hreg hn hm hfm).subset x.property
  exact ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior x).comp
    (hg := isLocalDiffeomorphAt_subtypeVal_scalarRegularSublevel hreg hn hm hfm hx)


end TauCeti

end
