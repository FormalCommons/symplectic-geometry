/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Support
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Ball

/-!
# A cut-off read through an open partial homeomorphism

For an open partial homeomorphism `e : X → E` into a finite-dimensional real normed space, a point
`x` of its source and a neighbourhood `U` of `x`, there is a smooth `χ : E → ℝ` with values in
`[0, 1]`, equal to `1` near `e x` and with compact support, such that the points of the source of
`e` that `e` sends into `tsupport χ` form a compact subset of `U`
(`OpenPartialHomeomorph.exists_contDiff_isCompact_source_inter_preimage_tsupport_subset`).

The function `χ` is a bump function about `e x` of small radius, from Tau Ceti's
`TauCeti.exists_contDiffBump_tsupport_subset_ball`, with the radius given by
`OpenPartialHomeomorph.exists_ball_subset_target_mapsTo_symm`. Compactness comes from Tau Ceti's
`OpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport`.
-/

public section

open Set
open scoped Topology ContDiff

namespace OpenPartialHomeomorph

/-- For an open partial homeomorphism `e` into a finite-dimensional real normed space, a point `x`
of its source and a neighbourhood `U` of `x`, there is a smooth `χ` with values in `[0, 1]`, equal
to `1` near `e x` and with compact support, such that the set of points of the source of `e` that
`e` sends into `tsupport χ` is compact and lies in `U`. -/
theorem exists_contDiff_isCompact_source_inter_preimage_tsupport_subset
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OpenPartialHomeomorph X E) {x : X} (hx : x ∈ e.source)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧ χ =ᶠ[𝓝 (e x)] 1 ∧
      HasCompactSupport χ ∧ IsCompact (e.source ∩ e ⁻¹' tsupport χ) ∧
      e.source ∩ e ⁻¹' tsupport χ ⊆ U := by
  obtain ⟨ε, hε, hball, hmaps⟩ := e.exists_ball_subset_target_mapsTo_symm hx hU
  obtain ⟨f, hsub⟩ := TauCeti.exists_contDiffBump_tsupport_subset_ball (e x) hε
  have hK : e.source ∩ e ⁻¹' tsupport f = e.symm '' tsupport f :=
    (e.symm_image_eq_source_inter_preimage (hsub.trans hball)).symm
  refine ⟨f, f.contDiff, fun w ↦ ⟨f.nonneg, f.le_one⟩, f.eventuallyEq_one, f.hasCompactSupport,
    ?_, ?_⟩
  · rw [hK]
    exact e.isCompact_symm_image_tsupport_of_hasCompactSupport f.hasCompactSupport
      (hsub.trans hball)
  · rw [hK]
    exact (hmaps.mono_left hsub).image_subset

end OpenPartialHomeomorph
