/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity

/-!
# A step of the removal of punctures of pseudoholomorphic maps in a manifold

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Symplectic/Floer/Compactness/RemovableSingularity.lean`, as of the commit
`9417c6f053b8881b189573ee368b2d9a9610d05a` of Tau Ceti. It contains a step of the proof of Tau
Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`, and not
that theorem, which the library takes from Tau Ceti:

* `TauCeti.SmoothTwoForm.contMDiffAt_update_of_eq_chart`: a map whose coordinate expression in a
  chart extends to a `Cⁿ` map across a point is `Cⁿ` there, once updated to the matching value.

It is stated under its Tau Ceti name and namespace, with Tau Ceti's statement, proof and
docstring. The changes are these: it is public, where Tau Ceti's is `private`, since
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/RemovableSingularity.lean` uses it;
the variables of Tau Ceti's file that it does not use, and with them the `omit` line before it,
are left out; of Tau Ceti's `open` lines, the first is kept, the scoped one keeps only
`Manifold`, and `open SmoothAlmostComplexStructure` is left out; and this file imports Tau Ceti's
file in place of the imports of that file. Because of the first change, a move of Tau Ceti past
this commit keeps this file: it can be deleted only once Tau Ceti makes this declaration public.

The copy of `integrableOn_sq_norm_fderiv_one_ball`, a second step of that proof, was deleted at
the move of the library to Tau Ceti's commit `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`: Tau Ceti
no longer has it there, and its public
`TauCeti.integrableOn_sq_norm_fderiv_apply_ball_of_le_mul_add` says more.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless]

/-- **Back to the manifold.** Let `φ` be the chart at `q` and `L` linear coordinates on its model
space. Let `f` be `Cⁿ` on a disc about the complex coordinate `w₀` of `z₀`, with value `L (φ q)`
at `w₀`, and away from `w₀` let `f` be the coordinate expression `L ∘ φ ∘ u` of a map `u` with
values in the chart source. Then `u`, updated at `z₀` to `q`, is `Cⁿ` at `z₀`. -/
theorem contMDiffAt_update_of_eq_chart {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (q : M) (L : E ≃L[ℝ] W) {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {f : ℂ → W} {b : ℝ}
    (hb : 0 < b) {n : ℕ∞} (hf : ContDiffOn ℝ n f (ball (equivRealProdCLM.symm z₀) b))
    (hf₀ : f (equivRealProdCLM.symm z₀) = L (extChartAt I q q))
    (hfu : ∀ w ∈ ball (equivRealProdCLM.symm z₀) b \ {equivRealProdCLM.symm z₀},
      u (equivRealProdCLM w) ∈ (extChartAt I q).source ∧
        f w = L (extChartAt I q (u (equivRealProdCLM w)))) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (Function.update u z₀ q) z₀ := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set φ := extChartAt I q
  -- Near `z₀` the updated map is `φ⁻¹ ∘ L⁻¹ ∘ f` in the complex coordinate.
  have heq : (fun z ↦ φ.symm (L.symm (f (L'.symm z)))) =ᶠ[𝓝 z₀] Function.update u z₀ q := by
    filter_upwards [L'.symm.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hb)]
      with z hz
    by_cases hz₀ : z = z₀
    · subst hz₀
      simp [hf₀, φ]
    · obtain ⟨hs, hfz⟩ := hfu _ ⟨hz, fun h ↦ hz₀ (L'.symm.injective h)⟩
      simp only [L', ContinuousLinearEquiv.apply_symm_apply] at hs hfz
      rw [Function.update_of_ne hz₀, hfz, L.symm_apply_apply, φ.left_inv hs]
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I n φ.symm (L.symm (f (L'.symm z₀))) := by
    rw [hf₀, L.symm_apply_apply]
    exact (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
  have hfn : ContDiffAt ℝ n f (L'.symm z₀) :=
    hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hb))
  exact (hsymm.comp z₀ (L.symm.contDiff.contDiffAt.comp _
    (hfn.comp _ L'.symm.contDiff.contDiffAt)).contMDiffAt).congr_of_eventuallyEq heq.symm

end TauCeti.SmoothTwoForm
