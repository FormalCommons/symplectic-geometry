/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The Leibniz rule for the weak `∂̄`

On a complex manifold `M`, if `u : M → ℂ` satisfies the weak equation `∂̄u = f` on an open set
`Ω` (`SymplecticGeometry.HasWeakDbarOn`), and `η : M → ℂ` is smooth on `Ω`, then
`∂̄(η u) = η f + u ∂̄η` weakly on `Ω`, where `∂̄η` is the classical `∂̄` of `η`.

In the preferred chart `φ` at a point, on the chart image `D` of `Ω`, this is the product rule for
distributional derivatives: for a test function `θ` with compact support in `D`, the product
`(η ∘ φ.symm) θ` is again a test function with compact support in `D`, and the product rule for
the conjugate Wirtinger derivative (Tau Ceti's `TauCeti.conjWirtingerDeriv_fun_mul`) splits
`∂̄((η ∘ φ.symm) θ)` into `(η ∘ φ.symm) ∂̄θ + θ ∂̄(η ∘ φ.symm)`. The argument is the one of Tau
Ceti's `TauCeti.HasWeakLineDerivOn.contDiffOn_smul` for weak directional derivatives on an open
set of a vector space, carried out here for the conjugate Wirtinger derivative in the charts.

## Main results

* `SymplecticGeometry.HasWeakDbarOn.contMDiffOn_mul`: the Leibniz rule
  `∂̄(η u) = η ∂̄u + u ∂̄η` for the weak equation `∂̄u = f` and a factor `η` smooth on `Ω`.

## References

* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] {Ω : Set M}

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

/-- **The Leibniz rule for the weak `∂̄`.** On a complex manifold, if `∂̄u = f` weakly on an open
set `Ω` and `η : M → ℂ` is smooth on `Ω`, then `∂̄(η u) = η f + u ∂̄η` weakly on `Ω`, where `∂̄η`
is the `1`-form whose value at `p` is the classical `∂̄η` at `p` (Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.dbarFunction` for the complex structure of `M`). Nothing is
assumed about `η` off `Ω`, nor about its boundedness on `Ω`. -/
theorem HasWeakDbarOn.contMDiffOn_mul (hΩ : IsOpen Ω) {u : M → ℂ}
    {f : RoughForm 𝓘(ℝ, E) M ℂ 1} (h : HasWeakDbarOn Ω u f) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) :
    HasWeakDbarOn Ω (fun p ↦ η p * u p) fun p ↦ η p • f p +
      u p • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) ℂ (0 : Fin 1)
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p) := by
  rw [hasWeakDbarOn_def] at h ⊢
  intro x v
  set α : RoughForm 𝓘(ℝ, E) M ℂ 1 := fun p ↦ η p • f p +
    u p • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) ℂ (0 : Fin 1)
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p) with hα
  obtain ⟨hu, hf, hw⟩ := h x v
  set φ := extChartAt 𝓘(ℝ, E) x
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage (I := 𝓘(ℝ, E)) hΩ x
  -- The reading of `η` is smooth on the chart image of `Ω`.
  have hr : ContDiffOn ℝ ∞ (η ∘ φ.symm) D := hη.contDiffOn_comp_extChartAt_symm x
  have hdr : ContinuousOn (fun y ↦ conjWirtingerDeriv (η ∘ φ.symm) y v) D :=
    (hr.conjWirtingerDeriv_apply_of_isOpen (m := 0) hD (by simp) v).continuousOn
  -- On the chart image of `Ω`, the reading of `α` is `η f + u ∂̄η` read in the chart.
  have hpull : EqOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α y ![v])
      (fun y ↦ (η ∘ φ.symm) y * mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) f y ![v] +
        u (φ.symm y) * conjWirtingerDeriv (η ∘ φ.symm) y v) D := fun y hy ↦ by
    have hd : mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
        (fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) ℂ (0 : Fin 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p)) y ![v] =
        conjWirtingerDeriv (η ∘ φ.symm) y v :=
      SmoothAlmostComplexStructure.mpullbackWithin_extChartAt_symm_ofSubsingleton_dbarFunction_apply
        x hy.1 η v
    dsimp only
    rw [← hd]
    simp only [hα, mpullbackWithin_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Function.comp_apply]
  refine ⟨hu.continuousOn_mul hr.continuousOn hD.isLocallyClosed,
    (locallyIntegrableOn_congr (ae_restrict_of_forall_mem hD.measurableSet hpull)).2
      ((hf.continuousOn_mul hr.continuousOn hD.isLocallyClosed).add
        (hu.mul_continuousOn hdr hD.isLocallyClosed)), fun θ hθ hθc hθD ↦ ?_⟩
  -- The test function `(η ∘ φ.symm) θ`.
  set g : E → ℂ := fun y ↦ (η ∘ φ.symm) y * θ y
  have hg : ContDiff ℝ ∞ g := by
    simpa [g] using (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right hr
      hθ.contDiffOn hD hθD
  have hgc : HasCompactSupport g := hθc.mul_left
  have hgD : tsupport g ⊆ D := (tsupport_mul_subset_right ..).trans hθD
  -- The product rule for `∂̄g` on the chart image of `Ω`.
  have hdg : ∀ y ∈ D, conjWirtingerDeriv g y v =
      (η ∘ φ.symm) y * conjWirtingerDeriv θ y v + θ y * conjWirtingerDeriv (η ∘ φ.symm) y v :=
    fun y hy ↦ by
      rw [conjWirtingerDeriv_fun_mul
        ((hr.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp))
        (hθ.differentiable (by simp) y)]
      simp only [add_apply, smul_apply, smul_eq_mul]
  -- The error term `u θ ∂̄(η ∘ φ.symm)` is integrable on the chart image of `Ω`.
  have hsupp : tsupport (fun y ↦ conjWirtingerDeriv (η ∘ φ.symm) y v * θ y) ⊆ D :=
    (tsupport_mul_subset_right ..).trans hθD
  have i₂ : Integrable (fun y ↦ u (φ.symm y) * (conjWirtingerDeriv (η ∘ φ.symm) y v * θ y))
      ((Module.finBasis ℝ E).addHaar.restrict D) :=
    (hu.integrable_smul_right_of_hasCompactSupport
      ((hdr.mul hθ.continuous.continuousOn).mono hsupp) hθc.mul_left hsupp).restrict
  -- Test the equation for `u` against `g`, and split both sides.
  have hL : ∫ y in D, η (φ.symm y) * u (φ.symm y) * conjWirtingerDeriv θ y v
        ∂(Module.finBasis ℝ E).addHaar =
      ∫ y in D, u (φ.symm y) * conjWirtingerDeriv g y v ∂(Module.finBasis ℝ E).addHaar -
        ∫ y in D, u (φ.symm y) * (conjWirtingerDeriv (η ∘ φ.symm) y v * θ y)
          ∂(Module.finBasis ℝ E).addHaar := by
    rw [← integral_sub (hu.integrable_mul_conjWirtingerDeriv (hg.of_le (by simp)) hgc hgD v) i₂]
    refine setIntegral_congr_fun hD.measurableSet fun y hy ↦ ?_
    rw [hdg y hy, Function.comp_apply]
    ring
  have hR : ∫ y in D, mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α y ![v] * θ y
        ∂(Module.finBasis ℝ E).addHaar =
      ∫ y in D, mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) f y ![v] * g y
          ∂(Module.finBasis ℝ E).addHaar +
        ∫ y in D, u (φ.symm y) * (conjWirtingerDeriv (η ∘ φ.symm) y v * θ y)
          ∂(Module.finBasis ℝ E).addHaar := by
    rw [← integral_add (by simpa only [smul_eq_mul] using
      (hf.integrable_smul_right_of_hasCompactSupport hg.continuous.continuousOn hgc
        hgD).restrict) i₂]
    refine setIntegral_congr_fun hD.measurableSet fun y hy ↦ ?_
    refine (congrArg (· * θ y) (hpull hy)).trans ?_
    simp only [g]
    ring
  rw [hL, hR, hw g hg hgc hgD]
  ring

end SymplecticGeometry
