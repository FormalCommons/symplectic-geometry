/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Analysis.Complex.Wirtinger.Leibniz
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
`(η ∘ φ.symm) θ` is again a test function with compact support in `D` (Tau Ceti's
`ContinuousLinearMap.contDiff_of_tsupport_subset_right`), and testing the equation for `u` against
it is split by `MeasureTheory.LocallyIntegrableOn.integral_mul_conjWirtingerDeriv_mul`, the
product rule for the conjugate Wirtinger derivative tested against `θ`. The argument is the one
of Tau Ceti's `TauCeti.HasWeakLineDerivOn.contDiffOn_smul` for weak directional derivatives on
an open set of a vector space, carried out here for the conjugate Wirtinger derivative in the
charts.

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

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- In the chart at `x`, at a point `y` of the chart's target, the `1`-form
`η f + u ∂̄η` reads as `η f + u ∂̄η` read in the chart: `f` by its pullback and `∂̄η` by the
conjugate Wirtinger derivative of `η ∘ φ.symm`. -/
private theorem mpullbackWithin_extChartAt_symm_smul_add_smul_dbarFunction_apply (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) (u η : M → ℂ) (f : RoughForm 𝓘(ℝ, E) M ℂ 1)
    (v : E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E))
        (fun p ↦ η p • f p +
          u p • ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) ℂ (0 : Fin 1)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p)) y ![v] =
      η ((extChartAt 𝓘(ℝ, E) x).symm y) *
          mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y ![v] +
        u ((extChartAt 𝓘(ℝ, E) x).symm y) *
          conjWirtingerDeriv (η ∘ (extChartAt 𝓘(ℝ, E) x).symm) y v := by
  have hd : mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E))
      (fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) ℂ (0 : Fin 1)
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p)) y ![v] =
      conjWirtingerDeriv (η ∘ (extChartAt 𝓘(ℝ, E) x).symm) y v :=
    SmoothAlmostComplexStructure.mpullbackWithin_extChartAt_symm_ofSubsingleton_dbarFunction_apply
      x hy η v
  rw [← hd]
  simp only [mpullbackWithin_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]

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
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p)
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
        u (φ.symm y) * conjWirtingerDeriv (η ∘ φ.symm) y v) D := fun y hy ↦
    mpullbackWithin_extChartAt_symm_smul_add_smul_dbarFunction_apply x hy.1 u η f v
  refine ⟨hu.continuousOn_mul hr.continuousOn hD.isLocallyClosed,
    (locallyIntegrableOn_congr (ae_restrict_of_forall_mem hD.measurableSet hpull)).2
      ((hf.continuousOn_mul hr.continuousOn hD.isLocallyClosed).add
        (hu.mul_continuousOn hdr hD.isLocallyClosed)), fun θ hθ hθc hθD ↦ ?_⟩
  -- The test function `(η ∘ φ.symm) θ`.
  set g : E → ℂ := fun y ↦ (η ∘ φ.symm) y * θ y
  have hg : ContDiff ℝ ∞ g := by
    simpa [g] using (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right hr
      hθ.contDiffOn hD hθD
  have hgD : tsupport g ⊆ D := (tsupport_mul_subset_right ..).trans hθD
  have hr₁ : ContDiffOn ℝ 1 (η ∘ φ.symm) D := hr.of_le (by simp)
  -- The error term `u θ ∂̄(η ∘ φ.symm)`, and the Leibniz rule tested against `θ`.
  have i₂ := hu.integrable_mul_conjWirtingerDeriv_mul hD hr₁ hθ.continuous hθc hθD v
  have hL := hu.integral_mul_conjWirtingerDeriv_mul hD hr₁ (hθ.of_le (by simp)) hθc hθD v
  have hR : ∫ y in D, mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α y ![v] * θ y
        ∂(Module.finBasis ℝ E).addHaar =
      ∫ y in D, mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) f y ![v] * g y
          ∂(Module.finBasis ℝ E).addHaar +
        ∫ y in D, u (φ.symm y) * (conjWirtingerDeriv (η ∘ φ.symm) y v * θ y)
          ∂(Module.finBasis ℝ E).addHaar := by
    rw [← integral_add (by simpa only [smul_eq_mul] using
      (hf.integrable_smul_right_of_hasCompactSupport hg.continuous.continuousOn hθc.mul_left
        hgD).restrict) i₂]
    refine setIntegral_congr_fun hD.measurableSet fun y hy ↦ ?_
    refine (congrArg (· * θ y) (hpull hy)).trans ?_
    simp only [g]
    ring
  have hw' := hw g hg hθc.mul_left hgD
  simp only [g, Function.comp_apply] at hL hR hw' ⊢
  rw [hR]
  linear_combination hw' - hL

end SymplecticGeometry
