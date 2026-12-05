/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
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

The same holds one degree up: if a `1`-form `f` satisfies the weak equation `∂̄f = h` on `Ω`
(`SymplecticGeometry.HasWeakDbarOneOn`), then `∂̄(η f) = η h + ∂̄η ∧ f` weakly on `Ω`, the wedge
being Tau Ceti's `TauCeti.RoughForm.wedgeWith` for the multiplication of `ℂ`, which takes
`(v, w)` to `∂̄η(v) f(w) - ∂̄η(w) f(v)`. In the chart, the equation for `f` is tested against
`(η ∘ φ.symm) θ`, and the product rule is applied to each of the two terms `f(w) ∂̄θ(v)` and
`f(v) ∂̄θ(w)` of the weak equation; the pullback of the wedge is evaluated by
`TauCeti.mpullbackWithin_wedgeWith` and `TauCeti.RoughForm.wedgeWith_apply_one_one`.

## Main results

* `SymplecticGeometry.HasWeakDbarOn.contMDiffOn_mul`: the Leibniz rule
  `∂̄(η u) = η ∂̄u + u ∂̄η` for the weak equation `∂̄u = f` and a factor `η` smooth on `Ω`.
* `SymplecticGeometry.HasWeakDbarOneOn.contMDiffOn_smul`: the Leibniz rule
  `∂̄(η f) = η ∂̄f + ∂̄η ∧ f` for the weak equation `∂̄f = h` of a `1`-form and a factor `η`
  smooth on `Ω`.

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

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- In the chart at `x`, at a point `y` of the chart's target, the `2`-form `η h + ∂̄η ∧ f`
reads on `(v, w)` as `η h (v, w) + ∂̄η(v) f(w) - ∂̄η(w) f(v)` read in the chart: `h` and `f` by
their pullbacks and `∂̄η` by the conjugate Wirtinger derivative of `η ∘ φ.symm`. -/
private theorem mpullbackWithin_extChartAt_symm_smul_add_wedgeWith_dbarFunction_apply (x : M)
    {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) (η : M → ℂ) (f : RoughForm 𝓘(ℝ, E) M ℂ 1)
    (h : RoughForm 𝓘(ℝ, E) M ℂ 2) (v w : E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E))
        ((fun p ↦ η p • h p) + RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) ℂ (0 : Fin 1)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p) :
            RoughForm 𝓘(ℝ, E) M ℂ 1) f) y ![v, w] =
      η ((extChartAt 𝓘(ℝ, E) x).symm y) *
          mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) h y
            ![v, w] +
        (conjWirtingerDeriv (η ∘ (extChartAt 𝓘(ℝ, E) x).symm) y v *
            mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y
              ![w] -
          conjWirtingerDeriv (η ∘ (extChartAt 𝓘(ℝ, E) x).symm) y w *
            mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y
              ![v]) := by
  have hd (u : E) :=
    SmoothAlmostComplexStructure.mpullbackWithin_extChartAt_symm_ofSubsingleton_dbarFunction_apply
      x hy η u
  rw [← hd v, ← hd w]
  rw [mpullbackWithin_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    mpullbackWithin_wedgeWith, RoughForm.wedgeWith_apply_one_one _ _ _ y v w]
  simp only [mpullbackWithin_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.mul_apply']

/-- **The Leibniz rule for the weak `∂̄` of a `1`-form.** On a complex manifold, if `∂̄f = h`
weakly on an open set `Ω` for a `1`-form `f` and a `2`-form `h`, and `η : M → ℂ` is smooth on
`Ω`, then `∂̄(η f) = η h + ∂̄η ∧ f` weakly on `Ω`. Here `∂̄η` is the `1`-form whose value at `p`
is the classical `∂̄η` at `p` (Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.dbarFunction`
for the complex structure of `M`), and the wedge is Tau Ceti's `TauCeti.RoughForm.wedgeWith`
for the multiplication of `ℂ`, so that `(∂̄η ∧ f)(v, w) = ∂̄η(v) f(w) - ∂̄η(w) f(v)`. Nothing is
assumed about `η` off `Ω`, nor about its boundedness on `Ω`. -/
theorem HasWeakDbarOneOn.contMDiffOn_smul (hΩ : IsOpen Ω) {f : RoughForm 𝓘(ℝ, E) M ℂ 1}
    {h : RoughForm 𝓘(ℝ, E) M ℂ 2} (H : HasWeakDbarOneOn Ω f h) {η : M → ℂ}
    (hη : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω) :
    HasWeakDbarOneOn Ω (fun p ↦ η p • f p) ((fun p ↦ η p • h p) +
      RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) ℂ (0 : Fin 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p) :
          RoughForm 𝓘(ℝ, E) M ℂ 1) f) := by
  rw [hasWeakDbarOneOn_def] at H ⊢
  intro x v w
  obtain ⟨hfv, hh, hw⟩ := H x v w
  obtain ⟨hfw, -, -⟩ := H x w v
  set φ := extChartAt 𝓘(ℝ, E) x
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  set F : E → E → ℂ := fun u y ↦
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) f y ![u] with hF
  set r : E → ℂ := η ∘ φ.symm with hr_def
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage (I := 𝓘(ℝ, E)) hΩ x
  -- The reading of `η` is smooth on the chart image of `Ω`.
  have hr : ContDiffOn ℝ ∞ r D := hη.contDiffOn_comp_extChartAt_symm x
  have hr₁ : ContDiffOn ℝ 1 r D := hr.of_le (by simp)
  have hdr (u : E) : ContinuousOn (fun y ↦ conjWirtingerDeriv r y u) D :=
    (hr.conjWirtingerDeriv_apply_of_isOpen (m := 0) hD (by simp) u).continuousOn
  -- The readings of `η f` and of `η h + ∂̄η ∧ f` in the chart.
  have hpf (u : E) (y : E) : mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
      (fun p ↦ η p • f p) y ![u] = r y * F u y := by
    simp only [hF, hr_def, mpullbackWithin_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, Function.comp_apply]
  have hpull : EqOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
        ((fun p ↦ η p • h p) + RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) ℂ (0 : Fin 1)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction η p) :
            RoughForm 𝓘(ℝ, E) M ℂ 1) f) y ![v, w])
      (fun y ↦ r y * mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) h y ![v, w] +
        (conjWirtingerDeriv r y v * F w y - conjWirtingerDeriv r y w * F v y)) D :=
    fun y hy ↦ mpullbackWithin_extChartAt_symm_smul_add_wedgeWith_dbarFunction_apply x hy.1 η f h
      v w
  simp only [hpf]
  refine ⟨hfv.continuousOn_mul hr.continuousOn hD.isLocallyClosed,
    (locallyIntegrableOn_congr (ae_restrict_of_forall_mem hD.measurableSet hpull)).2
      ((hh.continuousOn_mul hr.continuousOn hD.isLocallyClosed).add
        ((hfw.continuousOn_mul (hdr v) hD.isLocallyClosed).sub
          (hfv.continuousOn_mul (hdr w) hD.isLocallyClosed))), fun θ hθ hθc hθD ↦ ?_⟩
  -- The test function `(η ∘ φ.symm) θ`.
  set g : E → ℂ := fun y ↦ r y * θ y
  have hg : ContDiff ℝ ∞ g := by
    simpa [g] using (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right hr
      hθ.contDiffOn hD hθD
  have hgc : HasCompactSupport g := hθc.mul_left
  have hgD : tsupport g ⊆ D := (tsupport_mul_subset_right ..).trans hθD
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  -- The Leibniz rule tested against `θ`, for the readings of `f` on `w` and on `v`.
  have hLv := hfw.integral_mul_conjWirtingerDeriv_mul hD hr₁ hθ₁ hθc hθD v
  have hLw := hfv.integral_mul_conjWirtingerDeriv_mul hD hr₁ hθ₁ hθc hθD w
  have iv := hfw.integrable_mul_conjWirtingerDeriv_mul hD hr₁ hθ.continuous hθc hθD v
  have iw := hfv.integrable_mul_conjWirtingerDeriv_mul hD hr₁ hθ.continuous hθc hθD w
  have hrf {u : E} (hu : LocallyIntegrableOn (F u) D (Module.finBasis ℝ E).addHaar) (z : E) :
      Integrable (fun y ↦ r y * F u y * conjWirtingerDeriv θ y z)
      ((Module.finBasis ℝ E).addHaar.restrict D) := by
    simpa only [smul_eq_mul] using (hu.continuousOn_smul_of_isOpen hD
      hr.continuousOn).integrable_mul_conjWirtingerDeriv hθ₁ hθc hθD z
  have hw' := hw g hg hgc hgD
  rw [integral_sub (hfw.integrable_mul_conjWirtingerDeriv hg₁ hgc hgD v)
    (hfv.integrable_mul_conjWirtingerDeriv hg₁ hgc hgD w)] at hw'
  have hR : ∫ y in D, (r y * mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) h y ![v, w] +
          (conjWirtingerDeriv r y v * F w y - conjWirtingerDeriv r y w * F v y)) * θ y
        ∂(Module.finBasis ℝ E).addHaar =
      ∫ y in D, mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) h y ![v, w] * g y
          ∂(Module.finBasis ℝ E).addHaar +
        (∫ y in D, F w y * (conjWirtingerDeriv r y v * θ y) ∂(Module.finBasis ℝ E).addHaar -
          ∫ y in D, F v y * (conjWirtingerDeriv r y w * θ y) ∂(Module.finBasis ℝ E).addHaar) := by
    rw [← integral_sub iv iw, ← integral_add (by simpa only [smul_eq_mul] using
      (hh.integrable_smul_right_of_hasCompactSupport hg.continuous.continuousOn hgc
        hgD).restrict) (iv.sub iw : Integrable (fun y ↦ _ - _) _)]
    refine setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_
    simp only [g]
    ring
  rw [integral_sub (hrf hfw v) (hrf hfv w),
    setIntegral_congr_fun hD.measurableSet fun y hy ↦ congrArg (· * θ y) (hpull hy), hR]
  simp only [g] at hw' hLv hLw
  linear_combination hw' - hLv + hLw

end SymplecticGeometry
