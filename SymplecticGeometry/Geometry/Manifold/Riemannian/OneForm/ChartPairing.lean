/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.InnerProductSpace.ComplexAlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import SymplecticGeometry.Geometry.Manifold.Riemannian.OneForm.Sharp
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.DegreeOne
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The weighted pairing with a one-form supported in a chart, read in the chart

Let `M` be a manifold modelled on a finite-dimensional real space `E`, with a smooth Riemannian
metric and its volume `μ`, and let `φ = extChartAt 𝓘(ℝ, E) x` be a preferred chart. For a smooth
complex `1`-form `f` with compact support inside an open set `Ω` and the chart source, and a
weight `ψ` smooth on `Ω`, this file writes the weighted pairing

`∫_Ω conj ⟪w, f⟫ e^{-ψ} dμ = ∑ j, ∫_D (φ.symm^* w)(b j) θ_j`

of any rough complex `1`-form `w` with `f` as a finite sum of integrals over the chart image
`D = φ.target ∩ φ.symm ⁻¹' Ω` of `Ω`, for Haar measure, of the readings of `w` in the chart on
the vectors of the basis `b = Module.finBasis ℝ E`, against smooth test functions `θ_j` with
compact support in `D` that do not depend on `w`
(`SymplecticGeometry.exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_sum`). The only
hypothesis on `w` is that its readings are locally integrable on `D`, which is what the weak
equations of `Geometry/Manifold/Complex/Dbar/Weak.lean` provide, and the pairing is then
integrable on `Ω`.

The steps:

* In degree one, `conj ⟪w, f⟫ = w(X) - i w(Y)` for the sharps `X` and `Y` of the real and
  imaginary parts of `f` (`SymplecticGeometry.complexAlternatingFormInner_one_eq_conj` and
  `TauCeti.SmoothForm.sharp_mapCoeff_apply`).
* At a point of the chart target, the value of a `1`-form on a vector field is its reading in the
  chart on the coordinate field, expanded in the basis `b`
  (`TauCeti.RoughForm.apply_extChartAt_symm_eq_sum`, in
  `Geometry/Manifold/DifferentialForm/DegreeOne.lean`). The coordinate fields of `X` and `Y` are
  smooth on the chart target (`ContMDiffAt.contDiffAt_mpullback_symm_of_mem_maximalAtlas`).
* The inverse chart carries Haar measure on `D`, weighted by the Riemannian Jacobian
  `TauCeti.riemannianJacobian` of the inverse chart, to the volume on the image of `D`
  (`Module.Basis.setIntegral_riemannianVolume_image_of_injOn` and
  `Module.Basis.integrableOn_riemannianVolume_image_iff_of_injOn`), and this Jacobian is smooth
  on the chart target (`TauCeti.contDiffOn_riemannianJacobian`). The test function `θ_j` is the
  `j`-th coordinate of the coordinate field of `X - i Y`, times this Jacobian and the weight
  `e^{-ψ ∘ φ.symm}`, extended by zero off `D`.

## Main results

* `TauCeti.SmoothForm.conj_complexAlternatingFormInner_one_eq_sub`: `conj ⟪η, f⟫ = η(X) - i η(Y)`
  for a smooth complex `1`-form `f`.
* `SymplecticGeometry.exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_sum`:
  the weighted pairing with `f` as a sum of chart integrals against test functions.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate MeasureTheory Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- In degree one, the conjugate of the Hermitian pairing `⟪η, f y⟫` with the value of a smooth
complex `1`-form `f` is `η(X) - i η(Y)`, for the sharps `X` and `Y` of the real and imaginary
parts of `f`. -/
theorem TauCeti.SmoothForm.conj_complexAlternatingFormInner_one_eq_sub
    (f : SmoothForm 𝓘(ℝ, E) M ℂ 1)
    (y : M) (η : TangentSpace 𝓘(ℝ, E) y [⋀^Fin 1]→L[ℝ] ℂ) :
    conj (SymplecticGeometry.complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 η (f.val y)) =
      η ![SmoothForm.sharp (SmoothForm.mapCoeff reCLM f) y] -
        I * η ![SmoothForm.sharp (SmoothForm.mapCoeff imCLM f) y] := by
  rw [SymplecticGeometry.complexAlternatingFormInner_one_eq_conj, conj_conj,
    SmoothForm.sharp_mapCoeff_apply,
    SmoothForm.sharp_mapCoeff_apply]

namespace SymplecticGeometry

open TauCeti

/-- The test functions of
`exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_sum`: smooth functions with
compact support in the chart image `D` of `Ω` such that, at each point of `D`, the
Riemannian Jacobian of the inverse chart times the weighted pairing of any `w` with `f` is the sum
of the readings of `w` against them. -/
private theorem exists_chart_testFunctions {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (x : M) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source) :
    ∃ θ : Fin (Module.finrank ℝ E) → E → ℂ,
      (∀ j, ContDiff ℝ ∞ (θ j) ∧ HasCompactSupport (θ j) ∧
        tsupport (θ j) ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω) ∧
      ∀ (w : RoughForm 𝓘(ℝ, E) M ℂ 1),
        ∀ z ∈ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
        riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) x).symm z •
            (conj (complexAlternatingFormInner
              (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x).symm z)) 1
              (w ((extChartAt 𝓘(ℝ, E) x).symm z)) (f.val ((extChartAt 𝓘(ℝ, E) x).symm z))) *
              Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) x).symm z))) =
          ∑ j, mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) w z
            ![Module.finBasis ℝ E j] * θ j z := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set b := Module.finBasis ℝ E
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  set X := SmoothForm.sharp (SmoothForm.mapCoeff reCLM f)
  set Y := SmoothForm.sharp (SmoothForm.mapCoeff imCLM f)
  set Xc : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (fun y ↦ X y)
  set Yc : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (fun y ↦ Y y)
  set ρ := riemannianJacobian (I := 𝓘(ℝ, E)) b φ.symm
  set Θ : Fin (Module.finrank ℝ E) → E → ℂ := fun j z ↦
    ((b.repr (Xc z) j : ℂ) - I * (b.repr (Yc z) j : ℂ)) * ((ρ z * Real.exp (-ψ (φ.symm z)) : ℝ) : ℂ)
  set θ : Fin (Module.finrank ℝ E) → E → ℂ := fun j ↦ D.indicator (Θ j)
  set K := φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  have hφs : (φ.symm : E → M) = (chartAt E x).symm := by simp [φ]
  have hDo : IsOpen D := isOpen_extChartAt_target_inter_preimage hΩ x
  have hK : IsCompact K := hf.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt x).mono fun y hy ↦ (hfΩ hy).2)
  have hKD : K ⊆ D := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨φ.map_source (hfΩ hy).2, by simpa [φ.left_inv (hfΩ hy).2] using (hfΩ hy).1⟩
  -- Off the support of `f`, the fields `X` and `Y` vanish, and so do their coordinate fields.
  have hXY {y : M} (hy : y ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) : X y = 0 ∧ Y y = 0 := by
    have h0 : f.val y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp only [X, Y, SmoothForm.sharp_mapCoeff_apply, h0]
    simp [ContinuousLinearMap.compContinuousAlternatingMap_zero]
  have hΘ0 (j) {z : E} (hz : φ.symm z ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) :
      Θ j z = 0 := by
    have hc : (chartAt E x).symm z ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := by
      rwa [← hφs]
    simp only [Θ, Xc, Yc, VectorField.mpullback, (hXY hc).1, (hXY hc).2, map_zero]
    -- The tangent spaces of the model are `E` itself; `simp` does not see through them.
    refine mul_eq_zero_of_left ?_ _
    change ((b.repr (0 : E)) j : ℂ) - I * ((b.repr (0 : E)) j : ℂ) = 0
    simp
  have hθK (j) : ∀ z ∉ K, θ j z = 0 := by
    intro z hz
    by_cases hzD : z ∈ D
    · rw [show θ j z = Θ j z from indicator_of_mem hzD _]
      exact hΘ0 j fun hy ↦ hz ⟨_, hy, φ.right_inv hzD.1⟩
    · exact indicator_of_notMem hzD _
  have htθ (j) : tsupport (θ j) ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (hθK j z h)) hK.isClosed
  have hmn : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hfield (V : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) :
      ContDiffOn ℝ ∞ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (fun y ↦ V y) :
        E → E) φ.target := fun z hz ↦ by
    have hz' : z ∈ (chartAt E x).target := by simpa [φ] using hz
    exact (ContMDiffAt.contDiffAt_mpullback_symm_of_mem_maximalAtlas (V.contMDiff _) hmn
      (IsManifold.chart_mem_maximalAtlas x) hz').contDiffWithinAt
  have hcoord (j) : ContDiff ℝ ∞ fun v : E ↦ (b.repr v j : ℂ) := by
    convert ofRealCLM.contDiff.comp (LinearMap.toContinuousLinearMap (b.coord j)).contDiff
      using 1
    ext v
    simp
  have hρ : ContDiffOn ℝ ∞ ρ φ.target := by
    refine contDiffOn_riemannianJacobian b (contMDiffOn_extChartAt_symm x) hmn
      (isOpen_extChartAt_target x) fun z hz ↦ ?_
    have h := (isInvertible_mfderivWithin_extChartAt_symm hz)
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
    exact h.injective
  have hexp : ContDiffOn ℝ ∞ (fun z ↦ Real.exp (-ψ (φ.symm z))) D := by
    have h := hψ.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
      fun z hz ↦ hz.2
    exact (contMDiffOn_iff_contDiffOn.1 h).neg.exp
  have hΘ (j) : ContDiffOn ℝ ∞ (Θ j) D :=
    ((((hcoord j).comp_contDiffOn (hfield X)).sub (contDiffOn_const.mul
      ((hcoord j).comp_contDiffOn (hfield Y)))).mono inter_subset_left).mul
      (ofRealCLM.contDiff.comp_contDiffOn ((hρ.mono inter_subset_left).mul hexp))
  have hθ (j) : ContDiff ℝ ∞ (θ j) :=
    (hΘ j).contDiff_indicator_of_isClosed hDo hK.isClosed hKD fun z ⟨hzD, hz⟩ ↦
      by_contra fun h ↦ hz (by simpa [θ, indicator_of_mem hzD] using hθK j z h)
  refine ⟨θ, fun j ↦ ⟨hθ j, hK.of_isClosed_subset (isClosed_tsupport _) (htθ j),
    (htθ j).trans hKD⟩, fun w z hz ↦ ?_⟩
  simp only [θ, indicator_of_mem hz, Θ]
  rw [SmoothForm.conj_complexAlternatingFormInner_one_eq_sub,
    RoughForm.apply_extChartAt_symm_eq_sum w (fun y ↦ X y) hz.1 b,
    RoughForm.apply_extChartAt_symm_eq_sum w (fun y ↦ Y y) hz.1 b]
  simp only [Complex.real_smul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- **The weighted pairing with a `1`-form supported in a chart, in the chart.** Let `M` be a
manifold modelled on `E` with a smooth Riemannian metric and its volume `μ`, `Ω ⊆ M` open, `ψ` a
weight smooth on `Ω`, `φ = extChartAt 𝓘(ℝ, E) x`, `D = φ.target ∩ φ.symm ⁻¹' Ω`, and `f` a
smooth complex `1`-form with compact support inside `Ω` and the source of `φ`. There are smooth
functions `θ j : E → ℂ`, for `j` indexing the basis `b = Module.finBasis ℝ E`, with compact
support inside `D`, such that for every rough complex `1`-form `w` whose readings in the chart on
the `b j` are locally integrable on `D` for Haar measure, `conj ⟪w, f⟫ e^{-ψ}` is integrable on
`Ω` and `∫_Ω conj ⟪w, f⟫ e^{-ψ} dμ = ∑ j, ∫_D (φ.symm^* w)(b j) θ j`. -/
theorem exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_sum {Ω : Set M}
    (hΩ : IsOpen Ω) {ψ : M → ℝ} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (x : M)
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source) :
    ∃ θ : Fin (Module.finrank ℝ E) → E → ℂ,
      (∀ j, ContDiff ℝ ∞ (θ j) ∧ HasCompactSupport (θ j) ∧
        tsupport (θ j) ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω) ∧
      ∀ w : RoughForm 𝓘(ℝ, E) M ℂ 1,
        (∀ j, LocallyIntegrableOn (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
            (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) w z ![Module.finBasis ℝ E j])
          ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω)
          (Module.finBasis ℝ E).addHaar) →
        IntegrableOn (fun y ↦ conj (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1
            (w y) (f.val y)) * Real.exp (-ψ y)) Ω (riemannianVolume 𝓘(ℝ, E) M) ∧
        ∫ y in Ω, conj (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y) (f.val y)) *
            Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M =
          ∑ j, ∫ z in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
            mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) w z
              ![Module.finBasis ℝ E j] * θ j z ∂(Module.finBasis ℝ E).addHaar := by
  obtain ⟨θ, hθ, hpt⟩ := exists_chart_testFunctions hΩ hψ x hf hfΩ
  refine ⟨θ, hθ, fun w hw ↦ ?_⟩
  set φ := extChartAt 𝓘(ℝ, E) x
  set b := Module.finBasis ℝ E
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  have hDo : IsOpen D := isOpen_extChartAt_target_inter_preimage hΩ x
  set g : M → ℂ := fun y ↦
    conj (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y) (f.val y)) *
      Real.exp (-ψ y)
  have hgS : ∀ y ∉ φ.symm '' D, g y = 0 := fun y hy ↦ by
    have hy' : y ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := fun h ↦ hy
      ⟨φ y, ⟨φ.map_source (hfΩ h).2, by simpa [φ.left_inv (hfΩ h).2] using (hfΩ h).1⟩,
        φ.left_inv (hfΩ h).2⟩
    simp only [g, show f.val y = (0 : TangentSpace 𝓘(ℝ, E) y [⋀^Fin 1]→L[ℝ] ℂ) from
      image_eq_zero_of_notMem_tsupport hy', map_zero]
    simp
  have hSΩ : φ.symm '' D ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hint (j) : IntegrableOn (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
      w z ![b j] * θ j z) D b.addHaar := by
    simpa only [smul_eq_mul] using ((hw j).integrable_smul_right_of_hasCompactSupport
      (hθ j).1.continuous.continuousOn (hθ j).2.1 (hθ j).2.2).integrableOn
  have hinj : InjOn φ.symm D := φ.symm.injOn.mono inter_subset_left
  have hdiff : ∀ z ∈ D, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z := fun z hz ↦ by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hz.1
    rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.of_forall_sdiff_eq_zero ?_ hΩ.measurableSet fun y hy ↦ hgS y hy.2
    exact (b.integrableOn_riemannianVolume_image_iff_of_injOn rfl hDo.measurableSet hinj hdiff
      g).2 (IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun j _ ↦ hint j)
        (fun z hz ↦ (hpt w z hz).symm) hDo.measurableSet)
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hSΩ
        fun y hy ↦ hgS y hy.2,
      b.setIntegral_riemannianVolume_image_of_injOn rfl hDo.measurableSet hinj hdiff g,
      setIntegral_congr_fun hDo.measurableSet (hpt w)]
    exact integral_finsetSum _ fun j _ ↦ hint j

end SymplecticGeometry

end
