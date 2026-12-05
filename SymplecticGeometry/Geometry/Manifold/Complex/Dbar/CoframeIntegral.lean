/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import SymplecticGeometry.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Weighted integrals of a `(0,1)`-form read in the unitary coframe of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional `E`, with a smooth Riemannian
metric and its volume `μ`, `b` a complex basis of `E` indexed by a finite linear order `ι`, `p`
a point, `φ` the extended chart at `p`, `U = SymplecticGeometry.unitaryCoframeDomain E p`,
`ω j = SymplecticGeometry.unitaryCoframeCutoffForm b p j` the cut-off unitary frame of
`(0,1)`-forms of `Dbar/UnitaryCoframe.lean`, and `κ` the Riemannian Jacobian of `φ.symm` for
the real basis `Module.finBasis ℝ E` of `E`. Let `Ω ⊆ M` be open, `ψ` a weight and `f` a
smooth `(0,1)`-form with `tsupport f ⊆ U ∩ Ω`.

This file turns the weighted `L²` norm `∫_Ω |f|² e^{-ψ} dμ` into an integral over all of `E`,
for the Haar measure of `Module.finBasis ℝ E`, of functions defined on all of `E`, as the flat
estimates of `Analysis/Complex/Wirtinger/WeightedEstimate.lean` need them:

* the coefficients `Fⱼ = SymplecticGeometry.unitaryCoframeChartCoeff b p f j`, equal to
  `⟪ω j, f⟫ ∘ φ.symm` on the chart target and to `0` off it. They are smooth on `E`, with support
  in the compact set `φ '' tsupport f`, since they are smooth on the open chart target and vanish
  on the open complement of that compact subset of the target;
* a smooth weight `ψ'` on `E` equal to `ψ ∘ φ.symm - log κ` near a given compact subset `K` of the
  open set `φ.target ∩ φ.symm ⁻¹' Ω`, on which that function is smooth. This is the library's
  `ContDiffOn.exists_contDiff_eventuallyEq_nhdsSet`, a cut-off argument like the one in the proof
  of `SymplecticGeometry.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent`;
* `∫_Ω |f|² e^{-ψ} dμ = ∫ (∑ⱼ ‖Fⱼ‖²) e^{-ψ'}` for every `ψ'` that agrees with
  `ψ ∘ φ.symm - log κ` on `φ '' tsupport f`. This is the change of variables
  `TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter`, after which
  `κ e^{-ψ ∘ φ.symm} = e^{-ψ'}` on `φ '' tsupport f`, and Parseval's identity in the cut-off frame,
  `SymplecticGeometry.norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm`. Both
  integrands vanish off `φ '' tsupport f`.

## Main definitions

* `SymplecticGeometry.unitaryCoframeChartCoeff b p f j`: the `j`-th coefficient of `f` in the
  cut-off unitary frame, read in the chart at `p`, extended by `0` off the chart target.

## Main results

* `SymplecticGeometry.contDiff_unitaryCoframeChartCoeff`: the coefficients are smooth on `E`.
* `SymplecticGeometry.tsupport_unitaryCoframeChartCoeff_subset` and
  `SymplecticGeometry.hasCompactSupport_unitaryCoframeChartCoeff`: their supports lie in the
  compact set `φ '' tsupport f`.
* `SymplecticGeometry.exists_contDiff_eventuallyEq_sub_log_riemannianJacobian`: a smooth weight on
  `E` that agrees with `ψ ∘ φ.symm - log κ` near a compact set.
* `SymplecticGeometry.setIntegral_norm_sq_mul_exp_eq_integral_sum_unitaryCoframeChartCoeff`: the
  weighted `L²` norm of `f` as an integral over `E`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle Set TauCeti MeasureTheory Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- **A weight on all of `E` for the volume read in a chart.** Let `Ω ⊆ M` be open, `ψ` smooth on
`Ω`, `φ` the extended chart at `p` and `κ` the Riemannian Jacobian of `φ.symm` for a real basis
`b'` of `E`. For every compact subset `K` of `φ.target ∩ φ.symm ⁻¹' Ω`, there is a smooth
`ψ' : E → ℝ` equal to `ψ ∘ φ.symm - log κ` on a neighbourhood of `K`. -/
theorem exists_contDiff_eventuallyEq_sub_log_riemannianJacobian {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (b' : Module.Basis ι' ℝ E) {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :
    ∃ ψ' : E → ℝ, ContDiff ℝ ∞ ψ' ∧ ψ' =ᶠ[𝓝ˢ K] fun z ↦ ψ ((extChartAt 𝓘(ℝ, E) p).symm z) -
      Real.log (riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z) := by
  set D := (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage hΩ p
  have hh : ContDiffOn ℝ ∞ (fun z ↦ ψ ((extChartAt 𝓘(ℝ, E) p).symm z) -
      Real.log (riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z)) D :=
    (contMDiffOn_iff_contDiffOn.1 (hψ.comp ((contMDiffOn_extChartAt_symm p).mono
        inter_subset_left) fun _ hz ↦ hz.2)).sub
      ((contDiffOn_log_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞) b' p (by simp)).mono
        inter_subset_left)
  exact hh.exists_contDiff_eventuallyEq_nhdsSet (n := ⊤) hK (hD.mem_nhdsSet.2 hKΩ)

variable [T2Space M] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The `j`-th coefficient of a complex `1`-form `f` in the cut-off unitary frame
`ω j = unitaryCoframeCutoffForm b p j`, read in the extended chart `φ` at `p` and extended by `0`
off the chart target: the function on `E` equal to `z ↦ ⟪ω j, f⟫ (φ.symm z)` on `φ.target` and to
`0` elsewhere. -/
def unitaryCoframeChartCoeff (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) (j : ι) : E → ℂ :=
  (extChartAt 𝓘(ℝ, E) p).target.indicator fun z ↦
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
      ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
      (f.val ((extChartAt 𝓘(ℝ, E) p).symm z))

/-- The definition of `unitaryCoframeChartCoeff`. -/
theorem unitaryCoframeChartCoeff_def (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) (j : ι) :
    unitaryCoframeChartCoeff b p f j = (extChartAt 𝓘(ℝ, E) p).target.indicator fun z ↦
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
        ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
        (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) :=
  (rfl)

/-- On the chart target, `unitaryCoframeChartCoeff b p f j` is the coefficient
`⟪ω j, f⟫ ∘ φ.symm`. -/
theorem unitaryCoframeChartCoeff_of_mem {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (j : ι) :
    unitaryCoframeChartCoeff b p f j z =
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
        ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
        (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) := by
  rw [unitaryCoframeChartCoeff_def, indicator_of_mem hz]

/-- Off the chart target, `unitaryCoframeChartCoeff b p f j` vanishes. -/
theorem unitaryCoframeChartCoeff_of_notMem {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {z : E}
    (hz : z ∉ (extChartAt 𝓘(ℝ, E) p).target) (j : ι) :
    unitaryCoframeChartCoeff b p f j z = 0 := by
  rw [unitaryCoframeChartCoeff_def, indicator_of_notMem hz]

/-- `unitaryCoframeChartCoeff b p f j` vanishes off the chart image of the support of `f`. -/
theorem unitaryCoframeChartCoeff_eq_zero_of_notMem_image {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {z : E}
    (hz : z ∉ extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) (j : ι) :
    unitaryCoframeChartCoeff b p f j z = 0 := by
  by_cases hzt : z ∈ (extChartAt 𝓘(ℝ, E) p).target
  · have h0 : f.val ((extChartAt 𝓘(ℝ, E) p).symm z) = 0 := image_eq_zero_of_notMem_tsupport
      fun h ↦ hz ⟨_, h, (extChartAt 𝓘(ℝ, E) p).right_inv hzt⟩
    rw [unitaryCoframeChartCoeff_of_mem b p hzt, h0, map_zero]
  · exact unitaryCoframeChartCoeff_of_notMem b p hzt j

/-- The support of `unitaryCoframeChartCoeff b p f j` lies in the chart image of the support of
`f`, when the support of `f` lies in `unitaryCoframeDomain E p`. -/
theorem tsupport_unitaryCoframeChartCoeff_subset {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) (j : ι) :
    tsupport (unitaryCoframeChartCoeff b p f j) ⊆
      extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
  closure_minimal (Function.support_subset_iff'.2 fun _ hz ↦
      unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hz j)
    (isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p hfU).isClosed

/-- If the support of `f` lies in `unitaryCoframeDomain E p`, then
`unitaryCoframeChartCoeff b p f j` has compact support. -/
theorem hasCompactSupport_unitaryCoframeChartCoeff {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) (j : ι) :
    HasCompactSupport (unitaryCoframeChartCoeff b p f j) :=
  (isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p hfU).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_unitaryCoframeChartCoeff_subset b p hfU j)

/-- **The coefficients of a form in the unitary coframe are smooth on `E`.** For a smooth
Riemannian metric and a smooth complex `1`-form `f` whose support lies in
`unitaryCoframeDomain E p`, the coefficient `unitaryCoframeChartCoeff b p f j`, extended by `0`
off the chart target, is smooth on all of `E`. -/
theorem contDiff_unitaryCoframeChartCoeff {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) (j : ι) :
    ContDiff ℝ ∞ (unitaryCoframeChartCoeff b p f j) := by
  have hK := isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p hfU
  have hKt : extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆
      (extChartAt 𝓘(ℝ, E) p).target :=
    (image_mono (subset_inter hfU (subset_univ _))).trans
      (image_extChartAt_unitaryCoframeDomain_inter_subset_target p univ)
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target
  · exact (((contMDiff_inner_unitaryCoframeCutoffForm b p j f).contDiffOn_comp_extChartAt_symm
      p).congr fun y hy ↦ unitaryCoframeChartCoeff_of_mem b p hy j).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hzK : z ∉ extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
      fun h ↦ hz (hKt h)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hy j

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [Fintype ι]

/-- **The weighted `L²` norm of a `(0,1)`-form, read in the unitary coframe of a chart.** Let
`Ω ⊆ M` be open, `ψ` any weight, and `f` a smooth `(0,1)`-form whose support lies in `U ∩ Ω`,
where `U = unitaryCoframeDomain E p`. Let `φ` be the extended chart at `p`, `κ` the Riemannian
Jacobian of `φ.symm` for `Module.finBasis ℝ E`, and `Fⱼ = unitaryCoframeChartCoeff b p f j`. Then
for every `ψ' : E → ℝ` equal to `ψ ∘ φ.symm - log κ` on `φ '' tsupport f`,
`∫_Ω |f|² e^{-ψ} dμ = ∫_E (∑ⱼ ‖Fⱼ‖²) e^{-ψ'}`, the norm on the left being that of the Hermitian
Gram product and the integral on the right being for the Haar measure of `Module.finBasis ℝ E`. -/
theorem setIntegral_norm_sq_mul_exp_eq_integral_sum_unitaryCoframeChartCoeff {Ω : Set M}
    (hΩ : IsOpen Ω) (ψ : M → ℝ) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω)
    {ψ' : E → ℝ} (hψ' : ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val,
      ψ' z = ψ ((extChartAt 𝓘(ℝ, E) p).symm z) - Real.log (riemannianJacobian (I := 𝓘(ℝ, E))
        (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm z)) :
    ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
        Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z, (∑ j, ‖unitaryCoframeChartCoeff b p f j z‖ ^ 2) * Real.exp (-ψ' z)
        ∂(Module.finBasis ℝ E).addHaar := by
  set D := extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)
  have hsub : unitaryCoframeDomain E p ⊆ (extChartAt 𝓘(ℝ, E) p).source := by
    simpa only [extChartAt_source] using unitaryCoframeDomain_subset_source p
  have hDm : MeasurableSet D :=
    (isOpen_image_extChartAt_unitaryCoframeDomain_inter (E := E) p hΩ).measurableSet
  rw [setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter hΩ
      (Module.finBasis ℝ E) p hsub fun y _ hy ↦ by
        have h0 : f.val y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hfU h).1
        simp [h0],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      (f := fun z ↦ (∑ j, ‖unitaryCoframeChartCoeff b p f j z‖ ^ 2) * Real.exp (-ψ' z))
      fun z hz ↦ by
        simp [unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p fun h ↦ hz (image_mono hfU h)]]
  refine setIntegral_congr_fun hDm fun z hz ↦ ?_
  have hzt : z ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    image_extChartAt_unitaryCoframeDomain_inter_subset_target p Ω hz
  rw [smul_eq_mul, norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm b p
    ((SmoothForm.isOfType_iff_forall.1 hf).2 _)
    fun h ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ h (hfU h').1]
  simp only [unitaryCoframeChartCoeff_of_mem b p hzt]
  by_cases hzK : z ∈ extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  · have hκ := riemannianJacobian_pos (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
      (isInvertible_mfderiv_extChartAt_symm hzt).injective
    rw [hψ' z hzK, show ∀ a c : ℝ, -(a - c) = c + -a from fun _ _ ↦ by ring, Real.exp_add,
      Real.exp_log hκ]
    ring
  · have h0 : f.val ((extChartAt 𝓘(ℝ, E) p).symm z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hzK ⟨_, h, (extChartAt 𝓘(ℝ, E) p).right_inv hzt⟩
    simp only [h0, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_mul, mul_zero]

end SymplecticGeometry

end
