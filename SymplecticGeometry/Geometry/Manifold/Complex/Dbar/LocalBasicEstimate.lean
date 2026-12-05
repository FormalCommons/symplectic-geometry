/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoframeIntegral
public import TauCeti.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.WeightedEstimate
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DualFrameMetric
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframeLeviForm
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.Complex.UniformLeviBound
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Support
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# The basic estimate near a point, for one weight

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
smooth Riemannian metric `⟪·, ·⟫` on its real tangent spaces and its volume `μ`. This file proves
Hörmander's basic estimate for smooth `(0,1)`-forms supported near a point `p`, for one weight.

* `SymplecticGeometry.exists_setIntegral_mul_norm_sq_mul_exp_le_of_mul_inner_le`: there are
  constants `c > 0`, `A ≥ 0` and `C ≥ 0`, depending only on `p` and the metric, such that for
  every open `Ω`, every weight `ψ` smooth on `Ω`, every function `m` with `0 ≤ m` and
  `m x ⟪v, v⟫ ≤ Re L_ψ(x)(v, v)` on `U₀ ∩ Ω`, where `L_ψ` is the Levi form and
  `U₀ = SymplecticGeometry.unitaryCoframeDomain E p`, and every smooth `(0,1)`-form `f` with
  support in `U₀ ∩ Ω`,
  `∫_Ω (c m - A) |f|² e^{-ψ} dμ ≤ C (∫_Ω |ϑ_ψ f|² e^{-ψ} dμ + ∫_Ω |∂̄f|² e^{-ψ} dμ)`.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_setIntegral_mul_norm_sq_mul_exp_le`: for
  `ρ` smooth near `p` and strictly plurisubharmonic at `p`, there are an open `U ∋ p` and
  constants `a > 0`, `A ≥ 0`, `C ≥ 0`, depending only on `p`, `ρ` and the metric, such that for
  every open `Ω`, every `t ≥ 0`, every `χ` smooth on `Ω`, every `l ≥ 0` on `Ω` with
  `l x ⟪v, v⟫ ≤ Re L_χ(x)(v, v)`, and every smooth `(0,1)`-form `f` with support in `U ∩ Ω`, the
  weight `ψ = t ρ + χ` satisfies
  `∫_Ω (a t - A + a l) |f|² e^{-ψ} dμ ≤ C (∫_Ω |ϑ_ψ f|² e^{-ψ} dμ + ∫_Ω |∂̄f|² e^{-ψ} dμ)`.
  This is the first result for `m = min a₀ 1 (t + l)` on a neighbourhood of `p` where the Levi
  form of `ρ` is at least `a₀ ⟪·, ·⟫`
  (`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_inner_le`).

For the first result, let `φ` be the chart at `p` and `κ` the Riemannian Jacobian of `φ.symm`.
The three integrals are those of `Dbar/CoframeIntegral.lean`, over `E`, for the coefficients
`Fⱼ` of `f` in the cut-off unitary frame and a smooth weight `ψ'` on `E` equal to
`ψ ∘ φ.symm - log κ` near the chart image of the support of `f`. The flat inequality
`SymplecticGeometry.exists_integral_leviForm_mul_exp_le_of_linearIndependent`, on the compact
chart image of the closure of `U₀`, bounds the integral of `Re L_{ψ'}(ξ, ξ) e^{-ψ'}`, for
`ξ = ∑ⱼ Fⱼ Xⱼ` and the dual frame `Xⱼ`, by `C` times the right side plus a multiple of
`∫ ∑ⱼ |Fⱼ|² e^{-ψ'}`. The Levi form of `ψ'` on `ξ` is that of `ψ` on the image `v` of `ξ` under the
differential of `φ.symm`, minus that of `log κ`
(`SymplecticGeometry.leviForm_comp_extChartAt_symm_sub_log_riemannianJacobian_apply`); the first
is at least `m ⟪v, v⟫ ≥ c m ∑ⱼ |Fⱼ|²`
(`SymplecticGeometry.exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt`),
and the second is at most `B ∑ⱼ |Fⱼ|²`
(`SymplecticGeometry.exists_abs_re_leviForm_log_riemannianJacobian_sum_smul_le_of_mem_image`).

## Main results

* `SymplecticGeometry.leviForm_comp_extChartAt_symm_sub_log_riemannianJacobian_apply`: the Levi
  form of `ψ ∘ φ.symm - log κ`.
* `SymplecticGeometry.exists_setIntegral_mul_norm_sq_mul_exp_le_of_mul_inner_le`: the estimate
  near `p` for a weight whose Levi form is bounded below by a given function.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_setIntegral_mul_norm_sq_mul_exp_le`: the
  basic estimate near a point, for one weight.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §4.2 and §5.2.
-/

public section

noncomputable section

open Bundle Set TauCeti MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SymplecticGeometry

-- Named, as the next instance is: the automatic names are those of the same instances of other
-- files of `Dbar/`, and a file that imports several of them would see them twice.
local instance instIsManifoldLocalBasicEstimate : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The Levi form of a weight read in a chart, with the volume density.** Let `φ` be the chart
at `p`, `κ` the Riemannian Jacobian of `φ.symm` for the basis `Module.finBasis ℝ E`, and `ψ`
smooth on an open set `Ω`. At each `z ∈ φ.target ∩ φ.symm ⁻¹' Ω`, the Levi form of
`ψ ∘ φ.symm - log κ` at `z` on `w` and `w'` is the Levi form of `ψ` at `φ.symm z` on the images of
`w` and `w'` under the differential of `φ.symm` at `z`, minus the Levi form of `log κ` at `z` on
`w` and `w'`. -/
theorem leviForm_comp_extChartAt_symm_sub_log_riemannianJacobian_apply (p : M) {Ω : Set M}
    (hΩ : IsOpen Ω) {ψ : M → ℝ} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) (w w' : E) :
    leviForm (fun y ↦ ψ ((extChartAt 𝓘(ℝ, E) p).symm y) - Real.log (riemannianJacobian
        (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm y)) z w w' =
      manifoldLeviForm E ψ ((extChartAt 𝓘(ℝ, E) p).symm z)
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z w)
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z w') -
        leviForm (fun y ↦ Real.log (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
          (extChartAt 𝓘(ℝ, E) p).symm y)) z w w' := by
  have : FiniteDimensional ℝ E := .complexToReal E
  set φ := extChartAt 𝓘(ℝ, E) p
  set κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
  have hlog : ContDiffAt ℝ 2 (fun y ↦ Real.log (κ y)) z :=
    ((contDiffOn_log_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞) (I := 𝓘(ℝ, E))
      (M := M) (Module.finBasis ℝ E) p (by simp)).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz.1)).of_le (by simp)
  have hsub : ContDiffAt ℝ 2 (fun y ↦ ψ (φ.symm y) - Real.log (κ y)) z :=
    ((contDiffOn_sub_log_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞)
      (Module.finBasis ℝ E) p hψ (by simp)).contDiffAt
      ((isOpen_extChartAt_target_inter_preimage hΩ p).mem_nhds hz)).of_le (by simp)
  have hcomp : ContDiffAt ℝ 2 (ψ ∘ φ.symm) z :=
    (hsub.add hlog).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  -- The weight is the difference `ψ ∘ φ.symm - log κ` of functions on `E`.
  have hL : leviForm (fun y ↦ ψ (φ.symm y) - Real.log (κ y)) z =
      leviForm (ψ ∘ φ.symm) z - leviForm (fun y ↦ Real.log (κ y)) z :=
    leviForm_sub hcomp hlog
  rw [hL, LinearMap.sub_apply, LinearMap.sub_apply, leviForm_comp_extChartAt_symm_apply hz.1
    ((hψ.contMDiffAt (hΩ.mem_nhds hz.2)).of_le (by norm_num))]

local instance instIsContinuousRiemannianBundleLocalBasicEstimate :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **The estimate near a point for a weight with a lower bound on its Levi form.** Let `M` be a
complex manifold with a smooth Riemannian metric `⟪·, ·⟫` and its volume `μ`, `p : M`, and
`U₀ = unitaryCoframeDomain E p`. There are constants `c > 0`, `A ≥ 0` and `C ≥ 0` with the
following property. Let `Ω ⊆ M` be open, `ψ` smooth on `Ω`, and `m : M → ℝ` with `0 ≤ m x` and
`m x * ⟪v, v⟫ ≤ Re L_ψ(x)(v, v)` for all `x ∈ U₀ ∩ Ω` and all tangent vectors `v` at `x`, `L_ψ`
being the Levi form. Then every smooth `(0,1)`-form `f` whose support lies in `U₀ ∩ Ω` satisfies
`∫_Ω (c m - A) |f|² e^{-ψ} dμ ≤ C (∫_Ω |ϑ_ψ f|² e^{-ψ} dμ + ∫_Ω |∂̄f|² e^{-ψ} dμ)`, where `ϑ_ψ` is
the formal adjoint of `∂̄` for the weight `ψ` and the norms of forms are those of the Hermitian
Gram products. -/
theorem exists_setIntegral_mul_norm_sq_mul_exp_le_of_mul_inner_le (p : M) :
    ∃ c > 0, ∃ A ≥ 0, ∃ C ≥ 0, ∀ Ω : Set M, IsOpen Ω → ∀ ψ : M → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω → ∀ m : M → ℝ,
      (∀ x ∈ unitaryCoframeDomain E p ∩ Ω, 0 ≤ m x ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) x, m x * ⟪v, v⟫ ≤ (manifoldLeviForm E ψ x v v).re) →
      ∀ f : SmoothForm 𝓘(ℝ, E) M ℂ 1,
      f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1 →
      tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω →
      ∫ x in Ω, (c * m x - A) *
          ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
          Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
        C * (∫ x in Ω, ‖(SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun
              ψ f x‖ ^ 2 * Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M +
          ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x
              (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val x)‖ ^ 2 *
            Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M) := by
  borelize E
  set b := Module.finBasis ℂ E
  set φ := extChartAt 𝓘(ℝ, E) p
  set U₀ := unitaryCoframeDomain E p
  set K₀ := φ '' closure U₀
  set μ := (Module.finBasis ℝ E).addHaar
  have hK₀ : IsCompact K₀ := isCompact_image_closure_unitaryCoframeDomain p
  have hK₀t : K₀ ⊆ φ.target := image_closure_unitaryCoframeDomain_subset_target p
  -- The metric against the frame, and the Levi form of `log κ`, on `φ '' U₀`.
  obtain ⟨c, c', hc, -, hcc⟩ :=
    exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt b p
  obtain ⟨B, hB⟩ := exists_abs_re_leviForm_log_riemannianJacobian_sum_smul_le_of_mem_image b p
  -- The flat inequality on `K₀`.
  obtain ⟨C, hC, A₀, hA₀, hflat⟩ := exists_integral_leviForm_mul_exp_le_of_linearIndependent
    (μ := μ) (isOpen_extChartAt_target p)
    (fun j ↦ (contDiffOn_unitaryCoframeDualAt b p j).of_le (by simp)) hK₀ hK₀t
    (fun z hz ↦ linearIndependent_unitaryCoframeDualAt b p (hK₀t hz)) (by simp)
    (d := fun j z ↦ LinearMap.trace ℂ E (wirtingerDeriv (unitaryCoframeDualAt b p j) z))
    (continuousOn_trace_wirtingerDeriv_unitaryCoframeDualAt b p)
    (continuousOn_unitaryCoframeDbarCoeff b p)
  refine ⟨c, hc, |B| + A₀, by positivity, C, hC, fun Ω hΩ ψ hψ m hm f hf hfU ↦ ?_⟩
  have hfU₀ := hfU.trans inter_subset_left
  set K := φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  have hK : IsCompact K := isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p hfU₀
  have hsrc : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ φ.source ∩ Ω := fun x hx ↦
    ⟨by simpa [φ, extChartAt_source] using unitaryCoframeDomain_subset_source p (hfU₀ hx),
      (hfU hx).2⟩
  have hKΩ : K ⊆ φ.target ∩ φ.symm ⁻¹' Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ.map_source (hsrc hx).1, by
      rw [mem_preimage, φ.left_inv (hsrc hx).1]; exact (hsrc hx).2⟩
  have hKK₀ : K ⊆ K₀ := image_mono (hfU₀.trans subset_closure)
  obtain ⟨ψ', hψ'c, hψ'⟩ := exists_contDiff_eventuallyEq_sub_log_riemannianJacobian_extChartAt_symm
    (Module.finBasis ℝ E) p hΩ hψ hK hKΩ
  have hψ'K : ∀ z ∈ K, ψ' z = ψ (φ.symm z) - Real.log (riemannianJacobian (I := 𝓘(ℝ, E))
      (Module.finBasis ℝ E) φ.symm z) :=
    fun z hz ↦ (hψ'.filter_mono (nhds_le_nhdsSet hz)).eq_of_nhds
  set F := unitaryCoframeChartCoeff b p f
  have hFc (j) : ContDiff ℝ ∞ (F j) := contDiff_unitaryCoframeChartCoeff b p hfU₀ j
  have hFK (j) : tsupport (F j) ⊆ K := tsupport_unitaryCoframeChartCoeff_subset b p hfU₀ j
  have hF0 {z : E} (hz : z ∉ K) (j) : F j z = 0 :=
    unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hz j
  have h := hflat ψ' (hψ'c.of_le (by simp)) F (fun j ↦ (hFc j).of_le (by simp))
    (fun j ↦ (hFK j).trans hKK₀)
  beta_reduce at h
  have hf0 {x : M} (hx : x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) : f.val x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  -- The three integrals, read in the chart.
  rw [setIntegral_norm_sq_dbarFormalAdjointFun_mul_exp_eq_integral_unitaryCoframeChartCoeff b p hΩ
      hψ hf hfU hψ',
    setIntegral_norm_delBar_sq_mul_exp_eq_integral_sum_unitaryCoframeChartCoeff b p hΩ ψ hf hfU
      hψ'K,
    setIntegral_riemannianVolume_mul_exp_eq_integral_mul_exp hΩ (Module.finBasis ℝ E) p hsrc hψ'K
      (G := fun z ↦ (c * m (φ.symm z) - (|B| + A₀)) * ∑ j, ‖F j z‖ ^ 2)
      (fun x _ hx ↦ by simp [hf0 hx]) (fun z hz ↦ by simp [hF0 hz]) fun z hz ↦ ?_]
  swap
  · have hzt : z ∈ φ.target := (hKΩ hz).1
    rw [norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm b p
      ((SmoothForm.isOfType_iff_forall.1 hf).2 _)
      fun h ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ h (hfU₀ h')]
    simp only [F, φ, unitaryCoframeChartCoeff_of_mem b p hzt]
  have he : Continuous fun z ↦ Real.exp (-ψ' z) := Real.continuous_exp.comp hψ'c.continuous.neg
  have hξc : Continuous fun z ↦ ∑ j, F j z • unitaryCoframeDualAt b p j z :=
    continuous_finsetSum _ fun j _ ↦
      ((hFc j).continuous.continuousOn.smul (contDiffOn_unitaryCoframeDualAt b p j).continuousOn
        ).continuous_of_tsupport_subset (isOpen_extChartAt_target p)
        ((tsupport_smul_subset_left _ _).trans ((hFK j).trans (hKK₀.trans hK₀t)))
  have iN : Integrable (fun z ↦ (∑ j, ‖F j z‖ ^ 2) * Real.exp (-ψ' z)) μ :=
    ((continuous_finsetSum _ fun j _ ↦ (hFc j).continuous.norm.pow 2).mul
      he).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun z hz ↦ by simp [hF0 hz])
  have iL : Integrable (fun z ↦ (leviForm ψ' z (∑ j, F j z • unitaryCoframeDualAt b p j z)
      (∑ j, F j z • unitaryCoframeDualAt b p j z)).re * Real.exp (-ψ' z)) μ :=
    ((Complex.continuous_re.comp ((hψ'c.of_le (by simp)).continuous_leviForm_apply_of_continuous
      hξc hξc)).mul he).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by simp [hF0 hz])
  -- The pointwise lower bound for the Levi form of `ψ'` on `ξ = ∑ⱼ Fⱼ Xⱼ`.
  have hpt (z : E) : (c * m (φ.symm z) - |B|) * ∑ j, ‖F j z‖ ^ 2 ≤
      (leviForm ψ' z (∑ j, F j z • unitaryCoframeDualAt b p j z)
        (∑ j, F j z • unitaryCoframeDualAt b p j z)).re := by
    by_cases hz : z ∉ K
    · simp [hF0 hz]
    rw [not_not] at hz
    have hzU₀ : z ∈ φ '' U₀ := image_mono hfU₀ hz
    have hxf : φ.symm z ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := by
      obtain ⟨y, hy, rfl⟩ := hz
      rwa [φ.left_inv (hsrc hy).1]
    obtain ⟨hm0, hmL⟩ := hm _ (hfU hxf)
    obtain ⟨hcv, -⟩ := hcc z hzU₀ fun j ↦ F j z
    have hBz := (abs_le.1 (hB z hzU₀ fun j ↦ F j z)).2
    have hmv := hmL (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) z
      (∑ j, F j z • unitaryCoframeDualAt b p j z : E))
    rw [leviForm_congr_of_eventuallyEq (hψ'.filter_mono (nhds_le_nhdsSet hz)),
      leviForm_comp_extChartAt_symm_sub_log_riemannianJacobian_apply p hΩ hψ (hKΩ hz),
      Complex.sub_re]
    have hN : 0 ≤ ∑ j, ‖F j z‖ ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcv hm0
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self B) hN
    nlinarith
  -- If the left side is integrable, compare it with the flat inequality; if not, it is `0`.
  by_cases hG : Integrable (fun z ↦ (c * m (φ.symm z) - (|B| + A₀)) * (∑ j, ‖F j z‖ ^ 2) *
      Real.exp (-ψ' z)) μ
  · have hle : ∫ z, ((c * m (φ.symm z) - (|B| + A₀)) * (∑ j, ‖F j z‖ ^ 2) * Real.exp (-ψ' z) +
          A₀ * ((∑ j, ‖F j z‖ ^ 2) * Real.exp (-ψ' z))) ∂μ ≤
        ∫ z, (leviForm ψ' z (∑ j, F j z • unitaryCoframeDualAt b p j z)
          (∑ j, F j z • unitaryCoframeDualAt b p j z)).re * Real.exp (-ψ' z) ∂μ :=
      integral_mono (hG.add (iN.const_mul A₀)) iL fun z ↦ by
        have := mul_le_mul_of_nonneg_right (hpt z) (Real.exp_pos (-ψ' z)).le
        linarith
    rw [integral_add hG (iN.const_mul A₀), integral_const_mul] at hle
    simp only [F, μ] at h hle ⊢
    linarith
  · rw [integral_undef hG]
    exact mul_nonneg hC (add_nonneg (integral_nonneg fun z ↦ by positivity)
      (integral_nonneg fun z ↦ by positivity))

end SymplecticGeometry

namespace TauCeti

open SymplecticGeometry

-- Named: the automatic names would be those of the same instances above and in other files.
local instance instIsManifoldLocalBasicEstimate' : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance instIsContinuousRiemannianBundleLocalBasicEstimate' :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **The basic estimate near a point, for one weight.** Let `M` be a complex manifold with a
smooth Riemannian metric `⟪·, ·⟫` and its volume `μ`, and let `ρ` be smooth on an open set `W ∋ p`
and strictly plurisubharmonic at `p`. Then there are an open `U ∋ p` and constants `a > 0`,
`A ≥ 0` and `C ≥ 0` with the following property. Let `Ω ⊆ M` be open, `t ≥ 0`, `χ` smooth on `Ω`,
and `l : M → ℝ` nonnegative on `Ω` with `l x * ⟪v, v⟫ ≤ Re L_χ(x)(v, v)` for all `x ∈ Ω` and all
tangent vectors `v` at `x`, `L_χ` being the Levi form. Let `ψ = t • ρ + χ`. Then every smooth
`(0,1)`-form `f` whose support lies in `U ∩ Ω` satisfies
`∫_Ω (a t - A + a l) |f|² e^{-ψ} dμ ≤ C (∫_Ω |ϑ_ψ f|² e^{-ψ} dμ + ∫_Ω |∂̄f|² e^{-ψ} dμ)`, where
`ϑ_ψ` is the formal adjoint of `∂̄` for the weight `ψ` and the norms of forms are those of the
Hermitian Gram products. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.exists_setIntegral_mul_norm_sq_mul_exp_le
    {p : M} {ρ : M → ℝ} (hsp : IsManifoldStrictlyPlurisubharmonicAt E ρ p) {W : Set M}
    (hW : IsOpen W) (hpW : p ∈ W) (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ a > 0, ∃ A ≥ 0, ∃ C ≥ 0,
      ∀ Ω : Set M, IsOpen Ω → ∀ t : ℝ, 0 ≤ t → ∀ χ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω →
      ∀ l : M → ℝ, (∀ x ∈ Ω, 0 ≤ l x) →
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x, l x * ⟪v, v⟫ ≤ (manifoldLeviForm E χ x v v).re) →
      ∀ f : SmoothForm 𝓘(ℝ, E) M ℂ 1,
      f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1 →
      tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ U ∩ Ω →
      ∫ x in Ω, (a * t - A + a * l x) *
          ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
          Real.exp (-(t • ρ + χ) x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
        C * (∫ x in Ω, ‖(SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun
              (t • ρ + χ) f x‖ ^ 2 * Real.exp (-(t • ρ + χ) x) ∂riemannianVolume 𝓘(ℝ, E) M +
          ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x
              (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val x)‖ ^ 2 *
            Real.exp (-(t • ρ + χ) x) ∂riemannianVolume 𝓘(ℝ, E) M) := by
  have : FiniteDimensional ℝ E := .complexToReal E
  obtain ⟨c, hc, A, hA, C, hC, hest⟩ :=
    exists_setIntegral_mul_norm_sq_mul_exp_le_of_mul_inner_le (E := E) p
  -- The Levi form of `ρ` is at least `a₀ ⟪·, ·⟫` on an open `V ∋ p`.
  obtain ⟨a₀, ha₀, hρL⟩ := hsp.exists_pos_eventually_mul_inner_le
    ((hρ.contMDiffAt (hW.mem_nhds hpW)).of_le (by norm_num))
  obtain ⟨V, hVL, hVo, hpV⟩ := eventually_nhds_iff.1 hρL
  refine ⟨unitaryCoframeDomain E p ∩ V ∩ W, ((isOpen_unitaryCoframeDomain p).inter hVo).inter hW,
    ⟨⟨mem_unitaryCoframeDomain_self p, hpV⟩, hpW⟩, c * min a₀ 1, by positivity, A, hA, C, hC,
    fun Ω hΩ t ht χ hχ l hl0 hlL f hf hfU ↦ ?_⟩
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set ψ := t • ρ + χ
  set Ω' := Ω ∩ (V ∩ W)
  have hΩ' : IsOpen Ω' := hΩ.inter (hVo.inter hW)
  have hfU' : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω' :=
    fun x hx ↦ ⟨(hfU hx).1.1.1, (hfU hx).2, (hfU hx).1.1.2, (hfU hx).1.2⟩
  have hρ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (t • ρ) Ω' :=
    ((contMDiffOn_const : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : M ↦ t) Ω').mul
      (hρ.mono fun _ hx ↦ hx.2.2)).congr fun x _ ↦ by simp
  have hχ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω' := hχ.mono inter_subset_left
  -- On `Ω'`, the Levi form of `ψ` is at least `min a₀ 1 * (t + l)` times the metric.
  have hm (x : M) (hx : x ∈ unitaryCoframeDomain E p ∩ Ω') : 0 ≤ min a₀ 1 * (t + l x) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x,
        min a₀ 1 * (t + l x) * ⟪v, v⟫ ≤ (manifoldLeviForm E ψ x v v).re := by
    have hl := hl0 x hx.2.1
    refine ⟨by positivity, fun v ↦ ?_⟩
    have hsplit (w : E) : (manifoldLeviForm E ψ x w w).re =
        t * (manifoldLeviForm E ρ x w w).re + (manifoldLeviForm E χ x w w).re := by
      rw [manifoldLeviForm_add ((hρ'.contMDiffAt (hΩ'.mem_nhds hx.2)).of_le (by norm_num))
          ((hχ'.contMDiffAt (hΩ'.mem_nhds hx.2)).of_le (by norm_num)),
        manifoldLeviForm_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    have hv : 0 ≤ ⟪v, v⟫ := real_inner_self_nonneg
    have h1 := mul_le_mul_of_nonneg_left (hVL x hx.2.2.1 v) ht
    have h2 := hlL x hx.2.1 v
    have h3 := mul_le_mul_of_nonneg_right (min_le_left a₀ 1) (mul_nonneg ht hv)
    have h4 := mul_le_mul_of_nonneg_right (min_le_right a₀ 1) (mul_nonneg hl hv)
    rw [hsplit v]
    nlinarith
  have h := hest Ω' hΩ' ψ (hρ'.add hχ') (fun x ↦ min a₀ 1 * (t + l x)) hm f hf hfU'
  -- The integrals over `Ω` are those over `Ω'`, since the integrands vanish off the support.
  have hΩΩ' {g : M → ℝ} (hg : ∀ x, x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val → g x = 0) :
      ∫ x in Ω, g x ∂riemannianVolume 𝓘(ℝ, E) M = ∫ x in Ω', g x ∂riemannianVolume 𝓘(ℝ, E) M :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet inter_subset_left
      fun x hx ↦ hg x fun h ↦ hx.2 (hfU' h).2
  have hf0 {x : M} (hx : x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) : f.val x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hdf0 {x : M} (hx : x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) :
      (J.delBar f).val x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (J.tsupport_delBar_subset f h)
  rw [hΩΩ' fun x hx ↦ by simp [hf0 hx],
    hΩΩ' fun x hx ↦ by simp [J.dbarFormalAdjointFun_eq_zero ψ hx],
    hΩΩ' fun x hx ↦ by simp [hdf0 hx]]
  refine le_of_eq_of_le (setIntegral_congr_fun hΩ'.measurableSet fun x _ ↦ ?_) h
  ring

end TauCeti

end
