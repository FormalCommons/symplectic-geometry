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
smooth Riemannian metric `⟪·, ·⟫` on its real tangent spaces and its volume `μ`. Let `ρ` be
smooth near `p` and strictly plurisubharmonic at `p`. This file proves Hörmander's basic estimate
for `(0,1)`-forms supported near `p`
(`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_setIntegral_mul_norm_sq_mul_exp_le`):
there are an open `U ∋ p` and constants `a > 0`, `A ≥ 0`, `C ≥ 0` such that for every open `Ω`,
every `t ≥ 0`, every `χ` smooth on `Ω`, every `l ≥ 0` on `Ω` with `l x ⟪v, v⟫ ≤ Re L_χ(x)(v, v)`,
and every smooth `(0,1)`-form `f` with support in `U ∩ Ω`, for the weight `ψ = t ρ + χ`,

`∫_Ω (a t - A + a l) |f|² e^{-ψ} dμ ≤ C (∫_Ω |ϑ_ψ f|² e^{-ψ} dμ + ∫_Ω |∂̄f|² e^{-ψ} dμ)`.

The constants depend only on `p`, `ρ` and the metric.

The proof takes `U` inside `SymplecticGeometry.unitaryCoframeDomain E p`, where the cut-off unitary
frame of `Dbar/UnitaryCoframe.lean` is defined, and inside a neighbourhood of `p` on which the Levi
form of `ρ` is at least `a₀ ⟪·, ·⟫`
(`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_inner_le`). Read in the
chart `φ` at `p`, the three integrals are those of `Dbar/CoframeIntegral.lean`, over `E`, for the
coefficients `Fⱼ` of `f` in the frame and the weight `ψ'`, a smooth function on `E` equal to
`ψ ∘ φ.symm - log κ` near the chart image of the support of `f`, `κ` being the Riemannian Jacobian
of `φ.symm`. The flat inequality
`SymplecticGeometry.exists_integral_leviForm_mul_exp_le_of_linearIndependent`, on the compact chart
image of the closure of `unitaryCoframeDomain E p`, bounds the integral of the Levi form of `ψ'`
on `ξ = ∑ⱼ Fⱼ Xⱼ` by `C` times the right side plus `A₀ ∫ ∑ⱼ |Fⱼ|² e^{-ψ'}`. Finally the Levi form
of `ψ'` at `z` on `ξ` is that of `ψ` at `φ.symm z` on the image `v` of `ξ`
(`TauCeti.leviForm_comp_extChartAt_symm_apply`) minus that of `log κ`, which is bounded by
`B ∑ⱼ |Fⱼ|²` (`SymplecticGeometry.exists_abs_re_leviForm_log_riemannianJacobian_sum_smul_le`), and
`⟪v, v⟫ ≥ c ∑ⱼ |Fⱼ|²`
(`SymplecticGeometry.exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt`).

## Main results

* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_setIntegral_mul_norm_sq_mul_exp_le`:
  the basic estimate near a point, for one weight.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §4.2 and §5.2.
-/

public section

noncomputable section

open Bundle Set TauCeti MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

namespace TauCeti

open SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance instIsContinuousRiemannianBundleLocalBasicEstimate :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M]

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
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set b := Module.finBasis ℂ E
  set φ := extChartAt 𝓘(ℝ, E) p
  set U₀ := unitaryCoframeDomain E p
  set K₀ := φ '' closure U₀
  set κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
  set μ := (Module.finBasis ℝ E).addHaar
  have hK₀ : IsCompact K₀ := isCompact_image_closure_unitaryCoframeDomain p
  have hK₀t : K₀ ⊆ φ.target := image_closure_unitaryCoframeDomain_subset_target p
  -- The Levi form of `ρ` is at least `a₀ ⟪·, ·⟫` on an open `V ∋ p`.
  obtain ⟨a₀, ha₀, hρL⟩ := hsp.exists_pos_eventually_mul_inner_le
    ((hρ.contMDiffAt (hW.mem_nhds hpW)).of_le (by norm_num))
  obtain ⟨V, hVL, hVo, hpV⟩ := eventually_nhds_iff.1 hρL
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
  refine ⟨U₀ ∩ V ∩ W, ((isOpen_unitaryCoframeDomain p).inter hVo).inter hW,
    ⟨⟨mem_unitaryCoframeDomain_self p, hpV⟩, hpW⟩, c * min a₀ 1, by positivity, |B| + A₀,
    by positivity, C, hC, fun Ω hΩ t ht χ hχ l hl0 hlL f hf hfU ↦ ?_⟩
  set ψ := t • ρ + χ
  set Ω' := Ω ∩ W
  have hΩ' : IsOpen Ω' := hΩ.inter hW
  have hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω' :=
    (show ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ((fun _ ↦ t) * ρ) Ω' from
      contMDiffOn_const.mul (hρ.mono inter_subset_right)).add (hχ.mono inter_subset_left)
  have hfU' : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ U₀ ∩ Ω' :=
    fun x hx ↦ ⟨(hfU hx).1.1.1, (hfU hx).2, (hfU hx).1.2⟩
  have hfU₀ := hfU'.trans inter_subset_left
  set K := φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  have hK : IsCompact K := isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p hfU₀
  have hsrc : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ φ.source ∩ Ω' := fun x hx ↦
    ⟨by simpa [φ, extChartAt_source] using unitaryCoframeDomain_subset_source p (hfU₀ hx),
      (hfU' hx).2⟩
  have hKΩ : K ⊆ φ.target ∩ φ.symm ⁻¹' Ω' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ.map_source (hsrc hx).1, by
      rw [mem_preimage, φ.left_inv (hsrc hx).1]; exact (hsrc hx).2⟩
  have hKK₀ : K ⊆ K₀ := image_mono (hfU₀.trans subset_closure)
  obtain ⟨ψ', hψ'c, hψ'⟩ := exists_contDiff_eventuallyEq_sub_log_riemannianJacobian_extChartAt_symm
    (Module.finBasis ℝ E) p hΩ' hψ hK hKΩ
  have hψ'K : ∀ z ∈ K, ψ' z = ψ (φ.symm z) - Real.log (κ z) :=
    fun z hz ↦ (hψ'.filter_mono (nhds_le_nhdsSet hz)).eq_of_nhds
  set F := unitaryCoframeChartCoeff b p f
  have hFc (j) : ContDiff ℝ ∞ (F j) := contDiff_unitaryCoframeChartCoeff b p hfU₀ j
  have hFK (j) : tsupport (F j) ⊆ K := tsupport_unitaryCoframeChartCoeff_subset b p hfU₀ j
  have hF0 {z : E} (hz : z ∉ K) (j) : F j z = 0 :=
    unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hz j
  have h := hflat ψ' (hψ'c.of_le (by simp)) F (fun j ↦ (hFc j).of_le (by simp))
    (fun j ↦ (hFK j).trans hKK₀)
  beta_reduce at h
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
    hΩΩ' fun x hx ↦ by simp [hdf0 hx],
    setIntegral_norm_sq_dbarFormalAdjointFun_mul_exp_eq_integral_unitaryCoframeChartCoeff b p hΩ'
      hψ hf hfU' hψ',
    setIntegral_norm_delBar_sq_mul_exp_eq_integral_sum_unitaryCoframeChartCoeff b p hΩ' ψ hf hfU'
      hψ'K,
    setIntegral_riemannianVolume_mul_exp_eq_integral_mul_exp hΩ' (Module.finBasis ℝ E) p hsrc hψ'K
      (G := fun z ↦ (c * min a₀ 1 * t - (|B| + A₀) + c * min a₀ 1 * l (φ.symm z)) *
        ∑ j, ‖F j z‖ ^ 2)
      (fun x _ hx ↦ by simp [hf0 hx])
      (fun z hz ↦ by simp [hF0 hz]) fun z hz ↦ ?_]
  swap
  · have hzt : z ∈ φ.target := (hKΩ hz).1
    rw [norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm b p
      ((SmoothForm.isOfType_iff_forall.1 hf).2 _)
      fun h ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ h (hfU₀ h')]
    simp only [F, unitaryCoframeChartCoeff_of_mem b p hzt]
    rfl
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
  have hpt (z : E) : (c * min a₀ 1 * t - |B| + c * min a₀ 1 * l (φ.symm z)) *
      ∑ j, ‖F j z‖ ^ 2 ≤ (leviForm ψ' z (∑ j, F j z • unitaryCoframeDualAt b p j z)
        (∑ j, F j z • unitaryCoframeDualAt b p j z)).re := by
    by_cases hz : z ∉ K
    · simp [hF0 hz]
    rw [not_not] at hz
    have hzt : z ∈ φ.target := (hKΩ hz).1
    have hzU₀ : z ∈ φ '' U₀ := image_mono hfU₀ hz
    have hxf : φ.symm z ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := by
      obtain ⟨y, hy, rfl⟩ := hz
      rwa [φ.left_inv (hsrc hy).1]
    have hxU := hfU hxf
    have hxΩ' : φ.symm z ∈ Ω' := (hKΩ hz).2
    have hψx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ (φ.symm z) :=
      (hψ.contMDiffAt (hΩ'.mem_nhds hxΩ')).of_le (by norm_num)
    have hρx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (t • ρ) (φ.symm z) :=
      (show ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ((fun _ ↦ t) * ρ) (φ.symm z) from contMDiffAt_const.mul
        ((hρ.contMDiffAt (hW.mem_nhds hxΩ'.2)).of_le (by norm_num)))
    have hχx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 χ (φ.symm z) :=
      (hχ.contMDiffAt (hΩ.mem_nhds hxΩ'.1)).of_le (by norm_num)
    have hlog : ContDiffAt ℝ 2 (fun y ↦ Real.log (κ y)) z :=
      ((contDiffOn_log_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞) (I := 𝓘(ℝ, E))
        (M := M) (Module.finBasis ℝ E) p (by simp)).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hzt)).of_le (by simp)
    have hsub : ContDiffAt ℝ 2 (fun y ↦ ψ (φ.symm y) - Real.log (κ y)) z :=
      ((contDiffOn_sub_log_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞)
        (Module.finBasis ℝ E) p hψ (by simp)).contDiffAt
        ((isOpen_extChartAt_target_inter_preimage hΩ' p).mem_nhds (hKΩ hz))).of_le (by simp)
    have hcomp : ContDiffAt ℝ 2 (ψ ∘ φ.symm) z :=
      (hsub.add hlog).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
    have hL : leviForm ψ' z =
        leviForm (ψ ∘ φ.symm) z - leviForm (fun y ↦ Real.log (κ y)) z := by
      rw [leviForm_congr_of_eventuallyEq (hψ'.filter_mono (nhds_le_nhdsSet hz))]
      exact leviForm_sub hcomp hlog
    obtain ⟨hcv, -⟩ := hcc z hzU₀ fun j ↦ F j z
    have hBz := (abs_le.1 (hB z hzU₀ fun j ↦ F j z)).2
    have hρv := hVL _ hxU.1.1.2 (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) z
      (∑ j, F j z • unitaryCoframeDualAt b p j z : E))
    have hχv := hlL _ hxU.2 (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) z
      (∑ j, F j z • unitaryCoframeDualAt b p j z : E))
    have hl := hl0 _ hxU.2
    rw [hL, LinearMap.sub_apply, LinearMap.sub_apply, Complex.sub_re,
      leviForm_comp_extChartAt_symm_apply hzt hψx, manifoldLeviForm_add hρx hχx,
      manifoldLeviForm_smul]
    have hsplit (v : E) :
        (((t : ℂ) • manifoldLeviForm E ρ (φ.symm z) + manifoldLeviForm E χ (φ.symm z)) v v).re =
          t * (manifoldLeviForm E ρ (φ.symm z) v v).re +
            (manifoldLeviForm E χ (φ.symm z) v v).re := by
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    have key := hsplit (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) z
      (∑ j, F j z • unitaryCoframeDualAt b p j z : E))
    have hN : 0 ≤ ∑ j, ‖F j z‖ ^ 2 := by positivity
    have hm1 : c * min a₀ 1 ≤ c * a₀ := by gcongr; exact min_le_left _ _
    have hm2 : c * min a₀ 1 ≤ c := mul_le_of_le_one_right hc.le (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_left hρv ht
    have h2 := mul_le_mul_of_nonneg_left hcv (mul_nonneg ht ha₀.le)
    have h3 := mul_le_mul_of_nonneg_left hcv hl
    have h4 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg ht hN)
    have h5 := mul_le_mul_of_nonneg_right hm2 (mul_nonneg hl hN)
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self B) hN
    nlinarith
  by_cases hG : Integrable (fun z ↦ (c * min a₀ 1 * t - (|B| + A₀) +
      c * min a₀ 1 * l (φ.symm z)) * (∑ j, ‖F j z‖ ^ 2) * Real.exp (-ψ' z)) μ
  · have hle : ∫ z, ((c * min a₀ 1 * t - (|B| + A₀) + c * min a₀ 1 * l (φ.symm z)) *
          (∑ j, ‖F j z‖ ^ 2) * Real.exp (-ψ' z) +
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

end TauCeti

end
