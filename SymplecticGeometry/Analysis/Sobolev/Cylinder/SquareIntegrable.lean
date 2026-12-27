/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Periodization
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Estimate
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Annihilator

/-!
# `Lᵠ` annihilators of `∂s + J₀ ∂t + B(s, t)` on the cylinder are square integrable

Let `V` be a finite-dimensional real inner product space, `J₀` a linear map of `V` with
`J₀² = -1`, and `B : ℝ × ℝ → (V →L[ℝ] V)` a continuous field of period one in `t` that is bounded
on the strip `ℝ × [0, 1]`. Consider the operator `D ξ = ∂s ξ + J₀ ∂t ξ + B ξ` on sections of the
trivial bundle with fibre `V` over the cylinder (`TauCeti.firstOrderJetCoeff J₀ (B z)`). If a
section `η ∈ Lᵠ` of the strip, `1 < q ≤ 2`, annihilates `D ξ` for every test section `ξ`, then `η`
is square integrable on the strip.

## Main results

* `CylinderSobolev.memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero_of_norm_le`:
  the statement above, in the namespace `TauCeti`.
* `TauCeti.CylinderSobolev.memLp_two_of_forall_integral_re_inner_jet_eq_zero`: the same for a
  finite-dimensional complex inner product space `F`, a coefficient field `a` on jets with principal
  part `b + i c` and zero-order part `a z ∘ inl`, and the pairing `Re ⟪·, ·⟫`.
* `SymplecticGeometry.norm_le_of_forall_mem_strip_of_periodic`: a map of period one in `t` that is
  bounded on the strip is bounded by the same constant on the plane.

## Proof

The proof is that of Tau Ceti's
`TauCeti.CylinderSobolev.memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero`, which
treats zero-order terms `B_t` that depend on `t` only, carried over to zero-order terms that also
depend on `s`. The steps of Tau Ceti's proof that do not involve `B` are copied from Tau Ceti in
`SymplecticGeometry.Analysis.Sobolev.Cylinder.Annihilator`; this file adapts the two that do:

* the weak adjoint equation for the translates of `η` (Tau Ceti's private
  `isWeakCRSolution_comp_translateChart` and `crFormalAdjoint_eq_neg_firstOrderJetCoeff`), where
  the zero-order coefficient of the translate by `c` is now `-B(· + c)ᵀ` and depends on `c`;
* the local estimate (Tau Ceti's private `exists_eLpNorm_two_le_of_isWeakCRSolution`), whose
  constant, given by `TauCeti.exists_eLpNormWkp_one_le_of_isWeakCRSolution_of_le`, depends on the
  zero-order coefficient only through a bound on its `L^∞` norm. Since `B` is bounded on the plane,
  one constant serves for all translates.

The interior estimate behind the local estimate is that of [McDuffSalamon2012, Appendix B.4],
which Tau Ceti's files cite; this file was not compared with the book.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open MeasureTheory Set Filter Complex
open ContinuousLinearMap (inl)
open scoped ENNReal NNReal InnerProductSpace

namespace SymplecticGeometry

/-- A map on the plane of period one in the second coordinate that is bounded by `K` on the strip
`ℝ × [0, 1]` is bounded by `K` everywhere. -/
theorem norm_le_of_forall_mem_strip_of_periodic {E : Type*} [Norm E] {f : ℝ × ℝ → E}
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {K : ℝ}
    (hK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖f z‖ ≤ K) (z : ℝ × ℝ) : ‖f z‖ ≤ K := by
  obtain ⟨s, t⟩ := z
  obtain ⟨t', ht', heq⟩ :=
    (show Function.Periodic (fun t ↦ f (s, t)) 1 from hper s).exists_mem_Ico₀ one_pos t
  rw [show f (s, t) = f (s, t') from heq]
  exact hK (s, t') ⟨mem_univ _, Ico_subset_Icc_self ht'⟩

end SymplecticGeometry

namespace TauCeti.CylinderSobolev

open StripSobolev (jet jet_apply stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The formal adjoint of `∂s + J₀ᵀ ∂t - B(· + c)ᵀ` is `-(∂s + J₀ ∂t + B(· + c))`, read on `ℂ`
through `translateChart c`. -/
private theorem crFormalAdjoint_eq_neg_firstOrderJetCoeff_translateChart {J₀ : V →L[ℝ] V}
    {B : ℝ × ℝ → V →L[ℝ] V} (c : ℝ) (φ : ℂ → V) (w : ℂ) :
    crFormalAdjoint (fun _ ↦ ContinuousLinearMap.adjoint J₀)
        (fderiv ℝ fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀)
        (fun w ↦ -ContinuousLinearMap.adjoint (B (translateChart c w))) φ w =
      -firstOrderJetCoeff J₀ (B (translateChart c w)) (φ w, fderiv ℝ φ w 1, fderiv ℝ φ w I) := by
  simp only [crFormalAdjoint_def, ContinuousLinearMap.adjoint_adjoint, fderiv_const_apply,
    map_neg, firstOrderJetCoeff_apply, zero_apply,
    ContinuousLinearMap.toLinearMap_zero, LinearMap.IsSymmetric.zero,
    LinearMap.IsSymmetric.clm_adjoint_eq, sub_zero, neg_apply, neg_add_rev]
  abel

/-- **The translates of a weak annihilator solve the adjoint equation.** If `g` is locally `Lᵠ`
and `∫ ⟪g, D ξ⟫ = 0` over the plane for every compactly supported `C²` map `ξ`, where
`D ξ = ∂s ξ + J₀ ∂t ξ + B ξ`, then each translate `g ∘ translateChart c`, read on `ℂ`, is a weak
solution of `∂s η + J₀ᵀ ∂t η - B(· + c)ᵀ η = 0`. -/
private theorem isWeakCRSolution_comp_translateChart_of_continuous {J₀ : V →L[ℝ] V}
    {B : ℝ × ℝ → V →L[ℝ] V} (hB : Continuous B) {q : ℝ≥0} (hq1 : (1 : ℝ≥0∞) ≤ q)
    {g : ℝ × ℝ → V} (hgloc : MemLpLoc q univ g)
    (hplane : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      ∫ z, ⟪g z, firstOrderJetCoeff J₀ (B z) (jet ξ z)⟫_ℝ = 0) (c : ℝ) :
    IsWeakCRSolution q ⊤ (fun _ ↦ ContinuousLinearMap.adjoint J₀)
      (fderiv ℝ fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀)
      (fun w ↦ -ContinuousLinearMap.adjoint (B (translateChart c w))) (g ∘ translateChart c) 0 := by
  have hS'c : Continuous fun w : ℂ ↦ -ContinuousLinearMap.adjoint (B (translateChart c w)) :=
    ((LinearIsometryEquiv.continuous _).comp (hB.comp (translateChart c).continuous)).neg
  have hgcloc : MemLpLoc q univ (g ∘ translateChart c) := by
    have h := (translateChart c).memLpLoc_comp_iff (p := q) (U := univ) (f := g)
      (μ := (volume : Measure ℂ))
    rw [(measurePreserving_translateChart c).map_eq, preimage_univ] at h
    exact h.2 hgloc
  have hpq : (⊤ : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ ≤ 1 := by
    simpa using ENNReal.inv_le_one.2 hq1
  refine (isWeakCRSolution_iff).2 ⟨hgcloc.mono_set (subset_univ _),
    (locallyIntegrable_zero).locallyIntegrableOn _, fun φ ↦
    ⟨integrable_inner_crFormalAdjoint_of_memLpLoc continuous_const.memLpLoc
      ((contDiff_const (n := 1)).continuous_fderiv one_ne_zero).memLpLoc hS'c.memLpLoc hpq
      (hgcloc.mono_set (subset_univ _)) φ, ?_⟩⟩
  -- The test function `φ`, read on the plane, is a compactly supported smooth map `ψ`.
  set ψ : ℝ × ℝ → V := (φ : ℂ → V) ∘ (translateChart c).symm
  have hψ : ContDiff ℝ 2 ψ := (φ.contDiff.of_le (by simp)).comp (contDiff_translateChart_symm c)
  have hpt (w : ℂ) : ⟪crFormalAdjoint (fun _ ↦ ContinuousLinearMap.adjoint J₀)
      (fderiv ℝ fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀)
      (fun w ↦ -ContinuousLinearMap.adjoint (B (translateChart c w))) φ w,
        (g ∘ translateChart c) w⟫_ℝ =
      -⟪g (translateChart c w), firstOrderJetCoeff J₀ (B (translateChart c w))
        (jet ψ (translateChart c w))⟫_ℝ := by
    rw [jet_comp_translateChart_symm, crFormalAdjoint_eq_neg_firstOrderJetCoeff_translateChart,
      inner_neg_left, real_inner_comm, Function.comp_apply]
  simp only [hpt, Pi.zero_apply, inner_zero_right, integral_zero, integral_neg, neg_eq_zero]
  rw [(measurePreserving_translateChart c).integral_comp (translateChart c).measurableEmbedding
    (fun z ↦ ⟪g z, firstOrderJetCoeff J₀ (B z) (jet ψ z)⟫_ℝ)]
  exact hplane ψ hψ (φ.hasCompactSupport.comp_homeomorph _)

/-- **The local estimate for the adjoint equation, uniformly in the zero-order term.** For `q > 1`
and `K ≥ 0` there is a constant `C` such that, for every continuous `S : ℂ → (V →L[ℝ] V)` with
`‖S‖ ≤ K`, every weak solution `ξ ∈ L^q_loc` of `∂s ξ + J₀ᵀ ∂t ξ + S ξ = 0` on `ℂ` satisfies
`‖ξ‖_{L²(U)} ≤ C ‖ξ‖_{Lᵠ(Ω)}` for `U = [-1, 1] × [0, 1]` and `Ω = (-2, 2) × (-1, 2)`. -/
private theorem exists_eLpNorm_two_le_of_isWeakCRSolution_of_norm_le {J₀ : V →L[ℝ] V}
    (hJ₀ : J₀ * J₀ = -1) {q : ℝ≥0} (hq : 1 < q) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ S : ℂ → V →L[ℝ] V, Continuous S → (∀ w, ‖S w‖ ≤ K) → ∀ ξ : ℂ → V,
      IsWeakCRSolution q ⊤ (fun _ ↦ ContinuousLinearMap.adjoint J₀)
        (fderiv ℝ fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀) S ξ 0 →
      eLpNorm ξ 2 (volume.restrict (Icc (-1) 1 ×ℂ Icc 0 1)) ≤
        C * eLpNorm ξ q (volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2)) := by
  set Ω : TopologicalSpace.Opens ℂ := ⟨Ioo (-2) 2 ×ℂ Ioo (-1) 2, isOpen_Ioo.reProdIm isOpen_Ioo⟩
  have hUcl : closure (Icc (-1 : ℝ) 1 ×ℂ Icc 0 1) = Icc (-1) 1 ×ℂ Icc 0 1 :=
    (isClosed_Icc.reProdIm isClosed_Icc).closure_eq
  have hUΩ : closure (Icc (-1 : ℝ) 1 ×ℂ Icc 0 1) ⊆ Ω := fun w hw ↦ by
    simp only [hUcl, Ω, TopologicalSpace.Opens.coe_mk, mem_reProdIm, mem_Icc, mem_Ioo] at hw ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set Mb : ℝ≥0 := ‖ContinuousLinearMap.adjoint J₀‖₊ + K
  have hJb : eLpNormWkp ⊤ Ω 1 (fun _ ↦ ContinuousLinearMap.adjoint J₀) ≤ Mb := by
    have hD : HasWeakFDerivOn volume (TopologicalSpace.Opens.interior (Ω : Set ℂ))
        (fun _ ↦ ContinuousLinearMap.adjoint J₀) 0 := by
      rw [TopologicalSpace.Opens.interior_coe, ← fderiv_const]
      exact contDiffOn_const.hasWeakFDerivOn_fderiv
    refine (eLpNormWkp_succ_le hD).trans ?_
    rw [eLpNormWkp_zero, eLpNorm_zero, add_zero, eLpNorm_exponent_top]
    · refine (eLpNormEssSup_le_of_ae_bound (C := ‖ContinuousLinearMap.adjoint J₀‖)
        (Eventually.of_forall fun _ ↦ le_rfl)).trans ?_
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _), ENNReal.coe_le_coe]
      exact le_self_add
    · exact continuous_const.aestronglyMeasurable
  have hpq : (⊤ : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_top, zero_add]
    exact ENNReal.inv_lt_one.2 (by exact_mod_cast hq)
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_one_le_of_isWeakCRSolution_of_le (V := V) (Ω := Ω)
    (p := ⊤) (q := q) (r := 2) (U := Icc (-1) 1 ×ℂ Icc 0 1) ENNReal.ofNat_lt_top hpq
    ENNReal.one_lt_two ENNReal.ofNat_ne_top le_top
    (by rw [hUcl]; exact isCompact_Icc.reProdIm isCompact_Icc) hUΩ Mb
  have hJJ : ∀ᵐ w ∂volume.restrict (Ω : Set ℂ), (fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀) w *
      (fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀) w = -1 :=
    Eventually.of_forall fun _ ↦ by
      rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, hJ₀, map_neg, ContinuousLinearMap.adjoint_one]
  refine ⟨C, fun S hS hSK ξ hξ ↦ ?_⟩
  have hSb : eLpNorm S ⊤ (volume.restrict (Ω : Set ℂ)) ≤ Mb := by
    rw [eLpNorm_exponent_top]
    · refine (eLpNormEssSup_le_of_ae_bound (C := K) (Eventually.of_forall hSK)).trans ?_
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_le_coe]
      exact le_add_self
    · exact hS.aestronglyMeasurable
  have := hC _ _ _ ξ 0 (hξ.mono le_top) (IsSobolevCRCoefficients.of_contDiffOn contDiffOn_const
    hS.continuousOn ⊤) hJJ hJb hSb memLpLoc_zero
  simpa [Ω] using eLpNorm_le_eLpNormWkp.trans this

/-- **`Lᵠ` annihilators of `∂s + J₀ ∂t + B(s, t)` on the cylinder are square integrable.** Let
`J₀` be a linear map of a finite-dimensional real inner product space `V` with `J₀² = -1`, and
`B : ℝ × ℝ → (V →L[ℝ] V)` continuous, of period one in `t`, with `‖B z‖ ≤ K` on the strip
`ℝ × [0, 1]`. If `η ∈ Lᵠ` on the strip, for some `1 < q ≤ 2`, satisfies `∫ ⟪η, D ξ⟫ = 0` over the
strip for every test section `ξ` of the cylinder, where `D ξ = ∂s ξ + J₀ ∂t ξ + B ξ`, then `η` is
square integrable on the strip.

This is Tau Ceti's
`TauCeti.CylinderSobolev.memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero` for a
zero-order term that may also depend on `s`, at the cost of the bound `K`, which holds there
automatically. -/
theorem memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero_of_norm_le
    {J₀ : V →L[ℝ] V} (hJ₀ : J₀ * J₀ = -1) {B : ℝ × ℝ → V →L[ℝ] V} (hB : Continuous B)
    (hBper : ∀ s t, B (s, t + 1) = B (s, t)) {K : ℝ≥0}
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) {q : ℝ≥0} (hq : 1 < q) (hq2 : q ≤ 2)
    {η : ℝ × ℝ → V} (hη : MemLp η q stripMeasure)
    (h : ∀ ξ ∈ testSection V,
      ∫ z, ⟪η z, firstOrderJetCoeff J₀ (B z) (jet ξ z)⟫_ℝ ∂stripMeasure = 0) :
    MemLp η 2 stripMeasure := by
  borelize V
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  -- A strongly measurable representative `g` of `η` of period one in `t`.
  obtain ⟨g, hgm, hgper, hgη⟩ := exists_stronglyMeasurable_periodic_ae_eq (hη.toLp η)
  have hgη' : g =ᵐ[stripMeasure] η := hgη.trans hη.coeFn_toLp
  have hgq : MemLp g q stripMeasure := hη.ae_eq hgη'.symm
  have hgloc : MemLpLoc q univ g := memLpLoc_univ_of_periodic hgm hgper hq.le hgq
  have hMc : Continuous fun z : ℝ × ℝ ↦ firstOrderJetCoeff J₀ (B z) := by
    have hM : (fun z : ℝ × ℝ ↦ firstOrderJetCoeff J₀ (B z)) = fun z ↦
        firstOrderJetCoeff J₀ 0 + (B z).comp (ContinuousLinearMap.fst ℝ V (V × V)) :=
      funext fun z ↦ ContinuousLinearMap.ext fun v ↦ by simp [firstOrderJetCoeff_apply]
    rw [hM]
    exact continuous_const.add (hB.clm_comp continuous_const)
  -- Each translate of `g`, read on `ℂ`, solves the adjoint equation, so the local estimate holds,
  -- with one constant since `B` is bounded by `K` on the plane.
  have hweak := isWeakCRSolution_comp_translateChart_of_continuous hB
    (by exact_mod_cast hq.le) hgloc
    fun ξ hξ hξc ↦ integral_inner_jet_eq_zero_of_forall_testSection hMc
      (fun s t ↦ by simp [hBper])
      (locallyIntegrableOn_univ.1 (hgloc.locallyIntegrableOn (by exact_mod_cast hq.le)
        isOpen_univ.isLocallyClosed)) hgper
      (fun P hP ↦ (integral_congr_ae (hgη'.mono fun z hz ↦ by rw [hz])).trans (h P hP)) hξ hξc
  obtain ⟨C, hC⟩ := exists_eLpNorm_two_le_of_isWeakCRSolution_of_norm_le hJ₀ hq K
  have hloc (c : ℝ) := hC _
    ((LinearIsometryEquiv.continuous _).comp (hB.comp (translateChart c).continuous)).neg
    (fun w ↦ (norm_neg _).trans_le ((LinearIsometryEquiv.norm_map _ _).trans_le
      (SymplecticGeometry.norm_le_of_forall_mem_strip_of_periodic hBper hBK _))) _ (hweak c)
  have hN : ∫⁻ z, ‖g z‖ₑ ^ (q : ℝ) ∂stripMeasure ≠ ∞ := by
    rw [← eLpNorm_nnreal_pow_eq_lintegral hq0 hgm.aestronglyMeasurable]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hgq.eLpNorm_ne_top
  have hfin := lintegral_rpow_two_ne_top_of_forall_window hgm (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by
      have : (q : ℝ) ≤ 2 := by exact_mod_cast hq2
      linarith) (by positivity)) (ENNReal.mul_ne_top (by norm_num) hN))) hN
    (setLIntegral_Ioo_rpow_two_le hgm hgper hq hq2 hloc)
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := stripMeasure) (p := 2) two_ne_zero
    hgm.aestronglyMeasurable
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h2
  refine ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (lt_top_iff_ne_top.2 fun htop ↦ hfin ?_)).ae_eq hgη'
  rw [← h2, htop, ENNReal.top_rpow_of_pos (by norm_num)]

/-- **`Lᵠ` annihilators of `∂s + i ∂t + B(s, t)` on the cylinder are square integrable.** Let `F`
be a finite-dimensional complex inner product space and `a` a coefficient field on jets
`(v, b, c)` (value, `∂s`, `∂t`) of maps `ℝ × ℝ → F`, of period one in `t`, with principal part
`a z (0, b, c) = b + i c` and continuous zero-order part `B z = a z ∘ inl` with `‖B z‖ ≤ K` on the
strip `ℝ × [0, 1]`. If `η ∈ Lᵠ` on the strip, for some `1 < q ≤ 2`, satisfies
`∫ Re ⟪η, a (jet ξ)⟫ = 0` over the strip for every test section `ξ` of the cylinder, then `η` is
square integrable on the strip. -/
theorem memLp_two_of_forall_integral_re_inner_jet_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {a : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hB : Continuous fun z ↦ (a z).comp (inl ℝ F (F × F))) {K : ℝ≥0}
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖(a z).comp (inl ℝ F (F × F))‖ ≤ K) {q : ℝ≥0}
    (hq : 1 < q) (hq2 : q ≤ 2) {η : ℝ × ℝ → F} (hη : MemLp η q stripMeasure)
    (h : ∀ ξ ∈ testSection F, ∫ z, (inner ℂ (η z) (a z (jet ξ z))).re ∂stripMeasure = 0) :
    MemLp η 2 stripMeasure := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hJ : (I • ContinuousLinearMap.id ℝ F) * (I • ContinuousLinearMap.id ℝ F) = -1 :=
    ContinuousLinearMap.ext fun v ↦ by simp [smul_smul]
  have hcoeff (z : ℝ × ℝ) : a z = firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F)
      ((a z).comp (inl ℝ F (F × F))) := ContinuousLinearMap.ext fun ⟨v₀, v₁, v₂⟩ ↦ by
    have hv : ((v₀, v₁, v₂) : F × F × F) = (v₀, 0) + (0, v₁, v₂) := by simp
    rw [firstOrderJetCoeff_apply, hv, map_add, ha]
    simp
    abel
  refine memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero_of_norm_le hJ hB
    (fun s t ↦ by simp only [hper]) hBK hq hq2 hη fun ξ hξ ↦ ?_
  simp_rw [← hcoeff]
  simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] using h ξ hξ

end TauCeti.CylinderSobolev

end
