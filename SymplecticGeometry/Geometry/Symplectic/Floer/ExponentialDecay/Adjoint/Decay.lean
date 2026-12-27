/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.ODE.ReturnMap
public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Stationary
public import TauCeti.Analysis.Sobolev.Cylinder
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.Sobolev.Cylinder.ReflectedAdjoint.Regularity
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.PointwiseBound

/-!
# Exponential decay of square-integrable annihilators at a nondegenerate end

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
a coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, of period one in `t`, with principal
part `b + i c`, so that its operator is `D = ∂ₛ + i ∂ₜ + B`. Suppose that `a` tends, uniformly in
`t ∈ [0, 1]`, to the stationary field of a loop `S` that is infinitesimally symplectic for
`Im ⟪·, ·⟫`, at one end of the cylinder. A `C¹` map `η₀`, bounded near that end, whose
reflection `η₀ ∘ ρ`, `ρ (s, t) = (-s, t)`, solves the equation of the reflected adjoint field
`TauCeti.CylinderSobolev.reflectedAdjointCoeff a` near the mirrored end, decays like
`e^{-μ |s|}` at that end, provided the loops `S + δ i` (at `+∞`), resp. `S - δ i` (at `-∞`), are
nondegenerate for `δ ∈ [0, μ]`.
By `TauCeti.CylinderSobolev.exists_contDiff_bounded_reflectedAdjointCoeff_eq_zero_ae_eq`, this
applies to the `C¹` representative of a square-integrable section of the strip that annihilates
the image of `D` on test sections.

The shifts have the opposite sign of the ones that solutions of `D ζ = 0` need at the same end:
the end `+∞` of `η₀` is the end `-∞` of its reflection.

## Main results

* `SymplecticGeometry.Floer.exists_norm_le_mul_exp_atTop_of_reflectedAdjointCoeff_jet_eq_zero`
  and `SymplecticGeometry.Floer.exists_norm_le_mul_exp_atBot_of_reflectedAdjointCoeff_jet_eq_zero`:
  the decay at `+∞` and at `-∞`.
* `exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_forall_integral_inner_jet_eq_zero`:
  a square-integrable annihilator has a `C¹` representative with `‖η₀ z‖ ≤ C e^{-μ |z.1|}`
  on the whole plane when both ends are nondegenerate in this sense.

## Proof

The reflection `η₀ ∘ ρ` is a bounded `C¹` solution of the equation of `a†`, whose principal part
is `b + i c` (`TauCeti.CylinderSobolev.reflectedAdjointCoeff_apply_zero`) and which tends to the
same stationary field at the other end
(`SymplecticGeometry.Floer.tendstoUniformlyOn_reflectedAdjointCoeff_atBot` and `_atTop`), since
that field is its own reflected adjoint. The pointwise decay theorems
`SymplecticGeometry.Floer.exists_norm_le_mul_exp_atBot` and `_atTop`, with right-hand side zero,
then bound it, and reflecting back gives the claim.

These are linear versions of the exponential decay of Salamon's lectures [Salamon1999] for
the formal adjoint; no copy of the lectures that is legally free to read was found, so the
statements were not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

namespace SymplecticGeometry.Floer

open Filter Set Complex MeasureTheory TauCeti TauCeti.Floer
open ContinuousLinearMap (inl)
open TauCeti.StripSobolev (jet stripMeasure)
open TauCeti.CylinderSobolev (testSection reflectedAdjointCoeff reflectedAdjointCoeff_add_one
  reflectedAdjointCoeff_apply_zero exists_contDiff_bounded_reflectedAdjointCoeff_eq_zero_ae_eq)
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Exponential decay at `+∞` of solutions of the adjoint equation.** Let `a` have period one in
`t` and tend, uniformly in `t ∈ [0, 1]` as `s → ∞`, to the stationary field of a loop `S` that is
infinitesimally symplectic for `Im ⟪·, ·⟫`, and let the loops `S + δ i`, `δ ∈ [0, μ]`, have
return maps without eigenvalue one. If `η₀` is `C¹`, of period one in `t` and bounded on
`s₀ ≤ s`, and its reflection `η₀ ∘ ρ`, `ρ (s, t) = (-s, t)`, solves the equation of the reflected
adjoint field of `a` on the corresponding half-line `s ≤ -s₀`, then there is `C` with
`‖η₀ z‖ ≤ C e^{-μ z.1}` whenever `s₀ ≤ z.1`. -/
theorem exists_norm_le_mul_exp_atTop_of_reflectedAdjointCoeff_jet_eq_zero
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hdet : ∀ δ ∈ Icc 0 μ, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ S t + δ • I • ContinuousLinearMap.id ℝ F) 1)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) (0, t)) atTop (Icc 0 1))
    {η₀ : ℝ × ℝ → F} (hη₀ : ContDiff ℝ 1 η₀) (hper₀ : ∀ s t, η₀ (s, t + 1) = η₀ (s, t))
    {s₀ M : ℝ} (hM : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖η₀ z‖ ≤ M)
    (heq : ∀ z : ℝ × ℝ, z.1 ≤ -s₀ →
      reflectedAdjointCoeff a z (jet (fun w ↦ η₀ (-w.1, w.2)) z) = 0) :
    ∃ C : ℝ, ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖η₀ z‖ ≤ C * Real.exp (-μ * z.1) := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_exp_atBot (S := S) hS hμ le_rfl hdet
    (reflectedAdjointCoeff_add_one hper) (reflectedAdjointCoeff_apply_zero a)
    (tendstoUniformlyOn_reflectedAdjointCoeff_atBot (fun t ↦ hS t) hlim)
    hη₀.comp_neg_fst (fun s t ↦ hper₀ (-s) t)
    (ζ := fun w ↦ η₀ (-w.1, w.2)) (s₀ := -s₀) (M := M) (C := 0)
    (fun z hz ↦ hM _ (by simp; linarith))
    (fun z hz ↦ by rw [heq z hz, norm_zero, zero_mul])
  refine ⟨C, fun z hz ↦ ?_⟩
  simpa using hC (-z.1, z.2) (by simpa using hz)

/-- **Exponential decay at `-∞` of solutions of the adjoint equation.** Let `a` have period one
in `t` and tend, uniformly in `t ∈ [0, 1]` as `s → -∞`, to the stationary field of a loop `S`
that is infinitesimally symplectic for `Im ⟪·, ·⟫`, and let the loops `S - δ i`, `δ ∈ [0, μ]`,
have return maps without eigenvalue one. If `η₀` is `C¹`, of period one in `t` and bounded on
`s ≤ s₀`, and its reflection `η₀ ∘ ρ`, `ρ (s, t) = (-s, t)`, solves the equation of the reflected
adjoint field of `a` on the corresponding half-line `-s₀ ≤ s`, then there is `C` with
`‖η₀ z‖ ≤ C e^{μ z.1}` whenever `z.1 ≤ s₀`. -/
theorem exists_norm_le_mul_exp_atBot_of_reflectedAdjointCoeff_jet_eq_zero
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hdet : ∀ δ ∈ Icc 0 μ, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ S t - δ • I • ContinuousLinearMap.id ℝ F) 1)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) (0, t)) atBot (Icc 0 1))
    {η₀ : ℝ × ℝ → F} (hη₀ : ContDiff ℝ 1 η₀) (hper₀ : ∀ s t, η₀ (s, t + 1) = η₀ (s, t))
    {s₀ M : ℝ} (hM : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖η₀ z‖ ≤ M)
    (heq : ∀ z : ℝ × ℝ, -s₀ ≤ z.1 →
      reflectedAdjointCoeff a z (jet (fun w ↦ η₀ (-w.1, w.2)) z) = 0) :
    ∃ C : ℝ, ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖η₀ z‖ ≤ C * Real.exp (μ * z.1) := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_exp_atTop (S := S) hS hμ le_rfl hdet
    (reflectedAdjointCoeff_add_one hper) (reflectedAdjointCoeff_apply_zero a)
    (tendstoUniformlyOn_reflectedAdjointCoeff_atTop (fun t ↦ hS t) hlim)
    hη₀.comp_neg_fst (fun s t ↦ hper₀ (-s) t)
    (ζ := fun w ↦ η₀ (-w.1, w.2)) (s₀ := -s₀) (M := M) (C := 0)
    (fun z hz ↦ hM _ (by simp; linarith))
    (fun z hz ↦ by rw [heq z hz, norm_zero, zero_mul])
  refine ⟨C, fun z hz ↦ ?_⟩
  simpa using hC (-z.1, z.2) (by simpa using hz)

/-- **Square-integrable annihilators decay exponentially at nondegenerate ends.** Let `a` be a
coefficient field of period one in `t`, with principal part `b + i c` and zero-order part
`z ↦ a z ∘ inl` of class `C¹` and of norm at most `K` on the strip, tending uniformly in
`t ∈ [0, 1]` to the stationary fields of loops `S⁺` as `s → ∞` and `S⁻` as `s → -∞`, both
infinitesimally symplectic for `Im ⟪·, ·⟫`. If the loops `S⁺ + δ i` and `S⁻ - δ i` have return
maps without eigenvalue one for every `δ ∈ [0, μ]`, then every `η ∈ L²` of the strip with
`∫ Re ⟪η, a (jet ξ)⟫ = 0` for all test sections `ξ` of the cylinder agrees almost everywhere on
the strip with a `C¹`, `1`-periodic map `η₀` with `‖η₀ z‖ ≤ C e^{-μ |z.1|}` for some
`C` and every `z`. -/
theorem exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_forall_integral_inner_jet_eq_zero
    {Sp Sm : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSp : ∀ t v w, (inner ℂ (Sp t v) w).im + (inner ℂ v (Sp t w)).im = 0)
    (hSm : ∀ t v w, (inner ℂ (Sm t v) w).im + (inner ℂ v (Sm t w)).im = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hdetp : ∀ δ ∈ Icc 0 μ, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Sp t + δ • I • ContinuousLinearMap.id ℝ F) 1)
    (hdetm : ∀ δ ∈ Icc 0 μ, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Sm t - δ • I • ContinuousLinearMap.id ℝ F) 1)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hB : ContDiff ℝ 1 fun z ↦ (a z).comp (inl ℝ F (F × F))) {K : ℝ≥0}
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖(a z).comp (inl ℝ F (F × F))‖ ≤ K)
    (hlimp : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ Sp t) (0, t)) atTop (Icc 0 1))
    (hlimm : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ Sm t) (0, t)) atBot (Icc 0 1))
    {η : ℝ × ℝ → F} (hη : MemLp η 2 stripMeasure)
    (h : ∀ ξ ∈ testSection F, ∫ z, (inner ℂ (η z) (a z (jet ξ z))).re ∂stripMeasure = 0) :
    ∃ η₀ : ℝ × ℝ → F, ContDiff ℝ 1 η₀ ∧ (∀ s t, η₀ (s, t + 1) = η₀ (s, t)) ∧
      η =ᵐ[stripMeasure] η₀ ∧ ∃ C : ℝ, ∀ z, ‖η₀ z‖ ≤ C * Real.exp (-μ * |z.1|) := by
  obtain ⟨η₀, hη₀, hper₀, hηη₀, ⟨M, hM⟩, heq⟩ :=
    exists_contDiff_bounded_reflectedAdjointCoeff_eq_zero_ae_eq hper ha hB hBK hη h
  obtain ⟨Cp, hCp⟩ := exists_norm_le_mul_exp_atTop_of_reflectedAdjointCoeff_jet_eq_zero hSp hμ
    hdetp hper hlimp hη₀ hper₀ (s₀ := 0) (fun z _ ↦ hM z) (fun z _ ↦ heq z)
  obtain ⟨Cm, hCm⟩ := exists_norm_le_mul_exp_atBot_of_reflectedAdjointCoeff_jet_eq_zero hSm hμ
    hdetm hper hlimm hη₀ hper₀ (s₀ := 0) (fun z _ ↦ hM z) (fun z _ ↦ heq z)
  refine ⟨η₀, hη₀, hper₀, hηη₀, max Cp Cm, fun z ↦ ?_⟩
  rcases le_total 0 z.1 with hz | hz
  · rw [abs_of_nonneg hz]
    exact (hCp z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [abs_of_nonpos hz, mul_neg, neg_mul, neg_neg]
    exact (hCm z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end SymplecticGeometry.Floer

end
