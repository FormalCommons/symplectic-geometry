/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Quasiholomorphic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Linearization
import SymplecticGeometry.Topology.VectorBundle.ZeroSet

/-!
# The Weinstein domain of the complement of a zero set

Let `(M, σ, J)` be a closed manifold with a symplectic form and a compatible almost complex
structure, with the metric `g = σ(·, J ·)` (`TauCeti.SmoothTwoForm.Compatible.riemannianBundle`),
and `s` a smooth section of `PowerBundle P k`, `k > 0`, whose derivative at each zero has a
complex-linear part larger than its complex-antilinear part, as in Giroux's Proposition 5
(`SymplecticGeometry.PowerBundle.exists_isStrongFilling_compl_zeroSet`). This file is about the
Liouville structure that Proposition 5 puts on the complement of the zero set of `s`, whose
primitive is `λ_s - dh` for a correction `h` supported near the zero set, and about the function
`φ = -log ‖s‖` on that complement.

## Main results

* `SymplecticGeometry.oneZeroPart_powerConnection_ne_zero_of_eq_zero`: at a zero `x` of a section
  differentiable there, if the complex-linear part of `D s x` is larger than its
  complex-antilinear part for some covariant derivative `D`, then
  `∂ s(x) = J.oneZeroPart (powerConnection α k s x)` is nonzero. At a zero, every covariant
  derivative of `s` is the intrinsic linearization of `s`
  (`CovariantDerivative.apply_eq_sectionLinearization`), so `D s x = D_k s x`.
* `SymplecticGeometry.exists_mul_le_mvfderiv_neg_log_norm_of_eval₂_eq_zeroSetPrimitive_sub`: for
  a `κ`-quasiholomorphic section, `κ < 1`, there are a neighbourhood `U` of the zero set and
  constants `ε > 0`, `c > 0` such that, for every function `h` supported in `U` with
  `‖s‖ ‖dh‖ ≤ ε` off the zero set, and every vector `X` at a point `x` of the complement with
  `σ_x(X, ·) = λ_s - dh_x`, `c (‖X‖² + ‖dφ_x‖²) ≤ dφ_x X`, all norms for `g`. The constant `c`
  does not depend on `h`, `x` or `X`.

  Near the zero set, `‖∂ s‖` is bounded below by some `m > 0`
  (`SymplecticGeometry.exists_mem_nhdsSet_forall_le_norm_oneZeroPart_powerConnection` and the
  previous result), so, for `ε = ε' m / (2πk)`, the hypothesis
  `2πk ‖s x‖ ‖dh_x‖ ≤ ε' ‖∂ s(x)‖` of the estimate
  `mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub_of_compatible`
  (in the namespace `SymplecticGeometry`) holds on `U`; off `U`, `x` is not in the support of
  `h`, so `dh_x = 0`. That estimate then gives the inequality with the constant of
  `κ' = (κ₀ + ε') / (1 - ε')`, which is less than `1` for `κ₀ = max κ 0` and
  `ε' = (1 - κ₀) / 4`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B, the proof
  of Proposition 13
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℤ}
  {s : Π y, PowerBundle P k y}

/-- **`∂ s` does not vanish at a transverse zero.** Let `x` be a zero of a section `s` of
`PowerBundle P k` differentiable at `x`, and `D` a covariant derivative on `PowerBundle P k` for
which the complex-antilinear part of `D s x` has smaller norm than its complex-linear part. Then
`∂ s(x) = J.oneZeroPart (powerConnection α k s x)` is nonzero: at a zero, `D s x` and
`powerConnection α k s x` are both the linearization of `s`. -/
theorem oneZeroPart_powerConnection_ne_zero_of_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (D : CovariantDerivative I (PowerModel k) (PowerBundle P k)) {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) (hx : s x = 0)
    (hdom : ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖) :
    J.oneZeroPart (powerConnection α k s x) ≠ 0 := by
  rw [D.apply_eq_sectionLinearization hs hx,
    ← (powerConnection α k).apply_eq_sectionLinearization hs hx,
    ← J.oneZeroPart_eq_complexLinearPartContinuousLinearMap] at hdom
  intro h0
  rw [h0, norm_zero] at hdom
  exact (norm_nonneg _).not_gt hdom

variable [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}

/-- **A uniform pseudogradient estimate on the complement of the zero set.** Let `M` be compact,
`σ` a two-form compatible with `J`, with metric `g = σ(·, J ·)`, `k > 0`, and `s` a smooth
section of `PowerBundle P k` whose derivative `D s x`, for a covariant derivative `D`, has at
each zero a complex-antilinear part smaller than its complex-linear part, for `g`. Let `s` be
`κ`-quasiholomorphic for `g` with `κ < 1`. Then there are a neighbourhood `U` of the zero set of
`s` and constants `ε > 0` and `c > 0` with the following property. For every function `h` with
`tsupport h ⊆ U` and `‖s x‖ ‖dh_x‖ ≤ ε` wherever `s x ≠ 0`, every point `x` where `s` does not
vanish and `h` is differentiable, and every tangent vector `X` at `x` with
`σ_x(X, ·) = λ_s - dh_x`, for the primitive `λ_s = zeroSetPrimitive α k hα hs`,
`c (‖X‖² + ‖dφ_x‖²) ≤ dφ_x X` for `φ = -log ‖s‖`, all norms for `g`. -/
theorem exists_mul_le_mvfderiv_neg_log_norm_of_eval₂_eq_zeroSetPrimitive_sub [CompactSpace M]
    (hk : 0 < k) (hα : IsCircleConnectionForm α) (hc : σ.Compatible J)
    (D : CovariantDerivative I (PowerModel k) (PowerBundle P k))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖)
    {κ : ℝ} (hκ₁ : κ < 1) (hq : letI := hc.riemannianBundle; IsQuasiholomorphic J α k κ s) :
    ∃ U ∈ 𝓝ˢ {x | s x = 0}, ∃ ε > 0, ∃ c > 0, ∀ h : M → ℝ, tsupport h ⊆ U →
      (letI := hc.riemannianBundle; ∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε) →
      ∀ x : nonzeroOpens hs, MDifferentiableAt I 𝓘(ℝ) h x →
      ∀ X : TangentSpace I (x : M),
        (∀ v, σ.eval₂ x X v = (zeroSetPrimitive α k hα hs).val x ![v] - mvfderiv I h x v) →
        letI := hc.riemannianBundle
        c * (‖X‖ ^ 2 + ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
          mvfderiv I (fun y ↦ -Real.log ‖s y‖) x X := by
  let := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- Step 1: `‖∂ s‖ ≥ m > 0` on a neighbourhood `U` of the zero set.
  obtain ⟨U, hU, m, hm, hmU⟩ := exists_mem_nhdsSet_forall_le_norm_oneZeroPart_powerConnection
    (J := J) hα hs (VectorBundle.isClosed_setOfPred_eq_zero ℝ (b := _root_.id)
      hs.continuous).isCompact
    fun x hx ↦ oneZeroPart_powerConnection_ne_zero_of_eq_zero D
      ((hs x).mdifferentiableAt (by simp)) hx (hdom x hx)
  -- The constants: `κ₀ = max κ 0`, `ε' = (1 - κ₀) / 4` and `κ' = (κ₀ + ε') / (1 - ε') < 1`.
  set κ₀ := max κ 0
  have hκ₀ : 0 ≤ κ₀ := le_max_right _ _
  have hκ₀₁ : κ₀ < 1 := max_lt hκ₁ zero_lt_one
  set ε' := (1 - κ₀) / 4
  have hε' : 0 < ε' := by simp only [ε']; linarith
  have hε'₁ : ε' < 1 := by simp only [ε']; linarith
  set κ' := (κ₀ + ε') / (1 - ε')
  have hκ'₀ : 0 ≤ κ' := div_nonneg (by linarith) (by linarith)
  have hκ'₁ : κ' < 1 := (div_lt_one (by linarith)).2 (by simp only [ε']; linarith)
  set C := (1 - κ' ^ 2) / (2 * (1 + κ' ^ 2))
  have hC : 0 < C := div_pos (by nlinarith) (by positivity)
  have hk' : (0 : ℝ) < 2 * Real.pi * k := by
    have : (0 : ℝ) < k := Int.cast_pos.2 hk
    positivity
  refine ⟨U, hU, ε' * m / (2 * Real.pi * k), by positivity,
    min (2 * Real.pi * k * C) ((2 * Real.pi * k)⁻¹ * C),
    lt_min (by positivity) (by positivity), fun h hhU hhs x hh X hX ↦ ?_⟩
  refine mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub_of_compatible hα hc
    hk hs hh (isQuasiholomorphic_def.1 (hq.mono (le_max_left κ 0)) x) ?_ hε'₁ hX
  -- Step 3: the hypothesis on `dh_x`, on `U` from the lower bound and off `U` since `dh_x = 0`.
  by_cases hxU : (x : M) ∈ U
  · calc 2 * Real.pi * k * (‖s x‖ * ‖mvfderiv I h x‖)
        ≤ 2 * Real.pi * k * (ε' * m / (2 * Real.pi * k)) :=
          mul_le_mul_of_nonneg_left (hhs x (mem_nonzeroOpens.1 x.property)) hk'.le
      _ = ε' * m := by field_simp
      _ ≤ ε' * ‖J.oneZeroPart (powerConnection α k s x)‖ :=
          mul_le_mul_of_nonneg_left (hmU x hxU) hε'.le
  · have h0 : h =ᶠ[𝓝 (x : M)] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 (hxU <| hhU ·)
    rw [h0.mvfderiv_eq, mvfderiv_const, ContinuousLinearMap.opNorm_zero, mul_zero, mul_zero]
    positivity

end SymplecticGeometry

end
