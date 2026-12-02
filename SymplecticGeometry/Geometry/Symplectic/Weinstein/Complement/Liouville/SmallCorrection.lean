/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.PolarBound
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# A bound on the differential of the cut-off primitive, uniform in the cut-off radius

This file is the first step of Lemma 7 of Giroux's Section A with a small correction: the
correcting function `h` on `M` can be chosen with `‖s‖ ‖dh‖` as small as we like. Here we bound
`‖dh‖` near the slice by a constant that does not depend on the radius of the cut-off.

Let `g p = Ψ (discBundlePolar Q k p)` on `S × ℝ`, in the setting of
`PowerBundle.exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar`. Let `g₀` be a function
on `S × ℝ`, `C¹` on the closed band `|r| ≤ r₃`, with `|g₀ p| ≤ C₁ |r|` and
`|dg₀_p (ξ φ, 0)| ≤ C₁ |r|` there, for the fundamental vector field `ξ` of `circleLieGenerator`.
For `r₃ < r₂`, the primitive of `PowerBundle.exists_pos_mfderiv_eq_polarPrimitiveDifference` is
such a function. Let `h : M → ℝ` satisfy `h (g p) = χ(r) g₀ p` for `0 < r < δ`, for a cut-off `χ`
with values in `[0, 1]` and `|χ'| ≤ 8 / δ`, as
`PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq` gives them. Then
`‖dh‖ ≤ C` at every `g p` with `0 < r < δ / 2`, for a `C` that depends neither on `δ ≤ r₃` nor
on `h` and `χ`.

Near such a `p`, the reading `ℓ ∘ dg_p` of `ℓ = dh_{g p}` is
`χ(r) dg₀_p + g₀ p χ'(r) dr`, whose norm is at most `‖dg₀‖ + C₁ r (8 / δ) ‖dr‖`, bounded on the
compact band since `r < δ / 2`. On the circle direction `(ξ φ, 0)`, where `dr` vanishes, it is
`χ(r) dg₀_p (ξ φ, 0)`, of size at most `C₁ r`. The comparison of
`exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar` then bounds `‖ℓ‖`.

## Main results

* `SymplecticGeometry.PowerBundle.exists_norm_mvfderiv_le_of_apply_discBundlePolar_eq_mul`: the
  differential of `h` is bounded at the points `g p` with `0 < r < δ / 2`, uniformly in `δ`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, proof
  of Lemma 7.
-/

public section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real TopologicalSpace
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞}
  {s : Π x, V x}

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

/-- **The differential of the cut-off primitive is bounded uniformly in the cut-off radius.**
Under the hypotheses of `exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar`, let `g₀` be
`C¹` at each point `p = (φ, r)` of `S × ℝ` with `|r| ≤ r₃`, and there satisfy `|g₀ p| ≤ C₁ |r|`
and `|dg₀_p (ξ φ, 0)| ≤ C₁ |r|`, for the fundamental vector field `ξ` of `circleLieGenerator` on
the frames. Then there is `C` with the following property. Let `0 < δ ≤ r₃`, let `χ : ℝ → ℝ` be
differentiable, with values in `[0, 1]` and `|χ'| ≤ 8 / δ`, and let `h : M → ℝ` satisfy
`h (Ψ (discBundlePolar Q k p)) = χ(r) g₀ p` whenever `0 < r < δ`. Then the differential
`mvfderiv I h` of `h`, with the norm dual to the Riemannian norm on `M`, has
norm at most `C` at `Ψ (discBundlePolar Q k p)` for every `p` with `0 < r < δ / 2`. -/
theorem exists_norm_mvfderiv_le_of_apply_discBundlePolar_eq_mul [CompactSpace B]
    [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [RiemannianBundle fun p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
        TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p]
    [IsContinuousRiemannianBundle ((EB × EuclideanSpace ℝ (Fin 1)) × ℝ)
      fun p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
        TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p]
    [RiemannianBundle fun x : M ↦ TangentSpace I x]
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
    {αQ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1} (hk : k ≠ 0)
    (hαQ : IsCircleConnectionForm αQ) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hαQ.curvature = -(2 * π * k) • τ) (hτ : SmoothTwoForm.IsNondegenerate τ)
    {σ : SmoothTwoForm I M}
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
      (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hαQ))) σ Ψ Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) {r₃ : ℝ}
    (hband : {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
      |p.2| ≤ r₃} ⊆ polarQuotientOpens Ψ hs h0)
    {g₀ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ → ℝ}
    (hg₀ : ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
      |p.2| ≤ r₃ → ContMDiffAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) 1 g₀ p) {C₁ : ℝ}
    (hC₁ : ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
      |p.2| ≤ r₃ → |g₀ p| ≤ C₁ * |p.2| ∧
        |mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) g₀ p
          (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, (0 : ℝ))| ≤
          C₁ * |p.2|) :
    ∃ C, ∀ δ, 0 < δ → δ ≤ r₃ → ∀ (h : M → ℝ) (χ : ℝ → ℝ), Differentiable ℝ χ →
      (∀ r, χ r ∈ Icc (0 : ℝ) 1) → (∀ r, |deriv χ r| ≤ 8 / δ) →
      (∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
        0 < p.2 → p.2 < δ → h (Ψ (discBundlePolar Q k p)) = χ p.2 * g₀ p) →
      ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
        0 < p.2 → p.2 < δ / 2 → ‖mvfderiv I h (Ψ (discBundlePolar Q k p))‖ ≤ C := by
  have hK : IsCompact {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ | |p.2| ≤ r₃} := by
    have : {p : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ | |p.2| ≤ r₃} =
        univ ×ˢ Metric.closedBall 0 r₃ := by
      ext p
      simp
    rw [this]
    exact isCompact_univ.prod (isCompact_closedBall 0 r₃)
  obtain ⟨C₀, hC₀, hpolar⟩ :=
    exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar hk hαQ hcurv hτ hΨ hs h0 hband
  -- The differentials of the radius and of `g₀` are bounded on the compact band.
  obtain ⟨B₁, hB₁, hsnd⟩ := hK.exists_pos_bound_norm_mvfderiv
    (I := (IB.prod (𝓡 1)).prod 𝓘(ℝ)) (f := Prod.snd)
    fun p _ ↦ contMDiffAt_snd
  obtain ⟨B₂, hB₂, hdg₀⟩ := hK.exists_pos_bound_norm_mvfderiv hg₀
  refine ⟨C₀ * (4 * |C₁| * B₁ + B₂ + |C₁|), fun δ hδ hδr₃ h χ hχ hχ01 hχ' hhχ p hp hpδ ↦ ?_⟩
  have hp₃ : |p.2| ≤ r₃ := by
    rw [abs_of_pos hp]
    linarith
  by_cases hd : MDifferentiableAt I 𝓘(ℝ) h (Ψ (discBundlePolar Q k p))
  swap
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hd, ContinuousLinearMap.comp_zero]
    exact ContinuousLinearMap.opNorm_zero.trans_le (by positivity)
  have hpQ := mem_polarQuotientOpens.1 (hband hp₃)
  have hgp : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
      (fun p ↦ Ψ (discBundlePolar Q k p)) p :=
    (contMDiffAt_comp_discBundlePolar hpQ.1 hpQ.2.1).mdifferentiableAt (by simp)
  have hev : h ∘ (fun p ↦ Ψ (discBundlePolar Q k p)) =ᶠ[𝓝 p] fun q ↦ χ q.2 * g₀ q := by
    filter_upwards [(continuous_snd.continuousAt (x := p)).eventually
      (Ioo_mem_nhds hp (by linarith : p.2 < δ))] with q hq
    exact hhχ q hq.1 hq.2
  have hχd : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) (fun q ↦ χ q.2) p :=
    (hχ p.2).mdifferentiableAt.comp p mdifferentiableAt_snd
  have hg₀d : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) g₀ p :=
    (hg₀ p hp₃).mdifferentiableAt one_ne_zero
  -- The differential of `q ↦ χ q.2` is `χ'(r) dr`.
  have hχsnd (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
      mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (fun q ↦ χ q.2) p v =
        mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) Prod.snd p v * deriv χ p.2 := by
    rw [show (fun q : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦ χ q.2) = χ ∘ Prod.snd from rfl,
      mvfderiv_comp_apply p (hχ p.2).mdifferentiableAt mdifferentiableAt_snd,
      mvfderiv_eq_fderiv, (hχ p.2).hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  -- The reading of `dh` in polar coordinates is the differential of `χ(r) g₀`.
  have hcomp (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
      mvfderiv I h (Ψ (discBundlePolar Q k p))
          (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p v) =
        χ p.2 * mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) g₀ p v +
          g₀ p * (mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) Prod.snd p v * deriv χ p.2) := by
    rw [← mvfderiv_comp_apply p hd hgp, hev.mvfderiv_eq, mvfderiv_fun_mul hχd hg₀d, add_apply,
      smul_apply, smul_apply, hχsnd, smul_eq_mul, smul_eq_mul]
  have hC₁0 : 0 ≤ C₁ := by
    have h := (abs_nonneg (g₀ p)).trans (hC₁ p hp₃).1
    rw [abs_of_pos hp] at h
    exact (mul_nonneg_iff_of_pos_right hp).1 h
  have hχ1 : |χ p.2| ≤ 1 := abs_le.2 ⟨by linarith [(hχ01 p.2).1], (hχ01 p.2).2⟩
  have hrδ : p.2 * (8 / δ) ≤ 4 := by
    rw [mul_div_assoc', div_le_iff₀ hδ]
    linarith
  rw [abs_of_nonneg hC₁0]
  -- The reading of `dh` along `dg_p` is bounded independently of `δ`.
  have hdr : ‖(mvfderiv I h (Ψ (discBundlePolar Q k p))).comp
      (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p)‖ ≤
        4 * C₁ * B₁ + B₂ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hcomp, Real.norm_eq_abs]
    calc _ ≤ |χ p.2| * |mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) g₀ p v| +
          |g₀ p| * (|mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) Prod.snd p v| * |deriv χ p.2|) := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 1 * (B₂ * ‖v‖) + C₁ * |p.2| * (B₁ * ‖v‖ * (8 / δ)) := by
          gcongr
          exacts [(Real.norm_eq_abs _).symm.trans_le
              (ContinuousLinearMap.le_of_opNorm_le _ (hdg₀ p hp₃) v),
            (hC₁ p hp₃).1, (Real.norm_eq_abs _).symm.trans_le
              (ContinuousLinearMap.le_of_opNorm_le _ (hsnd p hp₃) v), hχ' p.2]
      _ = B₂ * ‖v‖ + C₁ * B₁ * ‖v‖ * (p.2 * (8 / δ)) := by
          rw [abs_of_pos hp]
          ring
      _ ≤ B₂ * ‖v‖ + C₁ * B₁ * ‖v‖ * 4 := by gcongr
      _ = (4 * C₁ * B₁ + B₂) * ‖v‖ := by ring
  -- The differential of the radius takes the radial component.
  have hS (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
      mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) Prod.snd p v = v.2 := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_snd]
    -- `ContinuousLinearMap.snd` returns the second component, by definition. Its lemma
    -- `ContinuousLinearMap.coe_snd'` does not apply to `v`, a tangent vector of
    -- `S × ℝ` and not syntactically a pair of tangent vectors of `S` and of `ℝ`.
    rfl
  -- The comparison in polar coordinates bounds `dh` by its two readings.
  refine (hpolar p hp₃ hp.ne' (mvfderiv I h (Ψ (discBundlePolar Q k p)))).trans ?_
  gcongr ?_ * (?_ + ?_)
  -- On the circle direction `dr` vanishes, so only `χ(r) dg₀` remains, of size `O(r)`.
  have hrad (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) (hv : v.2 = 0) :
      |mvfderiv I h (Ψ (discBundlePolar Q k p))
          (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p v)| ≤
        |mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) g₀ p v| := by
    rw [hcomp, hS, hv, zero_mul, mul_zero, add_zero, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hχ1
  refine (inv_mul_le_iff₀ (abs_pos.2 hp.ne')).2 ?_
  exact (hrad _ rfl).trans ((hC₁ p hp₃).2.trans_eq (mul_comm _ _))

end PowerBundle

end SymplecticGeometry

end
