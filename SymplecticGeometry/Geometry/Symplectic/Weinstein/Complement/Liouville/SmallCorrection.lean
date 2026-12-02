/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.PolarBound
import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Descent
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Topology.Order.Compact
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy

/-!
# Giroux's Lemma 7 with a small correction

This file proves Lemma 7 of Giroux's Section A in a strengthened form: the correcting function `h`
on `M` can be chosen with its topological support in any given neighbourhood `U` of the image of
the zero section, and with `‖s‖ ‖dh‖ ≤ ε` for any given `ε > 0`, for a continuous Riemannian
metric on `M`. The first step bounds `‖dh‖` near the slice by a constant that does not depend on
the radius of the cut-off.

Let `g p = Ψ (discBundlePolar Q k p)` on `S × ℝ`, in the setting of
`PowerBundle.exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar`. Let `g₀` be a function
on `S × ℝ`, `C¹` on the closed band `|r| ≤ r₃`, with `|g₀ p| ≤ C₁ |r|` and
`|dg₀_p (ξ φ, 0)| ≤ C₁ |r|` there, for the fundamental vector field `ξ` of `circleLieGenerator`.
For `r₃ < r₂`, the primitive of `PowerBundle.exists_pos_mfderiv_eq_polarPrimitiveDifference` is
such a function. Let `h : M → ℝ` satisfy `h (g p) = χ(r) g₀ p` for `0 < r < δ`, for a cut-off `χ`
with values in `[0, 1]` and `|χ'| ≤ 8 / δ`, as
`PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq` gives them. Then
`‖dh‖ ≤ C` at every `g p` with `0 < r < δ`, for a `C` that depends neither on `δ ≤ r₃` nor
on `h` and `χ`.

Near such a `p`, the reading `ℓ ∘ dg_p` of `ℓ = dh_{g p}` is
`χ(r) dg₀_p + g₀ p χ'(r) dr`, whose norm is at most `‖dg₀‖ + C₁ r (8 / δ) ‖dr‖`, bounded on the
compact band since `r < δ`. On the circle direction `(ξ φ, 0)`, where `dr` vanishes, it is
`χ(r) dg₀_p (ξ φ, 0)`, of size at most `C₁ r`. The comparison of
`exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar` then bounds `‖ℓ‖`.

Lemma 7 follows, `PowerBundle.exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`. The
function `g₀` of `exists_pos_mfderiv_eq_polarPrimitiveDifference` is cut off near `r = δ / 2` and
carried to `M` through the polar coordinates and `Ψ`
(`PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq`, in
`Fibration/DiscBundle/Descent.lean`). The result `h` is smooth where `s` does not vanish, since
`s` vanishes on the image of the zero section, and its topological support lies in the target of
`Ψ` and in the compact image of the band `0 ≤ r ≤ δ / 2`, which lies in `U` for a small `δ`
(`PowerBundle.exists_pos_comp_discBundlePolar_mem_of_mem_nhdsSet`). For `0 < r < δ / 4`,
`h ∘ Ψ ∘ discBundlePolar Q k` is `g₀` near `(φ, r)`, so along `tubePolarMap` the differential of
`h` is `λ̂ - λ₀`, and the pull-back of `zeroSetPrimitive α k hα hs` minus `dh` is the model
primitive `λ₀` there. At a point `g p` of the support with `s (g p) ≠ 0` we have `0 < r ≤ δ / 2`,
`‖s (g p)‖ ≤ C' r` (`PowerBundle.exists_norm_apply_tubePolarMap_le`) and `‖dh‖ ≤ C`, so
`‖s‖ ‖dh‖ ≤ C' C δ`, which is at most `ε` for a small `δ`. The bound on `‖dh‖` asks for a
continuous metric on `S × ℝ`; any one will do, and Tau Ceti's
`TauCeti.nonempty_contMDiffRiemannianMetric` gives one.

Giroux states Lemma 7 for a primitive of the symplectic form on the complement of a symplectic
hypersurface and a tubular neighbourhood of it. Here it is stated for the primitive
`zeroSetPrimitive` given by the section `s` and for the tube `Ψ`, which is the case his
Proposition 5 uses; the exact form `dh` is written through the differential `mfderiv` of `h`,
evaluated along `tubePolarMap`, and its size through `mvfderiv`, with the norm dual to the
Riemannian one.

## Main results

* `SymplecticGeometry.PowerBundle.exists_norm_mvfderiv_le_of_apply_discBundlePolar_eq_mul`: the
  differential of `h` is bounded at the points `g p` with `0 < r < δ`, uniformly in `δ`.
* `SymplecticGeometry.PowerBundle.exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`:
  Giroux's Lemma 7, near the zero set of `s`, with the correction supported in a given
  neighbourhood of the zero set and with `‖s‖ ‖dh‖ ≤ ε`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, Lemma 7
  and its proof, and the proof of Proposition 5.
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

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

/-! ### The differential of the cut-off primitive -/

section Bound

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞}
  {s : Π x, V x}

/-- **The differential of the cut-off primitive is bounded uniformly in the cut-off radius.**
Under the hypotheses of `exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar`, let `g₀` be
`C¹` at each point `p = (φ, r)` of `S × ℝ` with `|r| ≤ r₃`, and there satisfy `|g₀ p| ≤ C₁ |r|`
and `|dg₀_p (ξ φ, 0)| ≤ C₁ |r|`, for the fundamental vector field `ξ` of `circleLieGenerator` on
the frames. Then there is `C` with the following property. Let `0 < δ ≤ r₃`, let `χ : ℝ → ℝ` be
differentiable, with values in `[0, 1]` and `|χ'| ≤ 8 / δ`, and let `h : M → ℝ` satisfy
`h (Ψ (discBundlePolar Q k p)) = χ(r) g₀ p` whenever `0 < r < δ`. Then the differential
`mvfderiv I h` of `h`, with the norm dual to the Riemannian norm on `M`, has
norm at most `C` at `Ψ (discBundlePolar Q k p)` for every `p` with `0 < r < δ`. -/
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
        0 < p.2 → p.2 < δ → ‖mvfderiv I h (Ψ (discBundlePolar Q k p))‖ ≤ C := by
  have hK : IsCompact {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ | |p.2| ≤ r₃} :=
    isCompact_setOf_abs_snd_le r₃
  obtain ⟨C₀, hC₀, hpolar⟩ :=
    exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar hk hαQ hcurv hτ hΨ hs h0 hband
  -- The differentials of the radius and of `g₀` are bounded on the compact band.
  obtain ⟨B₁, hB₁, hsnd⟩ := hK.exists_pos_bound_norm_mvfderiv
    (I := (IB.prod (𝓡 1)).prod 𝓘(ℝ)) (f := Prod.snd)
    fun p _ ↦ contMDiffAt_snd
  obtain ⟨B₂, hB₂, hdg₀⟩ := hK.exists_pos_bound_norm_mvfderiv hg₀
  refine ⟨C₀ * (8 * |C₁| * B₁ + B₂ + |C₁|), fun δ hδ hδr₃ h χ hχ hχ01 hχ' hhχ p hp hpδ ↦ ?_⟩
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
  -- The differential of the radius takes the radial component.
  have hS (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
      mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) Prod.snd p v = v.2 := by
    rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.mfderiv_snd_apply]
  -- The differential of `q ↦ χ q.2` is `χ'(r) dr`.
  have hχsnd (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
      mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (fun q ↦ χ q.2) p v =
        mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) Prod.snd p v * deriv χ p.2 := by
    rw [show (fun q : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦ χ q.2) = χ ∘ Prod.snd from rfl,
      TauCeti.mvfderiv_comp_snd_apply_eq_smul_deriv, hS, smul_eq_mul]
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
  have hrδ : p.2 * (8 / δ) ≤ 8 := by
    rw [mul_div_assoc', div_le_iff₀ hδ]
    linarith
  rw [abs_of_nonneg hC₁0]
  -- The reading of `dh` along `dg_p` is bounded independently of `δ`.
  have hdr : ‖(mvfderiv I h (Ψ (discBundlePolar Q k p))).comp
      (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p)‖ ≤
        8 * C₁ * B₁ + B₂ := by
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
      _ ≤ B₂ * ‖v‖ + C₁ * B₁ * ‖v‖ * 8 := by gcongr
      _ = (8 * C₁ * B₁ + B₂) * ‖v‖ := by ring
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

end Bound

/-! ### Lemma 7 with a small correction -/

section Lemma7

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}
  {s : Π x, PowerBundle P k x}

omit [FiniteDimensional ℝ E] in
/-- A step of the proof of `exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`: where
`h ∘ tubePolarMap` agrees near `p`, with `0 < r`, with a function `g₀` whose differential at `p`
is `polarPrimitiveDifference`, the pull-back of `zeroSetPrimitive α k hα hs - dh` along
`tubePolarMap` at `p` is `spherePrimitive`. -/
private lemma zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive_of_eventuallyEq
    (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    {h : M → ℝ} {p : polarQuotientOpens Ψ hs h0} (hp : 0 < p.val.2)
    (hd : MDifferentiableAt I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p))
    {g₀ : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ → ℝ}
    (hev : h ∘ tubePolarMap Ψ hs h0 =ᶠ[𝓝 p] g₀ ∘ Subtype.val)
    (hdg₀ : ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
      mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) g₀ p v =
        (polarPrimitiveDifference k α hα (hα.mpullback_pullbackLift f) hs h0).val p ![v])
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    (zeroSetPrimitive α k hα hs).val
        ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
        ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
      (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
        (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
      (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v] := by
  -- The differential of `h` along `tubePolarMap` is the difference of the primitives.
  have hdh : mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
      (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v) =
        (polarPrimitiveDifference k α hα (hα.mpullback_pullbackLift f) hs h0).val p ![v] := by
    rw [← mfderiv_comp_apply (hg := hd)
        (hf := (tubePolarMap Ψ hs h0).contMDiff.mdifferentiableAt (by simp)),
      hev.mfderiv_eq, ContinuousLinearMap.comp_apply]
    exact (Manifold.mfderiv_comp_subtype_val_apply v).trans (hdg₀ v)
  dsimp only
  rw [hdh, polarPrimitiveDifference_apply_of_ne_zero k α hα _ hs h0 hp.ne', sub_sub_cancel]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] in
/-- A step of the proof of `exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`: if the
topological support of `h` lies in the image under `g` of the band `0 ≤ r ≤ δ / 2`, where
`‖s (g p)‖ ≤ Cs |r|`, and `‖dh‖ ≤ C` at the points `g p` with `0 < r < δ`, then
`‖s‖ ‖dh‖ ≤ (Cs |C| + 1) δ` wherever `s` does not vanish. -/
private lemma norm_mul_norm_mvfderiv_le_of_tsupport_subset
    [RiemannianBundle fun x : M ↦ TangentSpace I x] {X : Type*} {g : X × ℝ → M} {h : M → ℝ}
    {δ Cs C : ℝ} (hδ : 0 < δ) (hCs0 : 0 ≤ Cs)
    (htK : tsupport h ⊆ g '' (univ ×ˢ Icc 0 (δ / 2)))
    (hCs : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) (δ / 2), ‖s (g p)‖ ≤ Cs * |p.2|)
    (hC : ∀ p : X × ℝ, 0 < p.2 → p.2 < δ → ‖mvfderiv I h (g p)‖ ≤ C)
    {x : M} (hx : s x ≠ 0) : ‖s x‖ * ‖mvfderiv I h x‖ ≤ (Cs * |C| + 1) * δ := by
  -- Off the support of `h` its differential vanishes.
  by_cases hxK : x ∈ tsupport h
  swap
  · rw [mvfderiv_of_notMem_tsupport hxK, ContinuousLinearMap.opNorm_zero, mul_zero]
    positivity
  -- On it, `x = g p` with `0 < r ≤ δ / 2`, where `‖s x‖ ≤ Cs r ≤ Cs δ` and `‖dh_x‖ ≤ C`.
  obtain ⟨p, hp, rfl⟩ := htK hxK
  have hsp := hCs p hp
  have hp0 : 0 < p.2 := by
    refine lt_of_le_of_ne hp.2.1 fun h ↦ hx ?_
    rw [← h, abs_zero, mul_zero] at hsp
    exact norm_le_zero_iff.1 hsp
  have hdh := hC p hp0 (by linarith [hp.2.2])
  calc ‖s (g p)‖ * ‖mvfderiv I h (g p)‖ ≤ (Cs * δ) * |C| := by
        refine mul_le_mul (hsp.trans ?_) (hdh.trans (le_abs_self C))
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
        rw [abs_of_pos hp0]
        exact mul_le_mul_of_nonneg_left (by linarith [hp.2.2]) hCs0
    _ ≤ (Cs * |C| + 1) * δ := by nlinarith [abs_nonneg C]


variable [I.Boundaryless] in
/-- **Giroux's Lemma 7, near the zero set, with a small correction.** Over a compact Hausdorff
base `B`, for a Hausdorff `M` with a continuous Riemannian metric, under the hypotheses of
`exists_pos_mfderiv_eq_polarPrimitiveDifference` and for a nondegenerate `τ`, let `U` be a
neighbourhood of the image under `Ψ` of the zero section and `ε > 0`. Then there are a function
`h : M → ℝ`, smooth where `s` does not vanish and with topological support in the target of `Ψ`
and in `U`, and `r₁ > 0`, with the band `|r| < r₁` of `S × ℝ` inside `polarQuotientOpens`, such
that
* at each point `p = (φ, r)` with `0 < r < r₁`, the pull-back of
  `zeroSetPrimitive α k hα hs - dh` along `g = tubePolarMap` is the model primitive
  `spherePrimitive` of the pulled-back connection form: on each tangent vector `v` at `p`, the
  value of `zeroSetPrimitive α k hα hs` at `g p` on `dg_p v`, minus `dh_{g p} (dg_p v)`, is that
  of `spherePrimitive` at `p` on `v`;
* at each `x` with `s x ≠ 0`, `‖s x‖ * ‖dh_x‖ ≤ ε`, for the norm of `mvfderiv I h x` dual to the
  Riemannian norm on `T_x M`. -/
theorem exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive [CompactSpace B] [T2Space B]
    [T2Space M] [RiemannianBundle fun x : M ↦ TangentSpace I x]
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x] (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {σ : SmoothTwoForm I M} (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hsrc : ∀ b, discBundleZeroSection IB ((f : B → M) *ᵖ P) k b ∈ Ψ.source)
    {c : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) → ℝ}
    (hc : ∀ φ, 0 < c φ)
    (hŝ : ∀ φ, TotalSpace.mk' (PowerModel k) (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, 0)))
          (hadamardQuotient (IB.prod (𝓡 1)) (PowerModel k)
            (fun p ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))
            (fun p ↦ s (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))) (φ, 0)) =
        TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
          (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
            (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
            (c φ • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1)))
    {U : Set M}
    (hU : U ∈ nhdsSet (range fun b ↦ Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : M → ℝ) (r₁ : ℝ), 0 < r₁ ∧ tsupport h ⊆ Ψ.target ∧ tsupport h ⊆ U ∧
      ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs) ∧
      {p : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
        polarQuotientOpens Ψ hs h0 ∧
      (∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
        ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
          (zeroSetPrimitive α k hα hs).val
              ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
              ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
            (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
              (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
          (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v]) ∧
      ∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε := by
  obtain ⟨r₂, hr₂, hband, g₀, hg₀, hdg₀, -, hbd⟩ :=
    exists_pos_mfderiv_eq_polarPrimitiveDifference f hk hα hασ hcurv hΨ hs h0 hsrc hc hŝ
  obtain ⟨C₁, hC₁⟩ := hbd (r₂ / 2) (by linarith)
  have hband₃ : {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| ≤ r₂ / 2} ⊆
      polarQuotientOpens Ψ hs h0 := fun p hp ↦ hband (by
    have hp' : |p.2| ≤ r₂ / 2 := hp
    rw [mem_ofPred_eq]
    linarith)
  -- Some continuous Riemannian metric on `S × ℝ`, for the comparison in polar coordinates.
  obtain ⟨gS⟩ := TauCeti.nonempty_contMDiffRiemannianMetric
    (IB := (IB.prod (𝓡 1)).prod 𝓘(ℝ)) (n := ⊤) (F := (EB × EuclideanSpace ℝ (Fin 1)) × ℝ)
    (E := fun p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ ↦
        TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p)
  let _ : RiemannianBundle fun p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ ↦
        TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p := ⟨gS.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle ((EB × EuclideanSpace ℝ (Fin 1)) × ℝ)
      fun p : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ ↦
          TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := (IB.prod (𝓡 1)).prod 𝓘(ℝ))
      (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  -- The bound on `dh`, uniform in the cut-off radius, and the bound `‖s‖ ≤ C r`.
  obtain ⟨C, hC⟩ := exists_norm_mvfderiv_le_of_apply_discBundlePolar_eq_mul hk
    (hα.mpullback_pullbackLift f) hcurv hτ hΨ hs h0 hband₃
    (fun p hp ↦ ((hg₀.contMDiffAt ((isOpen_lt (continuous_abs.comp continuous_snd)
      continuous_const).mem_nhds (show |p.2| < r₂ by linarith))).of_le (by simp))) hC₁
  obtain ⟨Cs, hCs0, hCs⟩ := exists_norm_apply_tubePolarMap_le hs h0 hband₃
  obtain ⟨δU, hδU, hUδ⟩ := exists_pos_comp_discBundlePolar_mem_of_mem_nhdsSet hsrc hU
  -- The cut-off radius `δ`.
  set δ := min (min (r₂ / 2) δU) (ε / (Cs * |C| + 1))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) hδU) (by positivity)
  have hδr : δ ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδU' : δ ≤ δU := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : (Cs * |C| + 1) * δ ≤ ε := by
    rw [← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  obtain ⟨h, hsupp, hsmooth, hhg, hnz, χ, hχ, hχ01, -, -, hχ', hhχ⟩ :=
    exists_tsupport_subset_target_and_apply_discBundlePolar_eq hδ
      (fun p hp ↦ ⟨(mem_polarQuotientOpens.1 (hband (show |p.2| < r₂ by linarith))).1,
        (mem_polarQuotientOpens.1 (hband (show |p.2| < r₂ by linarith))).2.1⟩)
      (hg₀.mono fun p (hp : |p.2| < δ) ↦ show |p.2| < r₂ by linarith)
  have hsm : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs) :=
    hsmooth.mono fun _ hx b hb ↦ mem_nonzeroOpens.1 hx (hb ▸ h0 b)
  -- The topological support of `h` lies in the compact image `K` of the band `0 ≤ r ≤ δ / 2`.
  set K : Set M := (fun p ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p)) ''
    (univ ×ˢ Icc 0 (δ / 2))
  have hKb (p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ)
      (hp : p ∈ univ ×ˢ Icc (0 : ℝ) (δ / 2)) : |p.2| ≤ δ / 2 := by
    rw [abs_of_nonneg hp.2.1]
    exact hp.2.2
  have hKc : IsCompact K := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    fun p hp ↦ by
      have hpQ := mem_polarQuotientOpens.1 (hband₃ ((hKb p hp).trans (by linarith)))
      exact (contMDiffAt_comp_discBundlePolar hpQ.1 hpQ.2.1).continuousAt.continuousWithinAt
  have htK : tsupport h ⊆ K := closure_minimal (fun x hx ↦ by
    obtain ⟨p, hp0, hlt, hpx, -⟩ := hnz x hx
    exact ⟨p, ⟨mem_univ _, hp0.le, hlt.le⟩, hpx⟩) hKc.isClosed
  refine ⟨h, δ / 4, by positivity, hsupp, htK.trans ?_, hsm, fun p hp ↦ hband ?_,
    fun p hp hp1 v ↦ ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hUδ p ((hKb p hp).trans_lt (by linarith))).2.2
  · have hp' : |p.2| < δ / 4 := hp
    rw [mem_ofPred_eq]
    linarith
  · -- Near `p`, the function `h ∘ tubePolarMap` is `g₀`.
    have hev : h ∘ tubePolarMap Ψ hs h0 =ᶠ[𝓝 p] g₀ ∘ Subtype.val := by
      filter_upwards [((continuous_snd.comp continuous_subtypeVal).continuousAt
        (x := p)).eventually (Ioo_mem_nhds hp hp1)] with q hq
      exact hhg q.val hq.1 hq.2.le
    exact zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive_of_eventuallyEq f hα hs h0 hp
      ((hsm.contMDiffAt ((nonzeroOpens hs).isOpen.mem_nhds
        (tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'))).mdifferentiableAt (by simp)) hev
      (hdg₀ p (by rw [abs_of_pos hp]; linarith)) v
  · refine (norm_mul_norm_mvfderiv_le_of_tsupport_subset hδ hCs0 htK (fun p hp ↦ ?_)
      (fun p hp0 hpδ ↦ hC δ hδ hδr h χ (hχ.differentiable (by simp)) hχ01 hχ' hhχ p hp0 hpδ)
      hx).trans hδε
    have hsp := hCs ⟨p, hband₃ ((hKb p hp).trans (by linarith))⟩
      ((hKb p hp).trans (by linarith))
    rwa [tubePolarMap_apply] at hsp


end Lemma7

end PowerBundle

end SymplecticGeometry

end
