/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Analysis.Calculus.FDeriv.Equiv
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.LinearAlgebra.SesquilinearForm.Hermitian
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Module.RCLike.Basic

/-!
# The Levi form through a chart that is not holomorphic

Tau Ceti's `TauCeti.leviForm_comp_apply` says that the Levi form is carried by a holomorphic
change of variables. This file bounds what is lost when the change of variables `e` is only
real `C²`: the error is first order in the conjugate Wirtinger derivative `\bar∂e` of `e` and in
its derivative, against the first and second derivatives of the function.

## Main results

* `TauCeti.le_re_leviForm_comp_symm`: for every `K` there is `C` such that, whenever the first
  derivatives of `e` and `e.symm` and the second derivative of `e` are bounded by `K`,
  `Re L(u)(p)(v, v) - C (‖\bar∂e(p)‖ ‖D²u(p)‖ + (‖\bar∂e(p)‖ + ‖D\bar∂e(p)‖) ‖Du(p)‖) ‖v‖²`
  is at most `Re L(u ∘ e⁻¹)(e p)(De_p v, De_p v)`.
* `TauCeti.leviForm_comp_symm_apply_of_conjWirtingerDeriv_eq_zero`: where `\bar∂e` and its
  derivative vanish at `p`, the Levi form is carried by `e` at `p`, on all pairs of vectors.

## Implementation notes

The proof follows that of `TauCeti.leviForm_comp_apply`: it expands both Levi forms with
`TauCeti.re_leviForm_apply` and the second-order chain rule `fderiv_fderiv_comp_apply`, and
computes the second derivative of `e⁻¹` with
`OpenPartialHomeomorph.fderiv_fderiv_symm_apply_fderiv_apply`
(`SymplecticGeometry.Analysis.Calculus.FDeriv.Equiv`). With
`ξ = De_p v` and `w = De⁻¹(I • ξ)`, the Levi form of `u ∘ e⁻¹` on `ξ` is
`(D²u(v, v) + D²u(w, w) - Du(De⁻¹(D²e(v, v) + D²e(w, w)))) / 4`; the vector `w - I • v` is
`2 De⁻¹(I • \bar∂e(v))`, and `D²e(v, v) + D²e(I • v, I • v)` is bounded by `‖D\bar∂e‖` through
`ContDiffAt.norm_fderiv_fderiv_apply_add_apply_I_smul_le`
(`SymplecticGeometry.Analysis.Complex.Wirtinger.Basic`).

The equality case applies that bound to `u` and to `-u`, which gives equality on the diagonal
of the real parts; both sides are Hermitian forms, as `De_p` is complex linear there, so they are
equal by polarization (`LinearMap.IsSymm.ext_of_re_apply_self`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 8.12; the error term here plays the role of their bound (4.1).
-/

public section

open Complex Filter Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The real part of the Levi form of `u ∘ e.symm` at `e p` on `De_p v`, in terms of the
derivatives of `u` and `e` at `p` and of the vector `w = De⁻¹(I • De_p v)`. -/
private theorem re_leviForm_comp_symm_apply_eq {e : OpenPartialHomeomorph V W} {p : V}
    (hp : p ∈ e.source) (he : ContDiffAt ℝ 2 e p) (hs : ContDiffAt ℝ 2 e.symm (e p))
    {u : V → ℝ} (hu : ContDiffAt ℝ 2 u p) (v : V) :
    (leviForm (u ∘ e.symm) (e p) (fderiv ℝ e p v) (fderiv ℝ e p v)).re =
      (fderiv ℝ (fderiv ℝ u) p v v +
          fderiv ℝ (fderiv ℝ u) p (fderiv ℝ e.symm (e p) (I • fderiv ℝ e p v))
            (fderiv ℝ e.symm (e p) (I • fderiv ℝ e p v)) -
        fderiv ℝ u p (fderiv ℝ e.symm (e p) (fderiv ℝ (fderiv ℝ e) p v v +
          fderiv ℝ (fderiv ℝ e) p (fderiv ℝ e.symm (e p) (I • fderiv ℝ e p v))
            (fderiv ℝ e.symm (e p) (I • fderiv ℝ e p v))))) / 4 := by
  have hfp : e.symm (e p) = p := e.left_inv hp
  have hd : DifferentiableAt ℝ e p := he.differentiableAt (by norm_num)
  have hds : DifferentiableAt ℝ e.symm (e p) := hs.differentiableAt (by norm_num)
  have hDA (a : V) : fderiv ℝ e.symm (e p) (fderiv ℝ e p a) = a :=
    e.fderiv_symm_apply_fderiv_apply_of_mem_source hp hd hds a
  have hAw : fderiv ℝ e p (fderiv ℝ e.symm (e p) (I • fderiv ℝ e p v)) = I • fderiv ℝ e p v :=
    e.fderiv_apply_fderiv_symm_apply_of_mem_source hp hd hds _
  have hg (a b : W) : fderiv ℝ (fderiv ℝ (u ∘ e.symm)) (e p) a b =
      fderiv ℝ (fderiv ℝ u) p (fderiv ℝ e.symm (e p) a) (fderiv ℝ e.symm (e p) b) +
        fderiv ℝ u p (fderiv ℝ (fderiv ℝ e.symm) (e p) a b) := by
    have h := fderiv_fderiv_comp_apply (by rwa [hfp] : ContDiffAt ℝ 2 u (e.symm (e p))) hs a b
    rwa [hfp] at h
  rw [re_leviForm_apply, hg, hg, ← hAw, e.fderiv_fderiv_symm_apply_fderiv_apply hp he hs,
    e.fderiv_fderiv_symm_apply_fderiv_apply hp he hs, hDA, hDA]
  simp only [map_add, map_neg]
  ring

/-- **The Levi form through a chart that is not holomorphic.** For every `K` there is `C` such
that for every open partial homeomorphism `e` between complex normed spaces and every `p` in its
source at which `e` is real `C²`, with `e.symm` real `C²` at `e p` and the first derivatives of
`e` and `e.symm` and the second derivative of `e` bounded by `K`, and for every `u` real `C²` at
`p` and every `v`, the real part of the Levi form of `u ∘ e.symm` at `e p` on `De_p v` is at
least that of `u` at `p` on `v`, minus
`C (‖\bar∂e(p)‖ ‖D²u(p)‖ + (‖\bar∂e(p)‖ + ‖D\bar∂e(p)‖) ‖Du(p)‖) ‖v‖²`.

For `e` holomorphic near `p` the error vanishes, and the two Levi forms agree
(`TauCeti.leviForm_comp_symm_apply_of_mem_maximalAtlas`). -/
theorem le_re_leviForm_comp_symm (K : ℝ) :
    ∃ C : ℝ, ∀ (e : OpenPartialHomeomorph V W) (p : V), p ∈ e.source →
      ContDiffAt ℝ 2 e p → ContDiffAt ℝ 2 e.symm (e p) →
      ‖fderiv ℝ e p‖ ≤ K → ‖fderiv ℝ e.symm (e p)‖ ≤ K → ‖fderiv ℝ (fderiv ℝ e) p‖ ≤ K →
      ∀ u : V → ℝ, ContDiffAt ℝ 2 u p → ∀ v : V,
        (leviForm u p v v).re - C * (‖conjWirtingerDeriv e p‖ * ‖fderiv ℝ (fderiv ℝ u) p‖ +
          (‖conjWirtingerDeriv e p‖ + ‖fderiv ℝ (conjWirtingerDeriv e) p‖) *
            ‖fderiv ℝ u p‖) * ‖v‖ ^ 2 ≤
        (leviForm (u ∘ e.symm) (e p) (fderiv ℝ e p v) (fderiv ℝ e p v)).re := by
  refine ⟨K * (K ^ 2 + 1) ^ 2, fun e p hp he hs hK₁ hK₂ hK₃ u hu v ↦ ?_⟩
  have hd : DifferentiableAt ℝ e p := he.differentiableAt (by norm_num)
  have hds : DifferentiableAt ℝ e.symm (e p) := hs.differentiableAt (by norm_num)
  have hK : 0 ≤ K := (norm_nonneg _).trans hK₁
  rw [re_leviForm_comp_symm_apply_eq hp he hs hu, re_leviForm_apply]
  set A := fderiv ℝ e p
  set D := fderiv ℝ e.symm (e p)
  set E₂ := fderiv ℝ (fderiv ℝ e) p
  set U₁ := fderiv ℝ u p
  set U₂ := fderiv ℝ (fderiv ℝ u) p
  set B := conjWirtingerDeriv e p
  set d := ‖fderiv ℝ (conjWirtingerDeriv e) p‖
  set w := D (I • A v)
  set n := ‖v‖
  have hIn : ‖I • v‖ = n := by simp [n, norm_smul]
  have hw : ‖w‖ ≤ K * K * n := by
    calc ‖w‖ ≤ K * ‖I • A v‖ := D.le_of_opNorm_le hK₂ _
      _ = K * ‖A v‖ := by simp [norm_smul]
      _ ≤ K * (K * n) := mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hK₁ v) hK
      _ = K * K * n := by ring
  -- The defect `w - I • v` of `De⁻¹ ∘ I ∘ De` from `I` on `v`.
  have hδn : ‖w - I • v‖ ≤ K * (2 * (‖B‖ * n)) := by
    refine (e.norm_fderiv_symm_I_smul_fderiv_apply_sub_I_smul_le hp hd hds v).trans ?_
    have := mul_le_mul_of_nonneg_right hK₂ (by positivity : 0 ≤ 2 * (‖B‖ * n))
    linarith
  have hH : 0 ≤ ‖U₂‖ := U₂.opNorm_nonneg
  have hn : 0 ≤ n := norm_nonneg _
  have hKn : 0 ≤ K * K * n + n := add_nonneg (mul_nonneg (mul_nonneg hK hK) hn) hn
  -- The term with the second derivative of `u`.
  have hT₁ : |U₂ w w - U₂ (I • v) (I • v)| ≤ ‖U₂‖ * (K * K * n + n) * (K * (2 * (‖B‖ * n))) := by
    rw [← Real.norm_eq_abs]
    refine (U₂.norm_apply_apply_sub_apply_apply_le w (I • v)).trans ?_
    rw [hIn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left hw n) hH) hδn
      (norm_nonneg _) (mul_nonneg hH hKn)
  -- The term with the first derivative of `u`.
  have hY : ‖E₂ w w - E₂ (I • v) (I • v)‖ ≤ K * (K * K * n + n) * (K * (2 * (‖B‖ * n))) := by
    refine (E₂.norm_apply_apply_sub_apply_apply_le w (I • v)).trans ?_
    rw [hIn]
    exact mul_le_mul (mul_le_mul hK₃ (add_le_add_left hw n) (by positivity) hK) hδn
      (norm_nonneg _) (mul_nonneg hK hKn)
  have hT₂ : |U₁ (D (E₂ v v + E₂ w w))| ≤
      ‖U₁‖ * (K * (4 * d * n ^ 2 + K * (K * K * n + n) * (K * (2 * (‖B‖ * n))))) := by
    rw [← Real.norm_eq_abs]
    refine U₁.le_opNorm_of_le ?_
    refine D.le_of_opNorm_le_of_le hK₂ ?_
    have h : E₂ v v + E₂ w w = (E₂ v v + E₂ (I • v) (I • v)) + (E₂ w w - E₂ (I • v) (I • v)) := by
      abel
    rw [h]
    exact (norm_add_le _ _).trans
      (add_le_add (he.norm_fderiv_fderiv_apply_add_apply_I_smul_le v) hY)
  -- Comparison of the constants.
  have h1 : 1 ≤ K ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg K)
  have P : 0 ≤ K * (K ^ 2 + 1) := mul_nonneg hK (zero_le_one.trans h1)
  have hc₁ : K * (K ^ 2 + 1) / 2 ≤ K * (K ^ 2 + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 P
    linarith
  have hc₂ : K ≤ K * (K ^ 2 + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hK
    have := mul_le_mul_of_nonneg_left h1 P
    linarith
  have hc₃ : K ^ 3 * (K ^ 2 + 1) / 2 ≤ K * (K ^ 2 + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : K ^ 2 ≤ K ^ 2 + 1) P
    have := mul_nonneg P (sq_nonneg K)
    linarith
  have i₁ := mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ ‖B‖ * ‖U₂‖ * n ^ 2)
  have i₂ := mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ d * ‖U₁‖ * n ^ 2)
  have i₃ := mul_le_mul_of_nonneg_right hc₃ (by positivity : 0 ≤ ‖B‖ * ‖U₁‖ * n ^ 2)
  have a₁ := (abs_le.mp hT₁).1
  have a₂ := (abs_le.mp hT₂).2
  rw [map_add, map_add] at a₂ ⊢
  linarith

/-- **The Levi form through a chart that is holomorphic to second order at a point.** Let `e` be
an open partial homeomorphism between complex normed spaces, real `C²` at `p ∈ e.source`, with
`e.symm` real `C²` at `e p`, whose conjugate Wirtinger derivative `\bar∂e` vanishes at `p` together
with its derivative. Then for every `u` real `C²` at `p` the Levi form of `u ∘ e.symm` at `e p` on
`(De_p v, De_p w)` is that of `u` at `p` on `(v, w)`, for all `v` and `w`.

This is the equality case of `TauCeti.le_re_leviForm_comp_symm`: there the error term vanishes. -/
theorem leviForm_comp_symm_apply_of_conjWirtingerDeriv_eq_zero {e : OpenPartialHomeomorph V W}
    {p : V} (hp : p ∈ e.source) (he : ContDiffAt ℝ 2 e p) (hs : ContDiffAt ℝ 2 e.symm (e p))
    (h₀ : conjWirtingerDeriv e p = 0) (h₁ : fderiv ℝ (conjWirtingerDeriv e) p = 0)
    {u : V → ℝ} (hu : ContDiffAt ℝ 2 u p) (v w : V) :
    leviForm (u ∘ e.symm) (e p) (fderiv ℝ e p v) (fderiv ℝ e p w) = leviForm u p v w := by
  -- `De_p` is the complex-linear map `∂e(p)`.
  set A := wirtingerDeriv e p
  have hA (x : V) : fderiv ℝ e p x = A x := by
    rw [← wirtingerDeriv_add_conjWirtingerDeriv e p x, h₀, zero_apply,
      add_zero]
  have hu' : ContDiffAt ℝ 2 (u ∘ e.symm) (e p) :=
    (by rwa [e.left_inv hp] : ContDiffAt ℝ 2 u (e.symm (e p))).comp _ hs
  set B := ((leviForm (u ∘ e.symm) (e p)).comp (A : V →ₗ[ℂ] W)).compl₂ (A : V →ₗ[ℂ] W)
  have hB (x y : V) : B x y = leviForm (u ∘ e.symm) (e p) (fderiv ℝ e p x) (fderiv ℝ e p y) := by
    simp [B, hA]
  have hBs : B.IsSymm := LinearMap.isSymm_def.2 fun x y ↦ by
    rw [hB, hB]
    exact LinearMap.isSymm_def.1 (isSymm_leviForm hu') _ _
  -- On the diagonal, `le_re_leviForm_comp_symm` applied to `u` and `-u`, with no error term.
  obtain ⟨C, hC⟩ := le_re_leviForm_comp_symm (V := V) (W := W)
    (max ‖fderiv ℝ e p‖ (max ‖fderiv ℝ e.symm (e p)‖ ‖fderiv ℝ (fderiv ℝ e) p‖))
  have hle (f : V → ℝ) (hf : ContDiffAt ℝ 2 f p) (x : V) :
      (leviForm f p x x).re ≤
        (leviForm (f ∘ e.symm) (e p) (fderiv ℝ e p x) (fderiv ℝ e p x)).re := by
    have h := hC e p hp he hs (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) f hf x
    rw [h₀, norm_zero,
      show ‖fderiv ℝ (conjWirtingerDeriv e) p‖ = 0 by
        rw [h₁]; exact ContinuousLinearMap.opNorm_zero] at h
    simpa using h
  have hdiag (x : V) : (B x x).re = (leviForm u p x x).re := by
    rw [hB]
    refine le_antisymm ?_ (hle u hu x)
    have h := hle (-u) hu.neg x
    rw [leviForm_neg, Pi.neg_comp, leviForm_neg] at h
    simpa using h
  rw [← hB, hBs.ext_of_re_apply_self (isSymm_leviForm hu) hdiag]

end TauCeti

end
