/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.LinearAlgebra.Complex.LinearPart
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Holomorphic maps read in isothermal charts solve the Cauchy–Riemann equation

Let `j` be a field of real linear maps of `ℂ`, such as complex structures, and let `e` be an
isothermal chart of `j`: an open partial homeomorphism of `ℂ`, of class `C¹` on its source with
invertible derivative there, whose derivative sends `j` to multiplication by `i`. Let `G : ℂ → V`
be a map whose derivative is complex linear from `j` to structures `J` on a real normed space
`V` that square to `-1` along `G`. Then `G ∘ e.symm`, the map `G` read in the coordinate of
`e`, is a `C¹` solution, hence a weak solution for every exponent, of Tau Ceti's homogeneous
equation `∂ₛu + J ∂ₜu = 0` on every open subset of the target of `e`
(`TauCeti.isWeakCauchyRiemannOn_comp_symm_of_isComplexLinear`).

The derivative of `e.symm` at `w` inverts that of `e` at `e.symm w`
(`OpenPartialHomeomorph.fderiv_apply_fderiv_symm_apply`), so it sends `i` to `j` applied to
its value at `1`. With `u = G ∘ e.symm`, the derivative of `G` then gives `∂ₜu = J ∂ₛu`, and
`∂ₛu + J ∂ₜu = (1 + J²) ∂ₛu = 0`. The inverse is `C¹` by Tau Ceti's
`OpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv`, and a `C¹` classical solution
is a weak one (`TauCeti.isWeakCauchyRiemannOn_of_contDiffOn`).

This is the step of the proof of [Pardon2016], Theorem 9.2.10, in which the maps of the
thickened space, holomorphic for the structures on the fibres, are read in isothermal charts of
those structures so that the elliptic estimates of the Cauchy–Riemann equation in the plane
apply to them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10.
-/

public section

open Complex TopologicalSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A holomorphic map read in an isothermal chart is a weak Cauchy–Riemann solution.** Let `e`
be an open partial homeomorphism of `ℂ`, of class `C¹` on its source with invertible derivative
there, whose derivative intertwines a field `j` of linear maps of `ℂ` with multiplication by `i`.
Let `T` be an open subset of the target of `e`, and let `G : ℂ → V` be `C¹` near `e.symm w` for
each `w ∈ T`, with derivative there complex linear from `j (e.symm w)` to `J w (G (e.symm w))`,
and `J w (G (e.symm w))² = -1`. Then `G ∘ e.symm` is a weak solution on `T`, for every exponent,
of the homogeneous equation `∂ₛu + J (z, u) ∂ₜu = 0`. -/
theorem isWeakCauchyRiemannOn_comp_symm_of_isComplexLinear [CompleteSpace V]
    {e : OpenPartialHomeomorph ℂ ℂ} {j : ℂ → ℂ →L[ℝ] ℂ} (he : ContDiffOn ℝ 1 e e.source)
    (heinv : ∀ z ∈ e.source, (fderiv ℝ e z).IsInvertible)
    (hej : ∀ z ∈ e.source, ∀ v, fderiv ℝ e z (j z v) = I * fderiv ℝ e z v)
    {T : Opens ℂ} (hT : (T : Set ℂ) ⊆ e.target) {J : ℂ → V → V →L[ℝ] V} {G : ℂ → V}
    (hG : ∀ w ∈ (T : Set ℂ), ContDiffAt ℝ 1 G (e.symm w))
    (hGJ : ∀ w ∈ (T : Set ℂ), IsComplexLinear (j (e.symm w)).toLinearMap
      (J w (G (e.symm w))).toLinearMap (fderiv ℝ G (e.symm w)).toLinearMap)
    (hJ : ∀ w ∈ (T : Set ℂ), J w (G (e.symm w)) * J w (G (e.symm w)) = -1) {p : ENNReal} :
    IsWeakCauchyRiemannOn p T J (fun _ _ ↦ 0) (G ∘ e.symm) := by
  have hes : ContDiffOn ℝ 1 e.symm T :=
    (e.contDiffOn_symm_of_isInvertible_fderiv he heinv).mono hT
  have hu : ContDiffOn ℝ 1 (G ∘ e.symm) T := fun w hw ↦
    ((hG w hw).comp w ((hes w hw).contDiffAt (T.isOpen.mem_nhds hw))).contDiffWithinAt
  refine isWeakCauchyRiemannOn_of_contDiffOn hu fun w hw ↦ ?_
  set z := e.symm w
  have hz : z ∈ e.source := e.map_target (hT hw)
  have hd : DifferentiableAt ℝ e z :=
    (he.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt one_ne_zero
  have hds : DifferentiableAt ℝ e.symm w :=
    (hes.contDiffAt (T.isOpen.mem_nhds hw)).differentiableAt one_ne_zero
  have hdG : DifferentiableAt ℝ G z := (hG w hw).differentiableAt one_ne_zero
  -- The derivative of `e.symm` sends `i` to `j z` applied to its value at `1`, since the
  -- derivative of `e` at `z` is injective and sends both to `i`.
  have hI : fderiv ℝ e.symm w I = j z (fderiv ℝ e.symm w 1) := by
    obtain ⟨L, hL⟩ := heinv z hz
    apply L.injective
    rw [← ContinuousLinearEquiv.coe_coe, hL, hej z hz,
      e.fderiv_apply_fderiv_symm_apply (hT hw) hd hds,
      e.fderiv_apply_fderiv_symm_apply (hT hw) hd hds, mul_one]
  have hcomp : fderiv ℝ (G ∘ e.symm) w = (fderiv ℝ G z).comp (fderiv ℝ e.symm w) :=
    fderiv_comp w hdG hds
  have hGI : fderiv ℝ G z (j z (fderiv ℝ e.symm w 1)) =
      J w (G z) (fderiv ℝ G z (fderiv ℝ e.symm w 1)) :=
    (hGJ w hw).apply _
  rw [hcomp, Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hI, hGI, ContinuousLinearMap.add_apply_eq_iff_sub_apply_eq_neg_apply (hJ w hw), map_zero,
    sub_self, neg_zero]

end TauCeti

end
