/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetOfContDiff
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Analysis.Sobolev.Strip.Jet
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Representative
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.WeakForm
import TauCeti.Analysis.Sobolev.Cylinder.Regularity

/-!
# Kernel elements of `∂ₛ + i ∂ₜ + B` in `W^{1,p}` are smooth and periodic

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
an essentially bounded coefficient field on jets `(v, b, c)` (value, `∂ₛ`, `∂ₜ`) of maps
`ℝ × ℝ → F`, of period one in `t`, with principal part `b + i c` and zero-order part
`B z = a z ∘ inl` of class `Cˡ`, `1 ≤ ℓ`. Its operator is `D = ∂ₛ + i ∂ₜ + B`. This file shows
that an element `x` of the Sobolev space `W^{1,p}` of the cylinder, `1 < p < ∞`, with `D x = 0`
is represented by the jet of a `t`-periodic map `ζ₀` of class `Cˡ` that solves `D ζ₀ = 0` at
every point. For `p = 2` this is the space `H¹` of the cylinder.

## Main results

* `SymplecticGeometry.Floer.exists_contDiff_periodic_ae_eq_jet_of_jetOperator_eq_zero`: a kernel
  element of `D` in `W^{1,p}` agrees almost everywhere on the strip with the jet of a periodic
  `Cˡ` classical solution of `D ζ₀ = 0`.

## Proof

Let `ρ (s, t) = (-s, t)`. The reflected value `y = ξ ∘ ρ` of `x = (ξ, ξ_s, ξ_t)` is in `Lᵖ`
(`TauCeti.StripSobolev.memLp_fst_apply_neg_fst`) and annihilates the reflected adjoint field
(`SymplecticGeometry.Floer.integral_re_inner_reflectedAdjointCoeff_eq_zero_of_jetOperator_eq_zero`),
whose principal part is again `b + i c` and whose zero-order part is of class `Cˡ`
(`SymplecticGeometry.Floer.contDiff_reflectedAdjointCoeff_comp_inl`). So `y` has a periodic
`Cˡ` representative `η₀`
(`SymplecticGeometry.Floer.exists_contDiff_periodic_ae_eq_of_forall_integral_inner_jet_eq_zero`),
and `ζ₀ = η₀ ∘ ρ` represents `ξ`, since `ρ` preserves the measure of the strip. Then `x` agrees
almost everywhere with the jet of `ζ₀` (`TauCeti.CylinderSobolev.ae_eq_jet_of_fst_ae_eq`), so
`a z (jet ζ₀ z) = 0` almost everywhere on the strip, and everywhere since that map is continuous
and of period one in `t` (`TauCeti.CylinderSobolev.eq_zero_of_ae_eq_zero`).

This is interior elliptic regularity for the Cauchy–Riemann operator with a term of order zero,
as in Appendix B.4 of McDuff–Salamon; this file was not compared with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory TauCeti
open ContinuousLinearMap (inl)
open TauCeti.StripSobolev (jet stripMeasure)
open scoped ENNReal NNReal

namespace SymplecticGeometry.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Kernel elements of `∂ₛ + i ∂ₜ + B` in `W^{1,p}` are smooth and periodic.** Let `a` be an
essentially bounded coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, of period one in
`t`, with principal part `a z (0, b, c) = b + i c` and zero-order part `z ↦ a z ∘ inl` of class
`Cˡ` on the plane, `1 ≤ ℓ`. If `x ∈ W^{1,p}` of the cylinder, `1 < p < ∞`, satisfies
`TauCeti.jetOperator p stripMeasure a x = 0`, then there is a map `ζ₀` of class `Cˡ` and of period
one in `t` whose jet agrees with `x` almost everywhere on the strip and satisfies
`a z (jet ζ₀ z) = 0` at every point `z` of the plane. For `p = 2` this is the statement for the
space `H¹` of the cylinder. -/
theorem exists_contDiff_periodic_ae_eq_jet_of_jetOperator_eq_zero
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F))) (haL : MemLp a ⊤ stripMeasure)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    {x : Lp (F × F × F) p stripMeasure} (hx : x ∈ CylinderSobolev.W1p F p)
    (hDx : jetOperator p stripMeasure a x = 0) :
    ∃ ζ₀ : ℝ × ℝ → F, ContDiff ℝ ℓ ζ₀ ∧ (∀ s t, ζ₀ (s, t + 1) = ζ₀ (s, t)) ∧
      (x : ℝ × ℝ → F × F × F) =ᵐ[stripMeasure] jet ζ₀ ∧ ∀ z, a z (jet ζ₀ z) = 0 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- The reflected value has a periodic `Cˡ` representative `η₀`.
  have hy : MemLp (fun z : ℝ × ℝ ↦ (x (-z.1, z.2)).1) (p.toNNReal : ℝ≥0∞) stripMeasure := by
    simpa [ENNReal.coe_toNNReal hpt] using StripSobolev.memLp_fst_apply_neg_fst x
  obtain ⟨η₀, hη₀, hη₀per, hyη₀⟩ :=
    exists_contDiff_periodic_ae_eq_of_forall_integral_inner_jet_eq_zero
      (reflectedAdjointCoeff_add_one hper) (reflectedAdjointCoeff_apply_zero a)
      (contDiff_reflectedAdjointCoeff_comp_inl hB)
      (by rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hpt, ENNReal.coe_one]) hy
      fun ζ hζ ↦ integral_re_inner_reflectedAdjointCoeff_eq_zero_of_jetOperator_eq_zero ha haL hx
        hDx hζ
  -- Its reflection `ζ₀` represents the value of `x`, hence `x` is the jet of `ζ₀`.
  set ζ₀ : ℝ × ℝ → F := fun z ↦ η₀ (-z.1, z.2)
  have hζ₀ : ContDiff ℝ ℓ ζ₀ := hη₀.comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hζ₀per (s t : ℝ) : ζ₀ (s, t + 1) = ζ₀ (s, t) := hη₀per (-s) t
  have hxζ₀ : ∀ᵐ z ∂stripMeasure, (x z).1 = ζ₀ z := by
    filter_upwards [StripSobolev.measurePreserving_neg_fst_strip.quasiMeasurePreserving.ae_eq_comp
      hyη₀] with z hz
    simpa using hz
  have hζ₀1 : ContDiff ℝ 1 ζ₀ := hζ₀.of_le (by exact_mod_cast hℓ)
  have hjet := CylinderSobolev.ae_eq_jet_of_fst_ae_eq hx hζ₀1.contDiffOn hxζ₀
  refine ⟨ζ₀, hζ₀, hζ₀per, hjet, fun z ↦ ?_⟩
  -- The equation holds almost everywhere on the strip, hence everywhere.
  have hac : Continuous a := continuous_of_continuous_comp_inl
    (A := I • ContinuousLinearMap.id ℝ F) (fun z b c ↦ by simpa using ha z b c) hB.continuous
  refine congrFun (CylinderSobolev.eq_zero_of_ae_eq_zero (ξ := fun z ↦ a z (jet ζ₀ z))
    (hac.clm_apply (StripSobolev.continuous_jet hζ₀1)) (fun s t ↦ ?_) ?_) z
  · rw [hper, CylinderSobolev.jet_add_one_of_periodic hζ₀per]
  · filter_upwards [hjet, coeFn_jetOperator haL x, Lp.coeFn_zero F p stripMeasure]
      with z hz h h0
    rw [Pi.zero_apply, ← hz, ← h, hDx, h0, Pi.zero_apply]

end SymplecticGeometry.Floer

end
