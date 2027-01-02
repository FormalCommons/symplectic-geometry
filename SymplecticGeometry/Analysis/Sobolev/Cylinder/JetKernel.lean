/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Jet
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnnihilatorRepresentative
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetOfContDiff
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Periodization
import SymplecticGeometry.Analysis.Sobolev.Strip.JetOfContDiff
import SymplecticGeometry.Analysis.Sobolev.Cylinder.ReflectedAdjoint.Basic
import SymplecticGeometry.Analysis.Sobolev.Cylinder.ReflectedWeakForm
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Analysis.Sobolev.Strip.Jet

/-!
# Kernel elements of `∂ₛ + i ∂ₜ + B` in `W^{1,p}` are of class `Cˡ` and periodic

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
an essentially bounded coefficient field on jets `(v, b, c)` (value, `∂ₛ`, `∂ₜ`) of maps
`ℝ × ℝ → F`, of period one in `t`, with principal part `b + i c` and zero-order part
`B z = a z ∘ inl` of class `Cˡ`, `1 ≤ ℓ`. Its operator is `D = ∂ₛ + i ∂ₜ + B`. This file shows
that if `x₁ ∈ W^{1,p₁}` and `x₂ ∈ W^{1,p₂}` of the cylinder, `1 < p₁, p₂ < ∞`, satisfy
`D x₁ = D x₂`, then `x₁ - x₂` is represented by the jet of a `t`-periodic map `ζ₀` of class `Cˡ`
that solves `D ζ₀ = 0` at every point. The difference need not lie in any single `Lᵖ` of the
strip, only locally in `L^{min p₁ p₂}`. The case `x₂ = 0` says that an element `x ∈ W^{1,p}` with
`D x = 0` is such a jet; for `p = 2` this is the space `H¹` of the cylinder. For `2 < p < ∞`, the
regularity of the continuous representative of a kernel element is the case `g = 0` of
`TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_ae_eq` and
`TauCeti.CylinderSobolev.apply_jet_continuousValue_eq_of_jetOperator_ae_eq`.

## Main results

* `TauCeti.CylinderSobolev.exists_contDiff_periodic_sub_ae_eq_jet_of_jetOperator_ae_eq`: the
  difference of an element of `W^{1,p₁}` and one of `W^{1,p₂}` with the same image under `D`
  agrees almost everywhere on the strip with the jet of a periodic `Cˡ` classical solution of
  `D ζ₀ = 0`.
* `TauCeti.CylinderSobolev.exists_contDiff_periodic_ae_eq_jet_of_jetOperator_eq_zero`: a kernel
  element of `D` in `W^{1,p}` agrees almost everywhere on the strip with the jet of a periodic
  `Cˡ` classical solution of `D ζ₀ = 0`.

## Proof

Let `ρ (s, t) = (-s, t)`. The reflected value `yⱼ = ξⱼ ∘ ρ` of `xⱼ = (ξⱼ, ξⱼ_s, ξⱼ_t)` is in
`L^{pⱼ}` (`TauCeti.StripSobolev.memLp_fst_apply_neg_fst`), and its pairing with the reflected
adjoint field applied to a test section `ζ` is that of `D xⱼ` with `ζ ∘ ρ`
(`TauCeti.CylinderSobolev.integral_re_inner_reflectedAdjointCoeff_eq_integral_re_inner_apply`).
So `y₁ - y₂` annihilates the reflected adjoint field
(`integral_re_inner_sub_reflectedAdjointCoeff_eq_zero_of_jetOperator_ae_eq`, in the namespace
`TauCeti.CylinderSobolev`),
whose principal part is again `b + i c` and whose zero-order part is of class `Cˡ`
(`TauCeti.CylinderSobolev.contDiff_reflectedAdjointCoeff_comp_inl`). Each `yⱼ` has a
representative of period one in `t` that is locally `L^{pⱼ}` on the plane
(`TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_memLpLoc_ae_eq`), so `y₁ - y₂` is
locally `L^{min p₁ p₂}` on the plane, and it has a periodic `Cˡ` representative `η₀`
(`exists_contDiff_periodic_ae_eq_of_periodic_of_forall_integral_inner_jet_eq_zero`, in the
namespace `TauCeti.CylinderSobolev`),
and `ζ₀ = η₀ ∘ ρ` represents `ξ₁ - ξ₂`, since `ρ` preserves the measure of the strip. The
difference of the weak derivatives of `ξ₁` and `ξ₂` is a weak derivative of `ξ₁ - ξ₂`, so
`x₁ - x₂` agrees almost everywhere with the jet of `ζ₀`
(`TauCeti.StripSobolev.ae_eq_jet_of_hasWeakFDerivOn`). Then `a z (jet ζ₀ z) = 0` almost
everywhere on the strip, hence everywhere, by continuity and periodicity
(`TauCeti.CylinderSobolev.apply_jet_eq_of_apply_jet_ae_eq`).

This is interior elliptic regularity for the Cauchy–Riemann operator with a term of order zero,
as in Appendix B.4 of McDuff–Salamon; this file was not compared with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory TauCeti
open ContinuousLinearMap (inl)
open TauCeti.StripSobolev (jet continuous_jet stripMeasure)
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Two `W^{1,p}` elements with the same image under `∂ₛ + i ∂ₜ + B` differ by a smooth periodic
classical solution.** Let `a` be an essentially bounded coefficient field on jets `(v, b, c)` of
maps `ℝ × ℝ → F`, of period one in `t`, with principal part `a z (0, b, c) = b + i c` and
zero-order part `z ↦ a z ∘ inl` of class `Cˡ` on the plane, `1 ≤ ℓ`. Let `x₁ ∈ W^{1,p₁}` and
`x₂ ∈ W^{1,p₂}` of the cylinder, `1 < p₁, p₂ < ∞`, have images
`TauCeti.jetOperator p₁ stripMeasure a x₁` and `TauCeti.jetOperator p₂ stripMeasure a x₂` that
agree almost everywhere on the strip. Then there is a map `ζ₀` of class `Cˡ` and of period one in
`t` whose jet agrees with `x₁ - x₂` almost everywhere on the strip and satisfies
`a z (jet ζ₀ z) = 0` at every point `z` of the plane. -/
theorem exists_contDiff_periodic_sub_ae_eq_jet_of_jetOperator_ae_eq
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F))) (haL : MemLp a ⊤ stripMeasure)
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ⊤)
    (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ⊤)
    {x₁ : Lp (F × F × F) p₁ stripMeasure} (hx₁ : x₁ ∈ CylinderSobolev.W1p F p₁)
    {x₂ : Lp (F × F × F) p₂ stripMeasure} (hx₂ : x₂ ∈ CylinderSobolev.W1p F p₂)
    (hD : (jetOperator p₁ stripMeasure a x₁ : ℝ × ℝ → F) =ᵐ[stripMeasure]
      jetOperator p₂ stripMeasure a x₂) :
    ∃ ζ₀ : ℝ × ℝ → F, ContDiff ℝ ℓ ζ₀ ∧ (∀ s t, ζ₀ (s, t + 1) = ζ₀ (s, t)) ∧
      (fun z ↦ x₁ z - x₂ z) =ᵐ[stripMeasure] jet ζ₀ ∧ ∀ z, a z (jet ζ₀ z) = 0 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- The reflected values have representatives of period one in `t`, locally `Lᵠ` for
  -- `q = min p₁ p₂`.
  have hq₁ : 1 < p₁.toNNReal := by
    rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hp₁t, ENNReal.coe_one]
  have hq₂ : 1 < p₂.toNNReal := by
    rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hp₂t, ENNReal.coe_one]
  obtain ⟨g₁, -, hg₁per, hg₁, hloc₁⟩ := exists_stronglyMeasurable_periodic_memLpLoc_ae_eq hq₁.le
    (by simpa [ENNReal.coe_toNNReal hp₁t] using StripSobolev.memLp_fst_apply_neg_fst x₁)
  obtain ⟨g₂, -, hg₂per, hg₂, hloc₂⟩ := exists_stronglyMeasurable_periodic_memLpLoc_ae_eq hq₂.le
    (by simpa [ENNReal.coe_toNNReal hp₂t] using StripSobolev.memLp_fst_apply_neg_fst x₂)
  set q := min p₁.toNNReal p₂.toNNReal
  replace hloc₁ := hloc₁.mono_exponent (q := q) (by exact_mod_cast min_le_left _ _)
  replace hloc₂ := hloc₂.mono_exponent (q := q) (by exact_mod_cast min_le_right _ _)
  -- It annihilates the reflected adjoint field, since `x₁` and `x₂` have the same image.
  have hann (ξ : ℝ × ℝ → F) (hξ : ξ ∈ testSection F) :
      ∫ z, (inner ℂ ((g₁ - g₂) z) (reflectedAdjointCoeff a z (jet ξ z))).re
        ∂stripMeasure = 0 := by
    refine (integral_congr_ae ?_).trans
      (integral_re_inner_sub_reflectedAdjointCoeff_eq_zero_of_jetOperator_ae_eq ha haL hx₁ hx₂ hD
        hξ)
    filter_upwards [hg₁, hg₂] with z h₁ h₂
    rw [Pi.sub_apply, h₁, h₂]
  obtain ⟨η₀, hη₀, hη₀per, hgη₀⟩ :=
    exists_contDiff_periodic_ae_eq_of_periodic_of_forall_integral_inner_jet_eq_zero
      (reflectedAdjointCoeff_add_one hper) (reflectedAdjointCoeff_apply_zero a)
      (contDiff_reflectedAdjointCoeff_comp_inl hB) (lt_min hq₁ hq₂)
      (fun s t ↦ by simp only [Pi.sub_apply, hg₁per, hg₂per]) (hloc₁.sub hloc₂) hann
  -- Its reflection `ζ₀` represents the value of `x₁ - x₂`, hence `x₁ - x₂` is the jet of `ζ₀`.
  set ζ₀ : ℝ × ℝ → F := fun z ↦ η₀ (-z.1, z.2)
  have hζ₀ : ContDiff ℝ ℓ ζ₀ := hη₀.comp_neg_fst
  have hζ₀per (s t : ℝ) : ζ₀ (s, t + 1) = ζ₀ (s, t) := hη₀per (-s) t
  have hgη₀' : g₁ - g₂ =ᵐ[stripMeasure] η₀ := by
    rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
    exact ae_restrict_of_ae hgη₀
  have hxζ₀ : ∀ᵐ z ∂stripMeasure, (x₁ z - x₂ z).1 = ζ₀ z := by
    refine StripSobolev.ae_comp_neg_fst_iff.1 ?_
    filter_upwards [hg₁, hg₂, hgη₀'] with z h₁ h₂ h
    simp only [Pi.sub_apply] at h
    simp [ζ₀, ← h, ← h₁, ← h₂]
  have hζ₀1 : ContDiff ℝ 1 ζ₀ := hζ₀.of_le (by exact_mod_cast hℓ)
  have hw := (StripSobolev.hasWeakFDerivOn_of_mem_W1p
    ⟨x₁, CylinderSobolev.W1p_le_stripW1p F p₁ hx₁⟩).sub
    (StripSobolev.hasWeakFDerivOn_of_mem_W1p ⟨x₂, CylinderSobolev.W1p_le_stripW1p F p₂ hx₂⟩)
  have hjet : (fun z ↦ x₁ z - x₂ z) =ᵐ[stripMeasure] jet ζ₀ :=
    StripSobolev.ae_eq_jet_of_hasWeakFDerivOn (hw.congr_ae_deriv (ae_of_all _ fun z ↦ by
      ext <;> simp)) hζ₀1.contDiffOn hxζ₀
  -- The equation holds almost everywhere on the strip, hence everywhere.
  refine ⟨ζ₀, hζ₀, hζ₀per, hjet, apply_jet_eq_of_apply_jet_ae_eq
    (continuous_of_continuous_comp_inl_I_smul ha hB.continuous) hper continuous_const
    (fun _ _ ↦ rfl) hζ₀1 hζ₀per ?_⟩
  filter_upwards [hjet, coeFn_jetOperator haL x₁, coeFn_jetOperator haL x₂, hD]
    with z hz h₁ h₂ h
  rw [← hz, map_sub, ← h₁, ← h₂, h, sub_self]

/-- **Kernel elements of `∂ₛ + i ∂ₜ + B` in `W^{1,p}` are of class `Cˡ` and periodic.** Let `a`
be an essentially bounded coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, of period
one in `t`, with principal part `a z (0, b, c) = b + i c` and zero-order part `z ↦ a z ∘ inl` of
class `Cˡ` on the plane, `1 ≤ ℓ`. If `x ∈ W^{1,p}` of the cylinder, `1 < p < ∞`, satisfies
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
  obtain ⟨ζ₀, hζ₀, hζ₀per, hjet, heq⟩ :=
    exists_contDiff_periodic_sub_ae_eq_jet_of_jetOperator_ae_eq hper ha hℓ hB haL hp hpt hp hpt
      hx (zero_mem _) (by rw [hDx, map_zero])
  refine ⟨ζ₀, hζ₀, hζ₀per, ?_, heq⟩
  filter_upwards [hjet, Lp.coeFn_zero (F × F × F) p stripMeasure] with z h h₀
  rw [← h, h₀, Pi.zero_apply, sub_zero]

end TauCeti.CylinderSobolev

end
