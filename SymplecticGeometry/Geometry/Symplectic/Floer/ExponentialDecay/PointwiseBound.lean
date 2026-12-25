/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Embedding
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Window

/-!
# Pointwise exponential decay of a solution of a linear Floer equation at a nondegenerate end

Under the hypotheses of `SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop` (a field
`a` with principal part `(0, b, c) ↦ b + i c` tending uniformly in `t` to the stationary operator
of a loop `S` whose shifted loops `S - δ i`, `δ ∈ [0, μ]`, are nondegenerate, and a `C¹` map `ζ`,
`1`-periodic in `t` and bounded for `s ≥ s₀`, with `‖a z (jet ζ z)‖ ≤ C e^{-ν s}` there,
`0 ≤ μ ≤ ν`), there is `C'` with `‖ζ (s, t)‖ ≤ C' e^{-μ s}` for every `s ≥ s₀`; and the same at
`-∞`, with `S + δ i` and `e^{μ s}` for `s ≤ s₀`.

## Main results

* `SymplecticGeometry.Floer.exists_norm_le_mul_exp_atTop`: the pointwise bound at `+∞`.
* `SymplecticGeometry.Floer.exists_norm_le_mul_exp_atBot`: the pointwise bound at `-∞`.

## Proof

The window bounds of `jet ζ` in `L⁴`
(`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top` and its version at
`-∞`) give the pointwise bound by Morrey's estimate on the cylinder, in the form
`TauCeti.CylinderSobolev.exists_norm_le_mul_exp_of_eLpNorm_jet_le`, which also handles the strip
of width one next to `s₀`, where one neighbouring window leaves the range of the window bounds.

The decay of solutions of the linear equation at a nondegenerate end follows the linear argument
of Salamon's lectures [Salamon1999]; the statements were not compared
with those there.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

namespace SymplecticGeometry.Floer

open Filter Set Complex MeasureTheory TauCeti TauCeti.Floer TauCeti.CircleSobolev
open TauCeti.StripSobolev (jet)
open scoped ENNReal NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Pointwise exponential decay at `+∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atTop`, there is `C'` such that
`‖ζ z‖ ≤ C' e^{-μ z.1}` at every point `z` with `s₀ ≤ z.1`. -/
theorem exists_norm_le_mul_exp_atTop {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ ν : ℝ} (hμ : 0 ≤ μ)
    (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ S t - δ • I • ContinuousLinearMap.id ℝ F) 1) : F →ₗ[ℝ] F)) ≠ 0)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) (0, t)) atTop (Icc 0 1))
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ M C : ℝ} (hM : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ M)
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖a z (jet ζ z)‖ ≤
      C * Real.exp (-ν * z.1)) :
    ∃ C' : ℝ, ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ C' * Real.exp (-μ * z.1) := by
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top hS hμ hμν hdet hper ha hlim
    hζ hζper hM hC (p := (4 : ℝ≥0)) ENNReal.coe_ne_top
  obtain ⟨K, hK⟩ := CylinderSobolev.exists_norm_le_mul_exp_of_eLpNorm_jet_le
    (by norm_num : (2 : ℝ≥0) < 4) hζ hζper (T := Ici s₀) (s₁ := s₀) (s₂ := s₀ + 1)
    (fun r hr hr' ↦ ⟨mem_Ici.2 (by
      by_contra h; exact hr' ⟨mem_Ici.1 hr, by linarith⟩), mem_Ici.2 (by linarith [mem_Ici.1 hr])⟩)
    (fun r hr _ ↦ hCp r hr)
  exact ⟨K, fun z hz ↦ hK z (mem_Ici.2 hz)⟩

/-- **Pointwise exponential decay at `-∞`.** Under the hypotheses of
`SymplecticGeometry.Floer.exists_eLpNorm_jet_le_mul_exp_atBot`, there is `C'` such that
`‖ζ z‖ ≤ C' e^{μ z.1}` at every point `z` with `z.1 ≤ s₀`. -/
theorem exists_norm_le_mul_exp_atBot {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ ν : ℝ} (hμ : 0 ≤ μ)
    (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ S t + δ • I • ContinuousLinearMap.id ℝ F) 1) : F →ₗ[ℝ] F)) ≠ 0)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) (0, t)) atBot (Icc 0 1))
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ M C : ℝ} (hM : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ M)
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖a z (jet ζ z)‖ ≤
      C * Real.exp (ν * z.1)) :
    ∃ C' : ℝ, ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ C' * Real.exp (μ * z.1) := by
  obtain ⟨Cp, hCp⟩ := exists_eLpNorm_jet_le_mul_exp_atBot_of_ne_top hS hμ hμν hdet hper ha hlim
    hζ hζper hM hC (p := (4 : ℝ≥0)) ENNReal.coe_ne_top
  -- The windows `[s - 1, s] × [0, 1]`, `s ≤ s₀`, are the windows `[r, r + 1] × [0, 1]`,
  -- `r ≤ s₀ - 1`.
  have hCp' : ∀ r ∈ Iic (s₀ - 1),
      eLpNorm (jet ζ) (4 : ℝ≥0) (volume.restrict (Icc r (r + 1) ×ˢ Icc 0 1)) ≤
        ENNReal.ofReal (Cp * Real.exp μ * Real.exp (μ * r)) := fun r hr ↦ by
    have h := hCp (r + 1) (by linarith [mem_Iic.1 hr])
    rw [add_sub_cancel_right] at h
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [mul_add, mul_one, Real.exp_add]
    ring
  obtain ⟨K, hK⟩ := CylinderSobolev.exists_norm_le_mul_exp_of_eLpNorm_jet_le
    (by norm_num : (2 : ℝ≥0) < 4) hζ hζper (T := Iic s₀) (s₁ := s₀ - 1) (s₂ := s₀)
    (fun r hr hr' ↦ ⟨mem_Iic.2 (by linarith [mem_Iic.1 hr]), mem_Iic.2 (by
      by_contra h; exact hr' ⟨by linarith, mem_Iic.1 hr⟩)⟩)
    (fun r _ hr ↦ hCp' r (mem_Iic.2 (by linarith [mem_Iic.1 hr])))
  exact ⟨K, fun z hz ↦ hK z (mem_Iic.2 hz)⟩

end SymplecticGeometry.Floer

end
