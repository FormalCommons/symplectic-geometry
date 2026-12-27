/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Jet
import SymplecticGeometry.Analysis.Sobolev.Cylinder.ContinuousValue
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetOfContDiff
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import TauCeti.Analysis.Sobolev.Cylinder.CauchyRiemann

/-!
# `W^{1,p}` solutions of `(∂ₛ + i ∂ₜ + B) ξ = g` with `g` of class `Cˡ` are of class `Cˡ`

Let `F` be a finite-dimensional complex normed space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
an essentially bounded coefficient field on jets `(v, b, c)` (value, `∂ₛ`, `∂ₜ`) of maps
`ℝ × ℝ → F`, of period one in `t`, with principal part `b + i c` and zero-order part
`B z = a z ∘ inl` of class `Cˡ`, `1 ≤ ℓ`. Its operator is `D = ∂ₛ + i ∂ₜ + B`. This file shows
that if an element `ζ` of the Sobolev space `W^{1,p}` of the cylinder, `2 < p < ∞`, satisfies
`D ζ = g` almost everywhere on the strip, for a map `g` of class `Cˡ` and of period one in `t`,
then the continuous representative of `ζ` is of class `Cˡ` and solves `D ξ = g` at every point.
For `g = 0` this is the regularity of the kernel of `D`; for `1 < p`, that kernel is treated in
`SymplecticGeometry/Analysis/Sobolev/Cylinder/JetKernel.lean`.

## Main results

* `TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_ae_eq`: the continuous
  representative `ξ` of such a `ζ` (`TauCeti.CylinderSobolev.continuousValue`) is of class `Cˡ`.
* `TauCeti.CylinderSobolev.apply_jet_continuousValue_eq_of_jetOperator_ae_eq`: its jet solves
  `a z (jet ξ z) = g z` at every point `z` of the plane.

## Proof

The equation reads `ξ_s + i ξ_t + B z ξ - g z = 0` almost everywhere on the strip, where
`(ξ, ξ_s, ξ_t)` is the jet of `ζ`. This is the equation of Tau Ceti's
`TauCeti.CylinderSobolev.contDiff_add_continuousValue_of_ae_eq_zero` with reference map `w = 0`,
the constant complex structure `A z v = i v`, read as a real-linear map, and the term of order
zero `G z v = B z v - g z`, which is of class `Cˡ` jointly in `(z, v)`. That theorem gives the
regularity. For the pointwise equation, the continuous representative `ξ` of `ζ` is of class `C¹`
and periodic, and its jet agrees with `ζ` almost everywhere on the strip
(`TauCeti.CylinderSobolev.ae_eq_jet_continuousValue_of_contDiffOn`), so it solves the equation
at every point (`TauCeti.CylinderSobolev.apply_jet_eq_of_ae_eq_jet_of_jetOperator_ae_eq`).

This is interior elliptic regularity for the Cauchy–Riemann operator with a term of order zero
and a smooth right-hand side, as in Appendix B.4 of McDuff–Salamon; this file was not compared
with the book.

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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {a : ℝ × ℝ → F × F × F →L[ℝ] F} {g : ℝ × ℝ → F} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{1,p}` solutions of `(∂ₛ + i ∂ₜ + B) ξ = g` are regular.** Let `2 < p < ∞`,
`1 ≤ ℓ ≤ ∞`, and let `a` be an essentially bounded coefficient field of period one in `t`, with
principal part `a z (0, v₁, v₂) = v₁ + i v₂` and zero-order part `z ↦ a z ∘ inl` of class `C^ℓ`.
Let `g` be a map of class `C^ℓ` and of period one in `t`. If `ζ ∈ W^{1,p}(ℝ × S¹, F)` satisfies
`TauCeti.jetOperator p stripMeasure a ζ = g` almost everywhere on the strip, then its continuous
representative is of class `C^ℓ` on the plane. -/
theorem contDiff_continuousValue_of_jetOperator_ae_eq (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞}
    (hℓ : 1 ≤ ℓ) (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F)))
    (haper : ∀ s t, a (s, t + 1) = a (s, t)) (ha : ∀ z v₁ v₂, a z (0, v₁, v₂) = v₁ + I • v₂)
    (haL : MemLp a ∞ stripMeasure) (hg : ContDiff ℝ ℓ g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (ζ : W1p F p)
    (hζ : jetOperator p stripMeasure a (ζ : Lp (F × F × F) p stripMeasure) =ᵐ[stripMeasure] g) :
    ContDiff ℝ ℓ (continuousValue p ζ) := by
  set J : F →L[ℝ] F := I • ContinuousLinearMap.id ℝ F
  have hJ : J * J = -1 := by
    ext v
    simp [J, smul_smul]
  have ha' (z : ℝ × ℝ) : a z = firstOrderJetCoeff J ((a z).comp (inl ℝ F (F × F))) :=
    eq_firstOrderJetCoeff_comp_inl fun b c ↦ by simpa [J] using ha z b c
  have h := contDiff_add_continuousValue_of_ae_eq_zero hp hpt hℓ (w := fun _ ↦ 0) contDiff_const
    (fun _ _ ↦ rfl) (A := fun _ _ ↦ J)
    (G := fun z v ↦ (a z).comp (inl ℝ F (F × F)) v - g z) contDiff_const
    (((hB.comp contDiff_fst).clm_apply contDiff_snd).sub (hg.comp contDiff_fst))
    (fun _ _ ↦ rfl) (fun s t ↦ by simp only [haper, hgper]) ζ (.of_forall fun _ ↦ hJ) (by
      filter_upwards [hζ, coeFn_jetOperator haL (ζ : Lp (F × F × F) p stripMeasure),
        fst_ae_eq_continuousValue hp hpt ζ] with z hz h₁ h₂
      rw [← hz, h₁, ha' z, firstOrderJetCoeff_apply, h₂]
      simp [J])
  simpa using h

/-- **`W^{1,p}` solutions of `(∂ₛ + i ∂ₜ + B) ξ = g` are classical solutions.** Under the
hypotheses of `TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_ae_eq`, the jet
`(ξ, ∂ₛ ξ, ∂ₜ ξ)` of the continuous representative `ξ` of `ζ` satisfies `a z (jet ξ z) = g z` at
every point `z` of the plane. -/
theorem apply_jet_continuousValue_eq_of_jetOperator_ae_eq (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞}
    (hℓ : 1 ≤ ℓ) (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F)))
    (haper : ∀ s t, a (s, t + 1) = a (s, t)) (ha : ∀ z v₁ v₂, a z (0, v₁, v₂) = v₁ + I • v₂)
    (haL : MemLp a ∞ stripMeasure) (hg : ContDiff ℝ ℓ g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (ζ : W1p F p)
    (hζ : jetOperator p stripMeasure a (ζ : Lp (F × F × F) p stripMeasure) =ᵐ[stripMeasure] g)
    (z : ℝ × ℝ) :
    a z (jet (continuousValue p ζ) z) = g z := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hξ : ContDiff ℝ 1 (continuousValue p ζ) :=
    (contDiff_continuousValue_of_jetOperator_ae_eq hp hpt hℓ hB haper ha haL hg hgper ζ hζ).of_le
      (by exact_mod_cast hℓ)
  have hξper := continuousValue_apply_add_one ζ
  have hjet := ae_eq_jet_continuousValue_of_contDiffOn hp hpt ζ hξ.contDiffOn
  have hac : Continuous a := continuous_of_continuous_comp_inl_I_smul ha hB.continuous
  exact apply_jet_eq_of_ae_eq_jet_of_jetOperator_ae_eq hac haper haL hg.continuous hgper hζ hξ
    hξper hjet z

end TauCeti.CylinderSobolev

end
