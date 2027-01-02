/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import SymplecticGeometry.Analysis.Sobolev.Cylinder.Rectangle
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Periodization
import TauCeti.Analysis.Calculus.FDeriv.Periodization
import TauCeti.Analysis.Sobolev.Cylinder.Periodization
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Submersion

/-!
# Weak derivatives on the plane of the periodic value of an element of `W^{1,p}`

An element `x = (ξ, ξ_s, ξ_t)` of Tau Ceti's Sobolev space `W^{1,p}(ℝ × S¹, V)` of the cylinder
(`TauCeti.CylinderSobolev.W1p`) is a jet in `Lᵖ` of the strip `ℝ × [0, 1]`. Extend its three
components to strongly measurable maps `g₀`, `g_s`, `g_t` on the plane of period one in `t`, as
`TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_ae_eq` does. This file shows that, for
every `1 ≤ p < ∞`, the field `z ↦ ds ⊗ g_s z + dt ⊗ g_t z` is a weak derivative of `g₀` on the
whole plane, across the lines `t ∈ ℤ`. Tau Ceti proves this for `2 < p < ∞` with the continuous
representative of `ξ` in place of `g₀`
(`TauCeti.CylinderSobolev.hasWeakFDerivOn_continuousValue`); the continuous representative is not
available for `p ≤ 2`, and the periodic one takes its place.

## Main results

* `TauCeti.CylinderSobolev.hasWeakFDerivOn_of_periodic_ae_eq`: for `1 ≤ p < ∞`, `x ∈ W^{1,p}` and
  periodic representatives `g₀`, `g_s`, `g_t` of its components, `z ↦ ds ⊗ g_s z + dt ⊗ g_t z` is
  a weak derivative of `g₀` on the plane.
* `TauCeti.CylinderSobolev.exists_hasWeakFDerivOn_periodic_ae_eq`: such a `g₀` exists, with a weak
  derivative `D` on the plane of period one in `t` whose partial derivatives are `ξ_s` and `ξ_t`
  on the strip, and both `g₀` and `D` are locally `Lᵖ` on the plane.
* `TauCeti.CylinderSobolev.hasWeakFDerivOn_comp_translateChart_of_periodic_ae_eq`: the same weak
  derivative read on `ℂ` through `translateChart c`, on every open set, together with the local
  `Lᵖ` bounds of both, in the form used by the window estimates of the cylinder.

## Proof

The proof is that of Tau Ceti's `TauCeti.CylinderSobolev.hasWeakLineDerivOn_continuousValue_fst`
and `TauCeti.CylinderSobolev.hasWeakLineDerivOn_continuousValue_snd` (a `private` lemma of
`TauCeti/Analysis/Sobolev/Cylinder/WeakDeriv.lean` behind both), with the periodic representative
`g₀` in place of the continuous one. The integral over the plane of a compactly supported function
times a map of period one in `t` unfolds onto the strip, where it is an integral against the
periodization of the compactly supported function, a scalar test section
(`TauCeti.CylinderSobolev.integral_smul_eq_integral_tsum_smul`); on the strip, the identity
`TauCeti.CylinderSobolev.integral_smul_add_eq_zero_of_mem_W1p` holds for every `1 ≤ p`. The only
place where Tau Ceti uses `2 < p` is the continuity, hence local integrability and periodicity, of
the representative, which `g₀` has for every `1 ≤ p` by
`TauCeti.CylinderSobolev.memLpLoc_univ_of_periodic`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on weak derivatives and Sobolev spaces on surfaces.
-/

public section

open MeasureTheory Set TopologicalSpace
open TauCeti.StripSobolev (jet jet_apply stripMeasure)
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On the plane, a periodic representative `g` of the derivative component `P x` of
`x ∈ W^{1,p}` is the weak derivative in the coordinate direction `e` of a periodic representative
`g₀` of the value of `x`. -/
private lemma hasWeakLineDerivOn_of_periodic_ae_eq (hpt : p ≠ ∞) (x : W1p V p) {e : ℝ × ℝ}
    (he : e = (1, 0) ∨ e = (0, 1)) {P : V × V × V →L[ℝ] V}
    (hP : ∀ (ξ : ℝ × ℝ → V) z, P (jet ξ z) = fderiv ℝ ξ z e) {g₀ g : ℝ × ℝ → V}
    (hg₀ : StronglyMeasurable g₀) (hg₀per : ∀ s t, g₀ (s, t + 1) = g₀ (s, t))
    (hg₀x : g₀ =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1)
    (hg : StronglyMeasurable g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgx : g =ᵐ[stripMeasure] fun z ↦ P ((x : Lp (V × V × V) p stripMeasure) z)) :
    HasWeakLineDerivOn volume ⊤ g₀ g e := by
  have hg₀li : LocallyIntegrable g₀ := locallyIntegrable_of_periodic hg₀ hg₀per Fact.out hpt
    (((Lp.memLp _).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ V (V × V))).ae_eq
      hg₀x.symm)
  have hgli : LocallyIntegrable g := locallyIntegrable_of_periodic hg hgper Fact.out hpt
    (((Lp.memLp _).continuousLinearMap_comp P).ae_eq hgx.symm)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    hg₀li.locallyIntegrableOn _, hgli.locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ := φ.contDiff (n := ⊤)
  have hφc : HasCompactSupport (φ : ℝ × ℝ → ℝ) := φ.hasCompactSupport
  have hφ1 : ContDiff ℝ 1 (φ : ℝ × ℝ → ℝ) := hφ.of_le (by simp)
  have hφe : Continuous fun z ↦ fderiv ℝ (φ : ℝ × ℝ → ℝ) z e :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl : ∀ z, lineDeriv ℝ (φ : ℝ × ℝ → ℝ) z e = fderiv ℝ φ z e := fun z ↦
    ((hφ1.differentiable one_ne_zero) z).lineDeriv_eq_fderiv
  -- The periodization `ψ` of `φ` is a scalar test section of the cylinder.
  set ψ : ℝ × ℝ → ℝ := fun z ↦ ∑' n : ℤ, (φ : ℝ × ℝ → ℝ) (z.1, z.2 + n)
  have hψ : ψ ∈ testSection ℝ := tsum_add_intCast_mem_testSection (hφ.of_le (by simp)) hφc
  have hψe (z : ℝ × ℝ) :
      ∑' n : ℤ, fderiv ℝ (φ : ℝ × ℝ → ℝ) (z.1, z.2 + n) e = fderiv ℝ ψ z e :=
    (fderiv_tsum_add_intCast_apply (hφ1.differentiable one_ne_zero) hφc z e).symm
  simp_rw [hl]
  rw [integral_smul_eq_integral_tsum_smul hφe (hφc.fderiv_apply (𝕜 := ℝ) e) hg₀li hg₀per,
    integral_smul_eq_integral_tsum_smul φ.continuous hφc hgli hgper]
  simp_rw [hψe]
  have e₁ : ∫ z, fderiv ℝ ψ z e • g₀ z ∂stripMeasure =
      ∫ z, fderiv ℝ ψ z e • ((x : Lp (V × V × V) p stripMeasure) z).1 ∂stripMeasure :=
    integral_congr_ae (hg₀x.mono fun z hz ↦ by simp only [hz])
  have e₂ : ∫ z, (∑' n : ℤ, (φ : ℝ × ℝ → ℝ) (z.1, z.2 + n)) • g z ∂stripMeasure =
      ∫ z, ψ z • P ((x : Lp (V × V × V) p stripMeasure) z) ∂stripMeasure :=
    integral_congr_ae (hgx.mono fun z hz ↦ by simp only [hz, ψ])
  rw [e₁, e₂]
  exact eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans (integral_smul_add_eq_zero_of_mem_W1p x.property hψ he hP))

/-- **The weak derivative on the plane of the periodic value.** For `1 ≤ p < ∞` and
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}(ℝ × S¹, V)`, let `g₀`, `g_s` and `g_t` be strongly measurable maps
of period one in `t` that agree on the strip with `ξ`, `ξ_s` and `ξ_t`. Then
`z ↦ ds ⊗ g_s z + dt ⊗ g_t z` is a weak derivative of `g₀` on the whole plane. -/
theorem hasWeakFDerivOn_of_periodic_ae_eq (hpt : p ≠ ∞) (x : W1p V p) {g₀ gs gt : ℝ × ℝ → V}
    (hg₀ : StronglyMeasurable g₀) (hgs : StronglyMeasurable gs) (hgt : StronglyMeasurable gt)
    (hg₀per : ∀ s t, g₀ (s, t + 1) = g₀ (s, t)) (hgsper : ∀ s t, gs (s, t + 1) = gs (s, t))
    (hgtper : ∀ s t, gt (s, t + 1) = gt (s, t))
    (hg₀x : g₀ =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1)
    (hgsx : gs =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.1)
    (hgtx : gt =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.2) :
    HasWeakFDerivOn volume ⊤ g₀ (fun z ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (gs z) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (gt z)) := by
  refine (Module.Basis.finTwoProd ℝ).hasWeakFDerivOn_of_forall
    ((locallyIntegrable_of_periodic hg₀ hg₀per Fact.out hpt
      (((Lp.memLp _).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ V (V × V))).ae_eq
        hg₀x.symm)).locallyIntegrableOn _) fun i ↦ ?_
  fin_cases i
  · simpa using hasWeakLineDerivOn_of_periodic_ae_eq hpt x (Or.inl rfl)
      (P := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
      (fun _ _ ↦ by simp [jet_apply]) hg₀ hg₀per hg₀x hgs hgsper hgsx
  · simpa using hasWeakLineDerivOn_of_periodic_ae_eq hpt x (Or.inr rfl)
      (P := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
      (fun _ _ ↦ by simp [jet_apply]) hg₀ hg₀per hg₀x hgt hgtper hgtx

/-- **`W^{1,p}` of the cylinder is weakly differentiable on the plane, for every `1 ≤ p < ∞`.**
The value of `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}(ℝ × S¹, V)` has a strongly measurable representative
`g₀` of period one in `t`, locally `Lᵖ` on the plane, with a weak derivative `D` on the whole
plane which is locally `Lᵖ`, of period one in `t`, and whose partial derivatives `D z (1, 0)` and
`D z (0, 1)` agree with `ξ_s` and `ξ_t` almost everywhere on the strip. -/
theorem exists_hasWeakFDerivOn_periodic_ae_eq (hpt : p ≠ ∞) (x : W1p V p) :
    ∃ (g₀ : ℝ × ℝ → V) (D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V), StronglyMeasurable g₀ ∧
      (∀ s t, g₀ (s, t + 1) = g₀ (s, t)) ∧
      g₀ =ᵐ[stripMeasure] (fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1) ∧
      HasWeakFDerivOn volume ⊤ g₀ D ∧ MemLpLoc p univ g₀ ∧ MemLpLoc p univ D ∧
      (∀ s t, D (s, t + 1) = D (s, t)) ∧
      ∀ᵐ z ∂stripMeasure, D z (1, 0) = ((x : Lp (V × V × V) p stripMeasure) z).2.1 ∧
        D z (0, 1) = ((x : Lp (V × V × V) p stripMeasure) z).2.2 := by
  have hp1 : 1 ≤ p := Fact.out
  lift p to ℝ≥0 using hpt
  set y : Lp (V × V × V) p stripMeasure := x.val
  obtain ⟨g₀, hg₀, hg₀per, hg₀x⟩ := exists_stronglyMeasurable_periodic_ae_eq
    ((ContinuousLinearMap.fst ℝ V (V × V)).compLp y)
  obtain ⟨gs, hgs, hgsper, hgsx⟩ := exists_stronglyMeasurable_periodic_ae_eq
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) |>.compLp y)
  obtain ⟨gt, hgt, hgtper, hgtx⟩ := exists_stronglyMeasurable_periodic_ae_eq
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) |>.compLp y)
  have hg₀x' : g₀ =ᵐ[stripMeasure] fun z ↦ (y z).1 :=
    hg₀x.trans (ContinuousLinearMap.coeFn_compLp _ y)
  have hgsx' : gs =ᵐ[stripMeasure] fun z ↦ (y z).2.1 :=
    hgsx.trans (ContinuousLinearMap.coeFn_compLp _ y)
  have hgtx' : gt =ᵐ[stripMeasure] fun z ↦ (y z).2.2 :=
    hgtx.trans (ContinuousLinearMap.coeFn_compLp _ y)
  have hloc {g : ℝ × ℝ → V} (hg : StronglyMeasurable g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
      (f : Lp V p stripMeasure) (hgf : g =ᵐ[stripMeasure] f) : MemLpLoc p univ g :=
    memLpLoc_univ_of_periodic hg hgper (by exact_mod_cast hp1) ((Lp.memLp f).ae_eq hgf.symm)
  refine ⟨g₀, _, hg₀, hg₀per, hg₀x', hasWeakFDerivOn_of_periodic_ae_eq ENNReal.coe_ne_top x hg₀
    hgs hgt hg₀per hgsper hgtper hg₀x' hgsx' hgtx', hloc hg₀ hg₀per _ hg₀x, ?_,
    fun s t ↦ by simp [hgsper, hgtper], ?_⟩
  · refine ((hloc hgs hgsper _ hgsx).clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) V
      (ContinuousLinearMap.fst ℝ ℝ ℝ))).add ((hloc hgt hgtper _ hgtx).clm_comp
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ))) |>.congr ?_
    intro z _
    ext <;> simp
  · filter_upwards [hgsx', hgtx'] with z hs ht
    simp [hs, ht]

end TauCeti.CylinderSobolev

end
