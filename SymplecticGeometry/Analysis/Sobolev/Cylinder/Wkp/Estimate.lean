/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Sobolev.Local.Norm
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.MeasureTheory.Function.MemLpLoc
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Analysis.Sobolev.Local.Norm.BoundedDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Estimate
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The interior estimate of order `k` for `∂ₛ + i ∂ₜ + S` on `ℂ` and on windows of the cylinder

Let `F` be a finite-dimensional complex inner product space, read as a real one, and write
`z = s + i t`. This file proves the interior elliptic estimate of order `k` for the operator
`ξ ↦ ∂ₛ ξ + i ∂ₜ ξ + S ξ` on an open set `Ω ⊆ ℂ` of finite measure, with a zeroth-order term
`S : ℂ → F →L[ℝ] F` that is `Cᵏ` on `Ω` with derivatives of order at most `k` bounded by `K`:
for `1 < q < ∞` and `U` with compact closure in `Ω`, there is one constant `C` with
`‖ξ‖_{W^{k+1,q}(U)} ≤ C (‖η‖_{W^{k,q}(Ω)} + ‖ξ‖_{L^q(Ω)})` for every such `S` and every `ξ` with
a locally `L^q` weak derivative solving `∂ₛ ξ + i ∂ₜ ξ + S ξ = η` almost everywhere on `Ω`.
The rectangles `U = (-1, 1) × [0, 1]` and `Ω = (-2, 2) × (-1, 2)` are the case that the windows of
the cylinder use.

The file then moves this estimate to the periodic windows of the cylinder `ℝ × ℝ/ℤ`. A section
`ζ : ℝ × ℝ → F` of period one in `t` is read on `ℂ` through Tau Ceti's `translateChart c`,
`w ↦ (w.re + c, w.im)`, so that the window `(c - 1, c + 1) × [0, 1]` becomes `(-1, 1) × [0, 1]`
and the wider window `(c - 2, c + 2) × [0, 1]` becomes `(-2, 2) × [0, 1]`; the weak jet of `ζ` is
`(ζ, D 1, D I)` for a weak derivative `D` of the reading. For a field
`a z (v₀, v₁, v₂) = v₁ + i v₂ + S z v₀` of period one in `t` whose term `S` has bounded derivatives
of order at most `k` on the whole strip, and `1 < p < ∞`, one constant `A` serves every centre
`c`: `‖ζ‖_{W^{k+1,p}(window)} ≤ A (‖a (jet ζ)‖_{W^{k,p}(wider window)} + ‖ζ‖_{Lᵖ(wider window)})`,
provided that `a (jet ζ)` is in `W^{k,p}_loc` across the lines `t ∈ ℤ`.

## Main results

* `SymplecticGeometry.CylinderSobolev.exists_eLpNormWkp_succ_le_of_ae_eq`: the estimate above.
* `SymplecticGeometry.CylinderSobolev.exists_eLpNormWkp_succ_le_rect_of_ae_eq`: its case on the
  two rectangles.
* `SymplecticGeometry.CylinderSobolev.eLpNormWkp_le_three_mul_of_ae_periodic`: the `W^{k,p}` norm on
  `(-2, 2) × (-1, 2)` of a map periodic under `w ↦ w + I` is at most three times its norm on
  `(-2, 2) × [0, 1]`.
* `SymplecticGeometry.CylinderSobolev.exists_eLpNormWkp_succ_window_le`: the window estimate of
  order `k` on the cylinder, with a constant independent of the centre and of `ζ`.
* `SymplecticGeometry.CylinderSobolev.memWkpLoc_succ_window`: when the right side is finite, `ζ` is
  of order `k + 1` on the window.

## Proof

This is Tau Ceti's `TauCeti.crInteriorEstimate` (McDuff–Salamon, Lemma B.4.6 and
Proposition B.4.9) with the constant complex structure `J = i`, whose weak derivative is `0`, and
a finite coefficient exponent `p ≥ q` with `1/p + 1/q < 1`
(`TauCeti.ENNReal.exists_le_and_inv_add_inv_lt_one`). The strong equation is the weak one by
`TauCeti.IsSobolevCRCoefficients.isWeakCRSolution_iff_ae`, and the coefficients are bounded in
`W^{max k 1, p}(Ω)` and `W^{k,p}(Ω)` by `TauCeti.eLpNormWkp_const` with Mathlib's
`eLpNorm_le_of_ae_bound` and by `TauCeti.eLpNormWkp_le_of_norm_iteratedFDeriv_le`, as Tau
Ceti's window estimate in `TauCeti.Analysis.Sobolev.Cylinder.Annihilator` does at order zero with
`p = ∞`.

On the windows, the estimate on the rectangles is applied to the readings of `ζ` and of `S`
through `translateChart c`, whose linear part has norm at most one, so that the bounds on the
derivatives of `S ∘ translateChart c` do not depend on `c`
(`TauCeti.norm_iteratedFDeriv_comp_translateChart_le`, from Tau Ceti's
`ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le`). The norms on `(-2, 2) × (-1, 2)` are
then bounded by three times those on the wider window: `(-2, 2) × (-1, 2)` is covered by three
translates by multiples of `I` of pieces of `(-2, 2) × [0, 1]`, as in
`TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_three_mul_of_periodic` at order one, and the weak
derivatives of a periodic map are periodic almost everywhere
(`TauCeti.HasWeakFDerivOn.deriv_comp_add_right_ae_eq`, a local form of Tau Ceti's
`TauCeti.HasWeakLineDerivOn.deriv_comp_add_right_ae_eq`), so that the bound passes to every order
through Tau Ceti's chain bounds `TauCeti.WeakDerivChainLe.eLpNormWkp_le`. The equation of
`Cylinder/LocalEstimate.lean` is not differentiated.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix B.4.
-/

public section

open Complex MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace SymplecticGeometry.CylinderSobolev

open TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The interior estimate of order `k` for `∂ₛ + i ∂ₜ + S`.** Let `Ω ⊆ ℂ` be open of finite
measure, `U` have compact closure in `Ω`, `1 < q < ∞`, `k : ℕ` and `K : ℝ`. There is a constant
`C` such that for every `S : ℂ → F →L[ℝ] F` that is `Cᵏ` on `Ω` with
`‖Dⁱ S z‖ ≤ K` for `i ≤ k` and `z ∈ Ω`, and every `ξ` in `L^q_loc(Ω)` with a weak derivative `Dξ`
in `L^q_loc(Ω)` and `∂ₛ ξ + i ∂ₜ ξ + S ξ = η` almost everywhere on `Ω`,
`‖ξ‖_{W^{k+1,q}(U)} ≤ C (‖η‖_{W^{k,q}(Ω)} + ‖ξ‖_{L^q(Ω)})`. -/
theorem exists_eLpNormWkp_succ_le_of_ae_eq {Ω : Opens ℂ} (hΩ : volume (Ω : Set ℂ) ≠ ∞)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) {q : ℝ≥0} (hq : 1 < q)
    (k : ℕ) (K : ℝ) :
    ∃ C : ℝ≥0, ∀ (S : ℂ → F →L[ℝ] F) (ξ η : ℂ → F) (Dξ : ℂ → ℂ →L[ℝ] F),
      ContDiffOn ℝ k S Ω → (∀ z ∈ (Ω : Set ℂ), ∀ i ≤ k, ‖iteratedFDeriv ℝ i S z‖ ≤ K) →
      HasWeakFDerivOn volume Ω ξ Dξ → MemLpLoc q Ω ξ → MemLpLoc q Ω Dξ →
      (∀ᵐ z ∂volume.restrict Ω, Dξ z 1 + I • Dξ z I + S z (ξ z) = η z) →
      eLpNormWkp q U (k + 1) ξ ≤
        C * (eLpNormWkp q Ω k η + eLpNorm ξ q (volume.restrict Ω)) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨p, hqp, hpq⟩ := ENNReal.exists_le_and_inv_add_inv_lt_one hq
  set J₀ : F →L[ℝ] F := I • ContinuousLinearMap.id ℝ F
  set a : ℝ≥0∞ := volume (Ω : Set ℂ) ^ (p : ℝ≥0∞).toReal⁻¹
  have ha : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩ
  set M : ℝ≥0 := (a * ENNReal.ofReal ‖J₀‖ +
    (k + 1) * (a * ENNReal.ofReal K)).toNNReal
  have hMt : (a * ENNReal.ofReal ‖J₀‖ +
      (k + 1) * (a * ENNReal.ofReal K) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top)⟩
  have hM : (a * ENNReal.ofReal ‖J₀‖ +
      (k + 1) * (a * ENNReal.ofReal K) : ℝ≥0∞) = M := (ENNReal.coe_toNNReal hMt).symm
  obtain ⟨C, hC⟩ := crInteriorEstimate_iff.1
    (crInteriorEstimate (V := F) hpq hqp k hUc hUΩ M)
  refine ⟨C + 1, fun S ξ η Dξ hS hSK hξ hξq hDξq heq ↦ ?_⟩
  by_cases hη : eLpNormWkp q Ω k η = ∞
  · simp [hη]
  have hJ : eLpNormWkp p Ω (max k 1) (fun _ ↦ J₀) ≤ M := by
    rw [← hM, eLpNormWkp_const Ω.isOpen]
    refine (eLpNorm_le_of_ae_bound aestronglyMeasurable_const (.of_forall fun _ ↦ le_rfl)).trans ?_
    rw [Measure.restrict_apply_univ]
    exact le_self_add
  have hSM : eLpNormWkp p Ω k S ≤ M := by
    rw [← hM]
    exact (eLpNormWkp_le_of_norm_iteratedFDeriv_le Ω.isOpen hS hSK).trans le_add_self
  have hc := IsSobolevCRCoefficients.of_contDiffOn (Ω := Ω) (contDiffOn_const (c := J₀))
    hS.continuousOn p
  have hsol : IsWeakCRSolution q Ω (fun _ ↦ J₀) (fderiv ℝ fun _ ↦ J₀) S ξ η :=
    (hc.isWeakCRSolution_iff_ae hpq.le ENNReal.coe_ne_top ENNReal.coe_ne_top hξ hξq hDξq).2
      (by simpa [J₀] using heq)
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), (fun _ ↦ J₀) z * (fun _ ↦ J₀) z = -1 :=
    .of_forall fun _ ↦ by ext v; simp [J₀, smul_smul]
  refine (hC _ S _ ξ η hsol hc hJ2 hJ hSM (memWkpLoc_of_eLpNormWkp_ne_top hη)).trans ?_
  gcongr
  exact_mod_cast le_self_add

/-- **The interior estimate of order `k` on the rectangles of the windows.** The case of
`SymplecticGeometry.CylinderSobolev.exists_eLpNormWkp_succ_le_of_ae_eq` with
`Ω = (-2, 2) × (-1, 2)` and `U = (-1, 1) × [0, 1]`. -/
theorem exists_eLpNormWkp_succ_le_rect_of_ae_eq {q : ℝ≥0} (hq : 1 < q) (k : ℕ) (K : ℝ) :
    ∃ C : ℝ≥0, ∀ (S : ℂ → F →L[ℝ] F) (ξ η : ℂ → F) (Dξ : ℂ → ℂ →L[ℝ] F),
      ContDiffOn ℝ k S (Ioo (-2) 2 ×ℂ Ioo (-1) 2) →
      (∀ z ∈ Ioo (-2) 2 ×ℂ Ioo (-1) 2, ∀ i ≤ k, ‖iteratedFDeriv ℝ i S z‖ ≤ K) →
      HasWeakFDerivOn volume ⟨Ioo (-2) 2 ×ℂ Ioo (-1) 2, isOpen_Ioo.reProdIm isOpen_Ioo⟩ ξ Dξ →
      MemLpLoc q (Ioo (-2) 2 ×ℂ Ioo (-1) 2) ξ → MemLpLoc q (Ioo (-2) 2 ×ℂ Ioo (-1) 2) Dξ →
      (∀ᵐ z ∂volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2),
        Dξ z 1 + I • Dξ z I + S z (ξ z) = η z) →
      eLpNormWkp q (Ioo (-1) 1 ×ℂ Icc 0 1) (k + 1) ξ ≤
        C * (eLpNormWkp q (Ioo (-2) 2 ×ℂ Ioo (-1) 2) k η +
          eLpNorm ξ q (volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2))) := by
  set Ω : Opens ℂ := ⟨Ioo (-2) 2 ×ℂ Ioo (-1) 2, isOpen_Ioo.reProdIm isOpen_Ioo⟩
  have hcl : closure (Ioo (-1 : ℝ) 1 ×ℂ Icc 0 1) ⊆ Icc (-1) 1 ×ℂ Icc 0 1 :=
    closure_minimal (reProdIm_subset_iff.2 (prod_mono Ioo_subset_Icc_self subset_rfl))
      (isClosed_Icc.reProdIm isClosed_Icc)
  have hUΩ : closure (Ioo (-1 : ℝ) 1 ×ℂ Icc 0 1) ⊆ Ω := fun w hw ↦ by
    have hw := hcl hw
    simp only [Ω, Opens.coe_mk, mem_reProdIm, mem_Icc, mem_Ioo] at hw ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hΩ : volume (Ω : Set ℂ) ≠ ∞ :=
    ((measure_mono (reProdIm_subset_iff.2
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).trans_lt
      (isCompact_Icc.reProdIm isCompact_Icc).measure_lt_top).ne
  exact exists_eLpNormWkp_succ_le_of_ae_eq hΩ
    ((isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset isClosed_closure hcl) hUΩ hq k K

/-! ### Periodic windows -/

/-- The rectangle `(-2, 2) × [0, 1]` of `ℂ` agrees with its interior up to a null set. -/
private theorem volume_restrict_Icc_eq :
    volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Icc 0 1) = volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo 0 1) := by
  refine Measure.restrict_congr_set ?_
  have h1 : (Ioo (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      (Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq (Ioo_ae_eq_Icc.trans Ioo_ae_eq_Icc.symm) Ioo_ae_eq_Icc.symm
  have h := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq h1
  simpa [Complex.measurableEquivRealProd, reProdIm, preimage, ofPred_and] using h

/-- **The `Lᵖ` norm of a periodic map on three periods.** Let `1 ≤ p`, and let `f : ℂ → E` have
`f (w + I) = f w` for almost every `w ∈ (-2, 2) × (-1, 1)`. Then the `Lᵖ` norm of `f` on
`(-2, 2) × (-1, 2)` is at most three times the `Lᵖ` norm on `(-2, 2) × [0, 1]` of any `g` that
agrees with `f` almost everywhere on `(-2, 2) × (0, 1)`. -/
theorem eLpNorm_le_three_mul_of_ae_periodic {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℂ → E}
    (hper : ∀ᵐ w ∂volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1), f (w + I) = f w)
    (hfg : f =ᵐ[volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo 0 1)] g) :
    eLpNorm f p (volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2)) ≤
      3 * eLpNorm g p (volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Icc 0 1)) := by
  set W : Set ℂ := Ioo (-2 : ℝ) 2 ×ℂ Icc 0 1
  have hWm : MeasurableSet W := measurableSet_Ioo.reProdIm measurableSet_Icc
  have hW : eLpNorm f p (volume.restrict W) = eLpNorm g p (volume.restrict W) := by
    rw [volume_restrict_Icc_eq]
    exact eLpNorm_congr_ae hfg
  set t : Fin 3 → Set ℂ :=
    ![Ioo (-2 : ℝ) 2 ×ℂ Ioc (-1) 0, W, Ioo (-2 : ℝ) 2 ×ℂ Ico 1 2]
  have hcov : Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2 ⊆ ⋃ i, t i := by
    intro w hw
    simp only [mem_reProdIm, mem_Ioo] at hw
    simp only [mem_iUnion]
    rcases le_or_gt w.im 0 with h0 | h0
    · exact ⟨0, by simp [t, mem_reProdIm, hw.1, hw.2.1, h0]⟩
    rcases le_or_gt w.im 1 with h1 | h1
    · exact ⟨1, by simp [t, W, mem_reProdIm, hw.1, h0.le, h1]⟩
    · exact ⟨2, by simp [t, mem_reProdIm, hw.1, hw.2.2, h1.le]⟩
  have hlow : eLpNorm f p (volume.restrict (t 0)) ≤ eLpNorm f p (volume.restrict W) := by
    have hsub : t 0 ⊆ Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1 := fun w hw ↦ by
      simp only [t, Matrix.cons_val_zero, mem_reProdIm, mem_Ioc, mem_Ioo] at hw ⊢
      exact ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩
    rw [eLpNorm_congr_ae (show f =ᵐ[volume.restrict (t 0)] f ∘ (· + I) from
      (ae_restrict_of_ae_restrict_of_subset hsub hper).mono fun w hw ↦ hw.symm)]
    refine (measurePreserving_add_right volume I).eLpNorm_comp_restrict_le_of_mapsTo hWm
      (fun w hw ↦ ?_) f p
    simp only [t, Matrix.cons_val_zero, mem_reProdIm, mem_Ioc, mem_Ioo] at hw
    simp only [W, mem_reProdIm, add_re, I_re, add_zero, add_im, I_im, mem_Icc]
    exact ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have hup : eLpNorm f p (volume.restrict (t 2)) ≤ eLpNorm f p (volume.restrict W) := by
    set O : Set ℂ := Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1
    have hOm : MeasurableSet O := measurableSet_Ioo.reProdIm measurableSet_Ioo
    have hmp := (measurePreserving_sub_right volume I).restrict_preimage hOm
    have hper' : ∀ᵐ w ∂volume.restrict ((· - I) ⁻¹' O), f w = f (w - I) := by
      simpa using hmp.quasiMeasurePreserving.ae hper
    have hsub : t 2 ⊆ (· - I) ⁻¹' O := fun w hw ↦ by
      simp only [t, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_reProdIm,
        mem_Ico, mem_Ioo] at hw
      simp only [O, mem_preimage, mem_reProdIm, sub_re, I_re, sub_zero, sub_im, I_im, mem_Ioo]
      exact ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    rw [eLpNorm_congr_ae (show f =ᵐ[volume.restrict (t 2)] f ∘ (· - I) from
      ae_restrict_of_ae_restrict_of_subset hsub hper')]
    refine (measurePreserving_sub_right volume I).eLpNorm_comp_restrict_le_of_mapsTo hWm
      (fun w hw ↦ ?_) f p
    simp only [t, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_reProdIm,
      mem_Ico, mem_Ioo] at hw
    simp only [W, mem_reProdIm, sub_re, I_re, sub_zero, sub_im, I_im, mem_Icc]
    exact ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  calc eLpNorm f p (volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2))
      ≤ ∑ i, eLpNorm f p (volume.restrict (t i)) :=
        eLpNorm_restrict_le_sum_of_subset_iUnion f hp hcov
    _ ≤ eLpNorm f p (volume.restrict W) + eLpNorm f p (volume.restrict W) +
          eLpNorm f p (volume.restrict W) := by
        rw [Fin.sum_univ_three]
        exact add_le_add (add_le_add hlow le_rfl) hup
    _ = 3 * eLpNorm g p (volume.restrict W) := by rw [hW]; ring

/-- **The weak derivative of a map periodic on an open set.** Let `u` have the weak derivative
`Du` on `V`, and let `O ⊆ V` be open with `O + a ⊆ V`. If `u (x + a) = u x` for almost every
`x ∈ O`, then `Du (x + a) = Du x` for almost every `x ∈ O`. This is the local form of Tau Ceti's
`TauCeti.HasWeakLineDerivOn.deriv_comp_add_right_ae_eq`, which takes `V` to be the whole space. -/
theorem _root_.TauCeti.HasWeakFDerivOn.deriv_comp_add_right_ae_eq {E G : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure E}
    [μ.IsAddHaarMeasure] {V O : Opens E} {u : E → G} {Du : E → E →L[ℝ] G} {a : E}
    (hu : HasWeakFDerivOn μ V u Du) (hOV : O ≤ V) (hOa : MapsTo (· + a) O V)
    (hper : ∀ᵐ x ∂μ.restrict O, u (x + a) = u x) :
    ∀ᵐ x ∂μ.restrict O, Du (x + a) = Du x :=
  ((hu.comp_add_right hOa).congr_ae hper).ae_eq (hu.mono hOV)

/-- The chain bound between the iterated weak derivatives on `(-2, 2) × (-1, 2)` of a map that is
periodic almost everywhere, as above, and those on `(-2, 2) × (0, 1)` of a map that agrees with it
there. -/
private theorem weakDerivChainLe_of_ae_periodic {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : ℂ → E),
      (∀ᵐ w ∂volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1), f (w + I) = f w) →
      f =ᵐ[volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo 0 1)] g →
      WeakDerivChainLe p (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2) (Ioo (-2 : ℝ) 2 ×ℂ Icc 0 1) 3 m f g := by
  have hΩ : interior (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2) = Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2 :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).interior_eq
  have hW : interior (Ioo (-2 : ℝ) 2 ×ℂ Icc 0 1) = Ioo (-2 : ℝ) 2 ×ℂ Ioo 0 1 := by
    rw [interior_reProdIm, interior_Ioo, interior_Icc]
  induction m with
  | zero => exact fun f g hper hfg ↦
      weakDerivChainLe_zero_iff.2 (eLpNorm_le_three_mul_of_ae_periodic hp hper hfg)
  | succ m ih =>
    intro E _ _ f g hper hfg
    refine weakDerivChainLe_succ_iff.2
      ⟨eLpNorm_le_three_mul_of_ae_periodic hp hper hfg, fun Df Dg hDf hDg ↦ ih Df Dg ?_ ?_⟩
    · refine hDf.deriv_comp_add_right_ae_eq
        (O := ⟨Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1, isOpen_Ioo.reProdIm isOpen_Ioo⟩)
        (fun w hw ↦ ?_) (fun w hw ↦ ?_) hper <;>
      simp only [Opens.interior, Opens.coe_mk, hΩ, mem_reProdIm, mem_Ioo, add_re, I_re,
        add_zero, add_im, I_im] at hw ⊢
      · exact ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
      · exact ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    · have hsub : Opens.interior (Ioo (-2 : ℝ) 2 ×ℂ Icc 0 1) ≤
          Opens.interior (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2) :=
        interior_mono (reProdIm_subset_iff.2 (prod_mono subset_rfl fun x hx ↦
          ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      have h := (hDf.mono hsub).congr_ae (by simpa [Opens.interior, hW] using hfg)
      simpa [Opens.interior, hW] using h.ae_eq hDg

/-- **The `W^{k,p}` norm of a periodic map on three periods.** Let `1 ≤ p`, and let `f : ℂ → E`
be in `W^{k,q}_loc` on `(-2, 2) × (-1, 2)`, for some exponent `q`, with `f (w + I) = f w` almost
everywhere on `(-2, 2) × (-1, 1)`. Then its `W^{k,p}` norm on `(-2, 2) × (-1, 2)` is at most three
times its `W^{k,p}` norm on `(-2, 2) × [0, 1]`. -/
theorem eLpNormWkp_le_three_mul_of_ae_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ} {f : ℂ → E}
    (hf : MemWkpLoc q (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2) k f)
    (hper : ∀ᵐ w ∂volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1), f (w + I) = f w) :
    eLpNormWkp p (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2) k f ≤
      3 * eLpNormWkp p (Ioo (-2 : ℝ) 2 ×ℂ Icc 0 1) k f :=
  (weakDerivChainLe_of_ae_periodic hp k f f hper (ae_eq_refl _)).eLpNormWkp_le (by norm_num)
    (by norm_num) hf

/-- The derivatives of `S ∘ translateChart c` are bounded by those of `S` at the corresponding
point, since the linear part of `translateChart c` has norm at most one. -/
theorem _root_.TauCeti.norm_iteratedFDeriv_comp_translateChart_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : ℝ × ℝ → E) (c : ℝ) (i : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℝ i (S ∘ translateChart c) w‖ ≤
      ‖iteratedFDeriv ℝ i S (translateChart c w)‖ := by
  have he : S ∘ translateChart c = (fun z ↦ S (z + ((c, 0) : ℝ × ℝ))) ∘ equivRealProdCLM :=
    funext fun w ↦ by simp
  have hL : ‖(equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa using equivRealProd_apply_le' w
  rw [he]
  refine (ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le _ _ w i).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  have hx : equivRealProdCLM w + ((c, 0) : ℝ × ℝ) = translateChart c w := by simp
  rw [hx]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- **The window estimate of order `k` on the cylinder.** Let `a` be a field of period one in `t`
on the jets `(v₀, v₁, v₂)` of the trivial bundle with fibre `F` over the cylinder, of the form
`a z (v₀, v₁, v₂) = v₁ + i v₂ + S z v₀`, with `S` of class `Cᵏ` and derivatives of order at most
`k` bounded on the whole strip, and let `1 < p < ∞`. Then there is a constant `A` with the
following property, for every centre `c`.

Read a section `ζ` of period one in `t` on `ℂ` through `translateChart c`, so that the window
`(c - 1, c + 1) × [0, 1]` becomes `(-1, 1) × [0, 1]` and the wider window
`(c - 2, c + 2) × [0, 1]` becomes `(-2, 2) × [0, 1]`. Let this reading have a weak derivative `D`
on `(-2, 2) × (-1, 2)`, with both locally `Lᵖ` there, and let `η w = a z (ζ z, D w 1, D w I)`,
`z = translateChart c w`, be the field applied to its weak jet; assume that `η` is in
`W^{k,p}_loc` on `(-2, 2) × (-1, 2)`, as it is when `a (jet ζ)` is of order `k` on the cylinder.
Then `‖ζ‖_{W^{k+1,p}((-1, 1) × [0, 1])} ≤ A (‖η‖_{W^{k,p}((-2, 2) × [0, 1])} +
‖ζ‖_{Lᵖ((-2, 2) × [0, 1])})`, all read through `translateChart c`. -/
theorem exists_eLpNormWkp_succ_window_le {p : ℝ≥0} (hp : 1 < p) (k : ℕ)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} {S : ℝ × ℝ → F →L[ℝ] F}
    (ha : ∀ z v, a z v = v.2.1 + I • v.2.2 + S z v.1) (haper : ∀ s t, a (s, t + 1) = a (s, t))
    (hS : BddDerivOn ℝ k S univ) :
    ∃ A : ℝ≥0, ∀ (c : ℝ) (ζ : ℝ × ℝ → F) (D : ℂ → ℂ →L[ℝ] F),
      (∀ s t, ζ (s, t + 1) = ζ (s, t)) →
      HasWeakFDerivOn volume ⟨Ioo (-2) 2 ×ℂ Ioo (-1) 2, isOpen_Ioo.reProdIm isOpen_Ioo⟩
        (ζ ∘ translateChart c) D →
      MemLpLoc p (Ioo (-2) 2 ×ℂ Ioo (-1) 2) (ζ ∘ translateChart c) →
      MemLpLoc p (Ioo (-2) 2 ×ℂ Ioo (-1) 2) D →
      MemWkpLoc p (Ioo (-2) 2 ×ℂ Ioo (-1) 2) k
        (fun w ↦ a (translateChart c w) (ζ (translateChart c w), D w 1, D w I)) →
      eLpNormWkp p (Ioo (-1) 1 ×ℂ Icc 0 1) (k + 1) (ζ ∘ translateChart c) ≤
        A * (eLpNormWkp p (Ioo (-2) 2 ×ℂ Icc 0 1) k
            (fun w ↦ a (translateChart c w) (ζ (translateChart c w), D w 1, D w I)) +
          eLpNorm (ζ ∘ translateChart c) p (volume.restrict (Ioo (-2) 2 ×ℂ Icc 0 1))) := by
  obtain ⟨K, hK⟩ := hS.exists_bound
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_le_rect_of_ae_eq (F := F) hp k K
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  refine ⟨3 * C, fun c ζ D hζ hD hζp hDp hη ↦ ?_⟩
  set η : ℂ → F := fun w ↦ a (translateChart c w) (ζ (translateChart c w), D w 1, D w I)
  have hSc : ContDiff ℝ k (S ∘ translateChart c) :=
    (contDiffOn_univ.1 hS.contDiffOn).comp (contDiff_translateChart c)
  have hξper : ∀ᵐ w ∂volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1),
      (ζ ∘ translateChart c) (w + I) = (ζ ∘ translateChart c) w :=
    .of_forall fun w ↦ by simp [hζ]
  have hDper := hD.deriv_comp_add_right_ae_eq
    (O := ⟨Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1, isOpen_Ioo.reProdIm isOpen_Ioo⟩)
    (reProdIm_subset_iff.2 (prod_mono subset_rfl fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    (fun w hw ↦ by
      simp only [Opens.coe_mk, mem_reProdIm, mem_Ioo, add_re, I_re, add_zero, add_im,
        I_im] at hw ⊢
      exact ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩) hξper
  have hηper : ∀ᵐ w ∂volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 1), η (w + I) = η w := by
    filter_upwards [hDper] with w hw
    simp [η, hw, hζ, haper]
  have heq : ∀ᵐ w ∂volume.restrict (Ioo (-2 : ℝ) 2 ×ℂ Ioo (-1) 2),
      D w 1 + I • D w I + (S ∘ translateChart c) w ((ζ ∘ translateChart c) w) = η w :=
    .of_forall fun w ↦ by simp [η, ha]
  refine (hC (S ∘ translateChart c) (ζ ∘ translateChart c) η D hSc.contDiffOn
    (fun w _ i hi ↦ (norm_iteratedFDeriv_comp_translateChart_le S c i w).trans
      (hK i hi _ (mem_univ _))) hD hζp hDp heq).trans ?_
  calc (C : ℝ≥0∞) * (eLpNormWkp p (Ioo (-2) 2 ×ℂ Ioo (-1) 2) k η +
        eLpNorm (ζ ∘ translateChart c) p (volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2)))
      ≤ C * (3 * eLpNormWkp p (Ioo (-2) 2 ×ℂ Icc 0 1) k η +
          3 * eLpNorm (ζ ∘ translateChart c) p (volume.restrict (Ioo (-2) 2 ×ℂ Icc 0 1))) := by
        gcongr
        · exact eLpNormWkp_le_three_mul_of_ae_periodic hp1 hη hηper
        · exact eLpNorm_le_three_mul_of_ae_periodic hp1 hξper (ae_eq_refl _)
    _ = ((3 * C : ℝ≥0) : ℝ≥0∞) * (eLpNormWkp p (Ioo (-2) 2 ×ℂ Icc 0 1) k η +
          eLpNorm (ζ ∘ translateChart c) p (volume.restrict (Ioo (-2) 2 ×ℂ Icc 0 1))) := by
        push_cast
        ring

/-- **Order `k + 1` on the window.** Under the hypotheses of
`SymplecticGeometry.CylinderSobolev.exists_eLpNormWkp_succ_window_le`, if the field applied to the
weak jet of `ζ` has finite `W^{k,p}` norm and `ζ` has finite `Lᵖ` norm on the wider window
`(-2, 2) × [0, 1]`, both read through `translateChart c`, then the reading of `ζ` is in
`W^{k+1,p}_loc` on the window `(-1, 1) × [0, 1]`. -/
theorem memWkpLoc_succ_window {p : ℝ≥0} (hp : 1 < p) (k : ℕ)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} {S : ℝ × ℝ → F →L[ℝ] F}
    (ha : ∀ z v, a z v = v.2.1 + I • v.2.2 + S z v.1) (haper : ∀ s t, a (s, t + 1) = a (s, t))
    (hS : BddDerivOn ℝ k S univ) {c : ℝ} {ζ : ℝ × ℝ → F} {D : ℂ → ℂ →L[ℝ] F}
    (hζ : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (hD : HasWeakFDerivOn volume ⟨Ioo (-2) 2 ×ℂ Ioo (-1) 2, isOpen_Ioo.reProdIm isOpen_Ioo⟩
      (ζ ∘ translateChart c) D)
    (hζp : MemLpLoc p (Ioo (-2) 2 ×ℂ Ioo (-1) 2) (ζ ∘ translateChart c))
    (hDp : MemLpLoc p (Ioo (-2) 2 ×ℂ Ioo (-1) 2) D)
    (hη : MemWkpLoc p (Ioo (-2) 2 ×ℂ Ioo (-1) 2) k
      (fun w ↦ a (translateChart c w) (ζ (translateChart c w), D w 1, D w I)))
    (hηf : eLpNormWkp p (Ioo (-2) 2 ×ℂ Icc 0 1) k
      (fun w ↦ a (translateChart c w) (ζ (translateChart c w), D w 1, D w I)) ≠ ∞)
    (hζf : eLpNorm (ζ ∘ translateChart c) p (volume.restrict (Ioo (-2) 2 ×ℂ Icc 0 1)) ≠ ∞) :
    MemWkpLoc p (Ioo (-1) 1 ×ℂ Icc 0 1) (k + 1) (ζ ∘ translateChart c) := by
  obtain ⟨A, hA⟩ := exists_eLpNormWkp_succ_window_le hp k ha haper hS
  exact memWkpLoc_of_eLpNormWkp_ne_top ((hA c ζ D hζ hD hζp hDp hη).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
      ⟨lt_top_iff_ne_top.2 hηf, lt_top_iff_ne_top.2 hζf⟩))).ne

end SymplecticGeometry.CylinderSobolev

end
