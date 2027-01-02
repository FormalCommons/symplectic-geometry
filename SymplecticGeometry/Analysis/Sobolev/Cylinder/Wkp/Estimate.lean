/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Sobolev.Local.Norm
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Analysis.Sobolev.Local.Norm.BoundedDeriv
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Estimate
import TauCeti.Data.ENNReal.Holder

/-!
# The interior estimate of order `k` for `∂ₛ + i ∂ₜ + S` on a domain of `ℂ`

Let `F` be a finite-dimensional complex inner product space, read as a real one, and write
`z = s + i t`. This file proves the interior elliptic estimate of order `k` for the operator
`ξ ↦ ∂ₛ ξ + i ∂ₜ ξ + S ξ` on an open set `Ω ⊆ ℂ` of finite measure, with a zeroth-order term
`S : ℂ → F →L[ℝ] F` that is `Cᵏ` on `Ω` with derivatives of order at most `k` bounded by `K`:
for `1 < q < ∞` and `U` with compact closure in `Ω`, there is one constant `C` with
`‖ξ‖_{W^{k+1,q}(U)} ≤ C (‖η‖_{W^{k,q}(Ω)} + ‖ξ‖_{L^q(Ω)})` for every such `S` and every `ξ` with
a locally `L^q` weak derivative solving `∂ₛ ξ + i ∂ₜ ξ + S ξ = η` almost everywhere on `Ω`.
The rectangles `U = (-1, 1) × [0, 1]` and `Ω = (-2, 2) × (-1, 2)` are the case that the windows of
the cylinder use.

## Main results

* `SymplecticGeometry.CylinderSobolev.exists_eLpNormWkp_succ_le_of_ae_eq`: the estimate above.
* `SymplecticGeometry.CylinderSobolev.exists_eLpNormWkp_succ_le_rect_of_ae_eq`: its case on the
  two rectangles.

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

end SymplecticGeometry.CylinderSobolev

end
