/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.Wkp.Basic
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
public import TauCeti.Analysis.Sobolev.JetOperator
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# First-order operators on `W^{k,p}` of the cylinder

A coefficient field `a : ℝ × ℝ → L(F × F × F, W)` acts on the jets `(ξ, ∂ₛ ξ, ∂ₜ ξ)` of sections
of the trivial bundle with fibre `F` over the cylinder, `ξ ↦ (z ↦ a z (ξ z, ∂ₛ ξ z, ∂ₜ ξ z))`. On
`W^{1,p}` this is Tau Ceti's `TauCeti.jetOperator p stripMeasure a`, with values in `Lᵖ`. When `a`
is of class `Cᵏ`, has period one in `t` and has its derivatives of order at most `k` bounded on
the plane (`TauCeti.BddDerivOn ℝ k a Set.univ`), the operator maps `W^{k+1,p}` to `W^{k,p}` for
`1 ≤ p < ∞`.

## Main definitions and results

* `TauCeti.StripSobolev.norm_iteratedFDeriv_jet_le`: the `i`-th derivative of the jet of `ξ` is
  bounded by the `i`-th and `(i + 1)`-th derivatives of `ξ`.
* `SymplecticGeometry.CylinderSobolev.norm_iteratedJet_apply_jet_le`: the pointwise bound
  `‖(D⁰, …, Dᵏ)(a (jet ξ)) z‖ ≤ 2ᵏ C ‖(D⁰, …, Dᵏ⁺¹) ξ z‖` when the derivatives of order at most
  `k` of `a` are bounded by `C`, by the Leibniz rule.
* `SymplecticGeometry.CylinderSobolev.Wkp.jetOperatorL a p k`: the operator
  `Wkp F p (k + 1) →L[ℝ] Wkp W p k` of such a field, the continuous extension of
  `ξ ↦ a (jet ξ)` from the smooth test sections
  (`SymplecticGeometry.CylinderSobolev.Wkp.coeFn_jetOperatorL_toWkp`).
* `SymplecticGeometry.CylinderSobolev.Wkp.toLpL_comp_jetOperatorL`: its value in `Lᵖ` is Tau
  Ceti's operator applied to the `W^{1,p}` part, `toLpL ∘L jetOperatorL = jetOperator ∘L
  firstOrderL`.

The operator is built with Mathlib's `LinearMap.extendOfNorm`, along the dense map
`SymplecticGeometry.CylinderSobolev.Wkp.toWkp` of the smooth test sections.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix B, on Sobolev spaces and first-order elliptic operators.
-/

public noncomputable section

open MeasureTheory Set Filter
open TauCeti.StripSobolev (jet jet_apply stripMeasure contDiff_jet)
open TauCeti.CylinderSobolev (W1p)
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ξ : ℝ × ℝ → V}

/-- The `i`-th derivative of the jet `(ξ, ∂ₛ ξ, ∂ₜ ξ)` of a map of class `Cⁱ⁺¹` is bounded by the
larger of the norms of the `i`-th and the `(i + 1)`-th derivatives of the map. -/
theorem norm_iteratedFDeriv_jet_le {i : ℕ} (hξ : ContDiff ℝ (i + 1) ξ) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (jet ξ) z‖ ≤
      max ‖iteratedFDeriv ℝ i ξ z‖ ‖iteratedFDeriv ℝ (i + 1) ξ z‖ := by
  have hd : ContDiff ℝ i (fderiv ℝ ξ) := hξ.fderiv_right le_rfl
  have hv (e : ℝ × ℝ) : ContDiffAt ℝ i (fun w ↦ fderiv ℝ ξ w e) z :=
    (hd.clm_apply contDiff_const).contDiffAt
  have hb (e : ℝ × ℝ) (he : ‖e‖ = 1) :
      ‖iteratedFDeriv ℝ i (fun w ↦ fderiv ℝ ξ w e) z‖ ≤ ‖iteratedFDeriv ℝ (i + 1) ξ z‖ := by
    simpa [he, norm_iteratedFDeriv_fderiv] using
      norm_iteratedFDeriv_clm_apply_const (c := e) hd.contDiffAt le_rfl
  rw [show jet ξ = fun w ↦ (ξ w, fderiv ℝ ξ w (1, 0), fderiv ℝ ξ w (0, 1)) from
      funext (jet_apply ξ),
    iteratedFDeriv_prodMk (hξ.of_le (by simp)).contDiffAt ((hv _).prodMk (hv _)) le_rfl,
    iteratedFDeriv_prodMk (hv _) (hv _) le_rfl, ContinuousMultilinearMap.opNorm_prod,
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max le_rfl (max_le (hb _ (by simp)) (hb _ (by simp)))

end TauCeti.StripSobolev

namespace SymplecticGeometry.CylinderSobolev

variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {a : ℝ × ℝ → (F × F × F →L[ℝ] W)} {ξ : ℝ × ℝ → F} {k : ℕ}

/-- **The Leibniz bound for a first-order operator.** If the derivatives of order at most `k` of a
`Cᵏ` coefficient field `a` are bounded by `C` everywhere, the iterated jet of order `k` of
`z ↦ a z (ξ z, ∂ₛ ξ z, ∂ₜ ξ z)` is bounded by `2ᵏ C` times the iterated jet of order `k + 1`
of `ξ`. -/
theorem norm_iteratedJet_apply_jet_le {C : ℝ} (ha : ContDiff ℝ k a)
    (hC : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i a z‖ ≤ C) (hξ : ContDiff ℝ (k + 1) ξ)
    (z : ℝ × ℝ) :
    ‖iteratedJet k (fun w ↦ a w (jet ξ w)) z‖ ≤ 2 ^ k * C * ‖iteratedJet (k + 1) ξ z‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 k.zero_le z)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  rw [iteratedJet_apply]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (ContinuousLinearMap.id ℝ (F × F × F →L[ℝ] W)) ha (contDiff_jet hξ) z
    (by exact_mod_cast hj) ContinuousLinearMap.norm_id_le).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), ((j : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i a z‖ *
        ‖iteratedFDeriv ℝ (j - i) (jet ξ) z‖
      ≤ ∑ i ∈ Finset.range (j + 1), ((j : ℕ).choose i : ℝ) * C * ‖iteratedJet (k + 1) ξ z‖ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hC i (hi.trans hj) z
        · refine (TauCeti.StripSobolev.norm_iteratedFDeriv_jet_le
            (hξ.of_le (by exact_mod_cast (by omega : (j : ℕ) - i + 1 ≤ k + 1))) z).trans
            (max_le ?_ ?_) <;>
          exact norm_iteratedFDeriv_le_norm_iteratedJet (by omega) z
    _ = 2 ^ (j : ℕ) * C * ‖iteratedJet (k + 1) ξ z‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose (j : ℕ)
    _ ≤ 2 ^ k * C * ‖iteratedJet (k + 1) ξ z‖ := by
        gcongr
        exact one_le_two

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a coefficient field `a` with bounded derivatives of order at most `k` and a smooth test
section `ξ`, the iterated jet of order `k` of `z ↦ a z (jet ξ z)` lies in every `Lᵖ` of the
strip. -/
theorem memLp_iteratedJet_apply_jet (ha : TauCeti.BddDerivOn ℝ k a univ)
    (hξ : ξ ∈ smoothTestSection F) (p : ℝ≥0∞) :
    MemLp (iteratedJet k fun z ↦ a z (jet ξ z)) p stripMeasure := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  have ha' : ContDiff ℝ k a := contDiffOn_univ.1 ha.contDiffOn
  have hξ' := contDiff_of_mem_smoothTestSection hξ (k + 1)
  exact (memLp_iteratedJet hξ (k + 1) p).of_le_mul
    (continuous_iteratedJet (ha'.clm_apply (contDiff_jet hξ'))).aestronglyMeasurable
    (Eventually.of_forall fun z ↦
      norm_iteratedJet_apply_jet_le ha' (fun i hi z ↦ hC i hi z (mem_univ z)) hξ' z)

/-- For a coefficient field of period one in `t` with bounded derivatives of order at most `k`,
`1 ≤ p < ∞` and a smooth test section `ξ`, the class of the iterated jet of order `k` of
`z ↦ a z (jet ξ z)` lies in `Wkp W p k`. -/
theorem toLp_iteratedJet_apply_jet_mem_Wkp [CompleteSpace W] (hpt : p ≠ ∞)
    (ha : TauCeti.BddDerivOn ℝ k a univ) (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (hξ : ξ ∈ smoothTestSection F) :
    (memLp_iteratedJet_apply_jet ha hξ p).toLp _ ∈ Wkp W p k := by
  refine toLp_iteratedJet_mem_Wkp_of_contDiff hpt
    ((contDiffOn_univ.1 ha.contDiffOn).clm_apply
      (contDiff_jet (contDiff_of_mem_smoothTestSection hξ (k + 1)))) (fun s t ↦ ?_) _
  rw [hper, TauCeti.CylinderSobolev.jet_add_one_of_periodic (mem_smoothTestSection_iff.1 hξ).2.1]

namespace Wkp

/-- The map `ξ ↦ a (jet ξ)` from the smooth test sections to `W^{k,p}`, before its extension. -/
private def jetOperatorAux [CompleteSpace W] (a : ℝ × ℝ → (F × F × F →L[ℝ] W)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (k : ℕ) (hpt : p ≠ ∞) (ha : TauCeti.BddDerivOn ℝ k a univ)
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) : smoothTestSection F →ₗ[ℝ] Wkp W p k where
  toFun ξ := ⟨_, toLp_iteratedJet_apply_jet_mem_Wkp hpt ha hper ξ.property⟩
  map_add' ξ η := by
    have hξ := contDiff_of_mem_smoothTestSection ξ.property
    have hη := contDiff_of_mem_smoothTestSection η.property
    have ha' : ContDiff ℝ k a := contDiffOn_univ.1 ha.contDiffOn
    have h : (fun z ↦ a z (jet ((ξ : ℝ × ℝ → F) + η) z)) =
        (fun z ↦ a z (jet (ξ : ℝ × ℝ → F) z)) + fun z ↦ a z (jet (η : ℝ × ℝ → F) z) := by
      rw [TauCeti.StripSobolev.jet_add ((hξ 1).differentiable one_ne_zero)
        ((hη 1).differentiable one_ne_zero)]
      ext z
      simp
    ext1
    simp only [Submodule.coe_add]
    rw [← MemLp.toLp_add]
    congr 1
    rw [h, iteratedJet_add (ha'.clm_apply (contDiff_jet (hξ (k + 1))))
      (ha'.clm_apply (contDiff_jet (hη (k + 1))))]
  map_smul' c ξ := by
    have h : (fun z ↦ a z (jet (c • (ξ : ℝ × ℝ → F)) z)) =
        c • fun z ↦ a z (jet (ξ : ℝ × ℝ → F) z) := by
      rw [TauCeti.StripSobolev.jet_smul]
      ext z
      simp
    ext1
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    congr 1
    rw [h, iteratedJet_smul c ((contDiffOn_univ.1 ha.contDiffOn).clm_apply
      (contDiff_jet (contDiff_of_mem_smoothTestSection ξ.property (k + 1))))]

private theorem coe_jetOperatorAux [CompleteSpace W] (hpt : p ≠ ∞)
    (ha : TauCeti.BddDerivOn ℝ k a univ) (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ξ : smoothTestSection F) :
    (jetOperatorAux a p k hpt ha hper ξ : Lp (IteratedJet W k) p stripMeasure) =
      (memLp_iteratedJet_apply_jet ha ξ.property p).toLp _ :=
  (rfl)

private theorem norm_jetOperatorAux_le [CompleteSpace W] (hpt : p ≠ ∞)
    (ha : TauCeti.BddDerivOn ℝ k a univ) (hper : ∀ s t, a (s, t + 1) = a (s, t)) {C : ℝ}
    (hC : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i a z‖ ≤ C) (ξ : smoothTestSection F) :
    ‖jetOperatorAux a p k hpt ha hper ξ‖ ≤ 2 ^ k * C * ‖toWkp p (k + 1) ξ‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_jetOperatorAux, coe_toWkp]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(memLp_iteratedJet_apply_jet ha ξ.property p).coeFn_toLp,
    coeFn_iteratedJetLp (p := p) (k := k + 1) ξ] with z h₁ h₂
  rw [h₁, h₂]
  exact norm_iteratedJet_apply_jet_le (contDiffOn_univ.1 ha.contDiffOn) hC
    (contDiff_of_mem_smoothTestSection ξ.property (k + 1)) z

/-- **The first-order operator of a coefficient field on `W^{k+1,p}`.** For a field
`a : ℝ × ℝ → L(F × F × F, W)` of class `Cᵏ` and period one in `t` whose derivatives of order at
most `k` are bounded on the plane, a complete `W` and `1 ≤ p < ∞`, the operator
`ξ ↦ (z ↦ a z (ξ z, ∂ₛ ξ z, ∂ₜ ξ z))` from
`W^{k+1,p}` to `W^{k,p}`: the continuous extension of its values on smooth test sections
(`coeFn_jetOperatorL_toWkp`). Its value in `Lᵖ` is Tau Ceti's `TauCeti.jetOperator` applied to
the `W^{1,p}` part (`toLpL_jetOperatorL`). -/
def jetOperatorL [CompleteSpace W] (a : ℝ × ℝ → (F × F × F →L[ℝ] W)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) (hpt : p ≠ ∞) (ha : TauCeti.BddDerivOn ℝ k a univ)
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) : Wkp F p (k + 1) →L[ℝ] Wkp W p k :=
  (jetOperatorAux a p k hpt ha hper).extendOfNorm (toWkp p (k + 1))

variable [CompleteSpace W]

/-- On the class of a smooth test section `ξ`, the operator of `a` is the class of the iterated
jet of `z ↦ a z (jet ξ z)`. -/
theorem jetOperatorL_toWkp (hpt : p ≠ ∞) (ha : TauCeti.BddDerivOn ℝ k a univ)
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) (ξ : smoothTestSection F) :
    (jetOperatorL a p k hpt ha hper (toWkp p (k + 1) ξ) : Lp (IteratedJet W k) p stripMeasure) =
      (memLp_iteratedJet_apply_jet ha ξ.property p).toLp _ := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  rw [jetOperatorL, LinearMap.extendOfNorm_eq (denseRange_toWkp F p (k + 1))
    ⟨_, norm_jetOperatorAux_le hpt ha hper fun i hi z ↦ hC i hi z (mem_univ z)⟩,
    coe_jetOperatorAux]

/-- On the class of a smooth test section `ξ`, the operator of `a` is represented by the iterated
jet of `z ↦ a z (jet ξ z)`. -/
theorem coeFn_jetOperatorL_toWkp (hpt : p ≠ ∞) (ha : TauCeti.BddDerivOn ℝ k a univ)
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) (ξ : smoothTestSection F) :
    (jetOperatorL a p k hpt ha hper (toWkp p (k + 1) ξ) : Lp (IteratedJet W k) p stripMeasure)
      =ᵐ[stripMeasure] iteratedJet k fun z ↦ a z (jet (ξ : ℝ × ℝ → F) z) := by
  rw [jetOperatorL_toWkp]
  exact (memLp_iteratedJet_apply_jet ha ξ.property p).coeFn_toLp

/-- The operator of a coefficient field with bounded derivatives is bounded in `W^{k,p}`: its
norm is at most `2ᵏ C` when the derivatives of order at most `k` of the field are bounded
by `C`. -/
theorem norm_jetOperatorL_le (hpt : p ≠ ∞) (ha : TauCeti.BddDerivOn ℝ k a univ)
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) {C : ℝ}
    (hC : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i a z‖ ≤ C) :
    ‖jetOperatorL a p k hpt ha hper‖ ≤ 2 ^ k * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 k.zero_le 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  exact LinearMap.norm_extendOfNorm_apply_le (denseRange_toWkp F p (k + 1)) _
    (norm_jetOperatorAux_le hpt ha hper hC) x

/-- **The square of the realizations.** The value in `Lᵖ` of the operator of `a` on
`W^{k+1,p}` is Tau Ceti's first-order operator `TauCeti.jetOperator p stripMeasure a` applied to
the `W^{1,p}` part. -/
theorem toLpL_jetOperatorL (hpt : p ≠ ∞) (ha : TauCeti.BddDerivOn ℝ k a univ)
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) (x : Wkp F p (k + 1)) :
    toLpL W p k (jetOperatorL a p k hpt ha hper x) =
      TauCeti.jetOperator p stripMeasure a (firstOrderL F p k x) := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  have haL : MemLp a ∞ stripMeasure :=
    memLp_top_of_bound (contDiffOn_univ.1 ha.contDiffOn).continuous.aestronglyMeasurable C
      (Eventually.of_forall fun z ↦ by simpa using hC 0 k.zero_le z (mem_univ z))
  induction x using Wkp.induction with
  | hP => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h ξ =>
    refine Lp.ext ?_
    filter_upwards [coeFn_toLpL (jetOperatorL a p k hpt ha hper (toWkp p (k + 1) ξ)),
      coeFn_jetOperatorL_toWkp hpt ha hper ξ, TauCeti.coeFn_jetOperator (p := p) haL
        (firstOrderL F p k (toWkp p (k + 1) ξ) : Lp (F × F × F) p stripMeasure),
      coeFn_firstOrderL (toWkp p (k + 1) ξ), coeFn_iteratedJetLp (p := p) (k := k + 1) ξ]
      with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, h₄, coe_toWkp, h₅, IteratedJet.valueL_iteratedJet,
      IteratedJet.firstOrderL_iteratedJet]

/-- **The square of the realizations**, as an equality of operators:
`toLpL ∘L jetOperatorL = jetOperator ∘L firstOrderL`. -/
theorem toLpL_comp_jetOperatorL (hpt : p ≠ ∞) (ha : TauCeti.BddDerivOn ℝ k a univ)
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) :
    (toLpL W p k).comp (jetOperatorL a p k hpt ha hper) =
      (TauCeti.jetOperator p stripMeasure a).comp ((W1p F p).subtypeL.comp (firstOrderL F p k)) :=
  ContinuousLinearMap.ext (toLpL_jetOperatorL hpt ha hper)

end Wkp

end SymplecticGeometry.CylinderSobolev
