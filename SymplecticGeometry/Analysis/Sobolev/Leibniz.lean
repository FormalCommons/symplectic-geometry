/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The product with a `C¹` operator-valued factor on a compact set

Let `T : E → (F →L[ℝ] G)` be `C¹` on an open set `U` of a finite-dimensional real normed space
`E`, with `F` and `G` finite-dimensional, and let `v : E → F` have a weak derivative `D` on an
open set `Ω`. Tau Ceti's Leibniz rule `TauCeti.HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero`
gives the weak derivative `w ↦ T w ∘ D w + (DT w)ᵀ (v w)` of `w ↦ T w (v w)` on `Ω`, where
`(DT w)ᵀ = (fderiv ℝ T w).flip`. This file bounds it in `Lʳ`, with constants that depend only on
`T` and on a compact set `K` with `Ω ⊆ K ⊆ U`, and not on `v`: on `K` the norms of `T` and of
its derivative are bounded, so the `Lʳ` norm of the derivative of the product is at most a
constant times that of `D` plus a constant times a pointwise bound of `v` on `Ω`.

## Main results

* `SymplecticGeometry.eLpNorm_clm_comp_add_fderiv_flip_le`: for `1 ≤ r`, if `‖T‖ ≤ A` and
  `‖DT‖ ≤ B` almost everywhere, the `Lʳ` norm of `w ↦ T w ∘ D w + (DT w)ᵀ (v w)` is at most
  `A ‖D‖_{Lʳ} + B ‖v‖_{Lʳ}`. Its statement and proof follow Tau Ceti's scalar bound
  `TauCeti.eLpNorm_smul_add_fderiv_smulRight_le`, with an operator-valued factor in place of the
  scalar one.
* `SymplecticGeometry.exists_hasWeakFDerivOn_clm_apply_eLpNorm_le`: for `T` of class `C¹` on an
  open set containing a compact set `K`, and an open `Ω ⊆ K`, there are constants `A` and `B`
  such that for every `v` continuous on `K` with a weak derivative `D ∈ Lʳ(Ω)` on `Ω`, the
  product `w ↦ T w (v w)` is continuous on `K`, its weak derivative on `Ω` is in `Lʳ(Ω)` with
  norm at most `A ‖D‖_{Lʳ(Ω)} + B M` for every bound `M` of `‖v‖` on `Ω`, and
  `‖T w (v w)‖ ≤ A ‖v w‖` on `K`. The case of a closed disc `K` and its open disc `Ω` is the
  one used for cylinder charts.
* `SymplecticGeometry.exists_forall_hasWeakFDerivOn_clm_apply_eLpNorm_le`: the same for a family
  `v u` whose derivatives and values are bounded by `C N u`, with one constant `C'` that bounds
  the derivative and the values of every `w ↦ T w (v u w)` by `C' N u`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.3, Theorem 1(iv).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace SymplecticGeometry

open TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- The Leibniz derivative `w ↦ T w ∘ D w + (DT w)ᵀ (v w)` of `w ↦ T w (v w)` is almost
everywhere strongly measurable when `T`, `D` and `v` are. -/
theorem aestronglyMeasurable_clm_comp_add_fderiv_flip {μ : Measure E} {T : E → F →L[ℝ] G}
    (hT : AEStronglyMeasurable T μ) {v : E → F} {D : E → E →L[ℝ] F}
    (hD : AEStronglyMeasurable D μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun w ↦ (T w).comp (D w) + (fderiv ℝ T w).flip (v w)) μ := by
  have h₁ := (ContinuousLinearMap.compL ℝ E F G).aestronglyMeasurable_comp₂ hT hD
  have h₂ := (ContinuousLinearMap.flipₗᵢ ℝ E F G).toContinuousLinearEquiv.toContinuousLinearMap
    |>.aestronglyMeasurable_comp₂ (measurable_fderiv ℝ T).aestronglyMeasurable hv
  exact h₁.add h₂

/-- **`Lʳ` bound for the Leibniz derivative with an operator-valued factor.** Let
`T : E → (F →L[ℝ] G)` satisfy `‖T‖ ≤ A` and `‖DT‖ ≤ B` almost everywhere for a measure `μ` on
`E`. Then for `1 ≤ r` the derivative `w ↦ T w ∘ D w + (DT w)ᵀ (v w)` of `w ↦ T w (v w)` in
`TauCeti.HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero` has `Lʳ(μ)` norm at most
`A ‖D‖_{Lʳ(μ)} + B ‖v‖_{Lʳ(μ)}`. -/
theorem eLpNorm_clm_comp_add_fderiv_flip_le {μ : Measure E} {r : ℝ≥0∞}
    (hr : 1 ≤ r) {T : E → F →L[ℝ] G} (hT : AEStronglyMeasurable T μ) {A B : ℝ≥0}
    (hA : ∀ᵐ w ∂μ, ‖T w‖ ≤ A) (hB : ∀ᵐ w ∂μ, ‖fderiv ℝ T w‖ ≤ B) {v : E → F}
    {D : E → E →L[ℝ] F} (hD : AEStronglyMeasurable D μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun w ↦ (T w).comp (D w) + (fderiv ℝ T w).flip (v w)) r μ ≤
      A * eLpNorm D r μ + B * eLpNorm v r μ := by
  refine eLpNorm_le_mul_add_mul_of_ae_norm_le hr
    (aestronglyMeasurable_clm_comp_add_fderiv_flip hT hD hv) hD hv ?_
  filter_upwards [hA, hB] with w hAw hBw
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hAw (norm_nonneg _))
  · refine ((fderiv ℝ T w).flip.le_opNorm (v w)).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right hBw (norm_nonneg _)

variable [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The product with a `C¹` operator-valued factor on a compact set.** Let `1 ≤ r`, let
`K ⊆ E` be compact, `U ⊇ K` open, `Ω ⊆ K` open, and `T : E → (F →L[ℝ] G)` of class `C¹` on `U`.
Then there are constants `A` and `B` such that for every `v : E → F` continuous on `K` with a weak
derivative `D` on `Ω` that lies in `Lʳ(Ω)`:
* `w ↦ T w (v w)` is continuous on `K`;
* it has on `Ω` the weak derivative `D' w = T w ∘ D w + (DT w)ᵀ (v w)`, which lies in `Lʳ(Ω)`;
* `‖D'‖_{Lʳ(Ω)} ≤ A ‖D‖_{Lʳ(Ω)} + B M` for every `M` with `‖v w‖ ≤ M` on `Ω`;
* `‖T w (v w)‖ ≤ A ‖v w‖` on `K`.

The proof takes for `A` a bound of `‖T‖` on `K`, and for `B` a bound of `‖DT‖` on `K` times
`μ(Ω)^{1/r}`. -/
theorem exists_hasWeakFDerivOn_clm_apply_eLpNorm_le {r : ℝ≥0∞} (hr : 1 ≤ r) {K U : Set E}
    {Ω : Opens E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hΩK : (Ω : Set E) ⊆ K)
    {T : E → F →L[ℝ] G} (hT : ContDiffOn ℝ 1 T U) :
    ∃ A B : ℝ≥0, ∀ (v : E → F) (D : E → E →L[ℝ] F), ContinuousOn v K →
      HasWeakFDerivOn μ Ω v D → MemLp D r (μ.restrict Ω) →
      ContinuousOn (fun w ↦ T w (v w)) K ∧
      HasWeakFDerivOn μ Ω (fun w ↦ T w (v w))
        (fun w ↦ (T w).comp (D w) + (fderiv ℝ T w).flip (v w)) ∧
      MemLp (fun w ↦ (T w).comp (D w) + (fderiv ℝ T w).flip (v w)) r (μ.restrict Ω) ∧
      (∀ M : ℝ≥0∞, (∀ w ∈ (Ω : Set E), ‖v w‖ₑ ≤ M) →
        eLpNorm (fun w ↦ (T w).comp (D w) + (fderiv ℝ T w).flip (v w)) r (μ.restrict Ω) ≤
          A * eLpNorm D r (μ.restrict Ω) + B * M) ∧
      ∀ w ∈ K, ‖T w (v w)‖ₑ ≤ A * ‖v w‖ₑ := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hTc : ContinuousOn T K := hT.continuousOn.mono hKU
  have hT'c : ContinuousOn (fderiv ℝ T) K := (hT.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn hTc
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (E := E →L[ℝ] F →L[ℝ] G) hT'c
  have hμΩ : μ Ω ^ r.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (measure_mono hΩK |>.trans_lt hK.measure_lt_top).ne
  refine ⟨A₀.toNNReal, B₀.toNNReal * (μ Ω ^ r.toReal⁻¹).toNNReal,
    fun v D hv hD hDr ↦ ⟨hTc.clm_apply hv,
      hD.contDiffOn_clm_apply_of_ne_zero (hT.mono (hΩK.trans hKU)) one_ne_zero, ?_⟩⟩
  have hA : ∀ w ∈ K, ‖T w‖ ≤ A₀.toNNReal := fun w hw ↦ (hA₀ w hw).trans (Real.le_coe_toNNReal _)
  have hB : ∀ w ∈ K, ‖fderiv ℝ T w‖ ≤ B₀.toNNReal := fun w hw ↦
    (hB₀ w hw).trans (Real.le_coe_toNNReal _)
  have hle := eLpNorm_clm_comp_add_fderiv_flip_le hr
    ((hTc.mono hΩK).aestronglyMeasurable hΩm)
    (ae_restrict_of_forall_mem hΩm fun w hw ↦ hA w (hΩK hw))
    (ae_restrict_of_forall_mem hΩm fun w hw ↦ hB w (hΩK hw)) hDr.aestronglyMeasurable
    ((hv.mono hΩK).aestronglyMeasurable hΩm)
  have hvM : ∀ M : ℝ≥0∞, (∀ w ∈ (Ω : Set E), ‖v w‖ₑ ≤ M) →
      eLpNorm v r (μ.restrict Ω) ≤ (μ Ω ^ r.toReal⁻¹).toNNReal * M := fun M hM ↦ by
    refine (eLpNorm_le_of_ae_eNorm_bound ((hv.mono hΩK).aestronglyMeasurable hΩm)
      (ae_restrict_of_forall_mem hΩm hM)).trans_eq ?_
    rw [Measure.restrict_apply_univ, ENNReal.coe_toNNReal hμΩ, smul_eq_mul, mul_comm]
  have hbound : ∀ M : ℝ≥0∞, (∀ w ∈ (Ω : Set E), ‖v w‖ₑ ≤ M) →
      eLpNorm (fun w ↦ (T w).comp (D w) + (fderiv ℝ T w).flip (v w)) r (μ.restrict Ω) ≤
        A₀.toNNReal * eLpNorm D r (μ.restrict Ω) +
          ↑(B₀.toNNReal * (μ Ω ^ r.toReal⁻¹).toNNReal) * M := fun M hM ↦ by
    refine hle.trans (add_le_add le_rfl ?_)
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    exact hvM M hM
  obtain ⟨M, hMt, hM⟩ : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ w ∈ K, ‖v w‖ₑ ≤ M := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hv
    exact ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, fun w hw ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM w hw)⟩
  refine ⟨(memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hr)).2
    ((hbound M fun w hw ↦ hM w (hΩK hw)).trans_lt (by finiteness [hDr.eLpNorm_ne_top])), hbound,
    fun w hw ↦ ?_⟩
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((T w).le_of_opNorm_le (hA w hw) (v w))

/-- **The product with a `C¹` operator-valued factor, for a bounded family.** Let `1 ≤ r`, let
`K ⊆ E` be compact, `U ⊇ K` open, `Ω ⊆ K` open, and `T : E → (F →L[ℝ] G)` of class `C¹` on `U`.
Let `v u : E → F`, for `u` in a type `ι`, be continuous on `K`, with a weak derivative `D u` on
`Ω` that lies in `Lʳ(Ω)`, and let `C` and `N : ι → ℝ≥0∞` be such that `‖D u‖_{Lʳ(Ω)} ≤ C N u` and
`‖v u w‖ ≤ C N u` on `K`. Then there is a constant `C'` such that for every `u`:
* `w ↦ T w (v u w)` is continuous on `K`;
* it has on `Ω` the weak derivative `D' u w = T w ∘ D u w + (DT w)ᵀ (v u w)`, which lies in
  `Lʳ(Ω)`, with `‖D' u‖_{Lʳ(Ω)} ≤ C' N u`;
* `‖T w (v u w)‖ ≤ C' N u` on `K`.

It is `exists_hasWeakFDerivOn_clm_apply_eLpNorm_le` applied to each `v u`, with `C' = (A + B) C`
for its constants `A` and `B`. -/
theorem exists_forall_hasWeakFDerivOn_clm_apply_eLpNorm_le {r : ℝ≥0∞} (hr : 1 ≤ r)
    {K U : Set E} {Ω : Opens E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hΩK : (Ω : Set E) ⊆ K) {T : E → F →L[ℝ] G} (hT : ContDiffOn ℝ 1 T U) {ι : Type*}
    {v : ι → E → F} {D : ι → E → E →L[ℝ] F} {C : ℝ≥0} {N : ι → ℝ≥0∞}
    (hv : ∀ u, ContinuousOn (v u) K) (hD : ∀ u, HasWeakFDerivOn μ Ω (v u) (D u))
    (hDr : ∀ u, MemLp (D u) r (μ.restrict Ω))
    (hDn : ∀ u, eLpNorm (D u) r (μ.restrict Ω) ≤ C * N u)
    (hvn : ∀ u, ∀ w ∈ K, ‖v u w‖ₑ ≤ C * N u) :
    ∃ C' : ℝ≥0, ∀ u,
      ContinuousOn (fun w ↦ T w (v u w)) K ∧
      HasWeakFDerivOn μ Ω (fun w ↦ T w (v u w))
        (fun w ↦ (T w).comp (D u w) + (fderiv ℝ T w).flip (v u w)) ∧
      MemLp (fun w ↦ (T w).comp (D u w) + (fderiv ℝ T w).flip (v u w)) r (μ.restrict Ω) ∧
      eLpNorm (fun w ↦ (T w).comp (D u w) + (fderiv ℝ T w).flip (v u w)) r (μ.restrict Ω) ≤
        C' * N u ∧
      ∀ w ∈ K, ‖T w (v u w)‖ₑ ≤ C' * N u := by
  obtain ⟨A, B, h⟩ := exists_hasWeakFDerivOn_clm_apply_eLpNorm_le (μ := μ) hr hK hU hKU hΩK hT
  refine ⟨(A + B) * C, fun u ↦ ?_⟩
  obtain ⟨hc, hD', hDr', hbound, hpt⟩ := h (v u) (D u) (hv u) (hD u) (hDr u)
  have hX : (((A + B) * C : ℝ≥0) : ℝ≥0∞) * N u = A * (C * N u) + B * (C * N u) := by
    push_cast
    ring
  refine ⟨hc, hD', hDr', ?_, fun w hw ↦ ?_⟩
  · refine (hbound _ fun w hw ↦ hvn u w (hΩK hw)).trans ?_
    rw [hX]
    gcongr
    exact hDn u
  · refine (hpt w hw).trans ?_
    rw [hX]
    exact (mul_le_mul_right (hvn u w hw) _).trans le_self_add

end SymplecticGeometry

end
