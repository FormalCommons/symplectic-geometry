/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
import SymplecticGeometry.Order.Filter.AtTopBot.ForallSeq

/-!
# The critical-point estimates for a pair that depends on the centre

The estimates of
`SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Model` and
`SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction` hold
for one sequence `s` of pairs of asymptotically holomorphic sections, at every centre `y`. This
file gives them for a pair `t k a` that depends on the centre `a`, as when its first component is
the peak section at `a`, with constants uniform in `a`. The hypothesis is that along every
sequence of centres `x : ℕ → M` both components of `k ↦ t k (x k)` are asymptotically
holomorphic; for peak sections, the last conjunct of
`SymplecticGeometry.RescaledUnitaryCharts.exists_peakSection_estimates` gives this.

Each estimate weakens as its radius shrinks and its constant grows, so the uniform form follows
from the form for one sequence, applied to `k ↦ t k (x k)` at the centre `x k`, by
`Filter.exists_pos_eventually_forall_of_forall_seq` or
`Filter.exists_eventually_forall_of_forall_seq`.

## Main results

All in the namespace `SymplecticGeometry.RescaledUnitaryCharts`:

* `exists_norm_quotientReading_sub_quotientModel_le_uniform`: the error of the quadratic model,
  from `IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le`;
* `exists_jetNormAt_two_quotientReading_sub_quotientModel_le_uniform`: the `2`-jet of that error
  at the centre, which the previous estimate bounds at `z = 0`;
* `exists_norm_flatDbarWith_quotientModel_le_uniform`: `∂̄` of the quadratic model, from
  `IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le`;
* `exists_jetNorm_criticalPointCorrection_le_uniform`: the size of the correction, from
  `IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le`;
* `exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le_uniform`:
  the derivative of the corrected quotient minus the model, from
  `exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le` in the
  namespace `IsAsymptoticallyHolomorphic`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

variable [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The error of the quadratic model, uniformly in the centre.** In the setting of
`IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le`, let `t k a` be a
pair depending on a centre `a` such that, along every sequence of centres `x`, both components of
`k ↦ t k (x k)` are asymptotically holomorphic. There are `R > 0` and `C` such that, for `k`
large, at every centre `a` with `η / 2 ≤ ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖` where `∂` of the pencil
quotient of `t k a` vanishes, the error
`E = D.quotientReading k a (t k a) - D.quotientModel k a (t k a) 0` satisfies, at every `z` of the
ball of radius `R`, `‖E z‖ ≤ C * (k ^ (-1/2) * ‖z‖ + ‖z‖ ^ 3)`,
`‖fderiv ℝ E z‖ ≤ C * (k ^ (-1/2) + ‖z‖ ^ 2)` and
`‖iteratedFDeriv ℝ 2 E z‖ ≤ C * (k ^ (-1/2) + ‖z‖)`. -/
theorem exists_norm_quotientReading_sub_quotientModel_le_uniform
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {t : ∀ k : ℕ, M → Π y, PowerBundle P k y × PowerBundle P k y}
    (ht₀ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).1))
    (ht₁ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).2)) :
    ∃ R > 0, ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M, η / 2 ≤ ‖t k a a‖ →
      ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖ → J.delFunction (pencilQuotient k (t k a)) a = 0 →
      ∀ z ∈ Metric.ball (0 : StdSpace ι) R,
        ‖(D.quotientReading k a (t k a) - D.quotientModel k a (t k a) 0) z‖ ≤
            C * ((k : ℝ) ^ (-1 / 2 : ℝ) * ‖z‖ + ‖z‖ ^ 3) ∧
          ‖fderiv ℝ (D.quotientReading k a (t k a) - D.quotientModel k a (t k a) 0) z‖ ≤
            C * ((k : ℝ) ^ (-1 / 2 : ℝ) + ‖z‖ ^ 2) ∧
          ‖iteratedFDeriv ℝ 2 (D.quotientReading k a (t k a) - D.quotientModel k a (t k a) 0)
              z‖ ≤
            C * ((k : ℝ) ^ (-1 / 2 : ℝ) + ‖z‖) := by
  refine Filter.exists_pos_eventually_forall_of_forall_seq ?_ fun x ↦ ?_
  · intro R R' C C' _ hR hC k a h h₁ h₂ h₃ z hz
    obtain ⟨e₀, e₁, e₂⟩ := h h₁ h₂ h₃ z (Metric.ball_subset_ball hR hz)
    exact ⟨e₀.trans (by gcongr), e₁.trans (by gcongr), e₂.trans (by gcongr)⟩
  · obtain ⟨R, hR, C, h⟩ :=
      IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le D hg hJ hα
        hρ₀ hη (ht₀ x) (ht₁ x)
    exact ⟨R, hR, C, h.mono fun k hk ↦ hk (x k)⟩

/-- **The `2`-jet of the error of the quadratic model at the centre, uniformly in the centre.**
In the setting of `exists_norm_quotientReading_sub_quotientModel_le_uniform`, there is a constant
`C` such that, for `k` large, at every centre `a` with `η / 2 ≤ ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖`
where `∂` of the pencil quotient of `t k a` vanishes, the `2`-jet norm at `0` of the error
`D.quotientReading k a (t k a) - D.quotientModel k a (t k a) 0` is at most `C * k ^ (-1/2)`. -/
theorem exists_jetNormAt_two_quotientReading_sub_quotientModel_le_uniform
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {t : ∀ k : ℕ, M → Π y, PowerBundle P k y × PowerBundle P k y}
    (ht₀ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).1))
    (ht₁ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M, η / 2 ≤ ‖t k a a‖ →
      ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖ → J.delFunction (pencilQuotient k (t k a)) a = 0 →
        jetNormAt ℝ 2 (D.quotientReading k a (t k a) - D.quotientModel k a (t k a) 0) 0 ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨R, hR, C, h⟩ :=
    D.exists_norm_quotientReading_sub_quotientModel_le_uniform hg hJ hα hρ₀ hη ht₀ ht₁
  refine ⟨2 * C, h.mono fun k hk a h₁ h₂ h₃ ↦ ?_⟩
  obtain ⟨e₀, e₁, e₂⟩ := hk a h₁ h₂ h₃ 0 (Metric.mem_ball_self hR)
  simp only [norm_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at e₀ e₁ e₂
  simp only [jetNormAt_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]
  linarith

/-- **`∂̄` of the quadratic model is small, uniformly in the centre.** In the setting of
`IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le`, let `t k a` be a pair
depending on a centre `a` such that, along every sequence of centres `x`, both components of
`k ↦ t k (x k)` are asymptotically holomorphic. There is a constant `C` such that, for `k` large,
at every centre `a` with `η / 2 ≤ ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖`, for every `c : ℂ` and every `z`
with `‖z‖ ≤ 1`, the flat `∂̄` of the quadratic model `D.quotientModel k a (t k a) c` at `z`, for
the structure `J` pushed forward by the chart `D.chart k a`, has norm at most
`C * k ^ (-1/2) * ‖z‖`. -/
theorem exists_norm_flatDbarWith_quotientModel_le_uniform
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {t : ∀ k : ℕ, M → Π y, PowerBundle P k y × PowerBundle P k y}
    (ht₀ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).1))
    (ht₁ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M, η / 2 ≤ ‖t k a a‖ →
      ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖ → ∀ (c : ℂ) (z : StdSpace ι), ‖z‖ ≤ 1 →
        ‖flatDbarWith (J.chartPushforward (D.chart k a).toOpenPartialHomeomorph)
          (D.quotientModel k a (t k a) c) z‖ ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) * ‖z‖ := by
  refine Filter.exists_eventually_forall_of_forall_seq ?_ fun x ↦ ?_
  · intro C C' hC k a h h₁ h₂ c z hz
    exact (h h₁ h₂ c z hz).trans (by gcongr)
  · obtain ⟨C, h⟩ := IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le D hg hJ
      hα hρ₀ hη (ht₀ x) (ht₁ x)
    exact ⟨C, h.mono fun k hk ↦ hk (x k)⟩

/-- **The size of the correction, uniformly in the centre.** In the setting of
`IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le`, let `t k a` be a pair
depending on a centre `a` such that, along every sequence of centres `x`, both components of
`k ↦ t k (x k)` are asymptotically holomorphic. There are `R > 0` and `C` such that, for `k`
large, at every centre `a` with `η / 2 ≤ ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖` where `∂` of the pencil
quotient of `t k a` vanishes, for every `0 < r ≤ R` and every `c : ℂ`, the correction
`D.criticalPointCorrection k a r c (t k a)` has `2`-jet norm at most
`C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)` at every point. -/
theorem exists_jetNorm_criticalPointCorrection_le_uniform
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {t : ∀ k : ℕ, M → Π y, PowerBundle P k y × PowerBundle P k y}
    (ht₀ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).1))
    (ht₁ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).2)) :
    ∃ R > 0, ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M, η / 2 ≤ ‖t k a a‖ →
      ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖ → J.delFunction (pencilQuotient k (t k a)) a = 0 →
      ∀ (r : ℝ) (c : ℂ), 0 < r → r ≤ R → ∀ y : M,
        D.jetNorm k 2 (D.criticalPointCorrection k a r c (t k a)) y ≤
          C * (r + (k : ℝ) ^ (-1 / 2 : ℝ) / r + ‖c‖ / r ^ 2) := by
  refine Filter.exists_pos_eventually_forall_of_forall_seq ?_ fun x ↦ ?_
  · intro R R' C C' _ hR hC k a h h₁ h₂ h₃ r c hr hrR y
    exact (h h₁ h₂ h₃ r c hr (hrR.trans hR) y).trans (by gcongr)
  · obtain ⟨R, hR, C, h⟩ :=
      IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le D hg hJ hα hρ₀ hη
        (ht₀ x) (ht₁ x)
    exact ⟨R, hR, C, h.mono fun k hk ↦ hk (x k)⟩

/-- **The derivative of the corrected quotient, uniformly in the centre.** In the setting of
`exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le`, in the
namespace `IsAsymptoticallyHolomorphic`, let `t k a` be a pair depending on a centre `a` such
that, along every sequence of centres `x`, both components of `k ↦ t k (x k)` are asymptotically
holomorphic. There are `R > 0` and `C` such that, for `k` large, at every centre `a` with
`η / 2 ≤ ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖` where `∂` of the pencil quotient of `t k a` vanishes, for
every `0 < r ≤ R`, every `c : ℂ` and every `z` with `‖z‖ < r`, the reading `q'` at `a` of the
pencil quotient of the pair whose second component is corrected by
`D.criticalPointCorrection k a r c (t k a)` is differentiable at `z`, and
`‖fderiv ℝ (q' - D.quotientModel k a (t k a) c) z‖ ≤ C * (k ^ (-1/2) + r ^ 2 + ‖c‖ / r)`. -/
theorem exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le_uniform
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {t : ∀ k : ℕ, M → Π y, PowerBundle P k y × PowerBundle P k y}
    (ht₀ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).1))
    (ht₁ : ∀ x : ℕ → M, D.IsAsymptoticallyHolomorphic (fun k y ↦ (t k (x k) y).2)) :
    ∃ R > 0, ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M, η / 2 ≤ ‖t k a a‖ →
      ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖ → J.delFunction (pencilQuotient k (t k a)) a = 0 →
      ∀ (r : ℝ) (c : ℂ), 0 < r → r ≤ R → ∀ z : StdSpace ι, ‖z‖ < r →
        DifferentiableAt ℝ (D.quotientReading k a fun y ↦
          ((t k a y).1, (t k a y).2 - D.criticalPointCorrection k a r c (t k a) y)) z ∧
        ‖fderiv ℝ ((D.quotientReading k a fun y ↦
            ((t k a y).1, (t k a y).2 - D.criticalPointCorrection k a r c (t k a) y)) -
              D.quotientModel k a (t k a) c) z‖ ≤
          C * ((k : ℝ) ^ (-1 / 2 : ℝ) + r ^ 2 + ‖c‖ / r) := by
  refine Filter.exists_pos_eventually_forall_of_forall_seq ?_ fun x ↦ ?_
  · intro R R' C C' _ hR hC k a h h₁ h₂ h₃ r c hr hrR z hz
    obtain ⟨hd, hb⟩ := h h₁ h₂ h₃ r c hr (hrR.trans hR) z hz
    exact ⟨hd, hb.trans (by gcongr)⟩
  · obtain ⟨R, hR, C, h⟩ :=
      (ht₀ x).exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le
        D hg hJ hα hρ₀ hη (ht₁ x)
    exact ⟨R, hR, C, h.mono fun k hk ↦ hk (x k)⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
