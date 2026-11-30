/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Manifold.Complex.DbarFunction
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.DisjointBalls
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.CriticalPoints

/-!
# Jet bounds on the summed change of a pair

In Donaldson's construction of Lefschetz pencils, an asymptotically holomorphic pair `s₀ k` that
is uniformly transverse is changed at once on finitely many pairwise disjoint chart balls of
radius `r`: at each zero of `s₀ k` both components get their base-point corrections, and at each
critical point of the pencil quotient one component loses its critical-point correction. This
file bounds the size of the summed change, as the assembly of the construction needs it.

## Main results

* `IsAsymptoticallyHolomorphic.exists_eventually_norm_chart_symm_le_of_eq_zero`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts`: an asymptotically holomorphic pair has
  norm at most `C * r` on the closed chart ball of radius `r ≤ 1` about each of its zeros, for
  `k` large. It follows from
  `IsAsymptoticallyHolomorphic.exists_eventually_abs_norm_chart_symm_sub_norm_le`, applied to
  each component.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_add_sum_sub_le`: for every `lam > 0`
  there are `R > 0` and `c₀ > 0` such that, for `0 < r ≤ R`, shifts `c i` with
  `‖c i‖ ≤ c₀ * r ^ 2` and `k` large, each component of the summed change has `1`-jet norm at
  most `lam` everywhere, and `2`-jet norm at most `lam` wherever `η / 4 ≤ ‖s₀ k y‖`.

The bound is proved for the first component, and the second follows by applying it to the
swapped pair. The `1`-jet bound combines
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_basePointCorrection_le`, which bounds a
base-point correction by `C * (r + k ^ (-1/2))`, and
`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le`,
which bounds a critical-point correction by `C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)`, through
`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_le_of_pairwiseDisjoint`. For the `2`-jet
bound: by the first result, the norm of `s₀ k` is below `η / 4` on the closed base balls for `r`
small. So a point `y` with `η / 4 ≤ ‖s₀ k y‖` lies outside every closed base ball, where the
base-point corrections have zero jets
(`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_eq_zero_of_notMem_image_closedBall`), and only
the critical-point corrections count there.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
-/

public section

open Metric TauCeti Bundle
open scoped Manifold ContDiff Topology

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

omit [DecidableEq ι] in
/-- **An asymptotically holomorphic pair is small near its zeros.** Let `M` be a Hausdorff
boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form and `ρ₀ > 0`, and let both components of the pair `s` be asymptotically
holomorphic. There is `C ≥ 0` such that, for `k` large, every zero `b` of `s k`, every `r ≤ 1`
and every `z` in the closed ball of radius `r`, `‖s k ((D.chart k b).symm z)‖ ≤ C * r`. -/
theorem IsAsymptoticallyHolomorphic.exists_eventually_norm_chart_symm_le_of_eq_zero [T2Space M]
    [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C ≥ 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s k b = 0 → ∀ r : ℝ, r ≤ 1 →
      ∀ z ∈ closedBall (0 : StdSpace ι) r, ‖s k ((D.chart k b).symm z)‖ ≤ C * r := by
  obtain ⟨A₁, hA₁, h₁⟩ := hs₀.exists_eventually_abs_norm_chart_symm_sub_norm_le D hg hJ hα hρ₀ 2
  obtain ⟨A₂, -, h₂⟩ := hs₁.exists_eventually_abs_norm_chart_symm_sub_norm_le D hg hJ hα hρ₀ 2
  refine ⟨max A₁ A₂, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with k h₁ h₂ b hb r hr z hz
  have hz' := mem_closedBall_zero_iff.1 hz
  have hz2 : z ∈ ball (0 : StdSpace ι) 2 := mem_ball_zero_iff.2 (by linarith)
  have e₁ := h₁ b z hz2
  have e₂ := h₂ b z hz2
  rw [show (s k b).1 = 0 by simp [hb], norm_zero, sub_zero, abs_norm] at e₁
  rw [show (s k b).2 = 0 by simp [hb], norm_zero, sub_zero, abs_norm] at e₂
  rw [Prod.norm_def]
  exact max_le (e₁.trans (mul_le_mul (le_max_left _ _) hz' (norm_nonneg _) (by positivity)))
    (e₂.trans (mul_le_mul (le_max_right _ _) hz' (norm_nonneg _) (by positivity)))

/-- The bound of `exists_jetNorm_add_sum_sub_le` for the first component: each summand is a
base-point correction of the first component at a zero, `0`, or minus the critical-point
correction of the swapped pair. -/
private theorem exists_jetNorm_sum_fst_le [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E]
    [CompactSpace M] [∀ y, Nonempty (P y)]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).2))
    (ht : IsUniformlyTransversePair J α η s₀) {κ : Type*} {lam : ℝ} (hlam : 0 < lam) :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (S : Finset κ) (x : κ → M) (c : κ → ℂ) (u : κ → Π y, PowerBundle P k y),
        (S : Set κ).PairwiseDisjoint (fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r) →
        (∀ i ∈ S, ‖c i‖ ≤ c₀ * r ^ 2) →
        (∀ i ∈ S,
          (s₀ k (x i) = 0 ∧ u i = D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).1)) ∨
          u i = 0 ∨
          ((s₀ k (x i)).2 ≠ 0 ∧ ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).2‖ ∧
            J.delFunction (pencilQuotient k fun y ↦ (s₀ k y).swap) (x i) = 0 ∧
            u i = -D.criticalPointCorrection k (x i) r (c i) (fun y ↦ (s₀ k y).swap))) →
        (∀ y, D.jetNorm k 1 (∑ i ∈ S, u i) y ≤ lam) ∧
        (∀ y, η / 4 ≤ ‖s₀ k y‖ → D.jetNorm k 2 (∑ i ∈ S, u i) y ≤ lam) := by
  obtain ⟨C₁, hC₁⟩ := D.exists_jetNorm_basePointCorrection_le hg hJ hα hρ₀ hs₀
  obtain ⟨R₂, hR₂, C₂, hC₂⟩ :=
    IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le D hg hJ hα hρ₀ hη
      (s := fun k y ↦ (s₀ k y).swap) hs₁ hs₀
  obtain ⟨A, -, hA⟩ :=
    hs₀.exists_eventually_norm_chart_symm_le_of_eq_zero D hg hJ hα hρ₀ hs₁
  set K := max 1 (max C₁ (max C₂ A))
  have hK1 : 1 ≤ K := by simp [K]
  have hC₁K : C₁ ≤ K := by simp [K]
  have hC₂K : C₂ ≤ K := by simp [K]
  have hAK : A ≤ K := by simp [K]
  refine ⟨min (min 1 (lam / (3 * K))) (min R₂ (η / (8 * K))),
    lt_min (lt_min one_pos (by positivity)) (lt_min hR₂ (by positivity)),
    lam / (3 * K), by positivity, fun r hr hrR ↦ ?_⟩
  obtain ⟨⟨hr1, hrlam⟩, hrR₂, hrη⟩ := by simpa only [le_min_iff] using hrR
  have hKr : K * r ≤ lam / 3 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * K)] at hrlam
    linarith
  have hKη : K * r ≤ η / 8 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * K)] at hrη
    linarith
  filter_upwards [hC₁, hC₂, hA,
    IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le D hJ hα hρ₀ hη
      one_pos (s := fun k y ↦ (s₀ k y).swap) hs₁ hs₀ ht.swap,
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt K (by positivity : 0 < lam * r / 3)]
    with k hC₁k hC₂k hAk hηk hk hρk hκk
  intro S x c u hdisj hc hform
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hrk : r < ρ₀ * √k := hr1.trans_lt hρk
  -- The numerical bounds on the corrections.
  have hbase : C₁ * (r + δ) ≤ lam := by
    have := mul_le_mul_of_nonneg_right hC₁K (by positivity : 0 ≤ r + δ)
    nlinarith
  have hcrit : ∀ c' : ℂ, ‖c'‖ ≤ lam / (3 * K) * r ^ 2 →
      C₂ * (r + δ / r + ‖c'‖ / r ^ 2) ≤ lam := fun c' hc' ↦ by
    have h₁ : K * (δ / r) ≤ lam / 3 := by
      rw [← mul_div_assoc, div_le_iff₀ hr]
      linarith
    have h₂ : K * (‖c'‖ / r ^ 2) ≤ lam / 3 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : K * (lam / (3 * K) * r ^ 2) = lam / 3 * r ^ 2 := by field_simp
      nlinarith
    calc C₂ * (r + δ / r + ‖c'‖ / r ^ 2) ≤ K * (r + δ / r + ‖c'‖ / r ^ 2) :=
          mul_le_mul_of_nonneg_right hC₂K (by positivity)
      _ ≤ lam := by nlinarith
  -- A point where `s₀ k` is not small lies outside every closed base ball.
  have hfar : ∀ i, s₀ k (x i) = 0 → ∀ y, η / 4 ≤ ‖s₀ k y‖ →
      y ∉ (D.chart k (x i)).symm '' closedBall 0 r := by
    rintro i hi y hy ⟨z, hz, rfl⟩
    have := (hAk (x i) hi r hr1 z hz).trans (mul_le_mul_of_nonneg_right hAK hr.le)
    linarith
  -- The bounds on each summand.
  have hu : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, u i y = 0 := by
    intro i hi y hy
    rcases hform i hi with ⟨-, h⟩ | h | ⟨-, -, -, h⟩
    · rw [h]
      exact D.basePointCorrection_apply_eq_zero hr _ hy
    · simp [h]
    · rw [h, Pi.neg_apply, neg_eq_zero]
      exact D.criticalPointCorrection_apply_eq_zero hr _ _ hy
  have hj : ∀ i ∈ S, ∀ y, D.jetNorm k 1 (u i) y ≤ lam ∧
      (η / 4 ≤ ‖s₀ k y‖ → D.jetNorm k 2 (u i) y ≤ lam) := by
    intro i hi y
    rcases hform i hi with ⟨hb, h⟩ | h | ⟨h₀, h₁, h₂, h⟩ <;>
      simp only [h, jetNorm_neg, jetNorm_zero_fun]
    · exact ⟨(hC₁k (x i) (by simp [hb]) r hr hr1 y).trans hbase,
        fun hy ↦ (D.jetNorm_eq_zero_of_notMem_image_closedBall hk 2 hrk
          (fun y hy ↦ D.basePointCorrection_apply_eq_zero hr _ hy)
          (hfar i hb y hy)).trans_le hlam.le⟩
    · exact ⟨hlam.le, fun _ ↦ hlam.le⟩
    · rw [← Prod.norm_swap] at h₁
      have ha := hηk _ h₀ h₁
        (J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero h₂ 1)
      have hn : ∀ n ≤ 2, D.jetNorm k n
          (D.criticalPointCorrection k (x i) r (c i) fun y ↦ (s₀ k y).swap) y ≤ lam :=
        fun n hn ↦ (D.jetNorm_mono k _ y hn).trans
          ((hC₂k _ (by linarith) h₁ h₂ r (c i) hr hrR₂ y).trans (hcrit _ (hc i hi)))
      exact ⟨hn 1 (by norm_num), fun _ ↦ hn 2 le_rfl⟩
  exact ⟨fun y ↦ D.jetNorm_sum_le_of_pairwiseDisjoint hk 1 hrk hu hdisj hlam.le
      fun i hi ↦ (hj i hi y).1,
    fun y hy ↦ D.jetNorm_sum_le_of_pairwiseDisjoint hk 2 hrk hu hdisj hlam.le
      fun i hi ↦ (hj i hi y).2 hy⟩

/-- **Jet bounds on the summed change of a pair.** Let `M` be a compact Hausdorff boundaryless
manifold, modelled on a finite-dimensional space, with the continuous metric
`g(v, w) = σ(v, J w)` of a compatible pair, let `P` have nonempty fibres, `α` be a connection
form and `ρ₀ > 0`, and let `s₀` be a pair of asymptotically holomorphic sequences that is
uniformly transverse with constant `η > 0`. For every `lam > 0` there are `R > 0` and `c₀ > 0`
such that, for `0 < r ≤ R` and `k` large, the following holds for every finite family of centres
`x i`, `i ∈ S`, whose closed chart balls of radius `r` are pairwise disjoint, every family of
shifts `c i` with `‖c i‖ ≤ c₀ * r ^ 2`, and every family of pairs `t i` each of which is
* the pair of base-point corrections of the two components of `s₀ k` at a zero `x i` of `s₀ k`,
* or `(0, -D.criticalPointCorrection k (x i) r (c i) (s₀ k))`, at a point `x i` with
  `(s₀ k (x i)).1 ≠ 0` and `‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖` where `∂` of the pencil
  quotient of `s₀ k` vanishes,
* or the same with the components exchanged, for the swapped pair.

Each component of the change `(s₀ k + ∑ i ∈ S, t i) - s₀ k` has `1`-jet norm at most `lam` at
every point, and `2`-jet norm at most `lam` at every point `y` with `η / 4 ≤ ‖s₀ k y‖`. -/
theorem exists_jetNorm_add_sum_sub_le [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E]
    [CompactSpace M] [∀ y, Nonempty (P y)]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).2))
    (ht : IsUniformlyTransversePair J α η s₀) {κ : Type*} {lam : ℝ} (hlam : 0 < lam) :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (S : Finset κ) (x : κ → M) (c : κ → ℂ)
        (t : κ → Π y, PowerBundle P k y × PowerBundle P k y),
        (S : Set κ).PairwiseDisjoint (fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r) →
        (∀ i ∈ S, ‖c i‖ ≤ c₀ * r ^ 2) →
        (∀ i ∈ S,
          (s₀ k (x i) = 0 ∧
            t i = fun y ↦ (D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).1) y,
              D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).2) y)) ∨
          ((s₀ k (x i)).1 ≠ 0 ∧ ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖ ∧
            J.delFunction (pencilQuotient k (s₀ k)) (x i) = 0 ∧
            t i = fun y ↦ (0, -D.criticalPointCorrection k (x i) r (c i) (s₀ k) y)) ∨
          ((s₀ k (x i)).2 ≠ 0 ∧ ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).2‖ ∧
            J.delFunction (pencilQuotient k fun y ↦ (s₀ k y).swap) (x i) = 0 ∧
            t i = fun y ↦
              (-D.criticalPointCorrection k (x i) r (c i) (fun y ↦ (s₀ k y).swap) y, 0))) →
        (∀ y, D.jetNorm k 1 (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).1 - (s₀ k y).1) y ≤ lam ∧
          D.jetNorm k 1 (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).2 - (s₀ k y).2) y ≤ lam) ∧
        (∀ y, η / 4 ≤ ‖s₀ k y‖ →
          D.jetNorm k 2 (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).1 - (s₀ k y).1) y ≤ lam ∧
          D.jetNorm k 2 (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).2 - (s₀ k y).2) y ≤ lam) := by
  obtain ⟨R₁, hR₁, c₁, hc₁, h₁⟩ := D.exists_jetNorm_sum_fst_le hg hJ hα hρ₀ hη hs₀ hs₁ ht
    (κ := κ) hlam
  obtain ⟨R₂, hR₂, c₂, hc₂, h₂⟩ := D.exists_jetNorm_sum_fst_le hg hJ hα hρ₀ hη
    (s₀ := fun k y ↦ (s₀ k y).swap) hs₁ hs₀ ht.swap (κ := κ) hlam
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, min c₁ c₂, lt_min hc₁ hc₂, fun r hr hrR ↦ ?_⟩
  obtain ⟨hrR₁, hrR₂⟩ := by simpa only [le_min_iff] using hrR
  filter_upwards [h₁ r hr hrR₁, h₂ r hr hrR₂] with k h₁ h₂
  intro S x c t hdisj hc hform
  have hc₁' : ∀ i ∈ S, ‖c i‖ ≤ c₁ * r ^ 2 := fun i hi ↦
    (hc i hi).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hc₂' : ∀ i ∈ S, ‖c i‖ ≤ c₂ * r ^ 2 := fun i hi ↦
    (hc i hi).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  -- Each component of the change is the sum of that component of the summands.
  have he₁ : (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).1 - (s₀ k y).1) =
      ∑ i ∈ S, fun y ↦ (t i y).1 := by
    funext y
    simp [Finset.sum_apply, Prod.fst_sum]
  have he₂ : (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).2 - (s₀ k y).2) =
      ∑ i ∈ S, fun y ↦ (t i y).2 := by
    funext y
    simp [Finset.sum_apply, Prod.snd_sum]
  -- The first component is bounded through `s₀`, the second through the swapped pair.
  obtain ⟨hb₁, hb₁'⟩ := h₁ S x c (fun i y ↦ (t i y).1) hdisj hc₁' fun i hi ↦ by
    rcases hform i hi with ⟨hb, h⟩ | ⟨-, -, -, h⟩ | ⟨h₀, h₁, h₂, h⟩
    · exact .inl ⟨hb, by rw [h]⟩
    · exact .inr (.inl (by funext y; simp [h]))
    · exact .inr (.inr ⟨h₀, h₁, h₂, by funext y; simp [h]⟩)
  obtain ⟨hb₂, hb₂'⟩ := h₂ S x c (fun i y ↦ (t i y).2) hdisj hc₂' fun i hi ↦ by
    rcases hform i hi with ⟨hb, h⟩ | ⟨h₀, h₁, h₂, h⟩ | ⟨-, -, -, h⟩
    · exact .inl ⟨by simp [hb], by funext y; simp [h]⟩
    · exact .inr (.inr ⟨h₀, by simpa [Prod.norm_swap] using h₁, by simpa using h₂,
        by funext y; simp [h]⟩)
    · exact .inr (.inl (by funext y; simp [h]))
  rw [he₁, he₂]
  exact ⟨fun y ↦ ⟨hb₁ y, hb₂ y⟩,
    fun y hy ↦ ⟨hb₁' y hy, hb₂' y (by rwa [Prod.norm_swap])⟩⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
