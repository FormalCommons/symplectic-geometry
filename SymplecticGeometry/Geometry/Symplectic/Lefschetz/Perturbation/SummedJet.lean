/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint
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

* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_add_sum_sub_le`: for every `lam > 0`
  there are `R > 0` and `c₀ > 0` such that, for `0 < r ≤ R`, shifts `c i` with
  `‖c i‖ ≤ c₀ * r ^ 2` and `k` large, each component of the summed change has `1`-jet norm at
  most `lam` everywhere, and `2`-jet norm at most `lam` wherever `η / 4 ≤ ‖s₀ k y‖`.

The `1`-jet bound combines
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_basePointCorrection_le`, which bounds a
base-point correction by `C * (r + k ^ (-1/2))`, and
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_criticalPointCorrection_le`, which bounds
a critical-point correction by `C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)`, through
`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_le_of_pairwiseDisjoint`. For the `2`-jet
bound, a point `y` with `η / 4 ≤ ‖s₀ k y‖` is at rescaled distance bounded below from the zeros of
`s₀ k`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_eventually_le_rescaledDist_of_le_norm_prod`),
so for `r` small it lies outside every closed base ball, and the base-point corrections vanish
near it.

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

/-- **Jet bounds on the summed change of a pair.** Let `M` be a Hausdorff boundaryless manifold
with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form and `ρ₀ > 0`,
and let `s₀` be a pair of asymptotically holomorphic sequences that is uniformly transverse with
constant `η > 0`. For every `lam > 0` there are `R > 0` and `c₀ > 0` such that, for
`0 < r ≤ R` and `k` large, the following holds for every finite family of centres `x i`,
`i ∈ S`, whose closed chart balls of radius `r` are pairwise disjoint, every family of shifts
`c i` with `‖c i‖ ≤ c₀ * r ^ 2`, and every family of pairs `t i` each of which is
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
  obtain ⟨C₁, hC₁⟩ := D.exists_jetNorm_basePointCorrection_le hg hJ hα hρ₀ hs₀
  obtain ⟨C₂, hC₂⟩ := D.exists_jetNorm_basePointCorrection_le hg hJ hα hρ₀ hs₁
  obtain ⟨R₁, hR₁, C₃, hC₃⟩ :=
    IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le D hg hJ hα hρ₀ hη
      hs₀ hs₁
  obtain ⟨R₂, hR₂, C₄, hC₄⟩ :=
    IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le D hg hJ hα hρ₀ hη
      (s := fun k y ↦ (s₀ k y).swap) hs₁ hs₀
  obtain ⟨A₁, -, hA₁k⟩ := IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀
    hs₀ 2 1
  obtain ⟨A₂, -, hA₂k⟩ := IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀
    hs₁ 2 1
  set K := max 1 (max (max (max C₁ C₂) (max C₃ C₄)) (max A₁ A₂))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKC : max (max C₁ C₂) (max C₃ C₄) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKA : max A₁ A₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hC₁K : C₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hKC)
  have hC₂K : C₂ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hKC)
  have hC₃K : C₃ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hKC)
  have hC₄K : C₄ ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hKC)
  have hA₁K : A₁ ≤ K := (le_max_left _ _).trans hKA
  have hA₂K : A₂ ≤ K := (le_max_right _ _).trans hKA
  refine ⟨min (min 1 (lam / (3 * K))) (min (min R₁ R₂) (η / (8 * K))),
    lt_min (lt_min one_pos (by positivity)) (lt_min (lt_min hR₁ hR₂) (by positivity)),
    lam / (3 * K), by positivity, fun r hr hrR ↦ ?_⟩
  have hr1 : r ≤ 1 := hrR.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrlam : r ≤ lam / (3 * K) := hrR.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrR₁ : r ≤ R₁ :=
    hrR.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrR₂ : r ≤ R₂ :=
    hrR.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrη : r ≤ η / (8 * K) := hrR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKr : K * r ≤ lam / 3 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * K)] at hrlam
    linarith
  have hKη : K * r ≤ η / 8 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * K)] at hrη
    linarith
  filter_upwards [hC₁, hC₂, hC₃, hC₄, hA₁k, hA₂k,
    IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le D hJ hα hρ₀ hη
      one_pos hs₀ hs₁ ht,
    IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le D hJ hα hρ₀ hη
      one_pos (s := fun k y ↦ (s₀ k y).swap) hs₁ hs₀ ht.swap,
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt K (by positivity : 0 < lam * r / 3)]
    with k hC₁k hC₂k hC₃k hC₄k hA₁k hA₂k hη₁ hη₂ hk hρk hκk
  intro S x c t hdisj hc hform
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hrk : r < ρ₀ * √k := hr1.trans_lt hρk
  -- The numerical bounds on the corrections.
  have hbase : ∀ C ≤ K, C * (r + δ) ≤ lam := fun C hC ↦ by
    have := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ r + δ)
    nlinarith
  have hcrit : ∀ C ≤ K, ∀ c' : ℂ, ‖c'‖ ≤ lam / (3 * K) * r ^ 2 →
      C * (r + δ / r + ‖c'‖ / r ^ 2) ≤ lam := fun C hC c' hc' ↦ by
    have h₁ : K * (δ / r) ≤ lam / 3 := by
      rw [← mul_div_assoc, div_le_iff₀ hr]
      linarith
    have h₂ : K * (‖c'‖ / r ^ 2) ≤ lam / 3 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : K * (lam / (3 * K) * r ^ 2) = lam / 3 * r ^ 2 := by field_simp
      nlinarith
    calc C * (r + δ / r + ‖c'‖ / r ^ 2) ≤ K * (r + δ / r + ‖c'‖ / r ^ 2) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ lam := by nlinarith
  have hcrit₁ : ∀ a, (s₀ k a).1 ≠ 0 → ‖s₀ k a‖ ≤ 2 * ‖(s₀ k a).1‖ →
      J.delFunction (pencilQuotient k (s₀ k)) a = 0 → ∀ c' : ℂ,
      ‖c'‖ ≤ lam / (3 * K) * r ^ 2 → ∀ n ≤ 2, ∀ y,
      D.jetNorm k n (D.criticalPointCorrection k a r c' (s₀ k)) y ≤ lam := by
    intro a h₀ h₁ h₂ c' hc' n hn y
    have ha := hη₁ a h₀ h₁ (J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero h₂ 1)
    exact (D.jetNorm_mono k _ y hn).trans
      ((hC₃k a (by linarith) h₁ h₂ r c' hr hrR₁ y).trans (hcrit C₃ hC₃K c' hc'))
  have hcrit₂ : ∀ a, (s₀ k a).2 ≠ 0 → ‖s₀ k a‖ ≤ 2 * ‖(s₀ k a).2‖ →
      J.delFunction (pencilQuotient k fun y ↦ (s₀ k y).swap) a = 0 → ∀ c' : ℂ,
      ‖c'‖ ≤ lam / (3 * K) * r ^ 2 → ∀ n ≤ 2, ∀ y,
      D.jetNorm k n (D.criticalPointCorrection k a r c' fun y ↦ (s₀ k y).swap) y ≤ lam := by
    intro a h₀ h₁ h₂ c' hc' n hn y
    rw [← Prod.norm_swap] at h₁
    have ha := hη₂ a h₀ h₁
      (J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero h₂ 1)
    exact (D.jetNorm_mono k _ y hn).trans
      ((hC₄k a (by linarith) h₁ h₂ r c' hr hrR₂ y).trans (hcrit C₄ hC₄K c' hc'))
  -- A point where `s₀ k` is not small lies outside every closed base ball, by the mean value
  -- inequality for the readings of the components at the base point.
  have hsmall : ∀ (u : Π y, PowerBundle P k y) (A : ℝ), A ≤ K →
      (∀ (b : M), ∀ z ∈ ball (0 : StdSpace ι) 2, ContDiffAt ℝ ∞ (D.reading k b u) z ∧
        jetNormAt ℝ 1 (D.reading k b u) z ≤ A) →
      ∀ b, u b = 0 → ∀ z ∈ closedBall (0 : StdSpace ι) r, ‖u ((D.chart k b).symm z)‖ ≤ K * r := by
    intro u A hAK hu b hb z hz
    have h := (convex_ball (0 : StdSpace ι) 2).norm_image_sub_le_of_jetNormAt_le le_rfl
      (fun w hw ↦ (hu b w hw).1.differentiableAt (by simp)) (fun w hw ↦ (hu b w hw).2)
      (mem_ball_self two_pos) (closedBall_subset_ball (by linarith) hz)
    have h0 : D.reading k b u 0 = 0 := by rwa [reading_eq_zero_iff, D.chart_symm_zero hk]
    rw [h0, sub_zero, sub_zero] at h
    rw [← D.norm_reading]
    exact h.trans (mul_le_mul hAK (mem_closedBall_zero_iff.1 hz) (norm_nonneg _) hK0.le)
  have hfar : ∀ i, s₀ k (x i) = 0 → ∀ y, η / 4 ≤ ‖s₀ k y‖ →
      y ∉ (D.chart k (x i)).symm '' closedBall 0 r := by
    rintro i hi y hy ⟨z, hz, rfl⟩
    have h₁ := hsmall _ A₁ hA₁K (fun b w hw ↦ ⟨(hA₁k b w hw).1, (hA₁k b w hw).2.2.1⟩) (x i)
      (congrArg Prod.fst hi) z hz
    have h₂ := hsmall _ A₂ hA₂K (fun b w hw ↦ ⟨(hA₂k b w hw).1, (hA₂k b w hw).2.2.1⟩) (x i)
      (congrArg Prod.snd hi) z hz
    have : ‖s₀ k ((D.chart k (x i)).symm z)‖ ≤ K * r := by
      rw [Prod.norm_def]
      exact max_le h₁ h₂
    linarith
  -- A section vanishing off a ball has vanishing jets outside the closed ball.
  have hzero : ∀ i (u : Π y, PowerBundle P k y),
      (∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, u y = 0) → ∀ n y,
      y ∉ (D.chart k (x i)).symm '' closedBall 0 r → D.jetNorm k n u y = 0 := by
    intro i u hu n y hy
    have h : ∀ᶠ y' in 𝓝 y, u y' = (0 : Π y, PowerBundle P k y) y' := by
      filter_upwards [(D.isClosed_chart_symm_image_closedBall hk (x i) hrk).isOpen_compl.mem_nhds
        hy] with y' hy'
      exact hu y' fun h ↦ hy' (Set.image_mono ball_subset_closedBall h)
    rw [D.jetNorm_congr_of_eventuallyEq hk n h, jetNorm_zero_fun]
  -- The bounds on each summand.
  have hu₁ : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, (t i y).1 = 0 := by
    intro i hi y hy
    rcases hform i hi with ⟨-, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · simp only [h]
      exact D.basePointCorrection_apply_eq_zero hr _ hy
    · simp only [h]
    · simp only [h, neg_eq_zero]
      exact D.criticalPointCorrection_apply_eq_zero hr _ _ hy
  have hu₂ : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, (t i y).2 = 0 := by
    intro i hi y hy
    rcases hform i hi with ⟨-, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · simp only [h]
      exact D.basePointCorrection_apply_eq_zero hr _ hy
    · simp only [h, neg_eq_zero]
      exact D.criticalPointCorrection_apply_eq_zero hr _ _ hy
    · simp only [h]
  have hj₁ : ∀ i ∈ S, ∀ y, D.jetNorm k 1 (fun y ↦ (t i y).1) y ≤ lam ∧
      (η / 4 ≤ ‖s₀ k y‖ → D.jetNorm k 2 (fun y ↦ (t i y).1) y ≤ lam) := by
    intro i hi y
    rcases hform i hi with ⟨hb, h⟩ | ⟨-, -, -, h⟩ | ⟨h₀, h₁, h₂, h⟩ <;> simp only [h]
    · exact ⟨(hC₁k (x i) (congrArg Prod.fst hb) r hr hr1 y).trans (hbase C₁ hC₁K),
        fun hy ↦ (hzero i _ (fun y hy ↦ D.basePointCorrection_apply_eq_zero hr _ hy) 2 y
          (hfar i hb y hy)).trans_le hlam.le⟩
    · exact ⟨(D.jetNorm_zero_fun k 1 y).trans_le hlam.le,
        fun _ ↦ (D.jetNorm_zero_fun k 2 y).trans_le hlam.le⟩
    · exact ⟨(D.jetNorm_neg k 1 _ y).trans_le (hcrit₂ _ h₀ h₁ h₂ _ (hc i hi) 1 (by norm_num) y),
        fun _ ↦ (D.jetNorm_neg k 2 _ y).trans_le (hcrit₂ _ h₀ h₁ h₂ _ (hc i hi) 2 le_rfl y)⟩
  have hj₂ : ∀ i ∈ S, ∀ y, D.jetNorm k 1 (fun y ↦ (t i y).2) y ≤ lam ∧
      (η / 4 ≤ ‖s₀ k y‖ → D.jetNorm k 2 (fun y ↦ (t i y).2) y ≤ lam) := by
    intro i hi y
    rcases hform i hi with ⟨hb, h⟩ | ⟨h₀, h₁, h₂, h⟩ | ⟨-, -, -, h⟩ <;> simp only [h]
    · exact ⟨(hC₂k (x i) (congrArg Prod.snd hb) r hr hr1 y).trans (hbase C₂ hC₂K),
        fun hy ↦ (hzero i _ (fun y hy ↦ D.basePointCorrection_apply_eq_zero hr _ hy) 2 y
          (hfar i hb y hy)).trans_le hlam.le⟩
    · exact ⟨(D.jetNorm_neg k 1 _ y).trans_le (hcrit₁ _ h₀ h₁ h₂ _ (hc i hi) 1 (by norm_num) y),
        fun _ ↦ (D.jetNorm_neg k 2 _ y).trans_le (hcrit₁ _ h₀ h₁ h₂ _ (hc i hi) 2 le_rfl y)⟩
    · exact ⟨(D.jetNorm_zero_fun k 1 y).trans_le hlam.le,
        fun _ ↦ (D.jetNorm_zero_fun k 2 y).trans_le hlam.le⟩
  -- The change is the sum of the summands, and the bounds pass to the sum.
  have he₁ : (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).1 - (s₀ k y).1) =
      ∑ i ∈ S, fun y ↦ (t i y).1 := by
    funext y
    simp [Finset.sum_apply, Prod.fst_sum]
  have he₂ : (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).2 - (s₀ k y).2) =
      ∑ i ∈ S, fun y ↦ (t i y).2 := by
    funext y
    simp [Finset.sum_apply, Prod.snd_sum]
  rw [he₁, he₂]
  exact ⟨fun y ↦ ⟨D.jetNorm_sum_le_of_pairwiseDisjoint hk 1 hrk hu₁ hdisj hlam.le
      fun i hi ↦ (hj₁ i hi y).1, D.jetNorm_sum_le_of_pairwiseDisjoint hk 1 hrk hu₂ hdisj hlam.le
      fun i hi ↦ (hj₂ i hi y).1⟩,
    fun y hy ↦ ⟨D.jetNorm_sum_le_of_pairwiseDisjoint hk 2 hrk hu₁ hdisj hlam.le
      fun i hi ↦ (hj₁ i hi y).2 hy, D.jetNorm_sum_le_of_pairwiseDisjoint hk 2 hrk hu₂ hdisj
      hlam.le fun i hi ↦ (hj₂ i hi y).2 hy⟩⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
