/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.DisjointBalls

/-!
# Zeros and smoothness of the summed pair

In Donaldson's construction of Lefschetz pencils, a uniformly transverse pair `s₀ k` is changed
on finitely many chart balls of radius `r`: at zeros of `s₀ k` both components get their
base-point corrections, and at points of the critical set `pencilCriticalSet J k (s₀ k)` one
component gets its critical-point correction (the second one where the first component carries
at least half of the norm, and the first one, through the swapped pair, otherwise). This file
shows two properties of the summed pair `s = s₀ k + ∑ i ∈ S, t i`, for `r` small and `k` large:

* its zero set is that of `s₀ k`. Off the balls the two pairs agree; on a base ball the corrected
  pair vanishes only at the centre (`RescaledUnitaryCharts.eventually_eq_zero_iff_of_mem_ball`),
  as `s₀ k` does; on a critical ball the component that the correction leaves alone does not
  vanish;
* the readings of both of its components are smooth at the centre of every chart, since those of
  `s₀ k` and of each correction are
  (`RescaledUnitaryCharts.contDiffAt_reading_basePointCorrection`
  and `RescaledUnitaryCharts.contDiffAt_reading_criticalPointCorrection`). The second
  needs no disjointness of the balls.

Both use that the uncorrected component does not vanish on a critical ball: its norm at the
centre `a` is at least `η / 2`, since `η ≤ ‖s₀ k a‖`
(`IsUniformlyTransversePair.eventually_le_norm_of_mem_pencilCriticalSet`), so its reading has
norm at least `η / 4` on a ball of fixed radius
(`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading`).

## Main results

In the namespace `SymplecticGeometry.IsUniformlyTransversePair`:

* `exists_eventually_reading_fst_ne_zero_of_mem_pencilCriticalSet` and
  `exists_eventually_reading_snd_ne_zero_of_mem_pencilCriticalSet`: at a point of the critical
  set, the reading of the component that carries at least half of the norm does not vanish on a
  ball of fixed radius. The second is the first for the swapped pair.
* `setOf_add_sum_apply_eq_zero`: the zero set of the summed pair is that of `s₀ k`.
* `contDiffAt_reading_add_sum`: the readings of the components of the summed pair are smooth.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

open RescaledUnitaryCharts

namespace IsUniformlyTransversePair

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The uncorrected component does not vanish on a critical ball.** Let `M` be closed,
Hausdorff and boundaryless, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form and `ρ₀ > 0`. Let the pair `s` have asymptotically holomorphic components and be
uniformly transverse with constant `η > 0`. There is `R > 0` such that, for `k` large, at every
point `a` of `pencilCriticalSet J k (s k)` with `‖s k a‖ ≤ 2 * ‖(s k a).1‖`, the reading of the
first component in the chart at `a` does not vanish on the open ball of radius `R`. -/
theorem exists_eventually_reading_fst_ne_zero_of_mem_pencilCriticalSet {ι : Type*} [Fintype ι]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).2)
    (hs : IsUniformlyTransversePair J α η s) :
    ∃ R > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a ∈ pencilCriticalSet J k (s k),
      ‖s k a‖ ≤ 2 * ‖(s k a).1‖ →
      ∀ w ∈ ball (0 : StdSpace ι) R, D.reading k a (fun y ↦ (s k y).1) w ≠ 0 := by
  obtain ⟨R, hR, hlow⟩ := hs₁.exists_eventually_half_le_norm_reading D hg hJ hα hρ₀ (half_pos hη)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hlow, hs.eventually_le_norm_of_mem_pencilCriticalSet D hJ hα hρ₀ hη hs₁ hs₂]
    with k hl hn a ha ha₁ w hw
  have hη₁ : η / 2 ≤ ‖(s k a).1‖ := by linarith [hn a ha]
  exact norm_pos_iff.1 ((by positivity : (0 : ℝ) < η / 2 / 2).trans_le (hl a hη₁ w hw))

/-- The form of `exists_eventually_reading_fst_ne_zero_of_mem_pencilCriticalSet` for the second
component: at every point `a` of `pencilCriticalSet J k (s k)` with `2 * ‖(s k a).1‖ < ‖s k a‖`,
the reading of the second component does not vanish on the open ball of radius `R`. -/
theorem exists_eventually_reading_snd_ne_zero_of_mem_pencilCriticalSet {ι : Type*} [Fintype ι]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).2)
    (hs : IsUniformlyTransversePair J α η s) :
    ∃ R > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a ∈ pencilCriticalSet J k (s k),
      2 * ‖(s k a).1‖ < ‖s k a‖ →
      ∀ w ∈ ball (0 : StdSpace ι) R, D.reading k a (fun y ↦ (s k y).2) w ≠ 0 := by
  obtain ⟨R, hR, h⟩ := exists_eventually_reading_fst_ne_zero_of_mem_pencilCriticalSet D hg hJ hα
    hρ₀ hη (s := fun k y ↦ (s k y).swap) hs₂ hs₁ hs.swap
  refine ⟨R, hR, ?_⟩
  filter_upwards [h] with k hk a ha ha₂
  simpa only [Prod.fst_swap] using hk a (by rwa [pencilCriticalSet_swap])
    (by simpa only [Prod.norm_swap, Prod.fst_swap] using
      Prod.norm_le_two_mul_norm_snd_of_two_mul_norm_fst_le ha₂.le)

variable (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)

/-- **The summed pair has the zeros of `s₀ k`.** Let `M` be closed, Hausdorff and boundaryless,
with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form, and `D`
rescaled unitary charts with `ι = Fin 2` and `ρ₀ > 0`. Let the pair `s₀` have asymptotically
holomorphic components and be uniformly transverse with constant `η > 0`. There is `R > 0` such
that for every `0 < r ≤ R`, for `k` large, the following holds. Let `S` be a finite set of
indices with centres `x i`, shifts `c i` and pairs `t i`, such that each `i ∈ S` is

* a zero of `s₀ k`, with `t i` the base-point corrections of both components at `x i`, or
* a point of `pencilCriticalSet J k (s₀ k)` with `‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖`, with
  `t i` subtracting from the second component its critical-point correction with shift `c i`, or
* a point of that set with `2 * ‖(s₀ k (x i)).1‖ < ‖s₀ k (x i)‖`, with `t i` subtracting from the
  first component the critical-point correction of the swapped pair with shift `c i`,

all with radius `r`, and such that the images under `(D.chart k (x i)).symm` of the closed balls
of radius `r` are pairwise disjoint. Then the summed pair `s₀ k + ∑ i ∈ S, t i` vanishes exactly
where `s₀ k` does. -/
theorem setOf_add_sum_apply_eq_zero
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ}
    (hη : 0 < η) {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (hs : IsUniformlyTransversePair J α η s₀) {κ : Type*} :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (S : Finset κ) (x : κ → M) (c : κ → ℂ)
        (t : κ → Π y, PowerBundle P k y × PowerBundle P k y),
      (∀ i ∈ S,
        (s₀ k (x i) = 0 ∧ t i = fun y ↦
          (D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).1) y,
            D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).2) y)) ∨
        (x i ∈ pencilCriticalSet J k (s₀ k) ∧ ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖ ∧
          t i = fun y ↦ (0, -D.criticalPointCorrection k (x i) r (c i) (s₀ k) y)) ∨
        (x i ∈ pencilCriticalSet J k (s₀ k) ∧ 2 * ‖(s₀ k (x i)).1‖ < ‖s₀ k (x i)‖ ∧
          t i = fun y ↦
            (-D.criticalPointCorrection k (x i) r (c i) (fun y ↦ (s₀ k y).swap) y, 0))) →
      (S : Set κ).PairwiseDisjoint (fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r) →
      {y | (s₀ k + ∑ i ∈ S, t i) y = 0} = {y | s₀ k y = 0} := by
  obtain ⟨cB, hcB, hzero⟩ := D.eventually_eq_zero_iff_of_mem_ball hg hJ hα hρ₀ hs hs₁ hs₂
  obtain ⟨R₁, hR₁, hne₁⟩ :=
    exists_eventually_reading_fst_ne_zero_of_mem_pencilCriticalSet D hg hJ hα hρ₀ hη hs₁ hs₂ hs
  obtain ⟨R₂, hR₂, hne₂⟩ :=
    exists_eventually_reading_snd_ne_zero_of_mem_pencilCriticalSet D hg hJ hα hρ₀ hη hs₁ hs₂ hs
  refine ⟨min (cB * η) (min R₁ R₂), by positivity, fun r hr hrR ↦ ?_⟩
  obtain ⟨hrB, hr₁, hr₂⟩ : r ≤ cB * η ∧ r ≤ R₁ ∧ r ≤ R₂ := by
    simpa only [le_min_iff] using hrR
  filter_upwards [hzero, hne₁, hne₂] with k hzk hn₁ hn₂ S x c t hS hd
  -- Each `t i` vanishes off the image of the open ball of radius `r`.
  have htv : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0 := by
    intro i hi y hy
    rcases hS i hi with ⟨-, hti⟩ | ⟨-, -, hti⟩ | ⟨-, -, hti⟩ <;> rw [hti]
    · simp only [D.basePointCorrection_apply_eq_zero hr _ hy, Prod.mk_zero_zero]
    · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
    · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
  ext y
  simp only [Set.mem_ofPred_eq, Pi.add_apply]
  by_cases hball : ∃ i ∈ S, y ∈ (D.chart k (x i)).symm '' ball 0 r
  swap
  · -- Off every ball the sum vanishes at `y`.
    rw [Finset.sum_apply, Finset.sum_eq_zero fun i hi ↦ htv i hi y fun h ↦ hball ⟨i, hi, h⟩,
      add_zero]
  obtain ⟨i, hi, z, hz, rfl⟩ := hball
  rw [D.sum_apply_eq_of_mem htv hd hi (Set.image_mono ball_subset_closedBall ⟨z, hz, rfl⟩)]
  rcases hS i hi with ⟨h0, hti⟩ | ⟨hx, hx₁, hti⟩ | ⟨hx, hx₂, hti⟩
  · -- A base ball: both pairs vanish there only at the centre.
    obtain ⟨h₁, h₂⟩ := hzk (x i) h0 r hrB z hz
    simp only [reading_eq_zero_iff, Pi.add_apply] at h₁ h₂
    rw [hti]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    exact h₁.trans h₂.symm
  · -- A critical ball where the first component, which is not corrected, does not vanish.
    have hne := hn₁ (x i) hx hx₁ z (ball_subset_ball hr₁ hz)
    rw [Ne, reading_eq_zero_iff] at hne
    refine iff_of_false (fun h ↦ hne ?_) fun h ↦ hne (by rw [h, Prod.fst_zero])
    simpa only [hti, Prod.fst_add, add_zero, Prod.fst_zero] using congrArg Prod.fst h
  · -- A critical ball where the second component, which is not corrected, does not vanish.
    have hne := hn₂ (x i) hx hx₂ z (ball_subset_ball hr₂ hz)
    rw [Ne, reading_eq_zero_iff] at hne
    refine iff_of_false (fun h ↦ hne ?_) fun h ↦ hne (by rw [h, Prod.snd_zero])
    simpa only [hti, Prod.snd_add, add_zero, Prod.snd_zero] using congrArg Prod.snd h

/-- **The summed pair is smooth.** With the hypotheses of
`SymplecticGeometry.IsUniformlyTransversePair.setOf_add_sum_apply_eq_zero`, there is `R > 0` such
that for every `0 < r ≤ R`, for `k` large, for every finite set `S` of indices with centres
`x i`, shifts `c i` and pairs `t i` of the three kinds listed there, the readings of both
components of the summed pair `s₀ k + ∑ i ∈ S, t i` in the chart at every point `y` are smooth
at the centre. The balls need not be disjoint. -/
theorem contDiffAt_reading_add_sum
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ}
    (hη : 0 < η) {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (hs : IsUniformlyTransversePair J α η s₀) {κ : Type*} :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (S : Finset κ) (x : κ → M) (c : κ → ℂ)
        (t : κ → Π y, PowerBundle P k y × PowerBundle P k y),
      (∀ i ∈ S,
        (s₀ k (x i) = 0 ∧ t i = fun y ↦
          (D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).1) y,
            D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).2) y)) ∨
        (x i ∈ pencilCriticalSet J k (s₀ k) ∧ ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖ ∧
          t i = fun y ↦ (0, -D.criticalPointCorrection k (x i) r (c i) (s₀ k) y)) ∨
        (x i ∈ pencilCriticalSet J k (s₀ k) ∧ 2 * ‖(s₀ k (x i)).1‖ < ‖s₀ k (x i)‖ ∧
          t i = fun y ↦
            (-D.criticalPointCorrection k (x i) r (c i) (fun y ↦ (s₀ k y).swap) y, 0))) →
      ∀ y : M, ContDiffAt ℝ ∞ (D.reading k y fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).1) 0 ∧
        ContDiffAt ℝ ∞ (D.reading k y fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).2) 0 := by
  obtain ⟨R₁, hR₁, hne₁⟩ :=
    exists_eventually_reading_fst_ne_zero_of_mem_pencilCriticalSet D hg hJ hα hρ₀ hη hs₁ hs₂ hs
  obtain ⟨R₂, hR₂, hne₂⟩ :=
    exists_eventually_reading_snd_ne_zero_of_mem_pencilCriticalSet D hg hJ hα hρ₀ hη hs₁ hs₂ hs
  refine ⟨min R₁ R₂ / 2, by positivity, fun r hr hrR ↦ ?_⟩
  have hr₁ : r < R₁ := hrR.trans_lt ((half_lt_self (by positivity)).trans_le (min_le_left _ _))
  have hr₂ : r < R₂ := hrR.trans_lt ((half_lt_self (by positivity)).trans_le (min_le_right _ _))
  filter_upwards [((D.isAsymptoticallyHolomorphic_def _).1 hs₁).1,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₂).1, hne₁, hne₂,
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt r hρ₀]
    with k h₁k h₂k hn₁ hn₂ hk hrk S x c t hS y
  -- The readings of the components of `s₀ k` are smooth on the closed ball of radius `r` of
  -- every chart.
  have hsm₁ : ∀ a, ∀ w ∈ closedBall (0 : StdSpace (Fin 2)) r,
      ContDiffAt ℝ ∞ (D.reading k a fun y ↦ (s₀ k y).1) w := fun a w hw ↦
    D.contDiffAt_reading_of_forall_contDiffAt_zero hk a (closedBall_subset_ball hrk hw)
      fun y ↦ (h₁k y).1
  have hsm₂ : ∀ a, ∀ w ∈ closedBall (0 : StdSpace (Fin 2)) r,
      ContDiffAt ℝ ∞ (D.reading k a fun y ↦ (s₀ k y).2) w := fun a w hw ↦
    D.contDiffAt_reading_of_forall_contDiffAt_zero hk a (closedBall_subset_ball hrk hw)
      fun y ↦ (h₂k y).1
  -- The reading at `y` of minus a critical-point correction at a centre where the first
  -- component of the corrected pair stays away from zero is smooth at the centre.
  have hcrit : ∀ (a : M) (c' : ℂ) (u : Π y, PowerBundle P k y × PowerBundle P k y),
      (∀ w ∈ closedBall (0 : StdSpace (Fin 2)) r,
        ContDiffAt ℝ ∞ (D.reading k a fun y ↦ (u y).1) w) →
      (∀ w ∈ closedBall (0 : StdSpace (Fin 2)) r,
        ContDiffAt ℝ ∞ (D.reading k a fun y ↦ (u y).2) w) →
      (∀ w ∈ closedBall (0 : StdSpace (Fin 2)) r, D.reading k a (fun y ↦ (u y).1) w ≠ 0) →
      ContDiffAt ℝ ∞ (D.reading k y fun y' ↦ -D.criticalPointCorrection k a r c' u y') 0 := by
    intro a c' u h₀ h₁ hne
    rw [← Pi.neg_def, reading_neg]
    exact (D.contDiffAt_reading_criticalPointCorrection hk a hr hrk c' h₀ h₁ hne y).neg
  -- The reading at `y` of each `t i` is smooth at the centre.
  have hti : ∀ i ∈ S, ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (t i y).1) 0 ∧
      ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (t i y).2) 0 := by
    intro i hi
    have h0 : ContDiffAt ℝ ∞ (D.reading k y fun _ ↦ (0 : PowerBundle P k _)) 0 := by
      rw [← Pi.zero_def, reading_zero]
      exact contDiffAt_const
    rcases hS i hi with ⟨-, hti⟩ | ⟨hx, hx₁, hti⟩ | ⟨hx, hx₂, hti⟩ <;> simp only [hti]
    · exact ⟨D.contDiffAt_reading_basePointCorrection hk (x i) hr hrk (hsm₁ (x i)) y,
        D.contDiffAt_reading_basePointCorrection hk (x i) hr hrk (hsm₂ (x i)) y⟩
    · exact ⟨h0, hcrit (x i) (c i) (s₀ k) (hsm₁ (x i)) (hsm₂ (x i))
        fun w hw ↦ hn₁ (x i) hx hx₁ w (closedBall_subset_ball hr₁ hw)⟩
    · exact ⟨hcrit (x i) (c i) (fun y ↦ (s₀ k y).swap) (hsm₂ (x i)) (hsm₁ (x i))
        (fun w hw ↦ hn₂ (x i) hx hx₂ w (closedBall_subset_ball hr₂ hw)), h0⟩
  -- Each component of the sum is the sum of the components.
  have hfst : (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).1) =
      (fun y ↦ (s₀ k y).1) + ∑ i ∈ S, fun y ↦ (t i y).1 := by
    funext y
    simp only [Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum]
  have hsnd : (fun y ↦ ((s₀ k + ∑ i ∈ S, t i) y).2) =
      (fun y ↦ (s₀ k y).2) + ∑ i ∈ S, fun y ↦ (t i y).2 := by
    funext y
    simp only [Pi.add_apply, Finset.sum_apply, Prod.snd_add, Prod.snd_sum]
  rw [hfst, hsnd, reading_add, reading_add, reading_sum, reading_sum, Finset.sum_fn,
    Finset.sum_fn]
  exact ⟨(h₁k y).1.add (ContDiffAt.sum fun i hi ↦ (hti i hi).1),
    (h₂k y).1.add (ContDiffAt.sum fun i hi ↦ (hti i hi).2)⟩

end IsUniformlyTransversePair

end SymplecticGeometry

end
