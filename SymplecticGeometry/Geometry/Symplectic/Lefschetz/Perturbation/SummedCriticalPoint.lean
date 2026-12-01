/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
public import TauCeti.Geometry.Manifold.Projectivization.ProjectiveLine
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Manifold.Complex.DbarFunction
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedPair
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedZeros

/-!
# Lefschetz charts of the summed pair at the critical centres

In Donaldson's construction of Lefschetz pencils, a uniformly transverse pair `s₀ k` is changed
on finitely many disjoint chart balls of radius `r`: at zeros of `s₀ k` both components get their
base-point corrections, and at each point `x i` of the critical set
`pencilCriticalSet J k (s₀ k)` one component gets its critical-point correction with shift `c i`
(the second one where the first component carries at least half of the norm, and the first one,
through the swapped pair, otherwise). This file shows that, for `r` small and `k` large, the
pencil map of the summed pair `s = s₀ k + ∑ i ∈ S, t i` has a Lefschetz chart at each critical
centre `x i`, for every almost complex structure `J'` that the chart at `x i` pushes forward to
`J₀` near the centre, and that its value there is `ProjectiveLine.affineParam j (q 0 + c i)`,
for `j` the index of the affine chart and `q` the reading at `x i` of the pencil quotient of
`s₀ k`, or of its swap.

The proof checks the hypotheses of
`RescaledUnitaryCharts.isLefschetzChart_add_sum_criticalPointCorrection` and of its `_swap`
form (`Perturbation/SummedPair.lean`):

* the reading of the uncorrected component does not vanish on the closed ball of radius `r / 2`
  (`IsUniformlyTransversePair.exists_eventually_reading_fst_ne_zero_of_mem_pencilCriticalSet`
  and its `snd` form);
* the quadratic model at `x i` is the quadric after a linear change of coordinates
  (`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_linearEquiv_quotientModel_eq`),
  since `∂` of the pencil quotient vanishes at a critical point, so that the complex-linear part
  of the derivative of its reading is bounded below
  (`RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel.`
  `eventually_mul_norm_le_norm_complexLinearPart`).

## Main results

* `IsUniformlyTransverseQuotientDel.exists_isLefschetzChart_add_sum_of_mem_pencilCriticalSet`,
  in the namespace `SymplecticGeometry.RescaledUnitaryCharts`: the statement above.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace IsUniformlyTransverseQuotientDel

/-- **Lefschetz charts of the summed pair at the critical centres.** Let `M` be closed, Hausdorff
and boundaryless, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection
form, and `D` rescaled unitary charts with `ι = Fin 2` and `ρ₀ > 0`. Let the pair `s₀` have
asymptotically holomorphic components, be uniformly transverse with constant `η > 0`, and be
uniformly transverse in the sense of `∂` of the pencil quotient with constants `η` and `η' > 0`.
There is `R > 0` such that for every `0 < r ≤ R`, for `k` large, the following holds. Let `S` be
a finite set of indices with centres `x i`, shifts `c i` and pairs `t i`, such that each `i ∈ S`
is

* a zero of `s₀ k`, with `t i` the base-point corrections of both components at `x i`, or
* a point of `pencilCriticalSet J k (s₀ k)` with `‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖`, with
  `t i` subtracting from the second component its critical-point correction with shift `c i`, or
* a point of that set with `2 * ‖(s₀ k (x i)).1‖ < ‖s₀ k (x i)‖`, with `t i` subtracting from the
  first component the critical-point correction of the swapped pair with shift `c i`,

all with radius `r`, and such that the images under `(D.chart k (x i)).symm` of the closed balls
of radius `r` are pairwise disjoint. Let `i ∈ S` with `x i` in `pencilCriticalSet J k (s₀ k)`,
and let `J'` be an almost complex structure that `D.chart k (x i)` pushes forward to `J₀` on the
ball of radius `r / 4`. Write `π` for the pencil map of `s₀ k + ∑ j ∈ S, t j`. Then

* if `‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖`, `π` has a Lefschetz chart at `x i` for `J'` and the
  affine chart of index `0`, and `π (x i) = ProjectiveLine.affineParam 0 (q 0 + c i)` for `q`
  the reading at `x i` of the pencil quotient of `s₀ k`;
* otherwise `π` has a Lefschetz chart at `x i` for `J'` and the affine chart of index `1`, and
  `π (x i) = ProjectiveLine.affineParam 1 (q 0 + c i)` for `q` the reading at `x i` of the
  pencil quotient of the swapped pair `fun y ↦ (s₀ k y).swap`. -/
theorem exists_isLefschetzChart_add_sum_of_mem_pencilCriticalSet
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (hs : IsUniformlyTransversePair J α η s₀) (ht : D.IsUniformlyTransverseQuotientDel η η' s₀)
    {κ : Type*} :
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
      ∀ i ∈ S, x i ∈ pencilCriticalSet J k (s₀ k) → ∀ J' : SmoothAlmostComplexStructure I M,
        (∀ z ∈ ball 0 (r / 4),
          J'.chartPushforward (D.chart k (x i)).toOpenPartialHomeomorph z =
            stdComplexStructureCLM (Fin 2)) →
        (‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖ →
          (∃ φ, IsLefschetzChart J' (pencilMap k (s₀ k + ∑ j ∈ S, t j)) (x i) φ 0) ∧
            pencilMap k (s₀ k + ∑ j ∈ S, t j) (x i) =
              ProjectiveLine.affineParam 0 (D.quotientReading k (x i) (s₀ k) 0 + c i)) ∧
        (2 * ‖(s₀ k (x i)).1‖ < ‖s₀ k (x i)‖ →
          (∃ φ, IsLefschetzChart J' (pencilMap k (s₀ k + ∑ j ∈ S, t j)) (x i) φ 1) ∧
            pencilMap k (s₀ k + ∑ j ∈ S, t j) (x i) =
              ProjectiveLine.affineParam 1
                (D.quotientReading k (x i) (fun y ↦ (s₀ k y).swap) 0 + c i)) := by
  have ht' : D.IsUniformlyTransverseQuotientDel η η' fun k y ↦ (s₀ k y).swap :=
    D.isUniformlyTransverseQuotientDel_swap.2 ht
  obtain ⟨R₁, hR₁, hne₁⟩ :=
    IsUniformlyTransversePair.exists_eventually_reading_fst_ne_zero_of_mem_pencilCriticalSet D hg
      hJ hα hρ₀ hη hs₁ hs₂ hs
  obtain ⟨R₂, hR₂, hne₂⟩ :=
    IsUniformlyTransversePair.exists_eventually_reading_snd_ne_zero_of_mem_pencilCriticalSet D hg
      hJ hα hρ₀ hη hs₁ hs₂ hs
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun r hr hrR ↦ ?_⟩
  have hr₁ : r / 2 < R₁ := (half_lt_self hr).trans_le (hrR.trans (min_le_left _ _))
  have hr₂ : r / 2 < R₂ := (half_lt_self hr).trans_le (hrR.trans (min_le_right _ _))
  filter_upwards [hne₁, hne₂,
    hs.eventually_le_norm_of_mem_pencilCriticalSet D hJ hα hρ₀ hη hs₁ hs₂,
    IsAsymptoticallyHolomorphic.exists_linearEquiv_quotientModel_eq D hρ₀ hη hη' hs₁ hs₂,
    IsAsymptoticallyHolomorphic.exists_linearEquiv_quotientModel_eq D hρ₀ hη hη'
      (s := fun k y ↦ (s₀ k y).swap) hs₂ hs₁,
    eventually_mul_norm_le_norm_complexLinearPart D hg hη hη' one_pos hs₁ hs₂ ht,
    eventually_mul_norm_le_norm_complexLinearPart D hg hη hη' one_pos
      (s := fun k y ↦ (s₀ k y).swap) hs₂ hs₁ ht',
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt (r / 2) hρ₀]
    with k hn₁ hn₂ hnorm hA₁ hA₂ hL₁ hL₂ hk hrk S x c t hS hd i hi hx J' hJ'
  -- Each `t j` vanishes off the image of the open ball of radius `r`.
  have htv : ∀ j ∈ S, ∀ y ∉ (D.chart k (x j)).symm '' ball 0 r, t j y = 0 := by
    intro j hj y hy
    rcases hS j hj with ⟨-, htj⟩ | ⟨-, -, htj⟩ | ⟨-, -, htj⟩ <;> rw [htj]
    · simp only [D.basePointCorrection_apply_eq_zero hr _ hy, Prod.mk_zero_zero]
    · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
    · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
  have hηx : η ≤ ‖s₀ k (x i)‖ := hnorm _ hx
  have hηx' : η / 2 ≤ ‖s₀ k (x i)‖ := by linarith
  have hsx : s₀ k (x i) ≠ 0 := norm_pos_iff.1 (hη.trans_le hηx)
  refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
  · -- The first component carries at least half of the norm: the second one is corrected.
    have hti : t i = fun y ↦ (0, -D.criticalPointCorrection k (x i) r (c i) (s₀ k) y) := by
      rcases hS i hi with ⟨h0, -⟩ | ⟨-, -, hti⟩ | ⟨-, hx₂, -⟩
      · exact absurd h0 hsx
      · exact hti
      · exact absurd hx₁ (not_le.2 hx₂)
    have hdel := delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet hx
      (Prod.fst_ne_zero_of_norm_le_mul_norm_fst hsx hx₁)
    obtain ⟨A, hA⟩ := hA₁ (x i) hηx' hx₁ (hL₁ (x i) hηx hx₁
      (J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero hdel 1))
    obtain ⟨h₁, h₂⟩ := D.isLefschetzChart_add_sum_criticalPointCorrection (s₀ k) hk hr hrk htv hd
      hi (c i) hti (fun z hz ↦ hn₁ _ hx hx₁ z (closedBall_subset_ball hr₁ hz)) (hA (c i)) hJ'
    refine ⟨⟨_, h₁⟩, ?_⟩
    rw [← h₂, ProjectiveLine.affineParam_affineChart (h₁.source_subset h₁.mem_source)]
  · -- The second component carries more than half of the norm: the first one is corrected.
    have hti : t i = fun y ↦
        (-D.criticalPointCorrection k (x i) r (c i) (fun y ↦ (s₀ k y).swap) y, 0) := by
      rcases hS i hi with ⟨h0, -⟩ | ⟨-, hx₁, -⟩ | ⟨-, -, hti⟩
      · exact absurd h0 hsx
      · exact absurd hx₁ (not_le.2 hx₂)
      · exact hti
    have hx₂' : ‖(s₀ k (x i)).swap‖ ≤ 2 * ‖((s₀ k (x i)).swap).1‖ := by
      simpa only [Prod.norm_swap, Prod.fst_swap] using
        Prod.norm_le_two_mul_norm_snd_of_two_mul_norm_fst_le hx₂.le
    have hsx' : (s₀ k (x i)).swap ≠ 0 :=
      norm_pos_iff.1 (by rw [Prod.norm_swap]; exact hη.trans_le hηx)
    have hdel := delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet
      (J := J) (s := fun y ↦ (s₀ k y).swap) (by rwa [pencilCriticalSet_swap])
      (Prod.fst_ne_zero_of_norm_le_mul_norm_fst hsx' hx₂')
    have hηs : η ≤ ‖(s₀ k (x i)).swap‖ := by rwa [Prod.norm_swap]
    obtain ⟨A, hA⟩ := hA₂ (x i) (by rw [Prod.norm_swap]; exact hηx') hx₂'
      (hL₂ (x i) hηs hx₂'
        (J.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero hdel 1))
    obtain ⟨h₁, h₂⟩ := D.isLefschetzChart_add_sum_criticalPointCorrection_swap (s₀ k) hk hr hrk
      htv hd hi (c i) hti (fun z hz ↦ hn₂ _ hx hx₂ z (closedBall_subset_ball hr₂ hz)) (hA (c i))
      hJ'
    refine ⟨⟨_, h₁⟩, ?_⟩
    rw [← h₂, ProjectiveLine.affineParam_affineChart (h₁.source_subset h₁.mem_source)]

end IsUniformlyTransverseQuotientDel

end RescaledUnitaryCharts

end SymplecticGeometry

end
