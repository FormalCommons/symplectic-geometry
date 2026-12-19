/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic

/-!
# Sums of sections supported on disjoint chart balls

In Donaldson's construction of Lefschetz pencils, a pair of sections is changed near finitely
many points at once: near each common zero, and near each critical point of the pencil quotient,
a correction is added that vanishes off a small ball of the rescaled chart there. Since these
balls are disjoint, the summed change can be studied one ball at a time. This file gives the
statements that make this precise.

Let `t i`, for `i` in a finite set `S`, be sections, each vanishing off the image
`(D.chart k (x i)).symm '' ball 0 r`, and let `K i = (D.chart k (x i)).symm '' closedBall 0 r`.
For `k₀ ≤ k` and `r < ρ₀ * √k`, each `K i` is closed in a Hausdorff `M`
(`SymplecticGeometry.RescaledUnitaryCharts.isClosed_chart_symm_image_closedBall`). Then:

* near a point outside every `K j`, `j ∈ S`, the sum `∑ j ∈ S, t j` vanishes, and near a point
  outside every `K j` with `j ≠ i`, it is `t i`
  (`SymplecticGeometry.RescaledUnitaryCharts.eventually_sum_apply_eq_zero`,
  `SymplecticGeometry.RescaledUnitaryCharts.eventually_sum_apply_eq`), which, when the `K j` are
  pairwise disjoint, holds near every point of `K i`
  (`SymplecticGeometry.RescaledUnitaryCharts.eventually_sum_apply_eq_of_mem`);
* so the jet norms of the sum at such a point are `0`, or those of `t i`
  (`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_eq_zero`,
  `SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_eq`), and, when the `K i` are pairwise
  disjoint, every bound that holds for all the `t i` at a point holds for the sum there
  (`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_le_of_pairwiseDisjoint`);
* so, for any section `s`, near a point outside every `K j` the section `s + ∑ j ∈ S, t j` is `s`,
  and, when the `K j` are pairwise disjoint, near a point of `K i` it is `s + t i`
  (`SymplecticGeometry.RescaledUnitaryCharts.eventually_add_sum_apply_eq_self`,
  `SymplecticGeometry.RescaledUnitaryCharts.eventually_add_sum_apply_eq_of_mem`);
* so, when the `K j` miss the zero set of `s`, the section `s + ∑ j ∈ S, t j` is `s` near that
  set (`SymplecticGeometry.RescaledUnitaryCharts.eventually_nhdsSet_add_sum_apply_eq_self`);
  and, when the `K j` are pairwise disjoint and `s + t i` vanishes on the image of the open ball
  of `i` exactly where `s` does, for each `i`, then `s + ∑ j ∈ S, t j` has the zeros of `s`
  (`SymplecticGeometry.RescaledUnitaryCharts.setOfPred_add_sum_apply_eq_zero_of_forall_mem_ball`),
  in particular when the `K j` miss the zeros of `s` and no `s + t i` vanishes on `K i`
  (`SymplecticGeometry.RescaledUnitaryCharts.setOfPred_add_sum_apply_eq_zero`);
* when the `K i` are pairwise disjoint, the sum is `t i` on `K i`
  (`SymplecticGeometry.RescaledUnitaryCharts.sum_apply_eq_of_mem`), so on the closed ball of
  radius `r` the reading at `x i` of `u + ∑ j ∈ S, t j` is that of `u + t i`, and the same holds
  for the reading of the pencil quotient of a pair whose second component is changed by the sum
  (`SymplecticGeometry.RescaledUnitaryCharts.reading_add_sum_eqOn`,
  `SymplecticGeometry.RescaledUnitaryCharts.quotientReading_sub_sum_eqOn`).

These statements hold for any radius `r`; the construction chooses it small. The `K i` are
pairwise disjoint as soon as the centres are at rescaled distance more than `5 / 2 * r` from each
other and `k` is large
(`SymplecticGeometry.RescaledUnitaryCharts.eventually_disjoint_image_chart_symm_closedBall`), since
the rescaled distance from `x` to `(D.chart k x).symm z` is at most `√(3 / 2) * ‖z‖`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

open Metric TauCeti Bundle
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-! ### The sum near a point -/

section Germ

variable [T2Space M] {κ : Type*} {S : Finset κ} {k : ℕ} {x : κ → M} {r : ℝ}
  {V : M → Type*} [∀ y, AddCommMonoid (V y)] {t : κ → Π y, V y}

/-- **A sum of sections supported on chart balls vanishes away from them.** Let `k₀ ≤ k` and
`r < ρ₀ * √k`, and let each `t i`, `i ∈ S`, vanish off the image under `(D.chart k (x i)).symm`
of the ball of radius `r`. Near a point `y` that lies in none of the images of the closed balls
of radius `r`, the sum `∑ i ∈ S, t i` vanishes. -/
theorem eventually_sum_apply_eq_zero (hk : k₀ ≤ k) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0) {y : M}
    (hy : ∀ i ∈ S, y ∉ (D.chart k (x i)).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y, (∑ i ∈ S, t i) y' = 0 := by
  have hS : ∀ᶠ y' in 𝓝 y, ∀ i ∈ S, y' ∉ (D.chart k (x i)).symm '' closedBall 0 r :=
    (Filter.eventually_all_finset S).2 fun i hi ↦
      (D.isClosed_chart_symm_image_closedBall hk (x i) hr).isOpen_compl.mem_nhds (hy i hi)
  filter_upwards [hS] with y' hy'
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ ht i hi y' fun h ↦
    hy' i hi (Set.image_mono ball_subset_closedBall h)

/-- **A sum of sections supported on chart balls is one of them near its ball.** Under the
hypotheses of `SymplecticGeometry.RescaledUnitaryCharts.eventually_sum_apply_eq_zero`, near a
point `y` that lies in none of the images of the closed balls of radius `r` but the one of
`i ∈ S`, the sum `∑ j ∈ S, t j` is `t i`. -/
theorem eventually_sum_apply_eq (hk : k₀ ≤ k) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0) {i : κ} (hi : i ∈ S)
    {y : M} (hy : ∀ j ∈ S, j ≠ i → y ∉ (D.chart k (x j)).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y, (∑ j ∈ S, t j) y' = t i y' := by
  classical
  have h := D.eventually_sum_apply_eq_zero (S := S.erase i) hk hr
    (fun j hj ↦ ht j (Finset.mem_of_mem_erase hj))
    (fun j hj ↦ hy j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  filter_upwards [h] with y' hy'
  rw [← Finset.add_sum_erase S t hi, Pi.add_apply, hy', add_zero]

omit [T2Space M] in
/-- **On disjoint chart balls, a sum is one of its terms.** If each `t j`, `j ∈ S`, vanishes off
the image under `(D.chart k (x j)).symm` of the ball of radius `r`, and the images of the closed
balls of radius `r` are pairwise disjoint, then on the image of the closed ball of `i ∈ S` the
sum `∑ j ∈ S, t j` is `t i`. -/
theorem sum_apply_eq_of_mem
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) {y : M} (hy : y ∈ (D.chart k (x i)).symm '' closedBall 0 r) :
    (∑ j ∈ S, t j) y = t i y := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ht j hj y fun hyj ↦ ?_
  exact Set.disjoint_left.1 (hd hj hi hji) (Set.image_mono ball_subset_closedBall hyj) hy

/-- **On disjoint chart balls, a sum is one of its terms near each ball.** Let `k₀ ≤ k` and
`r < ρ₀ * √k`, and let each `t j`, `j ∈ S`, vanish off the image under `(D.chart k (x j)).symm`
of the ball of radius `r`, the images of the closed balls of radius `r` being pairwise disjoint.
Near a point of the image of the closed ball of `i ∈ S`, the sum `∑ j ∈ S, t j` is `t i`. -/
theorem eventually_sum_apply_eq_of_mem (hk : k₀ ≤ k) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) {y : M} (hy : y ∈ (D.chart k (x i)).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y, (∑ j ∈ S, t j) y' = t i y' :=
  D.eventually_sum_apply_eq hk hr ht hi fun _ hj hji hyj ↦
    Set.disjoint_left.1 (hd hj hi hji) hyj hy

/-- **A section plus a sum supported on disjoint chart balls, near one of the balls.** Let
`k₀ ≤ k` and `r < ρ₀ * √k`, and let each `t j`, `j ∈ S`, vanish off the image under
`(D.chart k (x j)).symm` of the ball of radius `r`, the images of the closed balls of radius `r`
being pairwise disjoint. Near a point of the image of the closed ball of `i ∈ S`, the section
`s + ∑ j ∈ S, t j` is `s + t i`. -/
theorem eventually_add_sum_apply_eq_of_mem (s : Π y, V y) (hk : k₀ ≤ k) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) {y : M} (hy : y ∈ (D.chart k (x i)).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y, (s + ∑ j ∈ S, t j) y' = (s + t i) y' := by
  filter_upwards [D.eventually_sum_apply_eq_of_mem hk hr ht hd hi hy] with y' hy'
  rw [Pi.add_apply, Pi.add_apply, hy']

/-- **A section plus a sum supported on chart balls, away from the balls.** Let `k₀ ≤ k` and
`r < ρ₀ * √k`, and let each `t i`, `i ∈ S`, vanish off the image under `(D.chart k (x i)).symm`
of the ball of radius `r`. Near a point that lies in none of the images of the closed balls of
radius `r`, the section `s + ∑ i ∈ S, t i` is `s`. -/
theorem eventually_add_sum_apply_eq_self (s : Π y, V y) (hk : k₀ ≤ k) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0) {y : M}
    (hy : ∀ i ∈ S, y ∉ (D.chart k (x i)).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y, (s + ∑ i ∈ S, t i) y' = s y' := by
  filter_upwards [D.eventually_sum_apply_eq_zero hk hr ht hy] with y' hy'
  rw [Pi.add_apply, hy', add_zero]

/-- **A section plus a sum supported on chart balls, near the zeros of the section.** Let
`k₀ ≤ k` and `r < ρ₀ * √k`, and let each `t i`, `i ∈ S`, vanish off the image under
`(D.chart k (x i)).symm` of the ball of radius `r`. If the images of the closed balls of radius
`r` miss the zero set of `s`, then `s + ∑ i ∈ S, t i` is `s` on a neighbourhood of that set. -/
theorem eventually_nhdsSet_add_sum_apply_eq_self (s : Π y, V y) (hk : k₀ ≤ k)
    (hr : r < ρ₀ * √k) (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hZ : ∀ i ∈ S, Disjoint ((D.chart k (x i)).symm '' closedBall 0 r) {y | s y = 0}) :
    ∀ᶠ y in 𝓝ˢ {y | s y = 0}, (s + ∑ i ∈ S, t i) y = s y :=
  eventually_nhdsSet_iff_forall.2 fun _ hy ↦
    D.eventually_add_sum_apply_eq_self s hk hr ht fun i hi hyi ↦
      Set.disjoint_left.1 (hZ i hi) hyi hy

omit [T2Space M] in
/-- **The zeros of a section plus a sum supported on disjoint chart balls, ball by ball.** Let
each `t i`, `i ∈ S`, vanish off the image under `(D.chart k (x i)).symm` of the ball of radius
`r`, the images of the closed balls of radius `r` being pairwise disjoint. If, for each `i ∈ S`,
the sections `s + t i` and `s` vanish at the same points of the image of the ball of `i`, then
`s + ∑ i ∈ S, t i` and `s` have the same zero set. -/
theorem setOfPred_add_sum_apply_eq_zero_of_forall_mem_ball (s : Π y, V y)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    (hst : ∀ i ∈ S, ∀ y ∈ (D.chart k (x i)).symm '' ball 0 r, (s + t i) y = 0 ↔ s y = 0) :
    {y | (s + ∑ i ∈ S, t i) y = 0} = {y | s y = 0} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  by_cases h : ∃ i ∈ S, y ∈ (D.chart k (x i)).symm '' ball 0 r
  · obtain ⟨i, hi, hyi⟩ := h
    rw [Pi.add_apply, D.sum_apply_eq_of_mem ht hd hi (Set.image_mono ball_subset_closedBall hyi),
      ← Pi.add_apply]
    exact hst i hi y hyi
  · push Not at h
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun i hi ↦ ht i hi y (h i hi),
      add_zero]

omit [T2Space M] in
/-- **The zeros of a section plus a sum supported on disjoint chart balls.** Let each `t i`,
`i ∈ S`, vanish off the image under `(D.chart k (x i)).symm` of the ball of radius `r`, and let
the images `K i` of the closed balls of radius `r` be pairwise disjoint and miss the zero set of
`s`. If, for each `i ∈ S`, the section `s + t i` has no zero on `K i`, then `s + ∑ i ∈ S, t i`
and `s` have the same zero set. -/
theorem setOfPred_add_sum_apply_eq_zero (s : Π y, V y)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    (hZ : ∀ i ∈ S, Disjoint ((D.chart k (x i)).symm '' closedBall 0 r) {y | s y = 0})
    (hne : ∀ i ∈ S, ∀ y ∈ (D.chart k (x i)).symm '' closedBall 0 r, (s + t i) y ≠ 0) :
    {y | (s + ∑ i ∈ S, t i) y = 0} = {y | s y = 0} :=
  D.setOfPred_add_sum_apply_eq_zero_of_forall_mem_ball s ht hd fun i hi y hy ↦
    have hy' := Set.image_mono ball_subset_closedBall hy
    iff_of_false (hne i hi y hy') fun h ↦ Set.disjoint_left.1 (hZ i hi) hy' h

end Germ

/-! ### Jet norms of the sum -/

section JetNorm

variable [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] [T2Space M]
  {κ : Type*} {S : Finset κ} {k : ℕ} {x : κ → M} {r : ℝ}
  {t : κ → Π y, PowerBundle P k y}

/-- **The jet norm of a sum away from the chart balls.** Let `k₀ ≤ k` and `r < ρ₀ * √k`, and let
each `t i`, `i ∈ S`, vanish off the image under `(D.chart k (x i)).symm` of the ball of radius
`r`. At a point that lies in none of the images of the closed balls of radius `r`, every jet norm
of `∑ i ∈ S, t i` is `0`. -/
theorem jetNorm_sum_eq_zero (hk : k₀ ≤ k) (n : ℕ) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0) {y : M}
    (hy : ∀ i ∈ S, y ∉ (D.chart k (x i)).symm '' closedBall 0 r) :
    D.jetNorm k n (∑ i ∈ S, t i) y = 0 := by
  rw [D.jetNorm_congr_of_eventuallyEq hk n (t := 0) (D.eventually_sum_apply_eq_zero hk hr ht hy),
    jetNorm_zero_fun]

/-- **The jet norm of a section away from its chart ball.** Let `k₀ ≤ k` and `r < ρ₀ * √k`, and
let `u` vanish off the image under `(D.chart k b).symm` of the ball of radius `r`. At a point
outside the image of the closed ball of radius `r`, every jet norm of `u` is `0`. -/
theorem jetNorm_eq_zero_of_notMem_image_closedBall (hk : k₀ ≤ k) (n : ℕ) (hr : r < ρ₀ * √k)
    {b : M} {u : Π y, PowerBundle P k y}
    (hu : ∀ y ∉ (D.chart k b).symm '' ball 0 r, u y = 0) {y : M}
    (hy : y ∉ (D.chart k b).symm '' closedBall 0 r) :
    D.jetNorm k n u y = 0 := by
  simpa using D.jetNorm_sum_eq_zero hk n hr (S := {()}) (x := fun _ ↦ b) (t := fun _ ↦ u)
    (by simpa using hu) (by simpa using hy)

/-- **The jet norm of a sum near one of the chart balls.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_eq_zero`, at a point that lies in none of
the images of the closed balls of radius `r` but the one of `i ∈ S`, every jet norm of
`∑ j ∈ S, t j` is that of `t i`. -/
theorem jetNorm_sum_eq (hk : k₀ ≤ k) (n : ℕ) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0) {i : κ} (hi : i ∈ S)
    {y : M} (hy : ∀ j ∈ S, j ≠ i → y ∉ (D.chart k (x j)).symm '' closedBall 0 r) :
    D.jetNorm k n (∑ j ∈ S, t j) y = D.jetNorm k n (t i) y :=
  D.jetNorm_congr_of_eventuallyEq hk n (D.eventually_sum_apply_eq hk hr ht hi hy)

/-- **Bounds on corrections pass to their sum.** Let `k₀ ≤ k` and `r < ρ₀ * √k`, and let each
`t i`, `i ∈ S`, vanish off the image under `(D.chart k (x i)).symm` of the ball of radius `r`,
the images of the closed balls of radius `r` being pairwise disjoint. If at a point `y` every
`t i` has `n`-jet norm at most `C ≥ 0`, so has `∑ i ∈ S, t i`. -/
theorem jetNorm_sum_le_of_pairwiseDisjoint (hk : k₀ ≤ k) (n : ℕ) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {y : M} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i ∈ S, D.jetNorm k n (t i) y ≤ C) :
    D.jetNorm k n (∑ i ∈ S, t i) y ≤ C := by
  by_cases h : ∃ i ∈ S, y ∈ (D.chart k (x i)).symm '' closedBall 0 r
  · obtain ⟨i, hi, hyi⟩ := h
    rw [D.jetNorm_congr_of_eventuallyEq hk n
      (D.eventually_sum_apply_eq_of_mem hk hr ht hd hi hyi)]
    exact hb i hi
  · push Not at h
    rw [D.jetNorm_sum_eq_zero hk n hr ht h]
    exact hC

end JetNorm

/-! ### Readings of the sum on a chart ball -/

section Reading

variable [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  {κ : Type*} {S : Finset κ} {k : ℕ} {x : κ → M} {r : ℝ}

/-- **The reading of a sum on one of the chart balls.** Let each `t j`, `j ∈ S`, vanish off the
image under `(D.chart k (x j)).symm` of the ball of radius `r`, the images of the closed balls
of radius `r` being pairwise disjoint. On the closed ball of radius `r`, the reading at `x i`,
for `i ∈ S`, of `u + ∑ j ∈ S, t j` is that of `u + t i`. -/
theorem reading_add_sum_eqOn {t : κ → Π y, PowerBundle P k y}
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) (u : Π y, PowerBundle P k y) :
    Set.EqOn (D.reading k (x i) (u + ∑ j ∈ S, t j)) (D.reading k (x i) (u + t i))
      (closedBall 0 r) := by
  intro z hz
  simp only [reading_def, Pi.add_apply, D.sum_apply_eq_of_mem ht hd hi ⟨z, hz, rfl⟩]

/-- **The pencil quotient of a pair changed by a sum, on one of the chart balls.** Under the
hypotheses of `SymplecticGeometry.RescaledUnitaryCharts.reading_add_sum_eqOn`, on the closed ball
of radius `r` the reading at `x i`, for `i ∈ S`, of the pencil quotient of the pair
`(s⁰, s¹ - ∑ j ∈ S, t j)` is that of `(s⁰, s¹ - t i)`. -/
theorem quotientReading_sub_sum_eqOn {t : κ → Π y, PowerBundle P k y}
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    Set.EqOn (D.quotientReading k (x i) fun y ↦ ((s y).1, (s y).2 - (∑ j ∈ S, t j) y))
      (D.quotientReading k (x i) fun y ↦ ((s y).1, (s y).2 - t i y)) (closedBall 0 r) := by
  intro z hz
  have h : D.reading k (x i) (∑ j ∈ S, t j) z = D.reading k (x i) (t i) z := by
    simp only [reading_def, D.sum_apply_eq_of_mem ht hd hi ⟨z, hz, rfl⟩]
  rw [quotientReading_sub_snd, quotientReading_sub_snd, h]

end Reading

end RescaledUnitaryCharts

end SymplecticGeometry

end
