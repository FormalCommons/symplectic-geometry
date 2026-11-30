/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledDist

/-!
# Sums of sections supported on disjoint chart balls

In Donaldson's construction of Lefschetz pencils, a pair of sections is changed near finitely
many points at once: near each common zero, and near each critical point of the pencil quotient,
a correction is added that vanishes off a small ball of the rescaled chart there. Since these
balls are disjoint, the summed change can be studied one ball at a time. This file gives the
statements that make this precise.

Let `t i`, for `i` in a finite set `S`, be sections, each vanishing off the image
`(D.chart k (x i)).symm '' ball 0 r`, and let `K i = (D.chart k (x i)).symm '' closedBall 0 r`.
For `k₀ ≤ k` and `r < ρ₀ * √k`, each `K i` is compact, so closed in a Hausdorff `M`. Then:

* near a point outside every `K j`, `j ∈ S`, the sum `∑ j ∈ S, t j` vanishes, and near a point
  outside every `K j` with `j ≠ i`, it is `t i`
  (`SymplecticGeometry.RescaledUnitaryCharts.eventually_sum_apply_eq_zero`,
  `SymplecticGeometry.RescaledUnitaryCharts.eventually_sum_apply_eq`);
* so the jet norms of the sum at such a point are `0`, or those of `t i`
  (`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_eq_zero`,
  `SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_eq`), and, when the `K i` are pairwise
  disjoint, every bound that holds for all the `t i` at a point holds for the sum there
  (`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sum_le_of_pairwiseDisjoint`);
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

/-- For `k₀ ≤ k` and `r < ρ₀ * √k`, the image under `(D.chart k x).symm` of the closed ball of
radius `r` is closed. -/
theorem isClosed_image_chart_symm_closedBall (hk : k₀ ≤ k) (x : M) (hr : r < ρ₀ * √k) :
    IsClosed ((D.chart k x).symm '' closedBall (0 : StdSpace ι) r) :=
  (D.isCompact_chart_symm_image hk x (isCompact_closedBall 0 r)
    (closedBall_subset_ball hr)).isClosed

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
      (D.isClosed_image_chart_symm_closedBall hk (x i) hr).isOpen_compl.mem_nhds (hy i hi)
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
    rw [D.jetNorm_sum_eq hk n hr ht hi fun j hj hji hyj ↦
      Set.disjoint_left.1 (hd hj hi hji) hyj hyi]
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

/-! ### Disjointness from the rescaled distance -/

section Distance

variable [PreconnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Far-apart centres have disjoint chart balls.** Let `M` be a preconnected Hausdorff manifold
with a Riemannian metric whose inner product is `g_J(u, w) = σ(u, J w)`, and let `ρ₀ > 0`. For
every radius `r` and all large `k`, if two points are at rescaled distance more than
`5 / 2 * r`, the images of the closed ball of radius `r` under the inverses of the charts
centred at them are disjoint. -/
theorem eventually_disjoint_image_chart_symm_closedBall
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) (r : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M, 5 / 2 * r < rescaledDist I k x y →
      Disjoint ((D.chart k x).symm '' closedBall (0 : StdSpace ι) r)
        ((D.chart k y).symm '' closedBall 0 r) := by
  filter_upwards [D.eventually_forall_rescaledDist_symm_le hg hρ₀ (r + 1)] with k hd x y hxy
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have h32 : √(3 / 2 : ℝ) ≤ 5 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hz' := mem_closedBall_zero_iff.1 hz
  have hw' := mem_closedBall_zero_iff.1 hw
  have h1 := hd x z (mem_ball_zero_iff.2 (by linarith))
  have h2 := hd y w (mem_ball_zero_iff.2 (by linarith))
  rw [hwz] at h2
  have htri := rescaledDist_triangle (I := I) k x ((D.chart k x).symm z) y
  rw [rescaledDist_comm (I := I) k ((D.chart k x).symm z) y] at htri
  have hz2 : √(3 / 2 : ℝ) * ‖z‖ ≤ 5 / 4 * r :=
    mul_le_mul h32 hz' (norm_nonneg z) (by norm_num)
  have hw2 : √(3 / 2 : ℝ) * ‖w‖ ≤ 5 / 4 * r :=
    mul_le_mul h32 hw' (norm_nonneg w) (by norm_num)
  linarith

end Distance

end RescaledUnitaryCharts

end SymplecticGeometry

end
