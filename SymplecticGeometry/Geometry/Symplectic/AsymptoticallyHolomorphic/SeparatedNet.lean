/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Unitary
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledDist
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance
import SymplecticGeometry.Combinatorics.SeparatedSet
import SymplecticGeometry.Combinatorics.SimpleGraph.GreedyColoring
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Separated sets for the rescaled distance

The estimates of Donaldson's construction sum Gaussian bounds `exp (-c d_k(x, y) ^ 2)` over a set
`S` of centres whose points are pairwise at rescaled distance `d_k = √(2π k) · d_{g_J}` at least
some `r₀ > 0`. Such sums are bounded uniformly in `k` once the number of points of `S` in a
`d_k`-ball of radius `r` grows at most polynomially in `r`, uniformly in `k`. This file proves
that count, first locally: inside one rescaled unitary chart, where `d_k` is comparable with
the norm of `StdSpace ι` (`RescaledUnitaryCharts.rescaledEDist_symm_mem_Icc` and
`RescaledUnitaryCharts.rescaledEDist_symm_symm_le`), the points of `S` in a `d_k`-ball of radius
`r` are sent by the chart to a separated set in a ball of radius `√2 * r`, whose size the
volume bound `TauCeti.card_le_of_le_dist_of_subset_closedBall` controls.

It then makes the count global on a compact manifold. The images of small balls under the
charts for one fixed power `k₁` cover `M`, and finitely many of them suffice. Since
`√k₁ * d_k = √k * d_{k₁}` (`SymplecticGeometry.sqrt_mul_rescaledEDist`), each of them has
`d_k`-radius a small multiple of `√k` about its centre, so by the local count it holds
`O((1 + √k) ^ dim)` points of `S`. This bounds the size of `S`, and with it the number of points
of `S` in a `d_k`-ball of radius `r` once `r` is a fixed multiple of `√k`; smaller balls are
covered by the local count. Each count is proved for the extended distance `rescaledEDist`, and
then deduced for the real one `rescaledDist` on a preconnected manifold.

Finally it builds the net of centres. Since the size of a separated set is bounded for each `k`,
a separated set that cannot be enlarged exists (`Finset.exists_separated_forall_exists_lt`);
every point is then at `d_k` less than `r₀` from one of its points, so lies in the image of the
closed ball of radius `r` of the chart at that point
(`RescaledUnitaryCharts.exists_norm_lt_symm_eq_of_rescaledEDist_lt`), once `√2 * r₀ ≤ r`. The
colouring is the greedy one of `Finset.exists_coloring_le_of_card_lt_le`, fed by the count at
radius `R` as in the proof of `Finset.exists_coloring_le_of_card_le_mul_pow`, here for the
extended distance. The net is built for `rescaledEDist`, and the net for `rescaledDist` follows
on a preconnected manifold.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.card_filter_rescaledEDist_le`: if the distinct points
  of `S` are at `d_k` at least `r₀ > 0`, then for every `y` and every `0 ≤ r` with
  `r < ρ₁ * √k / √2`, `ρ₁` a comparison radius for `D.chart k y`, at most
  `(1 + 2 √3 r / r₀) ^ dim` points of `S` are at `d_k` at most `r` from `y`.
* `SymplecticGeometry.RescaledUnitaryCharts.card_filter_rescaledDist_le`: the same for the real
  rescaled distance, on a preconnected manifold.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_forall_card_le_of_le_rescaledEDist`: on a
  compact manifold, a `d_k`-separated set with separation `r₀` has at most `C * (1 + √k) ^ dim`
  points, with `C` independent of `k`; `exists_forall_card_le_of_le_rescaledDist` is the same
  for the real rescaled distance, on a compact preconnected manifold.
* `SymplecticGeometry.RescaledUnitaryCharts.finite_of_le_rescaledEDist`: on a compact manifold,
  for every `k`, a `d_k`-separated set, not assumed finite, is finite;
  `finite_of_le_rescaledDist` is the same for the real rescaled distance, on a compact
  preconnected manifold.
* `RescaledUnitaryCharts.exists_eventually_le_rescaledEDist_of_chart_symm_mem`: if, for all
  large `k`, the image of a ball of fixed radius of the chart centred at any point of `S k` meets
  `Z k` at most in its centre, then the points of `S k` are at extended `d_k` at least a fixed
  `2 * ρ₁ > 0` from the other points of `Z k`, by
  `RescaledUnitaryCharts.eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt`. With `S = Z`,
  the sets `Z k` are uniformly separated.
  `SymplecticGeometry.RescaledUnitaryCharts.exists_eventually_le_rescaledDist_of_chart_symm_mem`
  is the same for the real rescaled distance, on a preconnected manifold.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_forall_card_filter_rescaledEDist_le`: on a
  compact manifold, at most `C * (1 + r) ^ dim` of its points lie in a `d_k`-ball of radius `r`,
  with `C` independent of `k`, of the ball and of `r`; `exists_forall_card_filter_rescaledDist_le`
  is the same for the real rescaled distance, on a compact preconnected manifold.
* `RescaledUnitaryCharts.exists_separated_chart_cover_coloring_of_rescaledEDist`: on a compact
  manifold, for every radius `r > 0` and all `k ≥ max k₀ 1`, a finite `r₀`-separated set of
  centres whose closed balls of radius `r` in the charts `D.chart k x` cover `M`, with the
  counting bound above and, for every `R ≥ 1`, a colouring by `O(R ^ dim)` colours of which each
  colour class is `R`-separated, all in the extended distance; `r₀` and the constant depend on
  `r`, but not on `k` or `R`.
  `SymplecticGeometry.RescaledUnitaryCharts.exists_separated_chart_cover_coloring`
  is the same for the real rescaled distance, on a compact preconnected manifold.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002].
-/

public section

open scoped Manifold ContDiff
open Bundle Metric Module TauCeti

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]

namespace RescaledUnitaryCharts

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Points of a separated set in a small `d_k`-ball.** Let `M` be Hausdorff, with a Riemannian
metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let `k ≥ k₀`, let `y` be a point, and let
`ρ₁ ≤ ρ₀` be a comparison radius for `D.chart k y` (`IsComparisonRadius`). Let `S` be a finite
set whose distinct points are at rescaled distance `d_k = √(2π k) · d_{g_J}` at least `r₀ > 0`.
Then for `0 ≤ r < ρ₁ * √k / √2`, at most `(1 + 2 √3 r / r₀) ^ dim` points of `S` are at `d_k`
at most `r` from `y`, where `dim` is the real dimension of `StdSpace ι`. -/
theorem card_filter_rescaledEDist_le [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (y : M) (hcmp : D.IsComparisonRadius k y ρ₁)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 ≤ r) (hrρ : r < (√2)⁻¹ * (ρ₁ * √k)) {S : Finset M}
    (hS : (S : Set M).Pairwise fun x x' ↦ ENNReal.ofReal r₀ ≤ rescaledEDist I k x x') :
    ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal r).card : ℝ) ≤
      (1 + 2 * √3 * r / r₀) ^ finrank ℝ (StdSpace ι) := by
  set φ := D.chart k y with hφ
  set T := S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal r
  have hmem (x : M) (hx : x ∈ T) : x ∈ φ.source ∧ ‖φ x‖ ≤ √2 * r :=
    D.mem_source_and_norm_le_of_rescaledEDist_le hg hρ₁₀ hk y hcmp hr hrρ
      (Finset.mem_filter.1 hx).2
  have hball (x : M) (hx : x ∈ T) : φ x ∈ ball (0 : StdSpace ι) (ρ₁ * √k) :=
    mem_ball_zero_iff.2 ((hmem x hx).2.trans_lt (by
      rwa [← lt_inv_mul_iff₀ (by positivity : (0 : ℝ) < √2)]))
  have hinj : Set.InjOn φ T := fun x hx x' hx' h ↦ by
    rw [← φ.left_inv (hmem x hx).1, h, φ.left_inv (hmem x' hx').1]
  -- The images are separated at norm distance `r₀ / √(3 / 2)`, by the two-point upper bound.
  have hδ : 0 < r₀ / √(3 / 2) := by positivity
  have hsep : ∀ a ∈ T.image φ, ∀ b ∈ T.image φ, a ≠ b → r₀ / √(3 / 2) ≤ dist a b := by
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    have h := D.rescaledEDist_symm_symm_le hg hρ₁₀ hk y hcmp (hball x hx) (hball x' hx')
    rw [← hφ, PartialDiffeomorph.symm_toPartialEquiv, φ.left_inv (hmem x hx).1,
      φ.left_inv (hmem x' hx').1] at h
    have h := (hS (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx').1
      fun h ↦ hne (h ▸ rfl)).trans h
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [dist_eq_norm, div_le_iff₀ (by positivity), mul_comm]
    exact h
  have hsub : (T.image φ : Set (StdSpace ι)) ⊆ closedBall 0 (√2 * r) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact mem_closedBall_zero_iff.2 (hmem x hx).2
  have h := card_le_of_le_dist_of_subset_closedBall (x := 0) (by positivity) hδ hsep hsub
  rw [Finset.card_image_of_injOn hinj] at h
  convert h using 3
  have h32 : √2 * √(3 / 2) = √3 := by
    rw [← Real.sqrt_mul zero_le_two]
    norm_num
  rw [div_div_eq_mul_div, ← h32]
  ring

/-- **Points of a separated set in a small `d_k`-ball, for the real distance.** The statement of
`card_filter_rescaledEDist_le` for the real rescaled distance `rescaledDist`, on a preconnected
manifold: if the distinct points of `S` are at `rescaledDist I k` at least `r₀ > 0`, then for
`0 ≤ r < ρ₁ * √k / √2` at most `(1 + 2 √3 r / r₀) ^ dim` points of `S` are at `rescaledDist I k`
at most `r` from `y`. -/
theorem card_filter_rescaledDist_le [T2Space M] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (y : M) (hcmp : D.IsComparisonRadius k y ρ₁)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 ≤ r) (hrρ : r < (√2)⁻¹ * (ρ₁ * √k)) {S : Finset M}
    (hS : (S : Set M).Pairwise fun x x' ↦ r₀ ≤ rescaledDist I k x x') :
    ((S.filter fun x ↦ rescaledDist I k x y ≤ r).card : ℝ) ≤
      (1 + 2 * √3 * r / r₀) ^ finrank ℝ (StdSpace ι) := by
  have h := D.card_filter_rescaledEDist_le hg hρ₁₀ hk y hcmp hr₀ hr hrρ (S := S)
    (hS.mono' fun _ _ ↦ ofReal_le_rescaledEDist_iff.2)
  convert h using 4 with x
  exact (rescaledEDist_le_ofReal_iff hr).symm

include D in
/-- **The size of a separated set, uniformly in `k`.** Let `M` be compact and Hausdorff, with a
Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, and let the rescaled unitary
charts have radius `ρ₀ > 0`. For every `r₀ > 0` there is a constant `C` such that for every
`k ≥ max k₀ 1`, every finite set `S` whose distinct points are at rescaled extended distance
`d_k = √(2π k) · d_{g_J}` at least `r₀` has at most `C * (1 + √k) ^ dim` points, where `dim` is
the real dimension of `StdSpace ι`. -/
theorem exists_forall_card_le_of_le_rescaledEDist [CompactSpace M] [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C, ∀ {k : ℕ}, max k₀ 1 ≤ k → ∀ S : Finset M,
      (S : Set M).Pairwise (fun x x' ↦ ENNReal.ofReal r₀ ≤ rescaledEDist I k x x') →
        (S.card : ℝ) ≤ C * (1 + √k) ^ finrank ℝ (StdSpace ι) := by
  classical
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  set n := finrank ℝ (StdSpace ι)
  set k₁ := max k₀ 1
  have hk₁ : k₀ ≤ k₁ := le_max_left _ _
  have hk₁0 : 0 < √(k₁ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (le_max_right k₀ 1))
  -- A cover of `M`, independent of `k`, by images of small balls under the charts for `k₁`.
  obtain ⟨ε, rfl⟩ : ∃ ε, ρ₁ = 4 * ε := ⟨ρ₁ / 4, by ring⟩
  have hε : 0 < ε := by linarith
  have hεB : ball (0 : StdSpace ι) (ε * √k₁) ⊆ ball 0 (4 * ε * √k₁) :=
    ball_subset_ball (by gcongr; linarith)
  set U : M → Set M := fun x ↦ (D.chart k₁ x).symm '' ball 0 (ε * √k₁)
  have hU (x : M) : U x ∈ nhds x :=
    D.image_symm_ball_mem_nhds hk₁ x (by positivity) (by gcongr; linarith)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  obtain ⟨a, ha, ha_def⟩ : ∃ a, 0 ≤ a ∧ a = 2 * √3 * (√(3 / 2) * ε) / r₀ :=
    ⟨_, by positivity, rfl⟩
  refine ⟨t.card * (1 + a) ^ n, fun {k} hk S hS ↦ ?_⟩
  have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < √(k : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast (le_max_right k₀ 1).trans hk)
  -- The points of `S` in `U x` are at `d_k` at most `√(3 / 2) * ε * √k` from `x`.
  have hcount (x : M) : ((S.filter (· ∈ U x)).card : ℝ) ≤ (1 + a) ^ n * (1 + √k) ^ n := by
    have hsub : S.filter (· ∈ U x) ⊆
        S.filter fun y ↦ rescaledEDist I k y x ≤ ENNReal.ofReal (√(3 / 2) * ε * √k) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hy.2
      have h₁ := D.rescaledEDist_symm_le hg hρ₁₀ hk₁ x (hcmp hk₁ x) (hεB hz)
      have h := sqrt_mul_rescaledEDist (I := I) k k₁ x ((D.chart k₁ x).symm z)
      rw [rescaledEDist_comm, ← ENNReal.mul_le_mul_iff_right
        (ENNReal.ofReal_pos.2 hk₁0).ne' ENNReal.ofReal_ne_top, h,
        ← ENNReal.ofReal_mul hk₁0.le]
      calc ENNReal.ofReal √k * rescaledEDist I k₁ x ((D.chart k₁ x).symm z)
          ≤ ENNReal.ofReal √k * ENNReal.ofReal (√(3 / 2) * (ε * √k₁)) := by
            gcongr
            exact h₁.trans (ENNReal.ofReal_le_ofReal (by
              gcongr; exact (mem_ball_zero_iff.1 hz).le))
        _ = ENNReal.ofReal (√k₁ * (√(3 / 2) * ε * √k)) := by
            rw [← ENNReal.ofReal_mul hk0.le]
            ring_nf
    refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
    refine (D.card_filter_rescaledEDist_le hg hρ₁₀ hk₀ x (hcmp hk₀ x) hr₀ (by positivity) ?_
      hS).trans ?_
    · rw [lt_inv_mul_iff₀ (by positivity)]
      have h32 : √2 * √(3 / 2) < 2 := by
        rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * (3 / 2) = 3 by norm_num,
          Real.sqrt_lt' two_pos]
        norm_num
      nlinarith [mul_lt_mul_of_pos_right h32 (mul_pos hε hk0)]
    · rw [← mul_pow]
      gcongr
      calc 1 + 2 * √3 * (√(3 / 2) * ε * √k) / r₀ = 1 + a * √k := by rw [ha_def]; ring
        _ ≤ (1 + a) * (1 + √k) := by nlinarith [mul_nonneg ha hk0.le]
  -- Summing over the cover.
  have hS : S ⊆ t.biUnion fun x ↦ S.filter (· ∈ U x) := by
    intro y hy
    have hyU : y ∈ ⋃ x ∈ t, U x := ht ▸ Set.mem_univ y
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 hyU
    exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨hy, hyx⟩⟩
  calc (S.card : ℝ) ≤ ∑ x ∈ t, ((S.filter (· ∈ U x)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hS).trans Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ t, (1 + a) ^ n * (1 + √k) ^ n := Finset.sum_le_sum fun x _ ↦ hcount x
    _ = t.card * (1 + a) ^ n * (1 + √k) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

include D in
/-- **The size of a separated set, uniformly in `k`, for the real distance.** The statement of
`exists_forall_card_le_of_le_rescaledEDist` for the real rescaled distance `rescaledDist`, on a
compact, Hausdorff, preconnected manifold: for every `r₀ > 0` there is `C` such that for every
`k ≥ max k₀ 1`, a finite set whose distinct points are at `rescaledDist I k` at least `r₀` has at
most `C * (1 + √k) ^ dim` points. -/
theorem exists_forall_card_le_of_le_rescaledDist [CompactSpace M] [T2Space M]
    [PreconnectedSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C, ∀ {k : ℕ}, max k₀ 1 ≤ k → ∀ S : Finset M,
      (S : Set M).Pairwise (fun x x' ↦ r₀ ≤ rescaledDist I k x x') →
        (S.card : ℝ) ≤ C * (1 + √k) ^ finrank ℝ (StdSpace ι) := by
  obtain ⟨C, hC⟩ := D.exists_forall_card_le_of_le_rescaledEDist hg hρ₀ hr₀
  exact ⟨C, fun hk S hS ↦ hC hk S (hS.mono' fun _ _ ↦ ofReal_le_rescaledEDist_iff.2)⟩

include D in
/-- **A separated set is finite.** On a compact Hausdorff manifold, with a Riemannian metric whose
inner product is `⟪u, w⟫ = σ(u, J w)` and rescaled unitary charts of radius `ρ₀ > 0`, for every
`k` a set whose distinct points are at `rescaledEDist I k` at least `r₀ > 0` is finite. -/
theorem finite_of_le_rescaledEDist [CompactSpace M] [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {r₀ : ℝ} (hr₀ : 0 < r₀) {k : ℕ} {S : Set M}
    (hS : S.Pairwise fun x x' ↦ ENNReal.ofReal r₀ ≤ rescaledEDist I k x x') :
    S.Finite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- At `k = 0` the rescaled distance vanishes, so `S` has at most one point.
    refine Set.Subsingleton.finite fun x hx x' hx' ↦ by_contra fun hne ↦ ?_
    have h : ENNReal.ofReal r₀ ≤ rescaledEDist I 0 x x' := hS hx hx' hne
    rw [rescaledEDist_def, Nat.cast_zero, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero,
      zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    linarith
  -- For `k > 0`, `S` is still `r₀`-separated at `l = max (max k₀ 1) k`, where the count applies.
  set l := max (max k₀ 1) k
  have hk0' : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk0)
  have hkl : √(k : ℝ) ≤ √(l : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast le_max_right _ _)
  have hSl : S.Pairwise fun x x' ↦ ENNReal.ofReal r₀ ≤ rescaledEDist I l x x' :=
    hS.mono' fun x x' h ↦ by
      rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hk0').ne' ENNReal.ofReal_ne_top,
        ← sqrt_mul_rescaledEDist (I := I) k l x x']
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hkl) h
  obtain ⟨C, hC⟩ := D.exists_forall_card_le_of_le_rescaledEDist hg hρ₀ hr₀
  by_contra hinf
  set A := C * (1 + √l) ^ finrank ℝ (StdSpace ι)
  obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊A⌋₊ + 1)
  have h := hC (le_max_left _ _) t (hSl.mono hts)
  rw [htc, Nat.cast_add, Nat.cast_one] at h
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans ((le_add_of_nonneg_right zero_le_one).trans h)
  linarith [Nat.lt_floor_add_one A, Nat.floor_le hA]

include D in
/-- **A separated set is finite, for the real distance.** The statement of
`finite_of_le_rescaledEDist` for the real rescaled distance `rescaledDist`, on a compact,
Hausdorff, preconnected manifold: for every `k`, a set whose distinct points are at
`rescaledDist I k` at least `r₀ > 0` is finite. -/
theorem finite_of_le_rescaledDist [CompactSpace M] [T2Space M] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {r₀ : ℝ} (hr₀ : 0 < r₀) {k : ℕ} {S : Set M}
    (hS : S.Pairwise fun x x' ↦ r₀ ≤ rescaledDist I k x x') : S.Finite :=
  D.finite_of_le_rescaledEDist hg hρ₀ hr₀ (hS.mono' fun _ _ ↦ ofReal_le_rescaledEDist_iff.2)

/-- **Points isolated from a set in the charts are far from it, in the extended distance.** Let
`M` be Hausdorff, with a Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let
`ρ₀ > 0`, and let `S k` and `Z k` be sets of points for each `k`. Suppose that there is `r > 0`
such that, for all large `k` and every `a ∈ S k`, the only `w` in the closed ball of radius `r`
with `(D.chart k a).symm w ∈ Z k` is `w = 0`. Then there is `ρ₁ > 0` such that, for all large
`k`, every point of `S k` is at rescaled extended distance at least `2 * ρ₁` from every other
point of `Z k`. The manifold need not be connected. -/
theorem exists_eventually_le_rescaledEDist_of_chart_symm_mem [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {S Z : ℕ → Set M} {r : ℝ} (hr : 0 < r)
    (hZ : ∀ᶠ k : ℕ in Filter.atTop, ∀ a ∈ S k, ∀ w ∈ closedBall (0 : StdSpace ι) r,
      (D.chart k a).symm w ∈ Z k → w = 0) :
    ∃ ρ₁ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a ∈ S k, ∀ b ∈ Z k, a ≠ b →
      ENNReal.ofReal (2 * ρ₁) ≤ rescaledEDist I k a b := by
  have h2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨r / 4, by positivity, ?_⟩
  filter_upwards [hZ,
    D.eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt hg hρ₀ (2 * (r / 4)),
    Filter.eventually_ge_atTop k₀] with k hZk hzk hk₀ a ha b hb hab
  by_contra hlt
  rw [not_le] at hlt
  -- `b` lies in the image of the ball of radius `r` of the chart centred at `a`.
  obtain ⟨z, hz, rfl⟩ := hzk a b hlt
  have hd := rescaledDist_lt_of_rescaledEDist_lt_ofReal hlt
  have hzr : z ∈ closedBall (0 : StdSpace ι) r :=
    mem_closedBall_zero_iff.2 (by nlinarith [rescaledDist_nonneg I k a ((D.chart k a).symm z)])
  exact hab (by rw [hZk a ha z hzr hb, D.chart_symm_zero hk₀])

/-- **Points isolated from a set in the charts are far from it.** Let `M` be Hausdorff and
preconnected, with a Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let
`ρ₀ > 0`, and let `S k` and `Z k` be sets of points for each `k`. Suppose that there is `r > 0`
such that, for all large `k` and every `a ∈ S k`, the only `w` in the closed ball of radius `r`
with `(D.chart k a).symm w ∈ Z k` is `w = 0`. Then there is `ρ₁ > 0` such that, for all large
`k`, every point of `S k` is at rescaled distance `d_k = √(2π k) · d_{g_J}` at least `2 * ρ₁`
from every other point of `Z k`. With `S = Z`, distinct points of `Z k` are this far apart. -/
theorem exists_eventually_le_rescaledDist_of_chart_symm_mem [T2Space M] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {S Z : ℕ → Set M} {r : ℝ} (hr : 0 < r)
    (hZ : ∀ᶠ k : ℕ in Filter.atTop, ∀ a ∈ S k, ∀ w ∈ closedBall (0 : StdSpace ι) r,
      (D.chart k a).symm w ∈ Z k → w = 0) :
    ∃ ρ₁ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a ∈ S k, ∀ b ∈ Z k, a ≠ b →
      2 * ρ₁ ≤ rescaledDist I k a b := by
  obtain ⟨ρ₁, hρ₁, h⟩ := D.exists_eventually_le_rescaledEDist_of_chart_symm_mem hg hρ₀ hr hZ
  refine ⟨ρ₁, hρ₁, ?_⟩
  filter_upwards [h] with k h a ha b hb hab
  exact ofReal_le_rescaledEDist_iff.1 (h a ha b hb hab)

include D in
/-- **Points of a separated set in a `d_k`-ball, uniformly in `k`.** Let `M` be compact and
Hausdorff, with a Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, and let the
rescaled unitary charts have radius `ρ₀ > 0`. For every `r₀ > 0` there is a constant `C` such
that for every `k ≥ max k₀ 1`, every finite set `S` whose distinct points are at rescaled
extended distance `d_k = √(2π k) · d_{g_J}` at least `r₀`, every point `y` and every `r ≥ 0`:
at most `C * (1 + r) ^ dim` points of `S` are at `d_k` at most `r` from `y`, where `dim` is the
real dimension of `StdSpace ι`. -/
theorem exists_forall_card_filter_rescaledEDist_le [CompactSpace M] [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C, ∀ {k : ℕ}, max k₀ 1 ≤ k → ∀ S : Finset M,
      (S : Set M).Pairwise (fun x x' ↦ ENNReal.ofReal r₀ ≤ rescaledEDist I k x x') →
        ∀ (y : M) {r : ℝ}, 0 ≤ r →
          ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal r).card : ℝ) ≤
            C * (1 + r) ^ finrank ℝ (StdSpace ι) := by
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  obtain ⟨A, hA⟩ := D.exists_forall_card_le_of_le_rescaledEDist hg hρ₀ hr₀
  set n := finrank ℝ (StdSpace ι)
  set b := 2 * √3 / r₀
  set c := √2 / ρ₁
  refine ⟨(1 + b) ^ n + max A 0 * (1 + c) ^ n, fun {k} hk S hS y r hr ↦ ?_⟩
  have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  rcases lt_or_ge r ((√2)⁻¹ * (ρ₁ * √k)) with hrρ | hrρ
  · -- A small ball: the local count in the chart centred at `y`.
    refine (D.card_filter_rescaledEDist_le hg hρ₁₀ hk₀ y (hcmp hk₀ y) hr₀ hr hrρ hS).trans ?_
    calc (1 + 2 * √3 * r / r₀) ^ n ≤ ((1 + b) * (1 + r)) ^ n := by
          gcongr
          calc 1 + 2 * √3 * r / r₀ = 1 + b * r := by ring
            _ ≤ (1 + b) * (1 + r) := by nlinarith [mul_nonneg hb hr]
      _ = (1 + b) ^ n * (1 + r) ^ n := mul_pow _ _ _
      _ ≤ ((1 + b) ^ n + max A 0 * (1 + c) ^ n) * (1 + r) ^ n := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · -- A large ball: `√k` is at most `c * r`, and the total count applies.
    have hkr : √k ≤ c * r := by
      rw [inv_mul_le_iff₀ (by positivity), mul_comm] at hrρ
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ₁]
      linarith
    calc ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal r).card : ℝ) ≤ S.card := by
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ A * (1 + √k) ^ n := hA hk S hS
      _ ≤ max A 0 * ((1 + c) * (1 + r)) ^ n := by
          gcongr
          · exact le_max_left _ _
          · nlinarith [mul_nonneg hc hr]
      _ = max A 0 * (1 + c) ^ n * (1 + r) ^ n := by rw [mul_pow, mul_assoc]
      _ ≤ ((1 + b) ^ n + max A 0 * (1 + c) ^ n) * (1 + r) ^ n := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

include D in
/-- **Points of a separated set in a `d_k`-ball, uniformly in `k`, for the real distance.** The
statement of `exists_forall_card_filter_rescaledEDist_le` for the real rescaled distance
`rescaledDist`, on a compact, Hausdorff, preconnected manifold: for every `r₀ > 0` there is `C`
such that for every `k ≥ max k₀ 1`, every finite set `S` whose distinct points are at
`rescaledDist I k` at least `r₀`, every `y` and every `r ≥ 0`, at most `C * (1 + r) ^ dim`
points of `S` are at `rescaledDist I k` at most `r` from `y`. -/
theorem exists_forall_card_filter_rescaledDist_le [CompactSpace M] [T2Space M]
    [PreconnectedSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C, ∀ {k : ℕ}, max k₀ 1 ≤ k → ∀ S : Finset M,
      (S : Set M).Pairwise (fun x x' ↦ r₀ ≤ rescaledDist I k x x') → ∀ (y : M) {r : ℝ}, 0 ≤ r →
        ((S.filter fun x ↦ rescaledDist I k x y ≤ r).card : ℝ) ≤
          C * (1 + r) ^ finrank ℝ (StdSpace ι) := by
  obtain ⟨C, hC⟩ := D.exists_forall_card_filter_rescaledEDist_le hg hρ₀ hr₀
  refine ⟨C, fun hk S hS y r hr ↦ ?_⟩
  have h := hC hk S (hS.mono' fun _ _ ↦ ofReal_le_rescaledEDist_iff.2) y hr
  convert h using 4 with x
  exact (rescaledEDist_le_ofReal_iff hr).symm

include D in
/-- **A coloured separated net of rescaled chart balls, in the extended distance.** Let `M` be
compact and Hausdorff, with a Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, and
let the rescaled unitary charts have radius `ρ₀ > 0`. For every radius `r > 0` there are
`r₀ > 0` and `C` such that for every `k ≥ max k₀ 1` there is a finite set `S` of centres with:

* its distinct points at rescaled extended distance `rescaledEDist I k` at least `r₀`;
* every point of `M` of the form `(D.chart k x).symm z` with `x ∈ S` and `‖z‖ ≤ r`;
* for every `y` and `ρ ≥ 0`, at most `C * (1 + ρ) ^ dim` points of `S` at rescaled extended
  distance at most `ρ` from `y`;
* for every `R ≥ 1`, a colouring `c : M → Fin N` with `N ≤ C * R ^ dim` colours in which
  distinct points of `S` of the same colour are at rescaled extended distance at least `R`.

Here `dim` is the real dimension of `StdSpace ι`, and `r₀`, `C` depend on `r`, but neither on
`k` nor on `R`. The manifold need not be connected. -/
theorem exists_separated_chart_cover_coloring_of_rescaledEDist [CompactSpace M] [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {r : ℝ} (hr : 0 < r) :
    ∃ r₀ > 0, ∃ C, ∀ {k : ℕ}, max k₀ 1 ≤ k → ∃ S : Finset M,
      (S : Set M).Pairwise (fun x x' ↦ ENNReal.ofReal r₀ ≤ rescaledEDist I k x x') ∧
      (∀ y : M, ∃ x ∈ S, ∃ z ∈ closedBall (0 : StdSpace ι) r, (D.chart k x).symm z = y) ∧
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
          C * (1 + ρ) ^ finrank ℝ (StdSpace ι)) ∧
      ∀ {R : ℝ}, 1 ≤ R → ∃ N : ℕ, (N : ℝ) ≤ C * R ^ finrank ℝ (StdSpace ι) ∧
        ∃ c : M → Fin N, (S : Set M).Pairwise fun x x' ↦
          c x = c x' → ENNReal.ofReal R ≤ rescaledEDist I k x x' := by
  classical
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  set n := finrank ℝ (StdSpace ι)
  have h2 : (0 : ℝ) < √2 := by positivity
  set r₀ := (√2)⁻¹ * min r ρ₁ with hr₀_def
  have hr₀ : 0 < r₀ := by positivity
  have hr₀r : √2 * r₀ ≤ r := by
    rw [hr₀_def, mul_inv_cancel_left₀ h2.ne']
    exact min_le_left _ _
  obtain ⟨A, hA⟩ := D.exists_forall_card_le_of_le_rescaledEDist hg hρ₀ hr₀
  obtain ⟨B, hB⟩ := D.exists_forall_card_filter_rescaledEDist_le hg hρ₀ hr₀
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right B 0
  refine ⟨r₀, hr₀, 2 ^ n * B' + 1, fun {k} hk ↦ ?_⟩
  have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ √(k : ℝ) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (le_max_right k₀ 1).trans hk)
  have hr₀ρ : r₀ ≤ (√2)⁻¹ * (ρ₁ * √k) := by
    rw [hr₀_def]
    gcongr
    exact (min_le_right _ _).trans (le_mul_of_one_le_right hρ₁.le hk1)
  -- A separated set that cannot be enlarged, since the separated sets have bounded size.
  obtain ⟨S, hS, hmax⟩ := Finset.exists_separated_forall_exists_lt
    (rescaledEDist_comm (I := I) k)
    (fun x ↦ by rw [rescaledEDist_self]; exact ENNReal.ofReal_pos.2 hr₀)
    (K := ⌊A * (1 + √(k : ℝ)) ^ n⌋₊) fun S hS ↦ Nat.le_floor (hA hk S hS)
  have hcount (y : M) (ρ : ℝ) (hρ : 0 ≤ ρ) :
      ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
        B' * (1 + ρ) ^ n :=
    (hB hk S hS y hρ).trans (by gcongr; exact le_max_left _ _)
  refine ⟨S, hS, fun y ↦ ?_, fun y ρ hρ ↦ (hcount y ρ hρ).trans ?_, fun {R} hR ↦ ?_⟩
  · -- The cover, from maximality and the comparison of `d_k` with the chart norm.
    obtain ⟨x, hx, hxy⟩ := hmax y
    obtain ⟨z, hz, rfl⟩ :=
      D.exists_norm_lt_symm_eq_of_rescaledEDist_lt hg hρ₁₀ hk₀ x (hcmp hk₀ x) hr₀ρ hxy
    exact ⟨x, hx, z, mem_closedBall_zero_iff.2 (hz.le.trans hr₀r), rfl⟩
  · gcongr
    have h1 : B' ≤ 2 ^ n * B' := le_mul_of_one_le_left hB' (one_le_pow₀ one_le_two)
    linarith
  · -- The greedy colouring of the graph of centres at distance less than `R`, whose degrees the
    -- count at radius `R` bounds.
    have hpow : B' * (1 + R) ^ n ≤ 2 ^ n * B' * R ^ n := by
      rw [mul_comm (2 ^ n) B', mul_assoc, ← mul_pow]
      gcongr
      linarith
    have hR0 : 0 ≤ 2 ^ n * B' * R ^ n :=
      mul_nonneg (mul_nonneg (by positivity) hB') (pow_nonneg (zero_le_one.trans hR) n)
    refine ⟨⌊2 ^ n * B' * R ^ n⌋₊ + 1, ?_, Finset.exists_coloring_le_of_card_lt_le
      (rescaledEDist_comm (I := I) k) S fun y _ ↦ Nat.le_floor ?_⟩
    · have h1 : (1 : ℝ) ≤ R ^ n := one_le_pow₀ hR
      have h2 := Nat.floor_le hR0
      push_cast
      nlinarith
    · refine le_trans ?_ ((hcount y R (zero_le_one.trans hR)).trans hpow)
      exact_mod_cast Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.2.le⟩

include D in
/-- **A coloured separated net of rescaled chart balls.** Let `M` be compact, Hausdorff and
preconnected, with a Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, and let the
rescaled unitary charts have radius `ρ₀ > 0`. For every radius `r > 0` there are `r₀ > 0` and
`C` such that for every `k ≥ max k₀ 1` there is a finite set `S` of centres with:

* its distinct points at rescaled distance `rescaledDist I k` at least `r₀`;
* every point of `M` of the form `(D.chart k x).symm z` with `x ∈ S` and `‖z‖ ≤ r`;
* for every `y` and `ρ ≥ 0`, at most `C * (1 + ρ) ^ dim` points of `S` at rescaled distance at
  most `ρ` from `y`;
* for every `R ≥ 1`, a colouring `c : M → Fin N` with `N ≤ C * R ^ dim` colours in which
  distinct points of `S` of the same colour are at rescaled distance at least `R`.

Here `dim` is the real dimension of `StdSpace ι`, and `r₀`, `C` depend on `r`, but neither on
`k` nor on `R`. -/
theorem exists_separated_chart_cover_coloring [CompactSpace M] [T2Space M]
    [PreconnectedSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {r : ℝ} (hr : 0 < r) :
    ∃ r₀ > 0, ∃ C, ∀ {k : ℕ}, max k₀ 1 ≤ k → ∃ S : Finset M,
      (S : Set M).Pairwise (fun x x' ↦ r₀ ≤ rescaledDist I k x x') ∧
      (∀ y : M, ∃ x ∈ S, ∃ z ∈ closedBall (0 : StdSpace ι) r, (D.chart k x).symm z = y) ∧
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤
          C * (1 + ρ) ^ finrank ℝ (StdSpace ι)) ∧
      ∀ {R : ℝ}, 1 ≤ R → ∃ N : ℕ, (N : ℝ) ≤ C * R ^ finrank ℝ (StdSpace ι) ∧
        ∃ c : M → Fin N,
          (S : Set M).Pairwise fun x x' ↦ c x = c x' → R ≤ rescaledDist I k x x' := by
  obtain ⟨r₀, hr₀, C, h⟩ := D.exists_separated_chart_cover_coloring_of_rescaledEDist hg hρ₀ hr
  refine ⟨r₀, hr₀, C, fun {k} hk ↦ ?_⟩
  obtain ⟨S, hS, hcov, hcount, hcol⟩ := h hk
  refine ⟨S, hS.mono' fun _ _ ↦ ofReal_le_rescaledEDist_iff.1, hcov, fun y ρ hρ ↦ ?_,
    fun {R} hR ↦ ?_⟩
  · convert hcount y ρ hρ using 4 with x
    exact (rescaledEDist_le_ofReal_iff hρ).symm
  · obtain ⟨N, hN, c, hc⟩ := hcol hR
    exact ⟨N, hN, c, hc.mono' fun _ _ h hcc ↦ ofReal_le_rescaledEDist_iff.1 (h hcc)⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
