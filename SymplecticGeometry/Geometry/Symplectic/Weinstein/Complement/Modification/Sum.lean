/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Quasiholomorphic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Connectivity
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.DisjointBalls
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The changes near finitely many zeros of `∇′s` at once

Giroux's construction of quasiholomorphic sections changes an asymptotically holomorphic section
`s₁` near every zero of the `(1,0)`-part of its covariant derivative. The change at one centre
`a` is `s₁ - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s₁)`
(`Complement/Modification/Local.lean`). This file sums these changes over a finite set `T` of
centres, whose chart balls `K a = (D.chart k a).symm '' closedBall 0 r` are pairwise disjoint,
and shows that the summed section
`s₁ - c⁻¹ • ∑ a ∈ T, D.criticalPointCorrection k a r 0 (D.peakPair k a c s₁)`
can be studied one ball at a time, with the statements of
`Lefschetz/Perturbation/DisjointBalls.lean`:

* near each point of `K a`, `a ∈ T`, it is the change at `a`, and near each point outside every
  `K a` it is `s₁`; so there its covariant derivative `powerConnection α k`, and with it the two
  parts of that derivative, are those of the change at `a`, respectively of `s₁`;
* it is smooth, as a map into the total space of the bundle, when the readings of `s₁` are
  smooth, since the reading of each correction is;
* when the balls `K a` miss the zero set of `s₁`, it agrees with `s₁` near that zero set, and it
  has the same zeros as `s₁` as soon as no single change vanishes on its ball. For the zeros of
  the `(1,0)`-part of `∇s₁`, of a uniformly transverse sequence, balls of a fixed radius miss the
  zero set for `k` large
  (`IsUniformlyTransverse.exists_eventually_disjoint_image_closedBall_of_oneZeroPart_eq_zero`).
* so it is `κ`-quasiholomorphic, and `∂` of it vanishes only at the centres, as soon as each
  single change has these properties on its ball and `s₁` has them outside every ball; and a
  centre that is a nondegenerate critical point of `-log ‖·‖` for the change at it alone is one
  for the summed section.

## Main results

In the namespace `SymplecticGeometry.RescaledUnitaryCharts`:

* `eventually_sub_smul_sum_criticalPointCorrection_peakPair_eq_of_mem`,
  `eventually_sub_smul_sum_criticalPointCorrection_peakPair_eq_self`: the summed section near a
  point of one of the balls, and away from all of them;
  `sub_smul_sum_criticalPointCorrection_peakPair_apply_of_mem` is the pointwise form on a ball.
* `powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_mem`,
  `powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_forall_notMem`: the same for
  the covariant derivative.
* `contDiffAt_reading_sub_smul_sum_criticalPointCorrection_peakPair`,
  `contMDiff_sub_smul_sum_criticalPointCorrection_peakPair`: smoothness of the summed section.
* `eventually_nhdsSet_sub_smul_sum_criticalPointCorrection_peakPair_eq_self`,
  `setOf_sub_smul_sum_criticalPointCorrection_peakPair_eq_zero`: near the zero set of `s₁` the
  summed section is `s₁`, and it has the zeros of `s₁`, when the balls miss that zero set.
* `isQuasiholomorphic_sub_smul_sum_criticalPointCorrection_peakPair`,
  `mem_of_oneZeroPart_powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_eq_zero`,
  `isManifoldNondegenerateCriticalPoint_neg_log_norm_sub_smul_sum_criticalPointCorrection_peakPair`:
  quasiholomorphy, the zeros of `∂` and the nondegenerate centres of the summed section, from
  those of the single changes on their balls.

In the namespace `SymplecticGeometry`:

* `IsUniformlyTransverse.exists_eventually_sub_smul_sum_criticalPointCorrection_peakPair`: the
  last two statements for the zeros of the `(1,0)`-part of `∇s₁`, for every radius up to a fixed
  one and `k` large.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

/-- Tau Ceti's line `ℂ` on which the circle acts through the character `z ↦ zᵏ`. -/
local notation "𝕃[" k "]" => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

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
  {k : ℕ} {T : Finset M} {r : ℝ} {c : ℂ} {s : Π y, PowerBundle P k y}

/-! ### The summed section, one ball at a time -/

/-- **The summed change on one of the balls.** If the images under `(D.chart k a).symm` of the
closed balls of radius `r > 0` about the centres `a ∈ T` are pairwise disjoint, then at a point
`y` of the image of the closed ball about `a ∈ T`, the section changed at every centre of `T` is
the section changed at `a` alone. -/
theorem sub_smul_sum_criticalPointCorrection_peakPair_apply_of_mem (hr : 0 < r)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    {a : M} (ha : a ∈ T) {y : M} (hy : y ∈ (D.chart k a).symm '' closedBall 0 r) :
    (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y =
      (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) y := by
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply,
    D.sum_apply_eq_of_mem (x := fun b ↦ b)
      (t := fun b ↦ D.criticalPointCorrection k b r 0 (D.peakPair k b c s))
      (fun b _ _ hy ↦ D.criticalPointCorrection_apply_eq_zero hr 0 _ hy) hd ha hy]

/-- **The summed change at a centre.** Under the hypotheses of
`RescaledUnitaryCharts.sub_smul_sum_criticalPointCorrection_peakPair_apply_of_mem`, for
`k₀ ≤ k`, at a centre `a ∈ T` the section changed at every centre of `T` takes the value of
the section changed at `a` alone. -/
theorem sub_smul_sum_criticalPointCorrection_peakPair_apply_self (hk : k₀ ≤ k) (hr : 0 < r)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    {a : M} (ha : a ∈ T) :
    (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) a =
      (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) a :=
  D.sub_smul_sum_criticalPointCorrection_peakPair_apply_of_mem hr hd ha
    ⟨0, mem_closedBall_self hr.le, D.chart_symm_zero hk a⟩

variable [T2Space M]

/-- **The summed change near one of the balls.** Let `k₀ ≤ k` and `0 < r < ρ₀ * √k`, and let
the images under `(D.chart k a).symm` of the closed balls of radius `r` about the centres `a ∈ T`
be pairwise disjoint. Near a point of the image of the closed ball about `a ∈ T`, the section
changed at every centre of `T` is the section changed at `a` alone. -/
theorem eventually_sub_smul_sum_criticalPointCorrection_peakPair_eq_of_mem (hk : k₀ ≤ k)
    (hr : 0 < r) (hrk : r < ρ₀ * √k)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    {a : M} (ha : a ∈ T) {y : M} (hy : y ∈ (D.chart k a).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y,
      (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y' =
        (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) y' := by
  simp only [sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact D.eventually_add_sum_apply_eq_of_mem (x := fun b ↦ b) s hk hrk
    (fun b _ _ hy ↦ by simp [D.criticalPointCorrection_apply_eq_zero hr 0 _ hy]) hd ha hy

/-- **The summed change away from the balls.** Let `k₀ ≤ k` and `0 < r < ρ₀ * √k`. Near a point
that lies in none of the images under `(D.chart k a).symm` of the closed balls of radius `r`
about the centres `a ∈ T`, the section changed at every centre of `T` is `s`. -/
theorem eventually_sub_smul_sum_criticalPointCorrection_peakPair_eq_self (hk : k₀ ≤ k)
    (hr : 0 < r) (hrk : r < ρ₀ * √k) {y : M}
    (hy : ∀ a ∈ T, y ∉ (D.chart k a).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y,
      (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y' = s y' := by
  simp only [sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact D.eventually_add_sum_apply_eq_self (x := fun b ↦ b) s hk hrk
    (fun b _ _ hy ↦ by simp [D.criticalPointCorrection_apply_eq_zero hr 0 _ hy]) hy

/-! ### Smoothness -/

/-- **The reading of the summed change is smooth.** For `k₀ ≤ k` with `k ≠ 0`, `0 < r ≤ 1` and
`r < ρ₀ * √k`, if `s` has a `C^m` reading at `0` in the chart centred at every point, so has the
section changed at every centre of `T`. The balls need not be disjoint. -/
theorem contDiffAt_reading_sub_smul_sum_criticalPointCorrection_peakPair {m : ℕ∞}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k)
    (hs : ∀ y, ContDiffAt ℝ m (D.reading k y s) 0) (y : M) :
    ContDiffAt ℝ m (D.reading k y
      (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s))) 0 := by
  rw [reading_sub, reading_smul, reading_sum, Finset.sum_fn]
  exact (hs y).sub ((ContDiffAt.sum fun b _ ↦
    D.contDiffAt_reading_criticalPointCorrection_peakPair hk hk0 b hr hr1 hrk c 0 hs y).const_smul
      c⁻¹)

/-- **The summed change is smooth.** For `ρ₀ > 0`, `k₀ ≤ k` with `k ≠ 0`, `0 < r ≤ 1` and
`r < ρ₀ * √k`, if `s` has a `C^m` reading at `0` in the chart centred at every point, then the
section changed at every centre of `T` is `C^m` as a map into the total space of
`PowerBundle P k`. -/
theorem contMDiff_sub_smul_sum_criticalPointCorrection_peakPair (hρ₀ : 0 < ρ₀) {m : ℕ∞}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k)
    (hs : ∀ y, ContDiffAt ℝ m (D.reading k y s) 0) :
    ContMDiff I (I.prod 𝓘(ℝ, 𝕃[k])) m fun y ↦ TotalSpace.mk' (𝕃[k]) y
      ((s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y) :=
  fun y ↦ D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0
    (D.contDiffAt_reading_sub_smul_sum_criticalPointCorrection_peakPair hk hk0 hr hr1 hrk hs y)

/-! ### The covariant derivative of the summed change -/

/-- **The covariant derivative of the summed change on one of the balls.** Let `ρ₀ > 0`,
`k₀ ≤ k` with `k ≠ 0`, `0 < r ≤ 1` and `r < ρ₀ * √k`, let `s` have a `C^1` reading at `0` in the
chart centred at every point, and let the images under `(D.chart k a).symm` of the closed balls
of radius `r` about the centres `a ∈ T` be pairwise disjoint. At a point of the image of the
closed ball about `a ∈ T`, the covariant derivative of the section changed at every centre of `T`
is that of the section changed at `a` alone. -/
theorem powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_mem (hρ₀ : 0 < ρ₀)
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k)
    (hs : ∀ y, ContDiffAt ℝ 1 (D.reading k y s) 0)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    {a : M} (ha : a ∈ T) {y : M} (hy : y ∈ (D.chart k a).symm '' closedBall 0 r) :
    powerConnection α k
        (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y =
      powerConnection α k (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) y :=
  (powerConnection α k).isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
    ((D.contMDiff_sub_smul_sum_criticalPointCorrection_peakPair hρ₀ hk hk0 hr hr1 hrk hs y)
      |>.mdifferentiableAt one_ne_zero)
    (D.eventually_sub_smul_sum_criticalPointCorrection_peakPair_eq_of_mem hk hr hrk hd ha hy)

/-- **The covariant derivative of the summed change away from the balls.** Let `ρ₀ > 0`,
`k₀ ≤ k` with `k ≠ 0`, `0 < r ≤ 1` and `r < ρ₀ * √k`, and let `s` have a `C^1` reading at `0` in
the chart centred at every point. At a point that lies in none of the images under
`(D.chart k a).symm` of the closed balls of radius `r` about the centres `a ∈ T`, the covariant
derivative of the section changed at every centre of `T` is that of `s`. -/
theorem powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_forall_notMem
    (hρ₀ : 0 < ρ₀) (hk : k₀ ≤ k) (hk0 : k ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k)
    (hs : ∀ y, ContDiffAt ℝ 1 (D.reading k y s) 0) {y : M}
    (hy : ∀ a ∈ T, y ∉ (D.chart k a).symm '' closedBall 0 r) :
    powerConnection α k
        (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y =
      powerConnection α k s y :=
  (powerConnection α k).isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
    ((D.contMDiff_sub_smul_sum_criticalPointCorrection_peakPair hρ₀ hk hk0 hr hr1 hrk hs y)
      |>.mdifferentiableAt one_ne_zero)
    (D.eventually_sub_smul_sum_criticalPointCorrection_peakPair_eq_self hk hr hrk hy)

/-! ### The zero set -/

/-- **The summed change leaves `s` alone near its zero set.** Let `k₀ ≤ k` and
`0 < r < ρ₀ * √k`, and let the images under `(D.chart k a).symm` of the closed balls of radius `r`
about the centres `a ∈ T` miss the zero set of `s`. Then the section changed at every centre of
`T` agrees with `s` on a neighbourhood of `{y | s y = 0}`. -/
theorem eventually_nhdsSet_sub_smul_sum_criticalPointCorrection_peakPair_eq_self (hk : k₀ ≤ k)
    (hr : 0 < r) (hrk : r < ρ₀ * √k)
    (hZ : ∀ a ∈ T, Disjoint ((D.chart k a).symm '' closedBall 0 r) {y | s y = 0}) :
    ∀ᶠ y in 𝓝ˢ {y | s y = 0},
      (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y = s y := by
  simp only [sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact D.eventually_nhdsSet_add_sum_apply_eq_self (x := fun b ↦ b) s hk hrk
    (fun b _ _ hy ↦ by simp [D.criticalPointCorrection_apply_eq_zero hr 0 _ hy]) hZ

omit [T2Space M] in
/-- **The zero set of the summed change.** Let `0 < r`, and let the images `K a` under
`(D.chart k a).symm` of the closed balls of radius `r` about the centres `a ∈ T` be pairwise
disjoint and miss the zero set of `s`. If, for each `a ∈ T`, the section changed at `a` alone
has no zero on `K a`, then the section changed at every centre of `T` has the zero set of
`s`. -/
theorem setOf_sub_smul_sum_criticalPointCorrection_peakPair_eq_zero (hr : 0 < r)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    (hZ : ∀ a ∈ T, Disjoint ((D.chart k a).symm '' closedBall 0 r) {y | s y = 0})
    (hne : ∀ a ∈ T, ∀ y ∈ (D.chart k a).symm '' closedBall 0 r,
      (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) y ≠ 0) :
    {y | (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y = 0} =
      {y | s y = 0} := by
  simp only [sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hne ⊢
  exact D.setOf_add_sum_apply_eq_zero (x := fun b ↦ b) s
    (fun b _ _ hy ↦ by simp [D.criticalPointCorrection_apply_eq_zero hr 0 _ hy]) hd hZ hne

/-! ### Quasiholomorphy, zeros of `∂` and nondegenerate centres -/

section Sum

variable {κ : ℝ}

/-- **The summed change is quasiholomorphic.** Let `ρ₀ > 0`, `k₀ ≤ k` with `k ≠ 0`, `0 < r ≤ 1`
and `r < ρ₀ * √k`, let `s` have a `C^1` reading at `0` in the chart centred at every point, and
let the images `K a = (D.chart k a).symm '' closedBall 0 r` of the closed balls about the centres
`a ∈ T` be pairwise disjoint. If, for each `a ∈ T`, the section changed at `a` alone satisfies
`‖∂̄‖ ≤ κ ‖∂‖` on `K a`, and `s` satisfies it outside every `K a`, then the section changed at
every centre of `T` is `κ`-quasiholomorphic. -/
theorem isQuasiholomorphic_sub_smul_sum_criticalPointCorrection_peakPair
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (hρ₀ : 0 < ρ₀) (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k)
    (hs : ∀ y, ContDiffAt ℝ 1 (D.reading k y s) 0)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    (hin : ∀ a ∈ T, ∀ z : StdSpace ι, ‖z‖ ≤ r →
      ‖J.zeroOnePart (powerConnection α k
          (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z))‖ ≤
        κ * ‖J.oneZeroPart (powerConnection α k
          (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z))‖)
    (hout : ∀ x, (∀ a ∈ T, x ∉ (D.chart k a).symm '' closedBall 0 r) →
      ‖J.zeroOnePart (powerConnection α k s x)‖ ≤ κ * ‖J.oneZeroPart (powerConnection α k s x)‖) :
    IsQuasiholomorphic J α k κ
      (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) := by
  refine isQuasiholomorphic_def.2 fun x ↦ ?_
  by_cases hx : ∃ a ∈ T, x ∈ (D.chart k a).symm '' closedBall 0 r
  · obtain ⟨a, ha, z, hz, rfl⟩ := hx
    rw [D.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_mem hρ₀ hk hk0 hr hr1
      hrk hs hd ha ⟨z, hz, rfl⟩]
    exact hin a ha z (mem_closedBall_zero_iff.1 hz)
  · push Not at hx
    rw [D.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_forall_notMem hρ₀ hk hk0
      hr hr1 hrk hs hx]
    exact hout x hx

/-- **The zeros of `∂` of the summed change.** In the setting of
`isQuasiholomorphic_sub_smul_sum_criticalPointCorrection_peakPair`, if, for each `a ∈ T`, the
`(1,0)`-part of `D_k` of the section changed at `a` alone vanishes at no
`(D.chart k a).symm z` with `0 < ‖z‖ ≤ r`, and that of `s` vanishes at no point outside every
`K a`, then the `(1,0)`-part of `D_k` of the section changed at every centre of `T` vanishes only
at points of `T`. -/
theorem mem_of_oneZeroPart_powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_eq_zero
    (hρ₀ : 0 < ρ₀) (hk : k₀ ≤ k) (hk0 : k ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k)
    (hs : ∀ y, ContDiffAt ℝ 1 (D.reading k y s) 0)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    (hin : ∀ a ∈ T, ∀ z : StdSpace ι, 0 < ‖z‖ → ‖z‖ ≤ r →
      J.oneZeroPart (powerConnection α k
          (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z)) ≠ 0)
    (hout : ∀ x, (∀ a ∈ T, x ∉ (D.chart k a).symm '' closedBall 0 r) →
      J.oneZeroPart (powerConnection α k s x) ≠ 0)
    {x : M} (hx : J.oneZeroPart (powerConnection α k
      (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) x) = 0) :
    x ∈ T := by
  by_cases hxT : ∃ a ∈ T, x ∈ (D.chart k a).symm '' closedBall 0 r
  · obtain ⟨a, ha, z, hz, rfl⟩ := hxT
    rcases (norm_nonneg z).eq_or_lt with hz0 | hz0
    · rwa [norm_eq_zero.1 hz0.symm, D.chart_symm_zero hk a]
    · rw [D.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_mem hρ₀ hk hk0 hr hr1
        hrk hs hd ha ⟨z, hz, rfl⟩] at hx
      exact absurd hx (hin a ha z hz0 (mem_closedBall_zero_iff.1 hz))
  · push Not at hxT
    rw [D.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_forall_notMem hρ₀ hk hk0
      hr hr1 hrk hs hxT] at hx
    exact absurd hx (hout x hxT)

/-- **Nondegenerate centres of the summed change.** Let `k₀ ≤ k`, `0 < r < ρ₀ * √k`, and let the
images under `(D.chart k a).symm` of the closed balls of radius `r` about the centres `a ∈ T` be
pairwise disjoint. If a centre `a ∈ T` is a nondegenerate critical point of `-log ‖·‖` of the
section changed at `a` alone, it is one of `-log ‖·‖` of the section changed at every centre of
`T`. -/
theorem
    isManifoldNondegenerateCriticalPoint_neg_log_norm_sub_smul_sum_criticalPointCorrection_peakPair
    (hk : k₀ ≤ k) (hr : 0 < r) (hrk : r < ρ₀ * √k)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    {a : M} (ha : a ∈ T)
    (h : IsManifoldNondegenerateCriticalPoint I (fun y ↦ -Real.log
      ‖(s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) y‖) a) :
    IsManifoldNondegenerateCriticalPoint I (fun y ↦ -Real.log
      ‖(s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y‖) a := by
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [D.eventually_sub_smul_sum_criticalPointCorrection_peakPair_eq_of_mem
    (s := s) (c := c) hk hr hrk hd ha ⟨0, mem_closedBall_self hr.le, D.chart_symm_zero hk a⟩]
    with y hy
  rw [hy]

end Sum

end RescaledUnitaryCharts

/-! ### Around the zeros of `∇′s` of a uniformly transverse sequence -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

/-- **The summed change around the zeros of `∇′s`.** Let the metric of `M` be
`g(v, w) = σ(v, J w)` for a compatible pair, `α` a connection form, `ρ₀ > 0` and `η > 0`, and let
`s` be asymptotically holomorphic and uniformly transverse with constant `η`. There is `R > 0`
such that for every `0 < r ≤ R`, for `k` large, every `c` and every finite set `T` of points
where the `(1,0)`-part of `powerConnection α k (s k)` vanishes, whose images `K a` under
`(D.chart k a).symm` of the closed balls of radius `r` are pairwise disjoint, the section `s k`
changed at every centre of `T` agrees with `s k` near the zero set of `s k`, and has the zero set
of `s k` as soon as, for each `a ∈ T`, the section changed at `a` alone has no zero on `K a`. -/
theorem IsUniformlyTransverse.exists_eventually_sub_smul_sum_criticalPointCorrection_peakPair
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ (c : ℂ) (T : Finset M),
      (∀ a ∈ T, J.oneZeroPart (powerConnection α k (s k) a) = 0) →
      (T : Set M).PairwiseDisjoint (fun a ↦ (D.chart k a).symm '' closedBall 0 r) →
      (∀ᶠ y in 𝓝ˢ {y | s k y = 0},
        (s k - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c (s k))) y =
          s k y) ∧
      ((∀ a ∈ T, ∀ y ∈ (D.chart k a).symm '' closedBall 0 r,
          (s k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s k))) y ≠ 0) →
        {y | (s k - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0
            (D.peakPair k b c (s k))) y = 0} = {y | s k y = 0}) := by
  obtain ⟨R, hR, hZ⟩ :=
    ht.exists_eventually_disjoint_image_closedBall_of_oneZeroPart_eq_zero D hg hJ hα hρ₀ hη hs
  refine ⟨R, hR, fun r hr hrR ↦ ?_⟩
  filter_upwards [hZ, Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt r hρ₀]
    with k hZk hk hrk c T hT hd
  have hZT : ∀ a ∈ T, Disjoint ((D.chart k a).symm '' closedBall 0 r) {y | s k y = 0} :=
    fun a ha ↦ (hZk a (hT a ha)).mono_left (Set.image_mono (closedBall_subset_closedBall hrR))
  exact ⟨D.eventually_nhdsSet_sub_smul_sum_criticalPointCorrection_peakPair_eq_self hk hr hrk hZT,
    D.setOf_sub_smul_sum_criticalPointCorrection_peakPair_eq_zero hr hd hZT⟩

end SymplecticGeometry

end
