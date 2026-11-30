/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.DisjointBalls
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial

/-!
# The pencil map of a pair changed on disjoint chart balls

In Donaldson's construction of Lefschetz pencils, a pair `s` of sections is changed at once near
each of finitely many points `x i`, `i ∈ S`: the change is `∑ i ∈ S, t i`, where each `t i` is a
pair of sections vanishing off the image `(D.chart k (x i)).symm '' ball 0 r`, and the images
`K i = (D.chart k (x i)).symm '' closedBall 0 r` are pairwise disjoint. At a base point `x i`,
`t i` adds the base-point correction to both components; at a critical point it subtracts the
critical-point correction from one of them. This file shows that everything the construction
reads of the summed pair `s + ∑ i ∈ S, t i` can be read off one ball at a time.

## Main results

* Near each point of `K i`, the summed pair is `s + t i`, and near each point outside every `K i`
  it is `s` (`SymplecticGeometry.RescaledUnitaryCharts.eventually_add_sum_apply_eq_of_mem`,
  `SymplecticGeometry.RescaledUnitaryCharts.eventually_add_sum_apply_eq_self`).
* Hence there the pencil map, its smoothness and the inequality `‖∂̄f‖ < ‖∂f‖` for the pencil
  quotient `f` of the pair or of its swap are those of `s + t i`, respectively of `s`
  (`SymplecticGeometry.RescaledUnitaryCharts.pencilMap_add_sum_eqOn`,
  `SymplecticGeometry.RescaledUnitaryCharts.contMDiffAt_pencilMap_add_sum_iff_of_mem`,
  `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_add_sum_iff_of_mem`
  and their analogues off the balls and for the swap).
* The pencil map of the summed pair is the linear model near a corrected base point, and has a
  Lefschetz chart at a corrected critical point
  (`SymplecticGeometry.RescaledUnitaryCharts.pencilMap_add_sum_basePointCorrection_chart_symm`,
  `SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_add_sum_criticalPointCorrection`,
  `SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_add_sum_criticalPointCorrection_swap`).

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
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
  {κ : Type*} {S : Finset κ} {k : ℕ} {x : κ → M} {r : ℝ}
  {t : κ → Π y, PowerBundle P k y × PowerBundle P k y}
  (s : Π y, PowerBundle P k y × PowerBundle P k y)

/-! ### The summed pair near a point -/

section Germ

variable [T2Space M]

/-- **The summed pair near one of the chart balls.** Let `k₀ ≤ k` and `r < ρ₀ * √k`, and let each
pair `t j`, `j ∈ S`, vanish off the image under `(D.chart k (x j)).symm` of the ball of radius
`r`, the images of the closed balls of radius `r` being pairwise disjoint. Near a point of the
image of the closed ball of `i ∈ S`, the pair `s + ∑ j ∈ S, t j` is `s + t i`. -/
theorem eventually_add_sum_apply_eq_of_mem (hk : k₀ ≤ k) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) {y : M} (hy : y ∈ (D.chart k (x i)).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y, (s + ∑ j ∈ S, t j) y' = (s + t i) y' := by
  filter_upwards [D.eventually_sum_apply_eq hk hr ht hi fun j hj hji hyj ↦
    Set.disjoint_left.1 (hd hj hi hji) hyj hy] with y' hy'
  rw [Pi.add_apply, Pi.add_apply, hy']

/-- **The summed pair away from the chart balls.** Let `k₀ ≤ k` and `r < ρ₀ * √k`, and let each
pair `t i`, `i ∈ S`, vanish off the image under `(D.chart k (x i)).symm` of the ball of radius
`r`. Near a point that lies in none of the images of the closed balls of radius `r`, the pair
`s + ∑ i ∈ S, t i` is `s`. -/
theorem eventually_add_sum_apply_eq_self (hk : k₀ ≤ k) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0) {y : M}
    (hy : ∀ i ∈ S, y ∉ (D.chart k (x i)).symm '' closedBall 0 r) :
    ∀ᶠ y' in 𝓝 y, (s + ∑ i ∈ S, t i) y' = s y' := by
  filter_upwards [D.eventually_sum_apply_eq_zero hk hr ht hy] with y' hy'
  rw [Pi.add_apply, hy', add_zero]

end Germ

/-! ### The pencil map of the summed pair -/

section PencilMap

/-- **The pencil map of the summed pair on one of the chart balls.** If each pair `t j`, `j ∈ S`,
vanishes off the image under `(D.chart k (x j)).symm` of the ball of radius `r`, and the images
of the closed balls of radius `r` are pairwise disjoint, then on the image of the closed ball of
`i ∈ S` the pencil map of `s + ∑ j ∈ S, t j` is that of `s + t i`. -/
theorem pencilMap_add_sum_eqOn
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) :
    Set.EqOn (pencilMap k (s + ∑ j ∈ S, t j)) (pencilMap k (s + t i))
      ((D.chart k (x i)).symm '' closedBall 0 r) := fun y hy ↦ by
  rw [pencilMap_def, pencilMap_def, Pi.add_apply, Pi.add_apply, D.sum_apply_eq_of_mem ht hd hi hy]

variable [T2Space M]

/-- **The smoothness of the pencil map of the summed pair on a chart ball.** Under the hypotheses
of `SymplecticGeometry.RescaledUnitaryCharts.eventually_add_sum_apply_eq_of_mem`, at a point of
the image of the closed ball of `i ∈ S`, the pencil map of `s + ∑ j ∈ S, t j` is `C^n` if and only
if that of `s + t i` is. -/
theorem contMDiffAt_pencilMap_add_sum_iff_of_mem {n : ℕ∞} (hk : k₀ ≤ k) (hr : r < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) {y : M} (hy : y ∈ (D.chart k (x i)).symm '' closedBall 0 r) :
    ContMDiffAt I 𝓘(ℝ, Fin 1 → ℂ) n (pencilMap k (s + ∑ j ∈ S, t j)) y ↔
      ContMDiffAt I 𝓘(ℝ, Fin 1 → ℂ) n (pencilMap k (s + t i)) y :=
  (pencilMap_eventuallyEq
    (D.eventually_add_sum_apply_eq_of_mem s hk hr ht hd hi hy)).contMDiffAt_iff

/-- **The smoothness of the pencil map of the summed pair away from the chart balls.** Under the
hypotheses of `SymplecticGeometry.RescaledUnitaryCharts.eventually_add_sum_apply_eq_self`, at a
point that lies in none of the images of the closed balls of radius `r`, the pencil map of
`s + ∑ i ∈ S, t i` is `C^n` if and only if that of `s` is. -/
theorem contMDiffAt_pencilMap_add_sum_iff_of_forall_notMem {n : ℕ∞} (hk : k₀ ≤ k)
    (hr : r < ρ₀ * √k) (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    {y : M} (hy : ∀ i ∈ S, y ∉ (D.chart k (x i)).symm '' closedBall 0 r) :
    ContMDiffAt I 𝓘(ℝ, Fin 1 → ℂ) n (pencilMap k (s + ∑ i ∈ S, t i)) y ↔
      ContMDiffAt I 𝓘(ℝ, Fin 1 → ℂ) n (pencilMap k s) y :=
  (pencilMap_eventuallyEq (D.eventually_add_sum_apply_eq_self s hk hr ht hy)).contMDiffAt_iff

/-- **`∂̄ < ∂` for the summed pair on a chart ball.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.eventually_add_sum_apply_eq_of_mem`, at a point `y` of
the image of the closed ball of `i ∈ S`, and for any almost complex structure `J'`, the pencil
quotient `f` of `s + ∑ j ∈ S, t j` satisfies `‖∂̄f y‖ < ‖∂f y‖` if and only if that of `s + t i`
does. -/
theorem norm_dbarFunction_lt_norm_delFunction_add_sum_iff_of_mem (hk : k₀ ≤ k)
    (hr : r < ρ₀ * √k) (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) {y : M} (hy : y ∈ (D.chart k (x i)).symm '' closedBall 0 r)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (J' : SmoothAlmostComplexStructure I M) :
    ‖J'.dbarFunction (pencilQuotient k (s + ∑ j ∈ S, t j)) y‖ <
        ‖J'.delFunction (pencilQuotient k (s + ∑ j ∈ S, t j)) y‖ ↔
      ‖J'.dbarFunction (pencilQuotient k (s + t i)) y‖ <
        ‖J'.delFunction (pencilQuotient k (s + t i)) y‖ := by
  have h := pencilQuotient_eventuallyEq (D.eventually_add_sum_apply_eq_of_mem s hk hr ht hd hi hy)
  rw [J'.dbarFunction_congr_of_eventuallyEq h, J'.delFunction_congr_of_eventuallyEq h]

/-- **`∂̄ < ∂` for the swapped summed pair on a chart ball.**
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_add_sum_iff_of_mem`
for the pencil quotients of the swapped pairs `y ↦ ((s + ∑ j ∈ S, t j) y).swap` and
`y ↦ ((s + t i) y).swap`. -/
theorem norm_dbarFunction_lt_norm_delFunction_add_sum_swap_iff_of_mem (hk : k₀ ≤ k)
    (hr : r < ρ₀ * √k) (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) {y : M} (hy : y ∈ (D.chart k (x i)).symm '' closedBall 0 r)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (J' : SmoothAlmostComplexStructure I M) :
    ‖J'.dbarFunction (pencilQuotient k fun y ↦ ((s + ∑ j ∈ S, t j) y).swap) y‖ <
        ‖J'.delFunction (pencilQuotient k fun y ↦ ((s + ∑ j ∈ S, t j) y).swap) y‖ ↔
      ‖J'.dbarFunction (pencilQuotient k fun y ↦ ((s + t i) y).swap) y‖ <
        ‖J'.delFunction (pencilQuotient k fun y ↦ ((s + t i) y).swap) y‖ := by
  have h := pencilQuotient_eventuallyEq
    ((D.eventually_add_sum_apply_eq_of_mem s hk hr ht hd hi hy).mono fun y' hy' ↦
      congrArg Prod.swap hy')
  rw [J'.dbarFunction_congr_of_eventuallyEq h, J'.delFunction_congr_of_eventuallyEq h]

/-- **`∂̄ < ∂` for the summed pair away from the chart balls.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.eventually_add_sum_apply_eq_self`, at a point `y` that
lies in none of the images of the closed balls of radius `r`, and for any almost complex
structure `J'`, the pencil quotient `f` of `s + ∑ i ∈ S, t i` satisfies `‖∂̄f y‖ < ‖∂f y‖` if and
only if that of `s` does. -/
theorem norm_dbarFunction_lt_norm_delFunction_add_sum_iff_of_forall_notMem (hk : k₀ ≤ k)
    (hr : r < ρ₀ * √k) (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    {y : M} (hy : ∀ i ∈ S, y ∉ (D.chart k (x i)).symm '' closedBall 0 r)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (J' : SmoothAlmostComplexStructure I M) :
    ‖J'.dbarFunction (pencilQuotient k (s + ∑ i ∈ S, t i)) y‖ <
        ‖J'.delFunction (pencilQuotient k (s + ∑ i ∈ S, t i)) y‖ ↔
      ‖J'.dbarFunction (pencilQuotient k s) y‖ < ‖J'.delFunction (pencilQuotient k s) y‖ := by
  have h := pencilQuotient_eventuallyEq (D.eventually_add_sum_apply_eq_self s hk hr ht hy)
  rw [J'.dbarFunction_congr_of_eventuallyEq h, J'.delFunction_congr_of_eventuallyEq h]

/-- **`∂̄ < ∂` for the swapped summed pair away from the chart balls.**
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_add_sum_iff_of_forall_notMem`
for the pencil quotients of the swapped pairs `y ↦ ((s + ∑ i ∈ S, t i) y).swap` and
`y ↦ (s y).swap`. -/
theorem norm_dbarFunction_lt_norm_delFunction_add_sum_swap_iff_of_forall_notMem (hk : k₀ ≤ k)
    (hr : r < ρ₀ * √k) (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    {y : M} (hy : ∀ i ∈ S, y ∉ (D.chart k (x i)).symm '' closedBall 0 r)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (J' : SmoothAlmostComplexStructure I M) :
    ‖J'.dbarFunction (pencilQuotient k fun y ↦ ((s + ∑ i ∈ S, t i) y).swap) y‖ <
        ‖J'.delFunction (pencilQuotient k fun y ↦ ((s + ∑ i ∈ S, t i) y).swap) y‖ ↔
      ‖J'.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ <
        ‖J'.delFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ := by
  have h := pencilQuotient_eventuallyEq
    ((D.eventually_add_sum_apply_eq_self s hk hr ht hy).mono fun y' hy' ↦ congrArg Prod.swap hy')
  rw [J'.dbarFunction_congr_of_eventuallyEq h, J'.delFunction_congr_of_eventuallyEq h]

end PencilMap

/-! ### The summed pair at corrected base and critical points -/

section Corrections

open Projectivization

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- For `ρ ≤ r`, the source of the chart at a critical point `x` of radius `ρ` lies in the
image under `(D.chart k x).symm` of the closed ball of radius `r`. -/
theorem criticalPointChart_source_subset_image_closedBall (k : ℕ) (x : M)
    {ρ r : ℝ} (hρr : ρ ≤ r) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    (D.criticalPointChart k x ρ A).source ⊆ (D.chart k x).symm '' closedBall 0 r := by
  rw [criticalPointChart_source]
  rintro y ⟨hys, hyb⟩
  exact ⟨D.chart k x y, closedBall_subset_closedBall hρr (ball_subset_closedBall hyb),
    (D.chart k x).left_inv hys⟩

/-- **The pencil map of the summed pair near a corrected base point.** Let each pair `t j`,
`j ∈ S`, vanish off the image under `(D.chart k (x j)).symm` of the ball of radius `r`, the
images of the closed balls of radius `r` being pairwise disjoint, and let `t i`, for `i ∈ S`,
add to both components of `s` their base-point corrections at `x i` with radius `r`. Under the
hypotheses of `SymplecticGeometry.RescaledUnitaryCharts.pencilMap_basePointCorrection_chart_symm`,
for every `z ≠ 0` in the closed ball of radius `r / 2`, the pencil map of `s + ∑ j ∈ S, t j`
takes at `(D.chart k (x i)).symm z` the value `g • [w]`, for
`w = (complexToRealEuclidean (Fin 2)).symm z`. -/
theorem pencilMap_add_sum_basePointCorrection_chart_symm
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    (hk : k₀ ≤ k) (hrk : r / 2 < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S)
    (hti : t i = fun y ↦ (D.basePointCorrection k (x i) r (fun y ↦ (s y).1) y,
      D.basePointCorrection k (x i) r (fun y ↦ (s y).2) y))
    (g : GL (Fin 2) ℂ)
    (hg : ∀ w : Fin 2 → ℂ,
      g • w = ![modelDel (D.reading k (x i) fun y ↦ (s y).1) 0 (complexToRealEuclidean (Fin 2) w),
        modelDel (D.reading k (x i) fun y ↦ (s y).2) 0 (complexToRealEuclidean (Fin 2) w)])
    {z : StdSpace (Fin 2)} (hz : z ∈ closedBall 0 (r / 2)) (hz0 : z ≠ 0) :
    pencilMap k (s + ∑ j ∈ S, t j) ((D.chart k (x i)).symm z) =
      g • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
        ((LinearEquiv.map_ne_zero_iff _).2 hz0) := by
  have hr : 0 ≤ r := by linarith [dist_nonneg.trans (mem_closedBall.1 hz)]
  have hzr : z ∈ closedBall (0 : StdSpace (Fin 2)) r :=
    closedBall_subset_closedBall (by linarith) hz
  have he : s + t i = fun y ↦ ((s y).1 + D.basePointCorrection k (x i) r (fun y ↦ (s y).1) y,
      (s y).2 + D.basePointCorrection k (x i) r (fun y ↦ (s y).2) y) := by
    funext y
    rw [hti, Pi.add_apply, Prod.add_def]
  rw [D.pencilMap_add_sum_eqOn s ht hd hi ⟨z, hzr, rfl⟩, he]
  exact D.pencilMap_basePointCorrection_chart_symm hk (x i) hrk s g hg hz hz0

/-- **The Lefschetz chart of the summed pair at a corrected critical point.** Let each pair
`t j`, `j ∈ S`, vanish off the image under `(D.chart k (x j)).symm` of the ball of radius `r`,
the images of the closed balls of radius `r` being pairwise disjoint, and let `t i`, for `i ∈ S`,
subtract from the second component of `s` its critical-point correction at `x i` with radius `r`
and shift `c`. Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_criticalPointCorrection` at `a = x i`,
the chart `D.criticalPointChart k (x i) (r / 4) A` is a Lefschetz chart at `x i` of the pencil
map `π` of `s + ∑ j ∈ S, t j`, for `J'` and the affine chart `affineChart 0`, and `π (x i)` has
affine coordinate `q 0 + c`, for `q = D.quotientReading k (x i) s`. -/
theorem isLefschetzChart_add_sum_criticalPointCorrection
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    (hk : k₀ ≤ k) (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) (c : ℂ)
    (hti : t i = fun y ↦ (0, -D.criticalPointCorrection k (x i) r c s y))
    (hs : ∀ z ∈ closedBall (0 : StdSpace (Fin 2)) (r / 2),
      D.reading k (x i) (fun y ↦ (s y).1) z ≠ 0)
    {A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hA : ∀ z, D.quotientModel k (x i) s c z = D.quotientReading k (x i) s 0 + c +
      LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)))
    {J' : SmoothAlmostComplexStructure I M}
    (hJ' : ∀ z ∈ ball 0 (r / 4),
      J'.chartPushforward (D.chart k (x i)).toOpenPartialHomeomorph z =
        stdComplexStructureCLM (Fin 2)) :
    IsLefschetzChart J' (pencilMap k (s + ∑ j ∈ S, t j)) (x i)
        (D.criticalPointChart k (x i) (r / 4) A) 0 ∧
      affineChart 0 (pencilMap k (s + ∑ j ∈ S, t j) (x i)) 0 =
        D.quotientReading k (x i) s 0 + c := by
  obtain ⟨h₁, h₂⟩ := D.isLefschetzChart_criticalPointCorrection hk hr hrk c hs hA hJ'
  have he : s + t i = fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k (x i) r c s y) := by
    funext y
    rw [hti, Pi.add_apply, Prod.add_def, add_zero, ← sub_eq_add_neg]
  have heq := D.pencilMap_add_sum_eqOn s ht hd hi
  rw [he] at heq
  have hsub := D.criticalPointChart_source_subset_image_closedBall k (x i)
    (by linarith : r / 4 ≤ r) A
  refine ⟨h₁.congr (heq.symm.mono hsub), ?_⟩
  rw [heq (hsub h₁.mem_source), h₂]

/-- **The Lefschetz chart of the summed pair at a corrected critical point, where the second
component dominates.** `isLefschetzChart_add_sum_criticalPointCorrection` for a pair `t i` that
subtracts from the first component of `s` the critical-point correction at `x i` of the swapped
pair `fun y ↦ (s y).swap`: under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_criticalPointCorrection_swap` at
`a = x i`, the chart `D.criticalPointChart k (x i) (r / 4) A` is a Lefschetz chart at `x i` of
the pencil map `π` of `s + ∑ j ∈ S, t j`, for `J'` and the affine chart `affineChart 1`, and
`π (x i)` has affine coordinate `q 0 + c` there, for `q` the reading at `x i` of the pencil
quotient of the swapped pair. -/
theorem isLefschetzChart_add_sum_criticalPointCorrection_swap
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    (hk : k₀ ≤ k) (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k)
    (ht : ∀ i ∈ S, ∀ y ∉ (D.chart k (x i)).symm '' ball 0 r, t i y = 0)
    (hd : (S : Set κ).PairwiseDisjoint fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r)
    {i : κ} (hi : i ∈ S) (c : ℂ)
    (hti : t i = fun y ↦ (-D.criticalPointCorrection k (x i) r c (fun y ↦ (s y).swap) y, 0))
    (hs : ∀ z ∈ closedBall (0 : StdSpace (Fin 2)) (r / 2),
      D.reading k (x i) (fun y ↦ (s y).2) z ≠ 0)
    {A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hA : ∀ z, D.quotientModel k (x i) (fun y ↦ (s y).swap) c z =
      D.quotientReading k (x i) (fun y ↦ (s y).swap) 0 + c +
        LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)))
    {J' : SmoothAlmostComplexStructure I M}
    (hJ' : ∀ z ∈ ball 0 (r / 4),
      J'.chartPushforward (D.chart k (x i)).toOpenPartialHomeomorph z =
        stdComplexStructureCLM (Fin 2)) :
    IsLefschetzChart J' (pencilMap k (s + ∑ j ∈ S, t j)) (x i)
        (D.criticalPointChart k (x i) (r / 4) A) 1 ∧
      affineChart 1 (pencilMap k (s + ∑ j ∈ S, t j) (x i)) 0 =
        D.quotientReading k (x i) (fun y ↦ (s y).swap) 0 + c := by
  obtain ⟨h₁, h₂⟩ := D.isLefschetzChart_criticalPointCorrection_swap hk hr hrk c hs hA hJ'
  have he : s + t i = fun y ↦
      ((s y).1 - D.criticalPointCorrection k (x i) r c (fun y ↦ (s y).swap) y, (s y).2) := by
    funext y
    rw [hti, Pi.add_apply, Prod.add_def, add_zero, ← sub_eq_add_neg]
  have heq := D.pencilMap_add_sum_eqOn s ht hd hi
  rw [he] at heq
  have hsub := D.criticalPointChart_source_subset_image_closedBall k (x i)
    (by linarith : r / 4 ≤ r) A
  refine ⟨h₁.congr (heq.symm.mono hsub), ?_⟩
  rw [heq (hsub h₁.mem_source), h₂]

end Corrections

end RescaledUnitaryCharts

end SymplecticGeometry

end
