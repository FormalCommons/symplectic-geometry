/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Inv
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroDistance

/-!
# The critical set of the pencil quotient

For a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`, the pencil quotient
`f = pencilQuotient k s` is the affine coordinate of the pencil map where `s⁰ ≠ 0`, and the
quotient `f'` of the swapped pair is the one where `s¹ ≠ 0`. This file collects the zeros of `∂f`
where `s⁰` carries at least half of the norm of `s`, and those of `∂f'` where `s¹` does, into
`SymplecticGeometry.pencilCriticalSet J k s`, and shows that for a uniformly transverse pair
these points are, for `k` large, finitely many, uniformly separated for the rescaled distance,
and uniformly far from the zeros of `s`.

## Main definitions

* `SymplecticGeometry.pencilCriticalSet J k s`: the union of the two sets above.

## Main results

* `SymplecticGeometry.delFunction_pencilQuotient_swap_eq_zero_iff`: where both components are
  nonzero, `∂f' = 0` exactly where `∂f = 0`, since `f' = f⁻¹` (`pencilQuotient_swap`) and
  `∂ (f⁻¹) = -(f ^ 2)⁻¹ • ∂f` (`TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv`).
* `IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_mem_pencilCriticalSet`,
  in the namespace `SymplecticGeometry.RescaledUnitaryCharts`:
  for a uniformly transverse pair, a zero `a` of `∂f` where the first component carries half of
  the norm is, for `k` large, at a fixed rescaled distance from every other point of the
  critical set. In the chart centred at `a`, the first component stays nonzero on a ball of
  fixed radius (`IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading`), so a
  point of the critical set there is a zero of `∂f` by the first result, and `∂f` has only one
  zero on that ball
  (`IsUniformlyTransverseQuotientDel.exists_eventually_delFunction_chart_symm_eq_zero`). The
  proof follows that of
  `IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero`,
  which separates the zeros of `∂f` only from each other.
* `IsUniformlyTransverseQuotientDel.exists_eventually_finite_pencilCriticalSet`, in the same
  namespace:
  for a uniformly transverse pair on a closed preconnected manifold, there are `ρ₁ > 0` and
  `c > 0` such that, for `k` large, the critical set of `s k` is finite, its distinct points
  are at rescaled distance at least `2 * ρ₁`, and each of its points `a` has `η ≤ ‖s k a‖` and
  is at rescaled distance at least `c` from every zero of `s k`. The previous result applies to
  `s` and to the swapped pair, since the critical set of the swapped pair is the same
  (`pencilCriticalSet_swap`), and `exists_eventually_le_rescaledDist_of_le_norm_prod` gives the
  distance to the zeros.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

section CriticalSet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ y, TopologicalSpace (P y)]
  [FiberBundle Circle P] [∀ y, MulAction Circleᵐᵒᵖ (P y)] [PrincipalBundle Circle P]
  (J : SmoothAlmostComplexStructure I M) {k : ℤ}

/-- The **critical set of the pencil quotient** of a pair `s = (s⁰, s¹)` of sections of
`PowerBundle P k`: the points `a` with `s⁰ a ≠ 0` and `‖s a‖ ≤ 2 * ‖s⁰ a‖` where `∂` of the
pencil quotient vanishes, together with the points with `s¹ a ≠ 0` and `‖s a‖ ≤ 2 * ‖s¹ a‖` where
`∂` of the pencil quotient of the swapped pair vanishes. -/
def pencilCriticalSet (k : ℤ) (s : Π y, PowerBundle P k y × PowerBundle P k y) : Set M :=
  {a | (s a).1 ≠ 0 ∧ ‖s a‖ ≤ 2 * ‖(s a).1‖ ∧ J.delFunction (pencilQuotient k s) a = 0} ∪
    {a | (s a).2 ≠ 0 ∧ ‖s a‖ ≤ 2 * ‖(s a).2‖ ∧
      J.delFunction (pencilQuotient k fun y ↦ (s y).swap) a = 0}

theorem pencilCriticalSet_def (k : ℤ) (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    pencilCriticalSet J k s =
      {a | (s a).1 ≠ 0 ∧ ‖s a‖ ≤ 2 * ‖(s a).1‖ ∧ J.delFunction (pencilQuotient k s) a = 0} ∪
        {a | (s a).2 ≠ 0 ∧ ‖s a‖ ≤ 2 * ‖(s a).2‖ ∧
          J.delFunction (pencilQuotient k fun y ↦ (s y).swap) a = 0} :=
  (rfl)

variable {J}

theorem mem_pencilCriticalSet_iff {s : Π y, PowerBundle P k y × PowerBundle P k y} {a : M} :
    a ∈ pencilCriticalSet J k s ↔
      ((s a).1 ≠ 0 ∧ ‖s a‖ ≤ 2 * ‖(s a).1‖ ∧ J.delFunction (pencilQuotient k s) a = 0) ∨
        ((s a).2 ≠ 0 ∧ ‖s a‖ ≤ 2 * ‖(s a).2‖ ∧
          J.delFunction (pencilQuotient k fun y ↦ (s y).swap) a = 0) := by
  rw [pencilCriticalSet_def, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]

/-- The swapped pair has the same critical set. -/
@[simp]
theorem pencilCriticalSet_swap (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    pencilCriticalSet J k (fun y ↦ (s y).swap) = pencilCriticalSet J k s := by
  rw [pencilCriticalSet_def, pencilCriticalSet_def, Set.union_comm]
  simp only [Prod.fst_swap, Prod.snd_swap, Prod.norm_swap, Prod.swap_swap]

/-- Where both components of the pair are nonzero, `∂` of the pencil quotient of the swapped pair
vanishes exactly where `∂` of the pencil quotient does: the first quotient is the inverse of the
second, which does not vanish there. -/
theorem delFunction_pencilQuotient_swap_eq_zero_iff
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} (h₀ : (s y).1 ≠ 0)
    (h₁ : (s y).2 ≠ 0) :
    J.delFunction (pencilQuotient k fun y ↦ (s y).swap) y = 0 ↔
      J.delFunction (pencilQuotient k s) y = 0 := by
  have hf : pencilQuotient k s y ≠ 0 := fun h ↦ h₁ (by
    rw [← pencilQuotient_smul_fst h₀, h, zero_smul])
  rw [show pencilQuotient k (fun y ↦ (s y).swap) = fun y ↦ (pencilQuotient k s y)⁻¹ from
    funext pencilQuotient_swap]
  exact J.delFunction_fun_inv_eq_zero_iff hf

end CriticalSet

/-! ### Separation of the critical set -/

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle Circle P] [∀ x, Nonempty (P x)]
  [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
  (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
  (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
  (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
  (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
  (ht₁ : IsUniformlyTransversePair J α η s) (ht : D.IsUniformlyTransverseQuotientDel η η' s)

include hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht

/-- **A zero of `∂` of the pencil quotient is far from the rest of the critical set.** Let `M`
be Hausdorff and preconnected, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form and `ρ₀ > 0`. Let the pair `s` of asymptotically holomorphic sequences be
uniformly transverse with constant `η > 0`, and uniformly transverse in the sense of `∂` of the
pencil quotient `f` with constants `η` and `η' > 0`. There is `ρ₁ > 0` such that, for `k` large,
every point `a` with `(s k a).1 ≠ 0`, `‖s k a‖ ≤ 2 * ‖(s k a).1‖` and `∂f a = 0` is at rescaled
distance at least `2 * ρ₁` from every other point of `pencilCriticalSet J k (s k)`. -/
theorem IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_mem_pencilCriticalSet
    [PreconnectedSpace M] :
    ∃ ρ₁ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a, (s k a).1 ≠ 0 → ‖s k a‖ ≤ 2 * ‖(s k a).1‖ →
      J.delFunction (pencilQuotient k (s k)) a = 0 →
      ∀ b ∈ pencilCriticalSet J k (s k), a ≠ b → 2 * ρ₁ ≤ rescaledDist I k a b := by
  obtain ⟨r, hr, hU⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_delFunction_chart_symm_eq_zero D hg hJ hα
      hρ₀ hη hη' one_pos hs₀ hs₁ ht
  obtain ⟨R, hR, hhalf⟩ :=
    hs₀.exists_eventually_half_le_norm_reading D hg hJ hα hρ₀ (half_pos hη)
  obtain ⟨ρ₁, hρ₁, hsep⟩ := D.exists_eventually_le_rescaledDist_of_chart_symm_mem hg hρ₀
    (S := fun k ↦ {a | (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧
      J.delFunction (pencilQuotient k (s k)) a = 0})
    (Z := fun k ↦ pencilCriticalSet J k (s k)) (lt_min hr (half_pos hR)) (by
      filter_upwards [hU, hhalf,
          IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le D hJ hα hρ₀ hη
            one_pos hs₀ hs₁ ht₁, Filter.eventually_ge_atTop k₀,
          Filter.eventually_ne_atTop 0]
        with k hUk hhk hηk hk₀ hk0 a ⟨hne, ha₁, ha⟩ w hw hb
      -- At a critical point `a`, `∂̄` dominates trivially and the reading of `∂f` vanishes at
      -- `0`, so `0` is the only point of the ball where `∂f` vanishes.
      have hd : 1 * ‖J.delFunction (pencilQuotient k (s k)) a‖ ≤
          ‖J.dbarFunction (pencilQuotient k (s k)) a‖ := by
        rw [ha, ContinuousLinearMap.opNorm_zero, mul_zero]
        exact ContinuousLinearMap.opNorm_nonneg _
      have h0 : ‖D.quotientDelReading k a (s k) 0‖ = 0 := by
        rw [D.norm_quotientDelReading_zero hg hk₀ hk0, ha, ContinuousLinearMap.opNorm_zero,
          mul_zero]
      have haη := hηk a hne ha₁ hd
      obtain ⟨z, -, -, huniq⟩ := hUk a haη ha₁ hd (by rw [h0]; positivity)
      have hw' := mem_closedBall_zero_iff.1 hw
      have hwr : w ∈ Metric.closedBall (0 : StdSpace ι) r :=
        mem_closedBall_zero_iff.2 (hw'.trans (min_le_left _ _))
      -- The first component does not vanish at the point `x` read at `w`, so a point of the
      -- critical set there is a zero of `∂f`.
      have hfst := hhk a (by linarith) w
        (mem_ball_zero_iff.2 (hw'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR))))
      rw [D.norm_reading] at hfst
      have hx₀ : (s k ((D.chart k a).symm w)).1 ≠ 0 := norm_pos_iff.1 (by linarith)
      have hx : J.delFunction (pencilQuotient k (s k)) ((D.chart k a).symm w) = 0 := by
        rcases mem_pencilCriticalSet_iff.1 hb with ⟨-, -, hb⟩ | ⟨hx₁, -, hb⟩
        · exact hb
        · exact (delFunction_pencilQuotient_swap_eq_zero_iff hx₀ hx₁).1 hb
      exact (huniq w hwr hx).trans
        (huniq 0 (Metric.mem_closedBall_self hr.le) (by rwa [D.chart_symm_zero hk₀])).symm)
  exact ⟨ρ₁, hρ₁, by
    filter_upwards [hsep] with k hk a hna ha₁ ha b hb hab using hk a ⟨hna, ha₁, ha⟩ b hb hab⟩

/-- **The critical set of the pencil quotient is finite, separated and away from the zeros.**
Let `M` be closed, Hausdorff and preconnected, with the metric `g(v, w) = σ(v, J w)` of a
compatible pair, `α` a connection form and `ρ₀ > 0`. Let the pair `s` of asymptotically
holomorphic sequences be uniformly transverse with constant `η > 0`, and uniformly transverse in
the sense of `∂` of the pencil quotient with constants `η` and `η' > 0`. There are `ρ₁ > 0` and
`c > 0` such that, for `k` large, the critical set `pencilCriticalSet J k (s k)` is finite, its
distinct points are at rescaled distance `rescaledDist I k` at least `2 * ρ₁`, and every point
`a` of it has `η ≤ ‖s k a‖` and is at rescaled distance at least `c` from every zero of
`s k`. -/
theorem IsUniformlyTransverseQuotientDel.exists_eventually_finite_pencilCriticalSet
    [PreconnectedSpace M] :
    ∃ ρ₁ > 0, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop,
      (pencilCriticalSet J k (s k)).Finite ∧
      (pencilCriticalSet J k (s k)).Pairwise (fun a b ↦ 2 * ρ₁ ≤ rescaledDist I k a b) ∧
      ∀ a ∈ pencilCriticalSet J k (s k),
        η ≤ ‖s k a‖ ∧ ∀ b, s k b = 0 → c ≤ rescaledDist I k a b := by
  have hs₀' : D.IsAsymptoticallyHolomorphic (fun k y ↦ ((s k y).swap).1) := hs₁
  have hs₁' : D.IsAsymptoticallyHolomorphic (fun k y ↦ ((s k y).swap).2) := hs₀
  have ht' := (isUniformlyTransverseQuotientDel_swap D).2 ht
  obtain ⟨ρ₁, hρ₁, h₁⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_mem_pencilCriticalSet
      D hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht
  obtain ⟨ρ₂, hρ₂, h₂⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_mem_pencilCriticalSet
      D hg hJ hα hρ₀ hη hη' hs₀' hs₁' ht₁.swap ht'
  obtain ⟨c, hc, hcB⟩ :=
    D.exists_eventually_le_rescaledDist_of_le_norm_prod hg hJ hα hρ₀ hs₀ hs₁ hη
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, c, hc, ?_⟩
  filter_upwards [h₁, h₂, hcB,
    IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le D hJ hα hρ₀ hη
      one_pos hs₀ hs₁ ht₁,
    IsUniformlyTransversePair.eventually_le_norm_of_mul_norm_oneZeroPart_le D hJ hα hρ₀ hη
      one_pos hs₀' hs₁' ht₁.swap]
    with k hk₁ hk₂ hcBk hη₁ hη₂
  -- At a zero of `∂`, `∂̄` dominates trivially, with `κ = 1`.
  have hd : ∀ {f : M → ℂ} {a : M}, J.delFunction f a = 0 →
      1 * ‖J.delFunction f a‖ ≤ ‖J.dbarFunction f a‖ := fun ha ↦ by
    rw [ha, ContinuousLinearMap.opNorm_zero, mul_zero]
    exact ContinuousLinearMap.opNorm_nonneg _
  have hη_mem : ∀ a ∈ pencilCriticalSet J k (s k), η ≤ ‖s k a‖ := by
    intro a ha
    rcases mem_pencilCriticalSet_iff.1 ha with ⟨ha₀, ha₁, ha⟩ | ⟨ha₀, ha₁, ha⟩
    · exact hη₁ a ha₀ ha₁ (hd ha)
    · simpa only [Prod.norm_swap] using
        hη₂ a ha₀ (by simpa only [Prod.norm_swap, Prod.fst_swap] using ha₁) (hd ha)
  have hpair : (pencilCriticalSet J k (s k)).Pairwise
      (fun a b ↦ 2 * min ρ₁ ρ₂ ≤ rescaledDist I k a b) := by
    intro a ha b hb hab
    rcases mem_pencilCriticalSet_iff.1 ha with ⟨ha₀, ha₁, ha⟩ | ⟨ha₀, ha₁, ha⟩
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans
        (hk₁ a ha₀ ha₁ ha b hb hab)
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans
        (hk₂ a ha₀ (by simpa only [Prod.norm_swap, Prod.fst_swap] using ha₁) ha b ?_ hab)
      rwa [pencilCriticalSet_swap]
  exact ⟨D.finite_of_le_rescaledDist hg hρ₀ (by positivity) hpair, hpair,
    fun a ha ↦ ⟨hη_mem a ha, fun b hb ↦ hcBk a b (hη_mem a ha) hb⟩⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
