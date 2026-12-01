/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Inv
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
* `SymplecticGeometry.delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet`: at a point
  of the critical set where `s⁰ ≠ 0`, `∂f = 0`, by the first result.
* `delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet_of_norm_le_two_mul_norm_fst` and
  `delFunction_pencilQuotient_swap_eq_zero_of_mem_pencilCriticalSet_of_norm_le_two_mul_norm_snd`,
  in the namespace `SymplecticGeometry`: at a point `a` of the critical set, `∂f a = 0` if
  `‖s a‖ ≤ 2 * ‖s⁰ a‖`, and `∂f' a = 0` if `‖s a‖ ≤ 2 * ‖s¹ a‖`.
* `norm_dbarFunction_pencilQuotient_swap_lt_norm_delFunction_pencilQuotient_swap_iff`, in the
  namespace `SymplecticGeometry`: in the same place, `‖∂̄f'‖ < ‖∂f'‖` exactly where
  `‖∂̄f‖ < ‖∂f‖`, by
  `TauCeti.SmoothAlmostComplexStructure.norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff`.
* `SymplecticGeometry.IsUniformlyTransversePair.eventually_le_norm_of_mem_pencilCriticalSet`:
  for a uniformly transverse pair with constant `η`, for `k` large, the pair has norm at least
  `η` on its critical set.
* `IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_mem_pencilCriticalSet`,
  in the namespace `SymplecticGeometry.RescaledUnitaryCharts`:
  for a uniformly transverse pair, a zero `a` of `∂f` where the first component carries half of
  the norm is, for `k` large, at a fixed rescaled distance from every other point of the
  critical set. A point `b` of the critical set where the first component does not vanish is a
  zero of `∂f` by `delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet`, so
  `IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero`,
  which separates the zeros of `∂f` from each other, applies. A point `b` where it vanishes is
  far from `a`, where the first component has norm at least `η / 2`, by
  `IsAsymptoticallyHolomorphic.exists_eventually_le_rescaledDist_of_le_norm`.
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

/-- The pair does not vanish on its critical set. -/
theorem ne_zero_of_mem_pencilCriticalSet {s : Π y, PowerBundle P k y × PowerBundle P k y} {a : M}
    (ha : a ∈ pencilCriticalSet J k s) : s a ≠ 0 := by
  rcases mem_pencilCriticalSet_iff.1 ha with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;>
    exact fun h' ↦ h (by simp [h'])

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
  rw [show pencilQuotient k (fun y ↦ (s y).swap) = fun y ↦ (pencilQuotient k s y)⁻¹ from
    funext pencilQuotient_swap]
  exact J.delFunction_fun_inv_eq_zero_iff (pencilQuotient_ne_zero h₀ h₁)

/-- At a point of the critical set where the first component of the pair is nonzero, `∂` of the
pencil quotient vanishes. -/
theorem delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {a : M} (ha : a ∈ pencilCriticalSet J k s)
    (h₀ : (s a).1 ≠ 0) : J.delFunction (pencilQuotient k s) a = 0 := by
  rcases mem_pencilCriticalSet_iff.1 ha with ⟨-, -, h⟩ | ⟨h₁, -, h⟩
  · exact h
  · exact (delFunction_pencilQuotient_swap_eq_zero_iff h₀ h₁).1 h

/-- At a point of the critical set where the first component carries at least half of the norm
of the pair, `∂` of the pencil quotient vanishes: that component is nonzero, since the pair is. -/
theorem delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet_of_norm_le_two_mul_norm_fst
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {a : M} (ha : a ∈ pencilCriticalSet J k s)
    (h : ‖s a‖ ≤ 2 * ‖(s a).1‖) : J.delFunction (pencilQuotient k s) a = 0 :=
  delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet ha
    (Prod.fst_ne_zero_of_norm_le_mul_norm_fst (ne_zero_of_mem_pencilCriticalSet ha) h)

/-- At a point of the critical set where the second component carries at least half of the norm
of the pair, `∂` of the pencil quotient of the swapped pair vanishes: this is the previous result
for the swapped pair, whose critical set is the same. -/
theorem delFunction_pencilQuotient_swap_eq_zero_of_mem_pencilCriticalSet_of_norm_le_two_mul_norm_snd
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {a : M} (ha : a ∈ pencilCriticalSet J k s)
    (h : ‖s a‖ ≤ 2 * ‖(s a).2‖) :
    J.delFunction (pencilQuotient k fun y ↦ (s y).swap) a = 0 :=
  delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet_of_norm_le_two_mul_norm_fst
    (s := fun y ↦ (s y).swap) (by rwa [pencilCriticalSet_swap])
    (by rwa [Prod.norm_swap, Prod.fst_swap])

/-- Where both components of the pair are nonzero, `∂̄` of the pencil quotient of the swapped pair
has smaller norm than its `∂` exactly where the same holds for the pencil quotient: the first
quotient is the inverse of the second, which does not vanish there. -/
theorem norm_dbarFunction_pencilQuotient_swap_lt_norm_delFunction_pencilQuotient_swap_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} (h₀ : (s y).1 ≠ 0)
    (h₁ : (s y).2 ≠ 0) :
    ‖J.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ <
        ‖J.delFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ ↔
      ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖ := by
  rw [funext pencilQuotient_swap]
  exact J.norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff (pencilQuotient_ne_zero h₀ h₁)

end CriticalSet

section NormOnCriticalSet

open RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [∀ x, Nonempty (P x)] in
/-- **The pair is not small on the critical set.** For a uniformly transverse pair `s` with
constant `η > 0` of asymptotically holomorphic sequences, for `k` large, every point `a` of
`pencilCriticalSet J k (s k)` has `η ≤ ‖s k a‖`. -/
theorem IsUniformlyTransversePair.eventually_le_norm_of_mem_pencilCriticalSet
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : IsUniformlyTransversePair J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ a ∈ pencilCriticalSet J k (s k), η ≤ ‖s k a‖ := by
  filter_upwards [
    IsUniformlyTransversePair.eventually_le_norm_of_delFunction_eq_zero D hJ hα hρ₀ hη
      hs₀ hs₁ ht,
    IsUniformlyTransversePair.eventually_le_norm_of_delFunction_pencilQuotient_swap_eq_zero D hJ
      hα hρ₀ hη hs₀ hs₁ ht]
    with k hη₁ hη₂ a ha
  rcases mem_pencilCriticalSet_iff.1 ha with ⟨ha₀, ha₁, ha⟩ | ⟨ha₀, ha₁, ha⟩
  · exact hη₁ a ha₀ ha₁ ha
  · exact hη₂ a ha₀ ha₁ ha

end NormOnCriticalSet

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

omit [∀ x, Nonempty (P x)] in
/-- **A zero of `∂` of the pencil quotient is far from the rest of the critical set.** Let `M`
be closed, Hausdorff and preconnected, with the metric `g(v, w) = σ(v, J w)` of a compatible
pair, `α` a connection form and `ρ₀ > 0`. Let the pair `s` of asymptotically holomorphic
sequences be uniformly transverse with constant `η > 0`, and uniformly transverse in the sense of
`∂` of the pencil quotient `f` with constants `η` and `η' > 0`. There is `ρ₁ > 0` such that,
for `k` large, every point `a` with `(s k a).1 ≠ 0`, `‖s k a‖ ≤ 2 * ‖(s k a).1‖` and `∂f a = 0`
is at rescaled distance at least `2 * ρ₁` from every other point of
`pencilCriticalSet J k (s k)`. -/
theorem IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_mem_pencilCriticalSet
    [PreconnectedSpace M] :
    ∃ ρ₁ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a, (s k a).1 ≠ 0 → ‖s k a‖ ≤ 2 * ‖(s k a).1‖ →
      J.delFunction (pencilQuotient k (s k)) a = 0 →
      ∀ b ∈ pencilCriticalSet J k (s k), a ≠ b → 2 * ρ₁ ≤ rescaledDist I k a b := by
  obtain ⟨ρ, hρ, hsep⟩ :=
    IsUniformlyTransverseQuotientDel.exists_eventually_le_rescaledDist_of_delFunction_eq_zero D
      hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht
  obtain ⟨c, hc, hcZ⟩ := hs₀.exists_eventually_le_rescaledDist_of_le_norm D hg hJ hα hρ₀
    (half_pos hη)
  refine ⟨min ρ (c / 2), lt_min hρ (half_pos hc), ?_⟩
  filter_upwards [hsep, hcZ,
    IsUniformlyTransversePair.eventually_le_norm_of_delFunction_eq_zero D hJ hα hρ₀ hη
      hs₀ hs₁ ht₁] with k hk hck hηk a ha₀ ha₁ ha b hb hab
  by_cases hb₀ : (s k b).1 = 0
  · -- `b` is a zero of the first component, while that component is at least `η / 2` at `a`.
    have haη := hηk a ha₀ ha₁ ha
    calc 2 * min ρ (c / 2) ≤ c := by linarith [min_le_right ρ (c / 2)]
      _ ≤ rescaledDist I k a b := hck a b (by linarith) hb₀
  · -- Otherwise `b` is a zero of `∂f`, and the separation of those zeros applies.
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans
      (hk a b ha₀ ha₁ ha
        (delFunction_pencilQuotient_eq_zero_of_mem_pencilCriticalSet hb hb₀) hab)

omit [∀ x, Nonempty (P x)] in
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
    ht₁.eventually_le_norm_of_mem_pencilCriticalSet D hJ hα hρ₀ hη hs₀ hs₁]
    with k hk₁ hk₂ hcBk hη_mem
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
