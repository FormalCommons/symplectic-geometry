/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Inv

/-!
# `∂̄ < ∂` away from the critical set of the pencil quotient

Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic sequences that is uniformly
transverse, and uniformly transverse in the sense of `∂` of the pencil quotient. This file shows
that, for every `ρ > 0` and `k` large, at every point `y` at rescaled distance at least `ρ` from
the critical set `pencilCriticalSet J k (s k)`, `∂` of the pencil quotient dominates `∂̄`
strictly: for the quotient `f` of `s k` wherever `(s k y).1 ≠ 0`, and for the quotient of the
swapped pair wherever `(s k y).2 ≠ 0`. So the pencil map of `s k` has no critical point there
outside the zeros of `s k`.

## Main results

* `SymplecticGeometry.norm_dbarFunction_pencilQuotient_swap_lt_iff`: where both components are
  nonzero, `‖∂̄f'‖ < ‖∂f'‖` for the quotient `f'` of the swapped pair exactly where
  `‖∂̄f‖ < ‖∂f‖`, since `f' = f⁻¹` (`pencilQuotient_swap`) and both `∂` and `∂̄` of `f⁻¹` are
  those of `f` times `-(f ^ 2)⁻¹` (`TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv`,
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_fun_inv`).
* `IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts`: the statement for the quotient `f` of
  `s k`. Where `‖(s k y).2‖ ≤ ‖(s k y).1‖`, a point with `‖∂f y‖ ≤ ‖∂̄f y‖` would be at
  rescaled distance less than `ρ` from a zero of `∂f` in the critical set, by
  `IsUniformlyTransverseQuotientDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart`
  with `κ = 1`. Where `‖(s k y).1‖ < ‖(s k y).2‖`, the same lemma applies to the swapped pair,
  whose critical set is the same (`pencilCriticalSet_swap`), and the previous result carries the
  inequality back to `f`.
* `IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_swap`, in
  the same namespace: the statement for the quotient of the swapped pair.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

section Swap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ y, TopologicalSpace (P y)]
  [FiberBundle Circle P] [∀ y, MulAction Circleᵐᵒᵖ (P y)] [PrincipalBundle Circle P]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {J : SmoothAlmostComplexStructure I M}
  {k : ℤ}

/-- Where both components of the pair are nonzero, `∂̄` of the pencil quotient of the swapped pair
is smaller than `∂` exactly where this holds for the pencil quotient: the first quotient is the
inverse `f⁻¹` of the second, and both `∂` and `∂̄` of `f⁻¹` are those of `f` times
`-(f ^ 2)⁻¹`. -/
theorem norm_dbarFunction_pencilQuotient_swap_lt_iff
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} (h₀ : (s y).1 ≠ 0)
    (h₁ : (s y).2 ≠ 0) :
    ‖J.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ <
        ‖J.delFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ ↔
      ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖ := by
  have hf : pencilQuotient k s y ≠ 0 := fun h ↦ h₁ (by
    rw [← pencilQuotient_smul_fst h₀, h, zero_smul])
  -- Instance search does not find `NormSMulClass ℂ` for these operators by itself, so the
  -- instance from their complex normed space structure is given explicitly.
  have hn (c : ℂ) (L : TangentSpace I y →L[ℝ] ℂ) : ‖c • L‖ = ‖c‖ * ‖L‖ :=
    @norm_smul _ _ _ _ _ NormedSpace.toNormSMulClass c L
  rw [show pencilQuotient k (fun y ↦ (s y).swap) = fun y ↦ (pencilQuotient k s y)⁻¹ from
    funext pencilQuotient_swap, J.dbarFunction_fun_inv hf, J.delFunction_fun_inv hf, hn, hn]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hf))))

end Swap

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

/-- **`∂` of the pencil quotient dominates away from the critical set.** Let `M` be closed and
Hausdorff, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form and
`ρ₀ > 0`. Let the pair `s` of asymptotically holomorphic sequences be uniformly transverse with
constant `η > 0`, and uniformly transverse in the sense of `∂` of the pencil quotient `f` with
constants `η` and `η' > 0`. For every `ρ > 0` and `k` large, at every point `y` at rescaled
distance at least `ρ` from every point of `pencilCriticalSet J k (s k)` and with
`(s k y).1 ≠ 0`, `‖∂̄f y‖ < ‖∂f y‖`. -/
theorem IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y,
      (∀ a ∈ pencilCriticalSet J k (s k), ρ ≤ rescaledDist I k a y) →
      (s k y).1 ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k (s k)) y‖ <
          ‖J.delFunction (pencilQuotient k (s k)) y‖ := by
  have hs₀' : D.IsAsymptoticallyHolomorphic (fun k y ↦ ((s k y).swap).1) := hs₁
  have hs₁' : D.IsAsymptoticallyHolomorphic (fun k y ↦ ((s k y).swap).2) := hs₀
  filter_upwards [
    IsUniformlyTransverseQuotientDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart D
      hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht one_pos hρ,
    IsUniformlyTransverseQuotientDel.eventually_exists_rescaledDist_lt_of_le_norm_zeroOnePart D
      hg hJ hα hρ₀ hη hη' hs₀' hs₁' ht₁.swap ((isUniformlyTransverseQuotientDel_swap D).2 ht)
      one_pos hρ]
    with k hk₁ hk₂ y hfar h₀
  by_cases h₁₀ : ‖(s k y).2‖ ≤ ‖(s k y).1‖
  · -- The first component dominates: a point where `∂̄` is not smaller would be near a critical
    -- point.
    by_contra hlt
    obtain ⟨a, ha₀, ha₁, ha, hay⟩ := hk₁ y h₀ h₁₀ (by rw [one_mul]; exact not_lt.1 hlt)
    exact (hfar a (mem_pencilCriticalSet_iff.2 (Or.inl ⟨ha₀, ha₁, ha⟩))).not_gt hay
  · -- The second component dominates: argue for the swapped pair, whose critical set is the same.
    have h₁₀ : ‖(s k y).1‖ < ‖(s k y).2‖ := not_le.1 h₁₀
    have h₁ : (s k y).2 ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h₁₀)
    refine (norm_dbarFunction_pencilQuotient_swap_lt_iff h₀ h₁).1 ?_
    by_contra hlt
    obtain ⟨a, ha₀, ha₁, ha, hay⟩ := hk₂ y h₁ h₁₀.le (by rw [one_mul]; exact not_lt.1 hlt)
    refine (hfar a ?_).not_gt hay
    rw [← pencilCriticalSet_swap]
    exact mem_pencilCriticalSet_iff.2 (Or.inl ⟨ha₀, ha₁, ha⟩)

/-- **`∂` of the pencil quotient of the swapped pair dominates away from the critical set.**
Under the hypotheses of
`IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction`, for every
`ρ > 0` and `k` large, at every point `y` at rescaled distance at least `ρ` from every point of
`pencilCriticalSet J k (s k)` and with `(s k y).2 ≠ 0`, `∂̄` of the pencil quotient of the swapped
pair has smaller norm at `y` than its `∂`. -/
theorem IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_swap
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y,
      (∀ a ∈ pencilCriticalSet J k (s k), ρ ≤ rescaledDist I k a y) →
      (s k y).2 ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k fun y ↦ (s k y).swap) y‖ <
          ‖J.delFunction (pencilQuotient k fun y ↦ (s k y).swap) y‖ := by
  filter_upwards [IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction
    D hg hJ hα hρ₀ hη hη' (s := fun k y ↦ (s k y).swap) hs₁ hs₀ ht₁.swap
    ((isUniformlyTransverseQuotientDel_swap D).2 ht) hρ] with k hk y hfar h₁
  exact hk y (by rwa [pencilCriticalSet_swap]) h₁

end RescaledUnitaryCharts

end SymplecticGeometry

end
