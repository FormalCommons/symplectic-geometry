/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.PencilMap
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.RegularSet
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedZeros

/-!
# The pencil map of the summed pair off the base and critical points

In Donaldson's construction of Lefschetz pencils, a uniformly transverse pair `s₀ k` is changed
on finitely many disjoint chart balls of radius `r`, at the zeros of `s₀ k` and at the points of
the critical set `pencilCriticalSet J k (s₀ k)`, into the summed pair
`s = s₀ k + ∑ i ∈ S, t i` (see `Perturbation/SummedZeros.lean` and `Perturbation/RegularSet.lean`
for the three kinds of corrections `t i`). This file collects what the pencil map of `s` does
away from these centres:

* it is smooth wherever `s₀ k` does not vanish: the readings of the components of `s` are smooth
  (`IsUniformlyTransversePair.contDiffAt_reading_add_sum`), `s` vanishes exactly where `s₀ k`
  does (`IsUniformlyTransversePair.setOf_add_sum_apply_eq_zero`), and
  `RescaledUnitaryCharts.contMDiffAt_pencilMap` applies;
* at a point that is neither a zero of `s₀ k` nor a critical point, it is regular, and `σ` is
  nondegenerate on the kernel of its derivative. There `s y ≠ 0`, and `∂` dominates `∂̄` for the
  pencil quotient of `s` where `‖s y‖ ≤ 2 * ‖(s y).1‖`, and for that of the swapped pair
  otherwise (`IsUniformlyTransverseQuotientDel.norm_dbarFunction_lt_norm_delFunction_add_sum`).
  In the first case `(s y).1 ≠ 0`, in the second `(s y).2 ≠ 0`, and the criteria
  `isRegularPoint_pencilMap_of_norm_dbarFunction_lt`,
  `isNondegenerate_ker_pencilMap_of_norm_dbarFunction_lt` and their swapped forms apply.

Neither conclusion involves the almost complex structure, so they hold for any structure
compatible with `σ` for which the pencil map is later shown to be a Lefschetz pencil
(`IsLefschetzPencil.of_isLefschetzChart`).

## Main results

* `IsUniformlyTransversePair.contMDiffAt_pencilMap_add_sum`: smoothness off the zeros of `s₀ k`.
* `RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel.`
  `isRegularPoint_and_isNondegenerate_ker_pencilMap_add_sum`: regularity, and `σ` nondegenerate
  on the kernels, off the zeros of `s₀ k` and the critical points.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff

namespace SymplecticGeometry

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
  (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)

namespace IsUniformlyTransversePair

/-- **The pencil map of the summed pair is smooth off the base locus.** With the hypotheses of
`SymplecticGeometry.IsUniformlyTransversePair.setOf_add_sum_apply_eq_zero`, there is `R > 0` such
that for every `0 < r ≤ R`, for `k` large, for every finite set `S` of indices with centres `x i`,
shifts `c i` and pairs `t i` of the three kinds listed there, such that the images under
`(D.chart k (x i)).symm` of the closed balls of radius `r` are pairwise disjoint, the pencil map
of the summed pair `s₀ k + ∑ i ∈ S, t i` is smooth, for the real structure of the projective
line, at every `y` with `s₀ k y ≠ 0`. -/
theorem contMDiffAt_pencilMap_add_sum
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
      ∀ y, s₀ k y ≠ 0 →
        ContMDiffAt I 𝓘(ℝ, Fin 1 → ℂ) (⊤ : ℕ∞) (pencilMap k (s₀ k + ∑ i ∈ S, t i)) y := by
  obtain ⟨R₁, hR₁, hzero⟩ := setOf_add_sum_apply_eq_zero D hg hJ hα hρ₀ hη hs₁ hs₂ hs (κ := κ)
  obtain ⟨R₂, hR₂, hsmooth⟩ := contDiffAt_reading_add_sum D hg hJ hα hρ₀ hη hs₁ hs₂ hs (κ := κ)
  refine ⟨min R₁ R₂, by positivity, fun r hr hrR ↦ ?_⟩
  obtain ⟨hr₁, hr₂⟩ : r ≤ R₁ ∧ r ≤ R₂ := by simpa only [le_min_iff] using hrR
  filter_upwards [hzero r hr hr₁, hsmooth r hr hr₂, Filter.eventually_ge_atTop k₀]
    with k hzerok hsmoothk hk S x c t hS hd y hy
  -- The summed pair vanishes exactly where `s₀ k` does, so it does not vanish at `y`.
  exact D.contMDiffAt_pencilMap hk (hsmoothk S x c t hS y).1 (hsmoothk S x c t hS y).2
    fun hsy ↦ hy (Set.ext_iff.1 (hzerok S x c t hS hd) y |>.1 hsy)

end IsUniformlyTransversePair

namespace RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel

/-- **Regular points of the pencil map of the summed pair.** With the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel.`
`norm_dbarFunction_lt_norm_delFunction_add_sum`, there are `R > 0` and `c₀ > 0` such that for
every `0 < r ≤ R`, for `k` large, for every finite set `S` of indices with centres `x i`, shifts
`c i` with `‖c i‖ ≤ c₀ * r ^ 2` and pairs `t i` of the three kinds listed there, such that every
point of `pencilCriticalSet J k (s₀ k)` is some `x i` and the images under
`(D.chart k (x i)).symm` of the closed balls of radius `r` are pairwise disjoint, every `y` with
`s₀ k y ≠ 0` outside `pencilCriticalSet J k (s₀ k)` is a regular point of the pencil map of the
summed pair `s₀ k + ∑ i ∈ S, t i`, and `σ` is nondegenerate on the kernel of the derivative of
that map at `y`. -/
theorem isRegularPoint_and_isNondegenerate_ker_pencilMap_add_sum [PreconnectedSpace M]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (hs : IsUniformlyTransversePair J α η s₀) (ht : D.IsUniformlyTransverseQuotientDel η η' s₀)
    {κ : Type*} :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop,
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
      (∀ i ∈ S, ‖c i‖ ≤ c₀ * r ^ 2) →
      (∀ a ∈ pencilCriticalSet J k (s₀ k), ∃ i ∈ S, x i = a) →
      (S : Set κ).PairwiseDisjoint (fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r) →
      ∀ y, s₀ k y ≠ 0 → y ∉ pencilCriticalSet J k (s₀ k) →
        IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k (s₀ k + ∑ i ∈ S, t i)) y ∧
        ((σ.bilinFormAt y).restrict
          (mfderiv I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k (s₀ k + ∑ i ∈ S, t i)) y).ker).Nondegenerate := by
  obtain ⟨R₀, hR₀, c₀, hc₀, hdom⟩ :=
    norm_dbarFunction_lt_norm_delFunction_add_sum D hg hJ hα hρ₀ hη hη' hs₁ hs₂ hs ht (κ := κ)
  obtain ⟨R₁, hR₁, hzero⟩ :=
    IsUniformlyTransversePair.setOf_add_sum_apply_eq_zero D hg hJ hα hρ₀ hη hs₁ hs₂ hs (κ := κ)
  obtain ⟨R₂, hR₂, hsmooth⟩ :=
    IsUniformlyTransversePair.contMDiffAt_pencilMap_add_sum D hg hJ hα hρ₀ hη hs₁ hs₂ hs (κ := κ)
  refine ⟨min R₀ (min R₁ R₂), by positivity, c₀, hc₀, fun r hr hrR ↦ ?_⟩
  obtain ⟨hr₀, hr₁, hr₂⟩ : r ≤ R₀ ∧ r ≤ R₁ ∧ r ≤ R₂ := by simpa only [le_min_iff] using hrR
  filter_upwards [hdom r hr hr₀, hzero r hr hr₁, hsmooth r hr hr₂]
    with k hdomk hzerok hsmoothk S x c t hS hc hcover hd y hy hyC
  set s := s₀ k + ∑ i ∈ S, t i
  -- The summed pair vanishes exactly where `s₀ k` does.
  have hsy : s y ≠ 0 := fun hsy ↦ hy (Set.ext_iff.1 (hzerok S x c t hS hd) y |>.1 hsy)
  have hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y :=
    (hsmoothk S x c t hS hd y hy).mdifferentiableAt (by simp)
  obtain ⟨h₁, h₂⟩ := hdomk S x c t hS hc hcover hd y hy hyC
  rcases le_or_gt ‖s y‖ (2 * ‖(s y).1‖) with hle | hlt
  · -- The first component carries half of the norm, so it does not vanish.
    have hne : (s y).1 ≠ 0 := Prod.fst_ne_zero_of_norm_le_mul_norm_fst hsy hle
    exact ⟨isRegularPoint_pencilMap_of_norm_dbarFunction_lt hne hp (h₁ hle),
      isNondegenerate_ker_pencilMap_of_norm_dbarFunction_lt hJ (hg y) hne hp (h₁ hle)⟩
  · -- The second component carries more than half of the norm, so it does not vanish.
    have hne : (s y).2 ≠ 0 :=
      Prod.snd_ne_zero_of_norm_fst_lt (by linarith [norm_nonneg (s y).1])
    exact ⟨isRegularPoint_pencilMap_of_norm_dbarFunction_swap_lt hne hp (h₂ hlt),
      isNondegenerate_ker_pencilMap_of_norm_dbarFunction_swap_lt hJ (hg y) hne hp (h₂ hlt)⟩

end RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel

end SymplecticGeometry

end
