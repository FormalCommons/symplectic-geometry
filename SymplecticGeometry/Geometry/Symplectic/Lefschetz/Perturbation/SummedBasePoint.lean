/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedPair
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The summed pair at its base points

In Donaldson's construction of Lefschetz pencils, a uniformly transverse pair `s₀ k` is changed
on finitely many disjoint chart balls of radius `r`: by the base-point corrections of both
components at the zeros of `s₀ k`, and by a critical-point correction of one component at the
points of `pencilCriticalSet J k (s₀ k)`. This file reads the pencil map of the summed pair
`s₀ k + ∑ i ∈ S, t i` near each centre `x i` that is a zero of `s₀ k`, for `k` large.

The linear parts at `x i` of the readings of the two components of `s₀ k` form an invertible
complex-linear map `g` once `k` is large
(`RescaledUnitaryCharts.eventually_exists_generalLinearGroup_smul_eq_modelDel_reading`), the
differentiability it asks for coming from asymptotic holomorphy. As no point of the critical set
is a zero of `s₀ k`, the pair `t i` at such a centre is the base-point correction, and
`SymplecticGeometry.RescaledUnitaryCharts.pencilMap_add_sum_basePointCorrection_chart_symm` and
`SymplecticGeometry.RescaledUnitaryCharts.exists_chart_add_sum_basePointCorrection` (the latter
with radius `r / 4`) give the linear model and a holomorphic chart of the pencil map.

## Main results

* `SymplecticGeometry.IsUniformlyTransversePair.eventually_exists_basePoint_model_add_sum`: at a
  zero `x i` of `s₀ k`, the pencil map of the summed pair is `z ↦ g • [z]` in the chart at `x i`
  on the closed ball of radius `r / 2`, and it is `y ↦ [φ y]` for a chart `φ` centred at `x i`
  and pseudoholomorphic for any almost complex structure that the chart at `x i` pushes forward
  to the standard one on the ball of radius `r / 4`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

open RescaledUnitaryCharts

namespace IsUniformlyTransversePair

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)

/-- **The summed pair at its base points.** Let `σ`, `J` give the metric
`g(v, w) = σ(v, J w)`, let `α` be a connection form, and let `D` be rescaled unitary charts with
`ι = Fin 2` and `ρ₀ > 0`. Let the pair `s₀` have asymptotically holomorphic components and be
uniformly transverse with constant `η > 0`. For every `r > 0` and `k` large, the following
holds. Let `S`, `x`, `c` and `t` be as in
`SymplecticGeometry.IsUniformlyTransversePair.setOf_add_sum_apply_eq_zero`: each `i ∈ S` is a
zero of `s₀ k` with `t i` the base-point corrections of both components, or a point of
`pencilCriticalSet J k (s₀ k)` with `t i` the critical-point correction of one component, all
with radius `r`, the images under `(D.chart k (x i)).symm` of the closed balls of radius `r`
being pairwise disjoint. Let `s = s₀ k + ∑ i ∈ S, t i`. Then for each `i ∈ S` with
`s₀ k (x i) = 0` there is `g : GL (Fin 2) ℂ` such that

* for every `z ≠ 0` in the closed ball of radius `r / 2`, the pencil map of `s` at
  `(D.chart k (x i)).symm z` is `g • [w]`, for `w = (complexToRealEuclidean (Fin 2)).symm z`;
* for every almost complex structure `J'` that `D.chart k (x i)` pushes forward to the standard
  one on the ball of radius `r / 4`, there is a chart `φ` of `M` into `ℂ²` with `x i` in its
  source and `φ (x i) = 0`, pseudoholomorphic on its source from `J'` to multiplication by `i`,
  such that the pencil map of `s` is `[φ y]` at every point `y` of the source with
  `φ y ≠ 0`. -/
theorem eventually_exists_basePoint_model_add_sum
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ}
    (hη : 0 < η) {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (hs : IsUniformlyTransversePair J α η s₀) {κ : Type*} {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in Filter.atTop,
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
      ∀ i ∈ S, s₀ k (x i) = 0 → ∃ g : GL (Fin 2) ℂ,
        (∀ z ∈ closedBall (0 : StdSpace (Fin 2)) (r / 2), ∀ hz : z ≠ 0,
          pencilMap k (s₀ k + ∑ j ∈ S, t j) ((D.chart k (x i)).symm z) =
            g • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
              ((LinearEquiv.map_ne_zero_iff _).2 hz)) ∧
        ∀ J' : SmoothAlmostComplexStructure I M,
          (∀ z ∈ ball 0 (r / 4),
            J'.chartPushforward (D.chart k (x i)).toOpenPartialHomeomorph z =
              stdComplexStructureCLM (Fin 2)) →
          ∃ φ : PartialDiffeomorph I 𝓘(ℝ, Fin 2 → ℂ) M (Fin 2 → ℂ) (⊤ : ℕ∞),
            x i ∈ φ.source ∧ φ (x i) = 0 ∧
            (∀ y ∈ φ.source, IsPseudoholomorphicAt J'
              (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) φ y) ∧
            ∀ y ∈ φ.source, ∀ hy : φ y ≠ 0, pencilMap k (s₀ k + ∑ j ∈ S, t j) y =
              Projectivization.mk ℂ (φ y) hy := by
  have hd₁ := ((D.isAsymptoticallyHolomorphic_def _).1 hs₁).1
  have hd₂ := ((D.isAsymptoticallyHolomorphic_def _).1 hs₂).1
  filter_upwards [D.eventually_exists_generalLinearGroup_smul_eq_modelDel_reading hg hα hρ₀ hη hs
      (hd₁.mono fun k h y ↦ ((h y).1.differentiableAt (by simp)))
      (hd₂.mono fun k h y ↦ ((h y).1.differentiableAt (by simp))),
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt (r / 2) hρ₀]
    with k hgl hk hrk S x c t hS hd i hi h0
  -- Each `t j` vanishes off the image of the open ball of radius `r`.
  have htv : ∀ j ∈ S, ∀ y ∉ (D.chart k (x j)).symm '' ball 0 r, t j y = 0 := by
    intro j hj y hy
    rcases hS j hj with ⟨-, htj⟩ | ⟨-, -, htj⟩ | ⟨-, -, htj⟩ <;> rw [htj]
    · simp only [D.basePointCorrection_apply_eq_zero hr _ hy, Prod.mk_zero_zero]
    · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
    · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
  -- A zero of `s₀ k` is not in the critical set, so `t i` is the base-point correction.
  have hti : t i = fun y ↦ (D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).1) y,
      D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).2) y) := by
    have hnc : x i ∉ pencilCriticalSet J k (s₀ k) := fun hx ↦ by
      rcases mem_pencilCriticalSet_iff.1 hx with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h0] at h
    rcases hS i hi with ⟨-, h⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
    exacts [h, (hnc hx).elim, (hnc hx).elim]
  obtain ⟨g, hg⟩ := hgl (x i) h0
  refine ⟨g, fun z hz hz0 ↦
    D.pencilMap_add_sum_basePointCorrection_chart_symm (s₀ k) hk hrk htv hd hi hti g hg hz hz0,
    fun J' hJ' ↦ ?_⟩
  exact D.exists_chart_add_sum_basePointCorrection (s₀ k) hk hrk htv hd hi hti g hg
    (by positivity) (by linarith) hJ'

end IsUniformlyTransversePair

end SymplecticGeometry

end
