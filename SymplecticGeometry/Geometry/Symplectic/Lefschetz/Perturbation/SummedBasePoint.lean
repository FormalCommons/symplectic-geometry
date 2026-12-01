/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.PairCorrection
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
differentiability it asks for coming from asymptotic holomorphy
(`IsAsymptoticallyHolomorphic.eventually_differentiableAt_reading`). As no point of the critical set
is a zero of `s₀ k` (`SymplecticGeometry.ne_zero_of_mem_pencilCriticalSet`), the pair `t i` at
such a centre is the base-point correction (`RescaledUnitaryCharts.IsPairCorrection`), and
`SymplecticGeometry.RescaledUnitaryCharts.pencilMap_add_sum_basePointCorrection_chart_symm` and
`SymplecticGeometry.RescaledUnitaryCharts.exists_chart_add_sum_basePointCorrection` (the latter
with radius `r / 4`) give the linear model and a holomorphic chart of the pencil map.

At such a centre, near `0`, the readings of the components of the summed pair are their linear
parts times the Gaussian. The model `∂̄` of such a product vanishes and its model `∂` at `0` is the
linear part (`SymplecticGeometry.modelDbar_mul_gaussian_eq_zero_of_isComplexLinear`,
`SymplecticGeometry.modelDel_mul_gaussian_zero_of_isComplexLinear`). Since the chart pushes `J`
forward to the standard structure at its centre, the `J`-parts of the derivatives of the
components at the centre are those model parts
(`RescaledUnitaryCharts.zeroOnePart_powerConnection_eq_zero_of_reading_eventuallyEq` and the
lemma after it). As the pair of linear parts is bounded below by `η`
(`RescaledUnitaryCharts.eventually_mul_norm_le_norm_prod_modelDel_reading`), the `(1,0)`-part of
the summed pair at the centre is injective.

## Main results

* `SymplecticGeometry.IsUniformlyTransversePair.eventually_exists_basePoint_model_add_sum`: at a
  zero `x i` of `s₀ k`, the pencil map of the summed pair is `z ↦ g • [z]` in the chart at `x i`
  on the closed ball of radius `r / 2`; and for every almost complex structure `J'` that the
  chart at `x i` pushes forward to the standard one on the ball of radius `r / 4`, there is a
  chart `φ` centred at `x i`, pseudoholomorphic for `J'`, in which the pencil map is `y ↦ [φ y]`.
* `IsUniformlyTransversePair.eventually_zeroOnePart_eq_zero_and_injective_add_sum`, in the
  namespace `SymplecticGeometry`: at such a zero `x i`, the `(0,1)`-parts for `J` of the
  derivatives of both components of the summed pair vanish, and the `(1,0)`-part
  `pairOneZeroPart` of the pair is injective.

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
`SymplecticGeometry.IsUniformlyTransversePair.setOf_add_sum_apply_eq_zero`: each `t i` is a
correction of `s₀ k` at `x i` with radius `r` and shift `c i` in the sense of `IsPairCorrection`
(the base-point corrections of both components at a zero of `s₀ k`, or minus the critical-point
correction of one component at a point of `pencilCriticalSet J k (s₀ k)`), the images
under `(D.chart k (x i)).symm` of the closed balls of radius `r` being pairwise disjoint. Let
`s = s₀ k + ∑ i ∈ S, t i`. Then for each `i ∈ S` with `s₀ k (x i) = 0` there is
`g : GL (Fin 2) ℂ` such that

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
      (∀ i ∈ S, D.IsPairCorrection k (s₀ k) r (x i) (c i) (t i)) →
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
  filter_upwards [D.eventually_exists_generalLinearGroup_smul_eq_modelDel_reading hg hα hρ₀ hη hs
      (hs₁.eventually_differentiableAt_reading D) (hs₂.eventually_differentiableAt_reading D),
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt (r / 2) hρ₀]
    with k hgl hk hrk S x c t hS hd i hi h0
  -- Each `t j` vanishes off the image of the open ball of radius `r`.
  have htv : ∀ j ∈ S, ∀ y ∉ (D.chart k (x j)).symm '' ball 0 r, t j y = 0 :=
    fun j hj _ hy ↦ (hS j hj).apply_eq_zero hr hy
  -- At a zero of `s₀ k`, `t i` is the base-point correction.
  have hti : t i = fun y ↦ (D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).1) y,
      D.basePointCorrection k (x i) r (fun y ↦ (s₀ k y).2) y) :=
    (hS i hi).eq_basePoint h0
  obtain ⟨g, hg⟩ := hgl (x i) h0
  refine ⟨g, fun z hz hz0 ↦
    D.pencilMap_add_sum_basePointCorrection_chart_symm (s₀ k) hk hrk htv hd hi hti g hg hz hz0,
    fun J' hJ' ↦ ?_⟩
  exact D.exists_chart_add_sum_basePointCorrection (s₀ k) hk hrk htv hd hi hti g hg
    (by positivity) (by linarith) hJ'

/-- **The `(0,1)`-parts of the summed pair vanish at its base points.** Under the hypotheses of
`SymplecticGeometry.IsUniformlyTransversePair.eventually_exists_basePoint_model_add_sum`, for `k`
large, at each centre `x i`, `i ∈ S`, that is a zero of `s₀ k`, the `(0,1)`-parts
`J.zeroOnePart` of `D_k` of both components of `s = s₀ k + ∑ j ∈ S, t j` vanish at `x i`, and the
`(1,0)`-part `pairOneZeroPart J α k s (x i)` of the pair is injective. -/
theorem eventually_zeroOnePart_eq_zero_and_injective_add_sum
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ}
    (hη : 0 < η) {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (hs : IsUniformlyTransversePair J α η s₀) {κ : Type*} {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (S : Finset κ) (x : κ → M) (c : κ → ℂ)
        (t : κ → Π y, PowerBundle P k y × PowerBundle P k y),
      (∀ i ∈ S, D.IsPairCorrection k (s₀ k) r (x i) (c i) (t i)) →
      (S : Set κ).PairwiseDisjoint (fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r) →
      ∀ i ∈ S, s₀ k (x i) = 0 →
        J.zeroOnePart (powerConnection α k (fun y ↦ ((s₀ k + ∑ j ∈ S, t j) y).1) (x i)) = 0 ∧
        J.zeroOnePart (powerConnection α k (fun y ↦ ((s₀ k + ∑ j ∈ S, t j) y).2) (x i)) = 0 ∧
        Function.Injective (pairOneZeroPart J α k (s₀ k + ∑ j ∈ S, t j) (x i)) := by
  filter_upwards [D.eventually_mul_norm_le_norm_prod_modelDel_reading hg hα hρ₀ hs
      (hs₁.eventually_differentiableAt_reading D) (hs₂.eventually_differentiableAt_reading D),
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_lt_mul_sqrt (r / 2) hρ₀]
    with k hlow hk hk0 hrk S x c t hS hd i hi h0
  have htv : ∀ j ∈ S, ∀ y ∉ (D.chart k (x j)).symm '' ball 0 r, t j y = 0 :=
    fun j hj _ hy ↦ (hS j hj).apply_eq_zero hr hy
  have hti := (hS i hi).eq_basePoint h0
  -- Near the centre, each component of the summed pair reads as the corrected component.
  have h₁ : D.reading k (x i) (fun y ↦ ((s₀ k + ∑ j ∈ S, t j) y).1) =ᶠ[𝓝 0]
      D.reading k (x i) ((fun y ↦ (s₀ k y).1) +
        D.basePointCorrection k (x i) r fun y ↦ (s₀ k y).1) :=
    Filter.eventuallyEq_of_mem (closedBall_mem_nhds 0 hr) fun z hz ↦ by
      simp only [reading_def, Pi.add_apply, D.sum_apply_eq_of_mem htv hd hi ⟨z, hz, rfl⟩, hti,
        Prod.fst_add]
  have h₂ : D.reading k (x i) (fun y ↦ ((s₀ k + ∑ j ∈ S, t j) y).2) =ᶠ[𝓝 0]
      D.reading k (x i) ((fun y ↦ (s₀ k y).2) +
        D.basePointCorrection k (x i) r fun y ↦ (s₀ k y).2) :=
    Filter.eventuallyEq_of_mem (closedBall_mem_nhds 0 hr) fun z hz ↦ by
      simp only [reading_def, Pi.add_apply, D.sum_apply_eq_of_mem htv hd hi ⟨z, hz, rfl⟩, hti,
        Prod.snd_add]
  refine ⟨D.zeroOnePart_powerConnection_eq_zero_of_reading_eventuallyEq hα hρ₀ hk hk0 hr hrk h₁,
    D.zeroOnePart_powerConnection_eq_zero_of_reading_eventuallyEq hα hρ₀ hk hk0 hr hrk h₂,
    (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_⟩
  rw [pairOneZeroPart_apply, Prod.mk_eq_zero] at hv
  -- In the chart, `v` is killed by both linear parts, so it is `0`.
  have e₁ := D.frameEquiv_oneZeroPart_powerConnection_apply_of_reading_eventuallyEq hα hρ₀ hk hk0
    hr hrk h₁ v
  have e₂ := D.frameEquiv_oneZeroPart_powerConnection_apply_of_reading_eventuallyEq hα hρ₀ hk hk0
    hr hrk h₂ v
  rw [hv.1, map_zero] at e₁
  rw [hv.2, map_zero] at e₂
  have hm := hlow (x i) h0 (mvfderiv I (D.chart k (x i)) (x i) v)
  rw [ContinuousLinearMap.prod_apply, ← e₁, ← e₂, Prod.mk_zero_zero, norm_zero] at hm
  have hm0 : mvfderiv I (D.chart k (x i)) (x i) v = 0 :=
    norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hm hη)
  rw [← D.mfderiv_chart_symm_zero_apply_mvfderiv_apply hk (x i) v, hm0]
  exact map_zero _

end IsUniformlyTransversePair

end SymplecticGeometry

end
