/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The metric split along a field of endomorphisms

Let `g` be a `C^n` metric on a real vector bundle `V` of finite rank, and `P` a `C^n` field of
endomorphisms `P x : V x →L[ℝ] V x`. Then

`g_P (v, w) = g (P v, P w) + g (v - P v, w - P w)`

is again a `C^n` metric, for every `P`: it is positive definite since `v = P v + (v - P v)`.
At a point where `P x` is idempotent, the range and the kernel of `P x` are `g_P`-orthogonal, and
the reflection `2 P x - 1` in the range along the kernel is a `g_P`-isometry. With
`R = 2 P - 1`, the identity `2 g_P (v, w) = g (v, w) + g (R v, R w)` holds for every `P`, so
`g_P` is the average of `g` and its pull-back by `R`. Tau Ceti's
`Bundle.ContMDiffRiemannianMetric.pullbackAverage` builds that average when `R` is a field of
automorphisms; the metric here needs no invertibility, and so applies to a field `P` that is a
projection only at some points.

The construction follows that of Tau Ceti's
`Bundle.ContMDiffRiemannianMetric.totallyRealCompatible`: a sum of two pull-backs of `g` by
`C^n` endomorphism fields (`ContMDiff.bilinearComp_bundle`), made into a metric by
`Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection`.

## Main definitions and results

* `Bundle.ContMDiffRiemannianMetric.projectionSplit`: the metric `g_P`.
* `Bundle.ContMDiffRiemannianMetric.projectionSplit_inner`: its inner product on a fibre.
* `Bundle.ContMDiffRiemannianMetric.two_mul_projectionSplit_inner`: `2 g_P = g + R^* g`.
* `Bundle.ContMDiffRiemannianMetric.projectionSplit_inner_apply_sub_apply`: where `P x` is
  idempotent, its range is `g_P`-orthogonal to its kernel.
* `Bundle.ContMDiffRiemannianMetric.projectionSplit_inner_reflection`: where `P x` is idempotent,
  `2 P x - 1` preserves `g_P`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 4.1.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable {X H B F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {IB : ModelWithCorners ℝ X H}
  [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω}

/-- **The metric split along a field of endomorphisms.** For a `C^n` metric `g` and a `C^n`
field `P` of fibre endomorphisms, the `C^n` metric
`g_P (v, w) = g (P v, P w) + g (v - P v, w - P w)`. -/
def projectionSplit (g : ContMDiffRiemannianMetric IB n F V) (P : ∀ x, V x →L[ℝ] V x)
    (hP : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x))) :
    ContMDiffRiemannianMetric IB n F V :=
  let : ∀ x, IsNormableSpace ℝ (V x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F V x).isNormableSpace
  let Q (x : B) : V x →L[ℝ] V x := ContinuousLinearMap.id ℝ (V x) - P x
  have hQ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (Q x)) :=
    TauCeti.contMDiff_id_endomorphism.sub_section hP
  let b₁ : TauCeti.Manifold.BilinearSection IB F V ℝ n :=
    ⟨fun x ↦ (g.inner x).bilinearComp (P x) (P x), g.contMDiff.bilinearComp_bundle hP⟩
  let b₂ : TauCeti.Manifold.BilinearSection IB F V ℝ n :=
    ⟨fun x ↦ (g.inner x).bilinearComp (Q x) (Q x), g.contMDiff.bilinearComp_bundle hQ⟩
  ofPositiveDefiniteSection (b₁ + b₂) <| by
    refine (TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x v w ↦ ?_, fun x v hv ↦ ?_⟩
    · simp only [b₁, b₂, ContMDiffSection.coe_add, ContMDiffSection.coeFn_mk, Pi.add_apply,
        add_apply, ContinuousLinearMap.bilinearComp_apply]
      rw [g.symm x (P x v), g.symm x (Q x v)]
    · simp only [b₁, b₂, ContMDiffSection.coe_add, ContMDiffSection.coeFn_mk, Pi.add_apply,
        add_apply, ContinuousLinearMap.bilinearComp_apply]
      by_cases h : P x v = 0
      · simpa [Q, h] using g.pos x v hv
      · exact add_pos_of_pos_of_nonneg (g.pos x _ h)
          (by simpa using g.toContinuousRiemannianMetric.inner_self_nonneg x (Q x v))

variable (g : ContMDiffRiemannianMetric IB n F V) (P : ∀ x, V x →L[ℝ] V x)
  (hP : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))

/-- The inner product of `g_P` on the fibre over `x` is
`g (P x v, P x w) + g (v - P x v, w - P x w)`. -/
@[simp]
theorem projectionSplit_inner (x : B) (v w : V x) :
    (g.projectionSplit P hP).inner x v w =
      g.inner x (P x v) (P x w) + g.inner x (v - P x v) (w - P x w) := by
  simp [projectionSplit]

/-- **`g_P` is an average.** With `R = 2 P - 1`, twice `g_P` is the sum of `g` and its pull-back
by `R`, for every field `P`. -/
theorem two_mul_projectionSplit_inner (x : B) (v w : V x) :
    2 * (g.projectionSplit P hP).inner x v w =
      g.inner x v w + g.inner x ((2 : ℝ) • P x v - v) ((2 : ℝ) • P x w - w) := by
  simp only [projectionSplit_inner, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul]
  ring

/-- **Range and kernel are orthogonal.** At a point where `P x` is idempotent, `P x v` is
`g_P`-orthogonal to `w - P x w`, which lies in the kernel of `P x`. -/
theorem projectionSplit_inner_apply_sub_apply {x : B} (hPx : IsIdempotentElem (P x))
    (v w : V x) : (g.projectionSplit P hP).inner x (P x v) (w - P x w) = 0 := by
  have h (u : V x) : P x (P x u) = P x u := by rw [← mul_apply_eq_comp, hPx.eq]
  simp [h]

/-- **The reflection is an isometry.** At a point where `P x` is idempotent, the reflection
`2 P x - 1` in its range along its kernel preserves `g_P`. -/
theorem projectionSplit_inner_reflection {x : B} (hPx : IsIdempotentElem (P x)) (v w : V x) :
    (g.projectionSplit P hP).inner x ((2 : ℝ) • P x v - v) ((2 : ℝ) • P x w - w) =
      (g.projectionSplit P hP).inner x v w := by
  have h (u : V x) : P x ((2 : ℝ) • P x u - u) = P x u := by
    rw [map_sub, map_smul, ← mul_apply_eq_comp, hPx.eq, two_smul,
      add_sub_cancel_right]
  have h' (u : V x) : (2 : ℝ) • P x u - u - P x u = -(u - P x u) := by
    rw [two_smul]; abel
  rw [projectionSplit_inner, projectionSplit_inner, h, h, h', h']
  simp only [map_neg, neg_apply, neg_neg]

end Bundle.ContMDiffRiemannianMetric

end
