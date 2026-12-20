/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Tactic.Abel

/-!
# Continuous linear maps: gluing, vanishing together, ranges and kernels, idempotents

For continuous linear maps `A B : M →L[R] M₂` and an endomorphism `P : M →L[R] M`, the map
`A ∘L P + B ∘L (id - P)` is `A` on the vectors that `P` fixes, and it differs from `B` by
`(A - B) ∘L P`. When `P` is a projection, it is `A` on the image of `P` and `B` on its kernel.

The holonomic approximation over a cube uses it with `A = fderiv ℝ f x`, `B = G x` and `P` the
projection onto the vectors in some of the coordinate directions.

The file also has a criterion for two continuous linear maps to vanish together: for
`A : V →L[S] F`, `L : W →L[S] G` and a surjective map `d : V → W` such that `A v` is zero exactly
when `L (d v)` is, `A` is zero exactly when `L` is. A typical `d` is the derivative of a chart, `A`
a form on a tangent space and `L` its reading in the chart.

A subspace is often given by its underlying set, as the range or the zeros of a continuous linear
map `f`, for instance in a tangent space that is the model space only by definition. The file
turns such a description into an equality with `LinearMap.range f` or `LinearMap.ker f`.

## Main results

* `ContinuousLinearMap.comp_add_comp_id_sub_sub`: the difference with `B` is `(A - B) ∘L P`.
* `ContinuousLinearMap.eq_zero_iff_of_apply_eq_zero_iff_of_surjective`: `A = 0 ↔ L = 0` when `d`
  is surjective and `A v = 0 ↔ L (d v) = 0` for every `v`.
* `ContinuousLinearMap.eq_range_of_coe_eq`, `ContinuousLinearMap.eq_ker_of_coe_eq`: a subspace whose
  underlying set is the range, or the set of zeros, of `f` is `LinearMap.range f`, or
  `LinearMap.ker f`.
* `ContinuousLinearMap.IsIdempotentElem.apply_apply`: an idempotent continuous linear map `p`
  satisfies `p (p x) = p x` for every vector `x`.-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [Ring R] {M : Type*} [TopologicalSpace M] [AddCommGroup M] [Module R M]
  [IsTopologicalAddGroup M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]
  [IsTopologicalAddGroup M₂]

/-- The map `A ∘L P + B ∘L (id - P)` differs from `B` by `(A - B) ∘L P`. -/
theorem comp_add_comp_id_sub_sub (A B : M →L[R] M₂) (P : M →L[R] M) :
    A ∘L P + B ∘L (ContinuousLinearMap.id R M - P) - B = (A - B) ∘L P := by
  rw [comp_sub, comp_id, sub_comp]
  abel

section EqZero

variable {S V W F G : Type*} [Semiring S] [AddCommMonoid V] [Module S V] [TopologicalSpace V]
  [AddCommMonoid W] [Module S W] [TopologicalSpace W] [AddCommMonoid F] [Module S F]
  [TopologicalSpace F] [AddCommMonoid G] [Module S G] [TopologicalSpace G]

/-- If `d` is surjective and, for every `v`, `A v` vanishes exactly when `L (d v)` does, then `A`
is zero if and only if `L` is. -/
theorem eq_zero_iff_of_apply_eq_zero_iff_of_surjective {A : V →L[S] F} {L : W →L[S] G}
    {d : V → W} (hsurj : Function.Surjective d) (h : ∀ v, A v = 0 ↔ L (d v) = 0) :
    A = 0 ↔ L = 0 := by
  simp only [ContinuousLinearMap.ext_iff, zero_apply, hsurj.forall, h]

end EqZero

section RangeKer

variable {R R₂ M M₂ : Type*} [Semiring R] [Semiring R₂] {σ : R →+* R₂} [AddCommMonoid M]
  [Module R M] [TopologicalSpace M] [AddCommMonoid M₂] [Module R₂ M₂] [TopologicalSpace M₂]
  {f : M →SL[σ] M₂}

/-- A subspace whose underlying set is the range of `f` is the range of `f`. -/
theorem eq_range_of_coe_eq [RingHomSurjective σ] {E : Submodule R₂ M₂}
    (h : (E : Set M₂) = Set.range f) : E = LinearMap.range (f : M →ₛₗ[σ] M₂) :=
  SetLike.coe_injective (by rw [h, LinearMap.coe_range, coe_coe])

/-- A subspace whose underlying set is the set of zeros of `f` is the kernel of `f`. -/
theorem eq_ker_of_coe_eq {E : Submodule R M} (h : (E : Set M) = {v | f v = 0}) :
    E = LinearMap.ker (f : M →ₛₗ[σ] M₂) :=
  SetLike.coe_injective (by rw [h]; ext; simp)

end RangeKer

namespace IsIdempotentElem

variable {S V : Type*} [Semiring S] [TopologicalSpace V] [AddCommMonoid V] [Module S V]
  {p : V →L[S] V}

/-- An idempotent continuous linear map fixes each of its values: `p (p x) = p x`. -/
theorem apply_apply (hp : IsIdempotentElem p) (x : V) : p (p x) = p x := by
  rw [← mul_apply_eq_comp, hp.eq]

end IsIdempotentElem

end ContinuousLinearMap

end
