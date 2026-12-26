/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The adjoint of a real-linear map for the real inner product

A complex inner product space `E` is a real inner product space for `Re ⟪·, ·⟫`
(`InnerProductSpace.complexToReal`), but that structure is not an instance. For complete complex
inner product spaces `E` and `G`, `ContinuousLinearMap.realAdjoint` is Mathlib's adjoint
`ContinuousLinearMap.adjoint` of a real-linear map `E →L[ℝ] G` for these real inner products,
stated without a local instance.

## Main definitions

* `ContinuousLinearMap.realAdjoint`: the adjoint `(E →L[ℝ] G) ≃ₗᵢ[ℝ] (G →L[ℝ] E)` for
  `Re ⟪·, ·⟫`.

## Main results

* `ContinuousLinearMap.realAdjoint_def`: it is `ContinuousLinearMap.adjoint` for the real inner
  product space structures `InnerProductSpace.complexToReal`.
* `ContinuousLinearMap.re_inner_realAdjoint_apply`, `ContinuousLinearMap.re_inner_apply_realAdjoint`
  and `ContinuousLinearMap.realAdjoint_eq_iff`: its defining property.
* `ContinuousLinearMap.realAdjoint_realAdjoint`, `ContinuousLinearMap.realAdjoint_comp` and
  `ContinuousLinearMap.realAdjoint_id`: how it meets composition.

The proofs are those of Mathlib's lemmas on `ContinuousLinearMap.adjoint`, applied to the real
structures.
-/

public noncomputable section

namespace ContinuousLinearMap

variable {E G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of a real-linear map between complete complex inner product spaces for the real
inner products `Re ⟪·, ·⟫`, as a real-linear isometric equivalence. -/
def realAdjoint : (E →L[ℝ] G) ≃ₗᵢ[ℝ] G →L[ℝ] E :=
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  letI : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  ContinuousLinearMap.adjoint

/-- `ContinuousLinearMap.realAdjoint` is Mathlib's adjoint for the real inner product space
structures `InnerProductSpace.complexToReal`. -/
theorem realAdjoint_def (A : E →L[ℝ] G) :
    letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    letI : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
    realAdjoint A = ContinuousLinearMap.adjoint A :=
  (rfl)

/-- The defining property of `ContinuousLinearMap.realAdjoint`:
`Re ⟪Aᵀ v, w⟫ = Re ⟪v, A w⟫`. -/
theorem re_inner_realAdjoint_apply (A : E →L[ℝ] G) (v : G) (w : E) :
    (inner ℂ (realAdjoint A v) w).re = (inner ℂ v (A w)).re := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  rw [realAdjoint_def]
  exact adjoint_inner_left A w v

/-- The defining property of `ContinuousLinearMap.realAdjoint`, with the adjoint on the right:
`Re ⟪v, Aᵀ w⟫ = Re ⟪A v, w⟫`. -/
theorem re_inner_apply_realAdjoint (A : E →L[ℝ] G) (v : E) (w : G) :
    (inner ℂ v (realAdjoint A w)).re = (inner ℂ (A v) w).re := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  rw [realAdjoint_def]
  exact adjoint_inner_right A v w

/-- `B` is the adjoint of `A` for `Re ⟪·, ·⟫` exactly when `Re ⟪B v, w⟫ = Re ⟪v, A w⟫` for all
`v` and `w`. -/
theorem realAdjoint_eq_iff (A : E →L[ℝ] G) (B : G →L[ℝ] E) :
    realAdjoint A = B ↔ ∀ v w, (inner ℂ (B v) w).re = (inner ℂ v (A w)).re := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  rw [realAdjoint_def]
  exact eq_comm.trans (eq_adjoint_iff B A)

/-- The real adjoint is an involution. -/
@[simp]
theorem realAdjoint_realAdjoint (A : E →L[ℝ] G) : realAdjoint (realAdjoint A) = A := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  exact adjoint_adjoint A

/-- The real adjoint of a composition is the composition of the real adjoints in the reverse
order. -/
@[simp]
theorem realAdjoint_comp (A : G →L[ℝ] H) (B : E →L[ℝ] G) :
    realAdjoint (A.comp B) = (realAdjoint B).comp (realAdjoint A) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  exact adjoint_comp A B

/-- The real adjoint of the identity is the identity. -/
@[simp]
theorem realAdjoint_id :
    realAdjoint (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  exact adjoint_id

end ContinuousLinearMap
