/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic

/-!
# The area form of the line of a character

Tau Ceti's `TauCeti.CharacterLine χ` is a copy of `ℂ` on which a topological group `G` acts
through a continuous character `χ : G →ₜ* Circle`. This file gives it, for every character `χ`,
its area form `σ = dx ∧ dy`: the constant two-form `(u, v) ↦ Im (conj u * v)`, that is, Tau Ceti's
`TauCeti.imInnerSymplecticForm` of the Hermitian inner product of
`SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Character`, made a constant smooth form
by `TauCeti.SymplecticForm.constSmooth`. The form uses neither the group nor the character.

The invariance of the form under the action of the circle with weight `k`, and the moment map of
that action, are in `Geometry/Symplectic/AsymptoticallyHolomorphic/Power/MomentMap.lean`.

## Main definitions

* `TauCeti.CharacterLine.areaForm χ`: the area form of the line of a character `χ`.

## Main results

* `TauCeti.CharacterLine.areaForm_apply`: `σ_z(u, v) = Im (conj u * v)`.
* `TauCeti.CharacterLine.isSymplectic_areaForm`: the area form is closed and nondegenerate.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.1
  (the standard symplectic form `ω₀ = Σ dxⱼ ∧ dyⱼ` on `ℝ²ⁿ`; the area form is `ω₀` for `n = 1`,
  through `ℂ = ℝ²`).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped Manifold InnerProductSpace

namespace TauCeti.CharacterLine

variable {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- The **area form** `dx ∧ dy` of the line of a character: the constant two-form
`(u, v) ↦ Im (conj u * v)`. -/
def areaForm : SmoothTwoForm 𝓘(ℝ, CharacterLine χ) (CharacterLine χ) :=
  (imInnerSymplecticForm (CharacterLine χ)).constSmooth

theorem areaForm_def : areaForm χ = (imInnerSymplecticForm (CharacterLine χ)).constSmooth :=
  (rfl)

variable {χ} in
/-- The area form of the line of a character is `(u, v) ↦ Im (conj u * v)`. -/
theorem areaForm_apply (z : CharacterLine χ) (u v : TangentSpace 𝓘(ℝ, CharacterLine χ) z) :
    (areaForm χ).eval₂ z u v =
      (starRingEnd ℂ (toComplex _ (NormedSpace.fromTangentSpace z u)) *
        toComplex _ (NormedSpace.fromTangentSpace z v)).im := by
  rw [areaForm_def, SymplecticForm.fromTangentSpace_constSmooth_apply,
    imInnerSymplecticForm_apply]
  -- The Hermitian product of the line of a character is that of `ℂ`, through `toComplex`.
  rw [← inner_toComplex, RCLike.inner_apply']

/-- The area form of the line of a character is symplectic: closed and nondegenerate. -/
theorem isSymplectic_areaForm : (areaForm χ).IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth _

end TauCeti.CharacterLine

end
