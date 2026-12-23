/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ParameterTorus
import SymplecticGeometry.Topology.CompactOpen

/-!
# The torus swept by a loop of free loops on `AddCircle 1`

Tau Ceti's `TauCeti.freeLoopTorusMap ℓ` is the torus swept by a loop `ℓ` of free loops on `Circle`,
with the torus parametrized by `UnitAddCircle × UnitAddCircle`. Free loops on `AddCircle (1 : ℝ)`
become free loops on `Circle` through the homeomorphism
`AddCircle.freeLoopHomeomorphCircle X : C(AddCircle (1 : ℝ), X) ≃ₜ C(Circle, X)`, Mathlib's
`Homeomorph.arrowCongr` of `AddCircle.homeomorphCircle` and the identity of `X`; a loop
`ℓ : C(UnitAddCircle, C(UnitAddCircle, X))` of free loops on `AddCircle (1 : ℝ)` becomes one on
`Circle` by composing with it. This file shows that the torus it sweeps sends `(t, s)` to
`ℓ s t`, so that no reparametrization appears.

## Main definitions

* `AddCircle.freeLoopHomeomorphCircle X`: the homeomorphism
  `C(AddCircle (1 : ℝ), X) ≃ₜ C(Circle, X)` that reads a free loop on `Circle`.

## Main results

* `AddCircle.freeLoopHomeomorphCircle_apply`, `AddCircle.freeLoopHomeomorphCircle_symm_apply`:
  how it and its inverse evaluate.
* `AddCircle.freeLoopHomeomorphCircle_const`: it sends a constant loop to a constant loop.
* `TauCeti.freeLoopTorusMap_comp_freeLoopHomeomorphCircle`: the torus of the transported loop
  of free loops is `(t, s) ↦ ℓ s t`.
-/

public section

namespace AddCircle

variable (X : Type*) [TopologicalSpace X]

/-- The homeomorphism of free loop spaces `C(AddCircle (1 : ℝ), X) ≃ₜ C(Circle, X)` that reads a
free loop `γ` on `AddCircle (1 : ℝ)` as the loop `γ ∘ φ⁻¹` on `Circle`, for
`φ := AddCircle.homeomorphCircle one_ne_zero`. -/
noncomputable def freeLoopHomeomorphCircle : C(AddCircle (1 : ℝ), X) ≃ₜ C(Circle, X) :=
  (homeomorphCircle one_ne_zero).arrowCongr (Homeomorph.refl X)

theorem freeLoopHomeomorphCircle_def :
    freeLoopHomeomorphCircle X = (homeomorphCircle one_ne_zero).arrowCongr (Homeomorph.refl X) :=
  (rfl)

variable {X}

@[simp]
theorem freeLoopHomeomorphCircle_apply (γ : C(AddCircle (1 : ℝ), X)) (z : Circle) :
    freeLoopHomeomorphCircle X γ z = γ ((homeomorphCircle one_ne_zero).symm z) := by
  simp [freeLoopHomeomorphCircle_def]

@[simp]
theorem freeLoopHomeomorphCircle_symm_apply (γ : C(Circle, X)) (t : AddCircle (1 : ℝ)) :
    (freeLoopHomeomorphCircle X).symm γ t = γ (homeomorphCircle one_ne_zero t) := by
  simp [freeLoopHomeomorphCircle_def]

/-- `AddCircle.freeLoopHomeomorphCircle` sends the constant loop at `m` on `AddCircle (1 : ℝ)` to
the constant loop at `m` on `Circle`. -/
@[simp]
theorem freeLoopHomeomorphCircle_const (m : X) :
    freeLoopHomeomorphCircle X (ContinuousMap.const _ m) = ContinuousMap.const Circle m := by
  ext; simp

end AddCircle

namespace TauCeti

variable {X : Type} [TopologicalSpace X]

/-- The torus swept by a loop `ℓ` of free loops on `AddCircle (1 : ℝ)`, moved to `Circle` through
`AddCircle.freeLoopHomeomorphCircle`, sends `(t, s)` to `ℓ s t`. -/
theorem freeLoopTorusMap_comp_freeLoopHomeomorphCircle
    (ℓ : C(UnitAddCircle, C(UnitAddCircle, X))) (t s : UnitAddCircle) :
    freeLoopTorusMap ((AddCircle.freeLoopHomeomorphCircle X).toContinuousMap.comp ℓ) (t, s) =
      ℓ s t := by
  simp

end TauCeti

end
