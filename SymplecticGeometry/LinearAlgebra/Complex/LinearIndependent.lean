/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Linear independence under maps that commute with `I`

A real-linear map between complex modules that commutes with multiplication by `I` is complex
linear, by Tau Ceti's `LinearMap.complexOfMapISmul`. So, when it is injective, it carries a family
that is linearly independent over `ℂ` to one that is linearly independent over `ℂ`.

## Main results

* `LinearMap.linearIndependent_comp_of_map_I_smul`: an injective real-linear map `u` between
  complex modules with `u (I • v) = I • u v` preserves linear independence over `ℂ`.
-/

public section

namespace LinearMap

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]

/-- An injective real-linear map `u` between complex modules with `u (I • v) = I • u v` carries a
family that is linearly independent over `ℂ` to a family that is linearly independent over
`ℂ`. -/
theorem linearIndependent_comp_of_map_I_smul {u : V →ₗ[ℝ] W} (hinj : Function.Injective u)
    (hu : ∀ v, u (Complex.I • v) = Complex.I • u v) {b : ι → V} (hb : LinearIndependent ℂ b) :
    LinearIndependent ℂ (u ∘ b) := by
  have := hb.map' (u.complexOfMapISmul hu)
    (LinearMap.ker_eq_bot.2 (by rwa [LinearMap.coe_complexOfMapISmul]))
  rwa [LinearMap.coe_complexOfMapISmul] at this

end LinearMap

end
