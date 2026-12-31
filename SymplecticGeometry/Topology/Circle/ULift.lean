/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The lifted circle as the unit circle of the lifted complex line

Tau Ceti's `Circle.homeomorphSphere` identifies `Circle` with the unit sphere of `ℂ`. This file
lifts it to any universe: `Circle.uliftHomeomorphSphere : ULift.{w} Circle ≃ₜ sphere (0 :
ULift.{w} ℂ) 1`, sending `z` to `⟨z.down⟩`, with the coercion lemmas for it and its inverse.
-/

public section

open Metric

namespace Circle

universe w

/-- `ULift Circle` is homeomorphic to the unit circle of `ULift ℂ`, by `z ↦ ⟨z.down⟩`: the lift
of `Circle.homeomorphSphere`. -/
noncomputable def uliftHomeomorphSphere : ULift.{w} Circle ≃ₜ sphere (0 : ULift.{w} ℂ) 1 :=
  (Homeomorph.ulift.trans homeomorphSphere).trans
    (Homeomorph.ulift.subtype fun x ↦ by simp [Homeomorph.ulift]).symm

@[simp]
lemma coe_uliftHomeomorphSphere_apply (z : ULift.{w} Circle) :
    (uliftHomeomorphSphere z : ULift.{w} ℂ) = ULift.up (z.down : ℂ) := by
  simp [uliftHomeomorphSphere, Homeomorph.ulift]

@[simp]
lemma coe_down_uliftHomeomorphSphere_symm_apply (x : sphere (0 : ULift.{w} ℂ) 1) :
    ((uliftHomeomorphSphere.symm x).down : ℂ) = (x : ULift.{w} ℂ).down := by
  simp [uliftHomeomorphSphere, Homeomorph.ulift]

end Circle

end
