/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import SymplecticGeometry.Topology.ContinuousMap.Basic

/-!
# Restricting a homotopy to subsets

A homotopy `F` between continuous maps `f₀, f₁ : X → Y` that sends `[0, 1] × s` into `t`, for
`s ⊆ X` and `t ⊆ Y`, restricts to a homotopy between the restrictions `s → t` of `f₀` and `f₁`
(`ContinuousMap.restrictMapsTo`): `ContinuousMap.Homotopy.restrictMapsTo`.
-/

public section

open Set

namespace ContinuousMap.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} {s : Set X}
  {t : Set Y}

/-- The restriction of a homotopy `F` from `f₀` to `f₁ : X → Y` that sends `[0, 1] × s` into `t`:
the homotopy `(τ, x) ↦ F (τ, x)` between the restrictions `s → t` of `f₀` and `f₁`. -/
def restrictMapsTo (F : f₀.Homotopy f₁) (hF : ∀ (τ : unitInterval) (x : X), x ∈ s → F (τ, x) ∈ t)
    (h₀ : MapsTo f₀ s t) (h₁ : MapsTo f₁ s t) :
    (f₀.restrictMapsTo h₀).Homotopy (f₁.restrictMapsTo h₁) where
  toFun q := ⟨F (q.1, q.2), hF q.1 q.2 q.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (F.apply_zero x)
  map_one_left x := Subtype.ext (F.apply_one x)

@[simp]
theorem coe_restrictMapsTo_apply (F : f₀.Homotopy f₁)
    (hF : ∀ (τ : unitInterval) (x : X), x ∈ s → F (τ, x) ∈ t) (h₀ : MapsTo f₀ s t)
    (h₁ : MapsTo f₁ s t) (q : unitInterval × s) :
    (F.restrictMapsTo hF h₀ h₁ q : Y) = F (q.1, q.2) :=
  (rfl)

end ContinuousMap.Homotopy
