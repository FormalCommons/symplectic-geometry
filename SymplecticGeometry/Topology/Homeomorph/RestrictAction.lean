/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Restricting an action by homeomorphisms to an invariant subset

Let a group `G` act on a space `Y` by homeomorphisms, through `ρ : G →* (Y ≃ₜ Y)`, and let
`Z ⊆ Y` be a subset that every `ρ g` maps into itself. Since `ρ g⁻¹` maps `Z` into itself too,
`ρ g` restricts to a homeomorphism of `Z`, and these restrictions form an action of `G` on `Z`
by homeomorphisms. It is built with Mathlib's `Homeomorph.subtype`.

## Main definitions

* `MonoidHom.restrictHomeomorph`: the action `G →* (Z ≃ₜ Z)`, with
  `MonoidHom.restrictHomeomorph_apply_coe`.
* `TopCat.restrictAction`: the same action, for `Y : TopCat`, typed as an action on the object
  `TopCat.of Z`, so that it can be passed where an action on an object of `TopCat` is expected.
  The inclusion `TopCat.ofHom (ContinuousMap.subtypeVal Z)` is equivariant for it
  (`TopCat.ofHom_subtypeVal_restrictAction`).
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G] {Y : Type*} [TopologicalSpace Y]

/-- The action of a group `G` on a subset `Z` of `Y` that each `ρ g` maps into itself: on `Z`,
`g` acts by the restriction of `ρ g`, a homeomorphism of `Z` with inverse the restriction of
`ρ g⁻¹`. -/
def restrictHomeomorph (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    G →* (Z ≃ₜ Z) where
  toFun g := (ρ g).subtype fun y ↦ ⟨fun hy ↦ hZ g hy, fun hy ↦ by
    simpa [← Homeomorph.mul_apply, ← map_mul] using hZ g⁻¹ hy⟩
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp]
theorem restrictHomeomorph_apply_coe (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (z : Z) :
    (ρ.restrictHomeomorph Z hZ g z : Y) = ρ g z := (rfl)

end MonoidHom

namespace TopCat

universe u

variable {G : Type*} [Group G] {Y : TopCat.{u}}

/-- The action `MonoidHom.restrictHomeomorph` of `G` on a subset `Z` of `Y` that each `ρ g` maps
into itself, as an action on the object `TopCat.of Z` of `TopCat`. The two have the same value;
only the stated type differs. With this type, the action can be given where an action on an object
of `TopCat` is expected, such as in statements about sheaves on `TopCat.of Z`. -/
def restrictAction (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    G →* (TopCat.of Z ≃ₜ TopCat.of Z) :=
  ρ.restrictHomeomorph Z hZ

theorem restrictAction_def (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    restrictAction ρ Z hZ = ρ.restrictHomeomorph Z hZ :=
  (rfl)

@[simp]
theorem restrictAction_apply_coe (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (z : TopCat.of Z) :
    (restrictAction ρ Z hZ g z : Y) = ρ g z := (rfl)

/-- The inclusion of `Z` into `Y` is equivariant for `restrictAction ρ Z hZ` and `ρ`. -/
theorem ofHom_subtypeVal_restrictAction (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (z : TopCat.of Z) :
    ofHom (ContinuousMap.subtypeVal Z) (restrictAction ρ Z hZ g z) =
      ρ g (ofHom (ContinuousMap.subtypeVal Z) z) := (rfl)

end TopCat

end
