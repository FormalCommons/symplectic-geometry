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
  `MonoidHom.restrictHomeomorph_apply_coe`. It is jointly continuous when the action on `Y` is
  (`MonoidHom.continuous_restrictHomeomorph`).
* `MonoidHom.restrictHomeomorphSetLike`: the same action for the underlying set of a `SetLike`
  object `s`, such as a `SubMulAction`, typed as an action on `↥s`, so that its lemmas apply to the
  points of `↥s`.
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

/-- The restriction of a jointly continuous action to an invariant subset is jointly
continuous. -/
theorem continuous_restrictHomeomorph [TopologicalSpace G] {ρ : G →* (Y ≃ₜ Y)}
    (hρ : Continuous fun q : G × Y ↦ ρ q.1 q.2) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    Continuous fun q : G × Z ↦ ρ.restrictHomeomorph Z hZ q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, restrictHomeomorph_apply_coe]
  exact hρ.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- The action `MonoidHom.restrictHomeomorph` of `G` on the underlying set of a `SetLike` object
`s` of `Y`, such as a `SubMulAction`, that each `ρ g` maps into itself, as an action on `↥s`. It
has the same value as `ρ.restrictHomeomorph s hs`, an action on `↥(s : Set Y)`; only the stated
type differs. With this type, `MonoidHom.restrictHomeomorphSetLike_apply_coe` applies to the
points of `↥s`, which `simp` does not match with the points of `↥(s : Set Y)`. -/
def restrictHomeomorphSetLike {S : Type*} [SetLike S Y] (ρ : G →* (Y ≃ₜ Y)) (s : S)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) : G →* (s ≃ₜ s) :=
  ρ.restrictHomeomorph s hs

theorem restrictHomeomorphSetLike_def {S : Type*} [SetLike S Y] (ρ : G →* (Y ≃ₜ Y)) (s : S)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) :
    ρ.restrictHomeomorphSetLike s hs = ρ.restrictHomeomorph s hs :=
  (rfl)

@[simp]
theorem restrictHomeomorphSetLike_apply_coe {S : Type*} [SetLike S Y] (ρ : G →* (Y ≃ₜ Y))
    (s : S) (hs : ∀ g, Set.MapsTo (ρ g) s s) (g : G) (z : s) :
    (ρ.restrictHomeomorphSetLike s hs g z : Y) = ρ g z := (rfl)

/-- The restriction of a jointly continuous action to an invariant `SetLike` object is jointly
continuous. -/
theorem continuous_restrictHomeomorphSetLike [TopologicalSpace G] {S : Type*} [SetLike S Y]
    {ρ : G →* (Y ≃ₜ Y)} (hρ : Continuous fun q : G × Y ↦ ρ q.1 q.2) (s : S)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) :
    Continuous fun q : G × s ↦ ρ.restrictHomeomorphSetLike s hs q.1 q.2 := by
  rw [restrictHomeomorphSetLike_def]
  -- `↥s` and `↥(s : Set Y)` agree up to unfolding the membership in `s`.
  exact continuous_restrictHomeomorph hρ s hs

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
