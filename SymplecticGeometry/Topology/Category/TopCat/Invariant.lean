/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Maps invariant under an action by homeomorphisms

Let a monoid `M` act on a space `Y` by homeomorphisms, through `ρ : M →* (Y ≃ₜ Y)`, and let
`q : Y ⟶ X` be invariant: `q (ρ g y) = q y` for every `g` and `y`. This file records
consequences used wherever sheaves are pushed forward along such maps.

## Main results

* `TopCat.mapsTo_map_obj_of_apply_eq`: each `ρ g` maps the preimage under `q` of an open of `X`
  into itself.
* `TopCat.comp_apply_eq_of_apply_eq`: the composite `q ≫ f` with any map `f` out of `X` is
  invariant too.
* `TopCat.comp_apply_eq_of_semiconj_of_apply_eq`: a map `p : Y' ⟶ Y` that is equivariant along
  a monoid hom `π : M' →* M`, followed by `q`, is invariant.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TopCat

variable {M : Type*} [Monoid M] {Y : TopCat.{u}} {ρ : M →* (Y ≃ₜ Y)}

/-- If `q ∘ ρ g = q` for every `g`, then each `ρ g` maps the preimage under `q` of an open `U` of
`X` into itself. -/
theorem mapsTo_map_obj_of_apply_eq {X : TopCat.{u}} (q : Y ⟶ X) (hq : ∀ g y, q (ρ g y) = q y)
    (U : Opens X) (g : M) :
    Set.MapsTo (ρ g) ((Opens.map q).obj U : Set Y) ((Opens.map q).obj U) :=
  Function.Semiconj.mapsTo_preimage (f := q) (fb := id) (hq g) (Set.mapsTo_id _)

/-- If `q ∘ ρ g = q` for every `g`, then `(q ≫ f) ∘ ρ g = q ≫ f` for every map `f` out of the
target of `q`. -/
theorem comp_apply_eq_of_apply_eq {X X' : TopCat.{u}} {q : Y ⟶ X}
    (hq : ∀ g y, q (ρ g y) = q y) (f : X ⟶ X') (g : M) (y : Y) :
    (q ≫ f) (ρ g y) = (q ≫ f) y := by
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hq]

/-- If `p ∘ σ g = ρ (π g) ∘ p` for every `g` and `q ∘ ρ h = q` for every `h`, then
`(p ≫ q) ∘ σ g = p ≫ q` for every `g`. -/
theorem comp_apply_eq_of_semiconj_of_apply_eq {M' : Type*} [Monoid M'] {Y' X : TopCat.{u}}
    {σ : M' →* (Y' ≃ₜ Y')} (π : M' →* M) {p : Y' ⟶ Y}
    (hp : ∀ g y, p (σ g y) = (ρ.comp π) g (p y)) {q : Y ⟶ X} (hq : ∀ g y, q (ρ g y) = q y)
    (g : M') (y : Y') : (p ≫ q) (σ g y) = (p ≫ q) y := by
  simp only [ConcreteCategory.comp_apply, hp, MonoidHom.comp_apply, hq]

end TopCat

end
