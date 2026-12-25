/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Maps invariant under an action by homeomorphisms

Let a monoid `M` act on a space `Y` by homeomorphisms, through `ρ : M →* (Y ≃ₜ Y)`, and let
`q : Y ⟶ X` be invariant: `q (ρ g y) = q y` for every `g` and `y`. This file records
consequences used wherever sheaves are pushed forward along such maps, together with lemmas on
maps that are equivariant along a monoid hom, used wherever sheaves are pulled back along them.

## Main results

* `TopCat.mapsTo_map_obj_of_apply_eq`: each `ρ g` maps the preimage under `q` of an open of `X`
  into itself.
* `TopCat.comp_apply_eq_of_apply_eq`: the composite `q ≫ f` with any map `f` out of `X` is
  invariant too.
* `TopCat.comp_apply_eq_of_semiconj_of_apply_eq`: a map `p : Y' ⟶ Y` that is equivariant along
  a monoid hom `π : M' →* M`, followed by `q`, is invariant.
* `TopCat.apply_eq_one_apply_of_apply_eq`: an invariant map is equivariant for the trivial action
  on its target.
* `TopCat.comp_apply_eq_of_semiconj_of_semiconj`: two equivariant maps, along monoid homs `π` and
  `π'`, compose to a map that is equivariant along `π'.comp π`.
* `TopCat.apply_ker_apply_eq_of_semiconj`: for a map equivariant along a hom `π` out of a group,
  the kernel of `π` acts along its fibres.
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

/-- A map `q` with `q ∘ ρ g = q` for every `g` is equivariant for the trivial action of `M` on its
target. -/
theorem apply_eq_one_apply_of_apply_eq {X : TopCat.{u}} (q : Y ⟶ X)
    (hq : ∀ g y, q (ρ g y) = q y) : ∀ g y, q (ρ g y) = (1 : M →* (X ≃ₜ X)) g (q y) :=
  fun g y ↦ by rw [MonoidHom.one_apply, Homeomorph.one_apply, hq]

/-- If `p ∘ σ g = ρ (π g) ∘ p` for every `g` and `p' ∘ ρ h = τ (π' h) ∘ p'` for every `h`, then
`(p ≫ p') ∘ σ g = τ (π' (π g)) ∘ (p ≫ p')` for every `g`. -/
theorem comp_apply_eq_of_semiconj_of_semiconj {M' M'' : Type*} [Monoid M'] [Monoid M'']
    {Y' Y'' : TopCat.{u}} {σ : M' →* (Y' ≃ₜ Y')} {τ : M'' →* (Y'' ≃ₜ Y'')} (π : M' →* M)
    (π' : M →* M'') (p : Y' ⟶ Y) (p' : Y ⟶ Y'') (hp : ∀ g y, p (σ g y) = (ρ.comp π) g (p y))
    (hp' : ∀ g y, p' (ρ g y) = (τ.comp π') g (p' y)) :
    ∀ g y, (p ≫ p') (σ g y) = (τ.comp (π'.comp π)) g ((p ≫ p') y) := fun g y ↦ by
  simp only [ConcreteCategory.comp_apply, hp, hp', MonoidHom.comp_apply]

/-- If `p ∘ σ g = ρ (π g) ∘ p` for every `g`, for a hom `π` out of a group, then each element of
the kernel of `π` acts on `Y'` along the fibres of `p`: `p ∘ σ g = p`. -/
theorem apply_ker_apply_eq_of_semiconj {G : Type*} [Group G] {Y' : TopCat.{u}}
    {σ : G →* (Y' ≃ₜ Y')} {π : G →* M} {p : Y' ⟶ Y} (hp : ∀ g y, p (σ g y) = (ρ.comp π) g (p y)) :
    ∀ (g : π.ker) y, p ((σ.comp π.ker.subtype) g y) = p y := by
  rintro ⟨g, hg⟩ y
  simp [hp, MonoidHom.mem_ker.1 hg]

end TopCat

end
