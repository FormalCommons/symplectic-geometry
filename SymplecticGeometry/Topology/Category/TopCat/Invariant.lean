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
# Actions by homeomorphisms, and invariant and equivariant maps

Let a monoid `M` act on a space `Y` by homeomorphisms, through `ρ : M →* (Y ≃ₜ Y)`. This file
records the morphism `TopCat.actionHom ρ g : Y ⟶ Y` of each `ρ g`, with how it meets the monoid
structure and preimages of opens, and lemmas on maps that are invariant, `q (ρ g y) = q y`, or
equivariant along a monoid hom. Invariant maps are used wherever sheaves are pushed forward
along such maps, equivariant maps wherever sheaves are pulled back along them.

## Main definitions and results

* `TopCat.actionHom`: the homeomorphism `ρ g` as a morphism `Y ⟶ Y`. It takes `1` to the
  identity and `g * h` to `actionHom ρ h ≫ actionHom ρ g` (`TopCat.actionHom_one`,
  `TopCat.actionHom_mul`), also on preimages of opens
  (`TopCat.map_actionHom_one_obj`, `TopCat.map_actionHom_mul_obj`).
* `TopCat.actionHom_comp_eq` and `TopCat.actionHom_comp_eq_comp_actionHom`: an invariant map,
  and an equivariant map, as equalities of morphisms; `TopCat.map_actionHom_obj_map_obj` and
  `TopCat.map_map_actionHom_obj` are the same on preimages of opens.
* `TopCat.mapsTo_map_obj_of_apply_eq`: each `ρ g` maps the preimage under an invariant `q` of an
  open of `X` into itself.
* `TopCat.comp_apply_eq_of_apply_eq`: the composite `q ≫ f` with any map `f` out of `X` is
  invariant too.
* `TopCat.comp_apply_eq_of_semiconj_of_apply_eq`: a map `p : Y' ⟶ Y` that is equivariant along
  a monoid hom `π : M' →* M`, followed by `q`, is invariant.
* `TopCat.apply_eq_one_apply_of_apply_eq`: an invariant map is equivariant for the trivial action
  on its target.
* `TopCat.comp_apply_eq_of_semiconj_of_semiconj`: two equivariant maps, along monoid homs `π` and
  `π'`, compose to a map that is equivariant along `π'.comp π`; its case
  `TopCat.comp_apply_eq_of_semiconj_of_semiconj'` is for actions of one monoid.
* `TopCat.apply_ker_apply_eq_of_semiconj`: for a map equivariant along a hom `π` out of a group,
  the kernel of `π` acts along its fibres.
* `TopCat.exists_comp_apply_eq_one_of_comp_apply_eq`: for a map `p` equivariant along a
  surjective monoid hom `π` and any map `p'` out of its target, if the fibres of `p` lie in orbits
  of the kernel of `π` and those of `p'` in orbits of the kernel of a monoid hom `π'`, then those
  of `p ≫ p'` lie in orbits of the kernel of `π'.comp π`.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TopCat

section ActionHom

variable {M : Type*} [Monoid M] {Y : TopCat.{u}} (ρ : M →* (Y ≃ₜ Y))

/-- The homeomorphism `ρ g` of `Y`, as a morphism of topological spaces: the forward map of
`TopCat.isoOfHomeo (ρ g)`, so that it agrees reducibly with what is built from that
isomorphism. -/
abbrev actionHom (g : M) : Y ⟶ Y :=
  (TopCat.isoOfHomeo (ρ g)).hom

/-- `TopCat.actionHom ρ g` maps a point `y` to `ρ g y`. -/
theorem actionHom_apply (g : M) (y : Y) : actionHom ρ g y = ρ g y :=
  rfl

theorem actionHom_one : actionHom ρ 1 = 𝟙 Y := by
  ext y
  simp

theorem actionHom_mul (g h : M) : actionHom ρ (g * h) = actionHom ρ h ≫ actionHom ρ g := by
  ext y
  simp

theorem map_actionHom_one_obj (V : Opens Y) : (Opens.map (actionHom ρ 1)).obj V = V := by
  rw [actionHom_one]
  rfl

theorem map_actionHom_mul_obj (g h : M) (V : Opens Y) :
    (Opens.map (actionHom ρ (g * h))).obj V =
      (Opens.map (actionHom ρ h)).obj ((Opens.map (actionHom ρ g)).obj V) := by
  rw [actionHom_mul]
  rfl

theorem actionHom_eq_id {g : M} (h : ρ g = 1) : actionHom ρ g = 𝟙 Y := by
  ext y
  simp [h]

/-- For `g` with `ρ g = 1`, the preimage under `ρ g` of an open set is the open set itself. -/
theorem map_actionHom_obj_of_eq_one {g : M} (h : ρ g = 1) (V : Opens Y) :
    (Opens.map (actionHom ρ g)).obj V = V := by
  rw [actionHom_eq_id ρ h, Opens.map_id_obj]

/-- For a group action, `σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
theorem map_actionHom_inv_map_actionHom_obj {G : Type*} [Group G] {X : TopCat.{u}}
    (σ : G →* (X ≃ₜ X)) (g : G) (V : Opens X) :
    (Opens.map (actionHom σ g⁻¹)).obj ((Opens.map (actionHom σ g)).obj V) = V := by
  rw [← Opens.map_comp_obj, ← actionHom_mul, mul_inv_cancel, actionHom_one]
  -- `Opens.map (𝟙 X)` is the identity functor by definition
  rfl

variable {ρ} {X : TopCat.{u}}

theorem actionHom_comp_eq (p : Y ⟶ X) (hp : ∀ g y, p (ρ g y) = p y) (g : M) :
    actionHom ρ g ≫ p = p := by
  ext y
  exact hp g y

/-- For `p` with `p ∘ ρ g = p`, the preimage under `ρ g` of the preimage `p⁻¹ U` is `p⁻¹ U`. -/
theorem map_actionHom_obj_map_obj (p : Y ⟶ X) (hp : ∀ g y, p (ρ g y) = p y) (g : M)
    (U : Opens X) :
    (Opens.map (actionHom ρ g)).obj ((Opens.map p).obj U) = (Opens.map p).obj U := by
  rw [← Opens.map_comp_obj, actionHom_comp_eq p hp g]

variable {σ : M →* (X ≃ₜ X)}

/-- A map `f` with `f ∘ σ(g) = ρ(g) ∘ f` gives a commutative square of morphisms. -/
theorem actionHom_comp_eq_comp_actionHom (f : X ⟶ Y) (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : M) : actionHom σ g ≫ f = f ≫ actionHom ρ g := by
  ext x
  exact hf g x

/-- For `f` with `f ∘ σ(g) = ρ(g) ∘ f`, the preimages `f⁻¹ (ρ(g)⁻¹ U)` and `σ(g)⁻¹ (f⁻¹ U)`
agree. -/
theorem map_map_actionHom_obj (f : X ⟶ Y) (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : M)
    (U : Opens Y) :
    (Opens.map f).obj ((Opens.map (actionHom ρ g)).obj U) =
      (Opens.map (actionHom σ g)).obj ((Opens.map f).obj U) := by
  rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, actionHom_comp_eq_comp_actionHom f hf]

end ActionHom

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
  fun g y ↦ by rw [one_apply, Homeomorph.one_apply, hq]

/-- If `p ∘ σ g = ρ (π g) ∘ p` for every `g` and `p' ∘ ρ h = τ (π' h) ∘ p'` for every `h`, then
`(p ≫ p') ∘ σ g = τ (π' (π g)) ∘ (p ≫ p')` for every `g`. -/
theorem comp_apply_eq_of_semiconj_of_semiconj {M' M'' : Type*} [Monoid M'] [Monoid M'']
    {Y' Y'' : TopCat.{u}} {σ : M' →* (Y' ≃ₜ Y')} {τ : M'' →* (Y'' ≃ₜ Y'')} (π : M' →* M)
    (π' : M →* M'') (p : Y' ⟶ Y) (p' : Y ⟶ Y'') (hp : ∀ g y, p (σ g y) = (ρ.comp π) g (p y))
    (hp' : ∀ g y, p' (ρ g y) = (τ.comp π') g (p' y)) :
    ∀ g y, (p ≫ p') (σ g y) = (τ.comp (π'.comp π)) g ((p ≫ p') y) := fun g y ↦ by
  simp only [ConcreteCategory.comp_apply, hp, hp', MonoidHom.comp_apply]

/-- If `p ∘ σ g = ρ g ∘ p` and `p' ∘ ρ g = τ g ∘ p'` for every `g`, for actions of one monoid `M`,
then `(p ≫ p') ∘ σ g = τ g ∘ (p ≫ p')` for every `g`. This is
`comp_apply_eq_of_semiconj_of_semiconj` for identity monoid homs. -/
theorem comp_apply_eq_of_semiconj_of_semiconj' {Y' Y'' : TopCat.{u}} {σ : M →* (Y' ≃ₜ Y')}
    {τ : M →* (Y'' ≃ₜ Y'')} (p : Y' ⟶ Y) (p' : Y ⟶ Y'') (hp : ∀ g y, p (σ g y) = ρ g (p y))
    (hp' : ∀ g y, p' (ρ g y) = τ g (p' y)) : ∀ g y, (p ≫ p') (σ g y) = τ g ((p ≫ p') y) :=
  fun g y ↦ by rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hp, hp']

/-- If `p ∘ σ g = ρ (π g) ∘ p` for every `g`, for a hom `π` out of a group, then each element of
the kernel of `π` acts on `Y'` along the fibres of `p`: `p ∘ σ g = p`. -/
theorem apply_ker_apply_eq_of_semiconj {G : Type*} [Group G] {Y' : TopCat.{u}}
    {σ : G →* (Y' ≃ₜ Y')} {π : G →* M} {p : Y' ⟶ Y} (hp : ∀ g y, p (σ g y) = (ρ.comp π) g (p y)) :
    ∀ (g : π.ker) y, p ((σ.comp π.ker.subtype) g y) = p y := by
  rintro ⟨g, hg⟩ y
  simp [hp, MonoidHom.mem_ker.1 hg]

/-- Let `p : Y₁ ⟶ Y₂` be equivariant along a surjective monoid hom `π : G →* G'`, let
`p' : Y₂ ⟶ Y` be any map, and let `π' : G' →* M`. If each fibre of `p` lies in an orbit of the
kernel of `π`, and each fibre of `p'` lies in an orbit of the kernel of `π'` (acting on `Y₂`),
then each fibre of `p ≫ p'` lies in an orbit of the kernel of `π' ∘ π`. -/
theorem exists_comp_apply_eq_one_of_comp_apply_eq {G G' : Type*} [Monoid G] [Monoid G']
    {Y₁ Y₂ : TopCat.{u}} {σ₁ : G →* (Y₁ ≃ₜ Y₁)} {σ₂ : G' →* (Y₂ ≃ₜ Y₂)} {π : G →* G'}
    {π' : G' →* M} {p : Y₁ ⟶ Y₂} {p' : Y₂ ⟶ Y} (hp : ∀ g y, p (σ₁ g y) = (σ₂.comp π) g (p y))
    (hπ : Function.Surjective π) (horb : ∀ y z, p y = p z → ∃ g : G, π g = 1 ∧ σ₁ g y = z)
    (horb' : ∀ y z, p' y = p' z → ∃ g : G', π' g = 1 ∧ σ₂ g y = z) :
    ∀ y z, (p ≫ p') y = (p ≫ p') z → ∃ g : G, (π'.comp π) g = 1 ∧ σ₁ g y = z := by
  intro y z h
  obtain ⟨g', hg', hy⟩ := horb' (p y) (p z) h
  obtain ⟨g₀, rfl⟩ := hπ g'
  obtain ⟨g₁, hg₁, rfl⟩ := horb (σ₁ g₀ y) z (by rw [hp, MonoidHom.comp_apply, hy])
  exact ⟨g₁ * g₀, by simp [hg₁, hg'], by simp⟩

end TopCat

end
