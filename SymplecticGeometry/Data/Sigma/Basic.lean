/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Sigma.Basic
public import Mathlib.Data.Set.Operations

/-!
# The components of `Sigma.map`

`Sigma.map f₁ f₂` sends a pair `⟨a, b⟩` of a dependent pair type to `⟨f₁ a, f₂ a b⟩`. Mathlib
states this only on pairs written out (`Sigma.map_mk`), so `simp` cannot reduce the first or the
second component of `Sigma.map f₁ f₂ x` for a pair `x` that is not of that form. This file adds the
two simp lemmas that do, in the manner of `Prod.map_fst` and `Prod.map_snd`. Mathlib has no lemma
that composes two `Sigma.map`s of types; `Sigma.map_map_eq_map` is one that allows the fibre maps
to be transports along equalities of indices, such as `cast`. The file also records that
restricting the index of a dependent pair type to a subtype, by `Sigma.map Subtype.val`, is
injective, once or twice over, and gives its image.

## Main results

* `Sigma.fst_map`: `(Sigma.map f₁ f₂ x).1 = f₁ x.1`.
* `Sigma.snd_map`: `(Sigma.map f₁ f₂ x).2 = f₂ x.1 x.2`.
* `Sigma.map_map_eq_map`: `Sigma.map g₁ g₂ (Sigma.map f₁ f₂ x) = Sigma.map k₁ k₂ x` when
  `g₁ ∘ f₁` agrees with `k₁` and the composite of the fibre maps agrees with `k₂` up to `HEq`.
* `Sigma.map_val_injective`: a point of a dependent pair type whose index is restricted to a
  subtype is determined by its image in the original one.
* `Sigma.mem_range_map_val_iff`, `Sigma.range_map_val`: the image of that restriction is the set
  of points whose index is in the subtype.
* `Sigma.map_val_map_val_injective`: a point of a twice restricted dependent pair type is
  determined by its image in the original one.
-/

public section

namespace Sigma

variable {α₁ α₂ : Type*} {β₁ : α₁ → Type*} {β₂ : α₂ → Type*}

/-- The first component of `Sigma.map f₁ f₂ x` is the image of that of `x` under `f₁`. -/
@[simp]
lemma fst_map (f₁ : α₁ → α₂) (f₂ : ∀ a, β₁ a → β₂ (f₁ a)) (x : Sigma β₁) :
    (Sigma.map f₁ f₂ x).1 = f₁ x.1 := rfl

/-- The second component of `Sigma.map f₁ f₂ x` is the image of that of `x` under `f₂ x.1`. -/
@[simp]
lemma snd_map (f₁ : α₁ → α₂) (f₂ : ∀ a, β₁ a → β₂ (f₁ a)) (x : Sigma β₁) :
    (Sigma.map f₁ f₂ x).2 = f₂ x.1 x.2 := rfl

/-- Applying `Sigma.map f₁ f₂` and then `Sigma.map g₁ g₂` is applying `Sigma.map k₁ k₂`, for any
`k₁` that agrees with `g₁ ∘ f₁` and any `k₂` that agrees, up to `HEq`, with the composite of the
fibre maps. Fibre maps that transport along equalities of indices, such as `cast`, meet the
second hypothesis by `cast_heq`. -/
theorem map_map_eq_map {α₃ : Type*} {β₃ : α₃ → Type*} {f₁ : α₁ → α₂}
    {f₂ : ∀ a, β₁ a → β₂ (f₁ a)} {g₁ : α₂ → α₃} {g₂ : ∀ a, β₂ a → β₃ (g₁ a)} {k₁ : α₁ → α₃}
    {k₂ : ∀ a, β₁ a → β₃ (k₁ a)} (h₁ : ∀ a, g₁ (f₁ a) = k₁ a)
    (h₂ : ∀ a b, g₂ (f₁ a) (f₂ a b) ≍ k₂ a b) (x : Sigma β₁) :
    Sigma.map g₁ g₂ (Sigma.map f₁ f₂ x) = Sigma.map k₁ k₂ x :=
  Sigma.ext (h₁ x.1) (h₂ x.1 x.2)

/-- **A point of a disjoint union restricted to a subtype of the index is determined by its image
in the original one.** -/
theorem map_val_injective {ι : Type*} {X : ι → Type*} {P : ι → Prop} :
    Function.Injective (Sigma.map (Subtype.val : Subtype P → ι) fun i ↦ (id : X i → X i)) :=
  Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id

/-- A point of a disjoint union is in the image of the disjoint union over a subtype of the index
exactly when its index is in the subtype. -/
theorem mem_range_map_val_iff {ι : Type*} {X : ι → Type*} {P : ι → Prop} {x : Sigma X} :
    x ∈ Set.range (Sigma.map (Subtype.val : Subtype P → ι) fun i ↦ (id : X i → X i)) ↔ P x.1 :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.1.property, fun h ↦ ⟨⟨⟨x.1, h⟩, x.2⟩, rfl⟩⟩

/-- The image of the disjoint union over a subtype of the index is the set of points whose index
is in the subtype. -/
theorem range_map_val {ι : Type*} {X : ι → Type*} {P : ι → Prop} :
    Set.range (Sigma.map (Subtype.val : Subtype P → ι) fun i ↦ (id : X i → X i)) =
      {x | P x.1} :=
  Set.ext fun _ ↦ mem_range_map_val_iff

/-- **A point of a twice restricted disjoint union is determined by its image in the original
one.** -/
theorem map_val_map_val_injective {ι : Type*} {X : ι → Type*} {P : ι → Prop}
    {Q : Subtype P → Prop} :
    Function.Injective fun x : Σ j : Subtype Q, X j.val.val ↦
      Sigma.map Subtype.val (fun _ ↦ id)
        (Sigma.map Subtype.val (fun _ ↦ id) x : Σ j : Subtype P, X j) :=
  map_val_injective.comp map_val_injective

end Sigma
