/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Sigma.Basic
import Mathlib.Data.Subtype

/-!
# The components of `Sigma.map`

`Sigma.map f₁ f₂` sends a pair `⟨a, b⟩` of a dependent pair type to `⟨f₁ a, f₂ a b⟩`. Mathlib
states this only on pairs written out (`Sigma.map_mk`), so `simp` cannot reduce the first or the
second component of `Sigma.map f₁ f₂ x` for a pair `x` that is not of that form. This file adds the
two simp lemmas that do, in the manner of `Prod.map_fst` and `Prod.map_snd`. It also records that
restricting the index of a dependent pair type to a subtype, by `Sigma.map Subtype.val`, is
injective, once or twice over.

## Main results

* `Sigma.fst_map`: `(Sigma.map f₁ f₂ x).1 = f₁ x.1`.
* `Sigma.snd_map`: `(Sigma.map f₁ f₂ x).2 = f₂ x.1 x.2`.
* `Sigma.map_val_injective`: a point of a dependent pair type whose index is restricted to a
  subtype is determined by its image in the original one.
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

/-- **A point of a disjoint union restricted to a subtype of the index is determined by its image
in the original one.** -/
theorem map_val_injective {ι : Type*} {X : ι → Type*} {P : ι → Prop} :
    Function.Injective (Sigma.map (Subtype.val : Subtype P → ι) fun i ↦ (id : X i → X i)) :=
  Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id

/-- **A point of a twice restricted disjoint union is determined by its image in the original
one.** -/
theorem map_val_map_val_injective {ι : Type*} {X : ι → Type*} {P : ι → Prop}
    {Q : Subtype P → Prop} :
    Function.Injective fun x : Σ j : Subtype Q, X j.val.val ↦
      Sigma.map Subtype.val (fun _ ↦ id)
        (Sigma.map Subtype.val (fun _ ↦ id) x : Σ j : Subtype P, X j) :=
  map_val_injective.comp map_val_injective

end Sigma
