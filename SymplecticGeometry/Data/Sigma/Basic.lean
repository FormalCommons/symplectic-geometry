/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Sigma.Basic

/-!
# The components of `Sigma.map`

`Sigma.map f₁ f₂` sends a pair `⟨a, b⟩` of a dependent pair type to `⟨f₁ a, f₂ a b⟩`. Mathlib
states this only on pairs written out (`Sigma.map_mk`), so `simp` cannot reduce the first or the
second component of `Sigma.map f₁ f₂ x` for a pair `x` that is not of that form. This file adds the
two simp lemmas that do, in the manner of `Prod.map_fst` and `Prod.map_snd`.

## Main results

* `Sigma.fst_map`: `(Sigma.map f₁ f₂ x).1 = f₁ x.1`.
* `Sigma.snd_map`: `(Sigma.map f₁ f₂ x).2 = f₂ x.1 x.2`.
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

end Sigma
