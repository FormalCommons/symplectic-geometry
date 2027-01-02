/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Embedding.Basic

/-!
# Embeddings as injective functions

Values of Mathlib's equivalence `Equiv.subtypeInjectiveEquivEmbedding` between the injective
functions `α → β` and the embeddings `α ↪ β`, in both directions, and commuting squares of
embeddings whose sides are equivalences.

## Main results

* `Equiv.subtypeInjectiveEquivEmbedding_apply`: the embedding of an injective function is
  that function.
* `Equiv.subtypeInjectiveEquivEmbedding_symm_apply`: the injective function of an embedding is
  that embedding.
* `Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm`: a commuting square of embeddings
  whose sides are equivalences still commutes after inverting them.
* `Function.Embedding.trans_equiv_eq_equiv_trans`: pasting commuting squares of embeddings.
-/

public section

namespace Equiv

/-- The embedding that `subtypeInjectiveEquivEmbedding` gives an injective function `f` is `f`. -/
@[simp]
theorem subtypeInjectiveEquivEmbedding_apply {α β : Sort*}
    (f : {f : α → β // Function.Injective f}) :
    subtypeInjectiveEquivEmbedding α β f = ⟨f.val, f.property⟩ :=
  (rfl)

/-- The injective function that the inverse of `subtypeInjectiveEquivEmbedding` gives an embedding
`f` is `f`. -/
@[simp]
theorem subtypeInjectiveEquivEmbedding_symm_apply {α β : Sort*} (f : α ↪ β) :
    (subtypeInjectiveEquivEmbedding α β).symm f = ⟨f, f.injective⟩ :=
  (rfl)

end Equiv

namespace Function.Embedding

variable {α β γ δ : Sort*}

/-- A commuting square of embeddings `i'.trans e₂ = e.trans i` whose sides `e` and `e₂` are
equivalences commutes after inverting `e` and `e₂`: `e.symm.trans i' = i.trans e₂.symm`. A
companion of Mathlib's `equiv_symm_toEmbedding_trans_toEmbedding`. -/
theorem equiv_symm_trans_eq_trans_equiv_symm {e : α ≃ β} {e₂ : γ ≃ δ} {i : β ↪ δ} {i' : α ↪ γ}
    (h : i'.trans e₂.toEmbedding = e.toEmbedding.trans i) :
    e.symm.toEmbedding.trans i' = i.trans e₂.symm.toEmbedding := by
  ext a
  have := DFunLike.congr_fun h (e.symm a)
  simp only [trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at this ⊢
  rw [← this, Equiv.symm_apply_apply]

/-- Let `i' : α' ↪ β'`, `i'' : α'' ↪ β''` and `I : α''' ↪ β'''` commute with `i : α ↪ β` through
`f` and `f₂`, through `g` and `g₂` (over `i'`), and through `F` and `F₂`. If the composites
`g.trans f` and `g₂.trans f₂` are `F` and `F₂` up to equivalences `e` and `e₂`, then
`i''.trans e₂ = e.trans I`. -/
theorem trans_equiv_eq_equiv_trans {α' α'' α''' β' β'' β''' : Sort*} {i : α ↪ β} {f : α' ↪ α}
    {f₂ : β' ↪ β} {i' : α' ↪ β'} {g : α'' ↪ α'} {g₂ : β'' ↪ β'} {i'' : α'' ↪ β''} {F : α''' ↪ α}
    {F₂ : β''' ↪ β} {I : α''' ↪ β'''} {e : α'' ≃ α'''} {e₂ : β'' ≃ β'''}
    (hsq : i'.trans f₂ = f.trans i) (hsq₂ : i''.trans g₂ = g.trans i')
    (hsq₃ : I.trans F₂ = F.trans i) (hr : g.trans f = e.toEmbedding.trans F)
    (hr₂ : g₂.trans f₂ = e₂.toEmbedding.trans F₂) :
    i''.trans e₂.toEmbedding = e.toEmbedding.trans I := by
  ext a
  apply F₂.injective
  have h₁ := DFunLike.congr_fun hr₂ (i'' a)
  have h₂ := DFunLike.congr_fun hsq₂ a
  have h₃ := DFunLike.congr_fun hsq (g a)
  have h₄ := DFunLike.congr_fun hr a
  have h₅ := DFunLike.congr_fun hsq₃ (e a)
  simp only [trans_apply, Equiv.coe_toEmbedding] at h₁ h₂ h₃ h₄ h₅ ⊢
  rw [← h₁, h₂, h₃, h₄, h₅]

end Function.Embedding

end
