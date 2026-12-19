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
functions `α → β` and the embeddings `α ↪ β`, in both directions.

## Main results

* `Equiv.subtypeInjectiveEquivEmbedding_apply`: the embedding of an injective function is
  that function.
* `Equiv.subtypeInjectiveEquivEmbedding_symm_apply`: the injective function of an embedding is
  that embedding.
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

end
