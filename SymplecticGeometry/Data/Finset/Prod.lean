/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Prod

/-!
# Pairs in decreasing order in a product of finsets

For finsets `s` and `t` of a preorder, `#{x ∈ s ×ˢ t | x.2 < x.1}` counts the pairs
`(a, b) ∈ s × t` with `b < a`. Such counts are the exponents of the signs of shuffles. This file
shows that an order embedding keeps them.

## Main results

* `Finset.card_filter_map_product_map_lt`: an order embedding keeps the number of pairs
  `(a, b) ∈ s × t` with `b < a`.
-/

public section

namespace Finset

/-- An order embedding keeps the number of pairs `(a, b) ∈ s × t` with `b < a`. -/
theorem card_filter_map_product_map_lt {α β : Type*} [Preorder α] [Preorder β] [DecidableLT α]
    [DecidableLT β] (e : α ↪o β) (s t : Finset α) :
    #{x ∈ s.map e.toEmbedding ×ˢ t.map e.toEmbedding | x.2 < x.1} = #{x ∈ s ×ˢ t | x.2 < x.1} := by
  rw [← prodMap_map_product, filter_map, card_map]
  simp [Function.comp_def]

end Finset

end
