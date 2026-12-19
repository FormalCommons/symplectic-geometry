/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Face maps of the simplex category

The underlying order-preserving map of the face map `SimplexCategory.δ i : ⦋n⦌ ⟶ ⦋n + 1⦌` is
`Fin.succAbove i`, which skips the vertex `i`. Mathlib states this as `SimplexCategory.coe_δ`
for the coercion of a morphism of the concrete category `SimplexCategory`; this file states it
for the coercion of `Hom.toOrderHom`, the form that appears after unfolding the action of a
morphism on the coordinates of a simplex, and where `coe_δ` does not rewrite.

## Main results

* `SimplexCategory.coe_toOrderHom_δ`: `⇑(δ i).toOrderHom = i.succAbove`.
-/

public section

namespace SimplexCategory

/-- The underlying function of the order-preserving map of the face map `δ i : ⦋n⦌ ⟶ ⦋n + 1⦌`
is `Fin.succAbove i`. -/
@[simp]
theorem coe_toOrderHom_δ {n : ℕ} (i : Fin (n + 2)) : ⇑(δ i).toOrderHom = i.succAbove := (rfl)

end SimplexCategory

end
