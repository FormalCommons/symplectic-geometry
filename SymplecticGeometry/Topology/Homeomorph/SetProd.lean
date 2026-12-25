/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The coordinates of `Homeomorph.Set.prod`

Mathlib's `Homeomorph.Set.prod s t` identifies the product set `s ×ˢ t` with the product of
subtypes `s × t`. Its generated lemma `Homeomorph.Set.prod_apply` is stated on the unfolded
subtype `{c // c.1 ∈ s ∧ c.2 ∈ t}`, so `simp` and `rw` cannot use it on a point of `↥(s ×ˢ t)`.
The two lemmas here give the two coordinates of the image, as points of `X` and `Y`, in terms of
the coordinates of the point.
-/

public section

namespace Homeomorph.Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y}

/-- The first coordinate of the image of a point under `Homeomorph.Set.prod` is its first
coordinate. -/
@[simp]
theorem coe_prod_apply_fst (x : ↥(s ×ˢ t)) :
    ((Homeomorph.Set.prod s t x).1 : X) = (x : X × Y).1 :=
  rfl

/-- The second coordinate of the image of a point under `Homeomorph.Set.prod` is its second
coordinate. -/
@[simp]
theorem coe_prod_apply_snd (x : ↥(s ×ˢ t)) :
    ((Homeomorph.Set.prod s t x).2 : Y) = (x : X × Y).2 :=
  rfl

end Homeomorph.Set

end
