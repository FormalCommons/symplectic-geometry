/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.ModularLattice

/-!
# Cutting two codisjoint elements of a modular lattice

In a modular lattice with a top element, let `a` and `b` be codisjoint, and let `c` be codisjoint
from `a ⊓ b`. Then `a ⊓ c ⊔ b ⊓ c = c` (`inf_sup_inf_eq_of_codisjoint`). For subspaces of a vector
space and `c` a hyperplane, this says that two subspaces spanning the space, whose intersection is
not contained in the hyperplane, meet it in subspaces spanning it.
-/

public section

variable {α : Type*} [Lattice α] [IsModularLattice α] [OrderTop α] {a b c : α}

/-- In a modular lattice, if `a` and `b` are codisjoint and `a ⊓ b` and `c` are codisjoint, then
`a ⊓ c` and `b ⊓ c` together give `c`. -/
theorem inf_sup_inf_eq_of_codisjoint (hab : Codisjoint a b) (h : Codisjoint (a ⊓ b) c) :
    a ⊓ c ⊔ b ⊓ c = c := by
  rw [codisjoint_iff] at hab h
  -- By the modular law `b = a ⊓ b ⊔ b ⊓ c`, so `a ⊔ b ⊓ c = ⊤`.
  have hb : b = a ⊓ b ⊔ b ⊓ c := by
    rw [inf_comm b c, ← sup_inf_assoc_of_le c (inf_le_right : a ⊓ b ≤ b), h, top_inf_eq]
  have htop : a ⊔ b ⊓ c = ⊤ :=
    top_unique (hab ▸ sup_le le_sup_left (hb.trans_le (sup_le_sup_right inf_le_left _)))
  rw [inf_comm a, inf_sup_assoc_of_le _ inf_le_right, htop, inf_top_eq]

end
