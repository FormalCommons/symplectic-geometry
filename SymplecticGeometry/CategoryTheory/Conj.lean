/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.Basic.Finite.Defs

/-!
# Finiteness of automorphism groups along isomorphisms

Isomorphic objects of a category have isomorphic automorphism groups
(`CategoryTheory.Iso.conjAut`), so one is finite exactly when the other is:
`CategoryTheory.Iso.finite_aut_iff`. Hence the objects with finite automorphism group are a union
of isomorphism classes.
-/

public section

namespace CategoryTheory.Iso

variable {C : Type*} [Category* C] {X Y : C}

/-- The automorphism group of an object is finite exactly when that of an isomorphic object is. -/
theorem finite_aut_iff (e : X ≅ Y) : Finite (Aut X) ↔ Finite (Aut Y) :=
  e.conjAut.toEquiv.finite_iff

end CategoryTheory.Iso

end
