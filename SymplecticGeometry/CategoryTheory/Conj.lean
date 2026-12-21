/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.Basic.Finite.Defs

/-!
# Finiteness and triviality of automorphism groups along isomorphisms

Isomorphic objects of a category have isomorphic automorphism groups
(`CategoryTheory.Iso.conjAut`), so one is finite exactly when the other is:
`CategoryTheory.Iso.finite_aut_iff`. Hence the objects with finite automorphism group are a union
of isomorphism classes; the same holds for trivial automorphism groups
(`CategoryTheory.Iso.subsingleton_aut_iff`).
-/

public section

namespace CategoryTheory.Iso

variable {C : Type*} [Category* C] {X Y : C}

/-- The automorphism group of an object is finite exactly when that of an isomorphic object is. -/
theorem finite_aut_iff (e : X ≅ Y) : Finite (Aut X) ↔ Finite (Aut Y) :=
  e.conjAut.toEquiv.finite_iff

/-- The automorphism group of an object is trivial exactly when that of an isomorphic object
is. -/
theorem subsingleton_aut_iff (e : X ≅ Y) : Subsingleton (Aut X) ↔ Subsingleton (Aut Y) :=
  e.conjAut.toEquiv.subsingleton_congr

end CategoryTheory.Iso

end
