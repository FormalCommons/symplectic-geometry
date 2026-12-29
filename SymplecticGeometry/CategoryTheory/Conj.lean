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

In a groupoid every endomorphism is an automorphism, so the automorphism group of an object is
finite, or trivial, exactly when its type of endomorphisms is
(`CategoryTheory.Groupoid.finite_aut_iff_finite_hom`,
`CategoryTheory.Groupoid.subsingleton_aut_iff_subsingleton_hom`).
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

namespace CategoryTheory.Groupoid

/-- In a groupoid, the automorphism group of an object is finite exactly when its type of
endomorphisms is. -/
theorem finite_aut_iff_finite_hom {C : Type*} [Groupoid C] (X : C) :
    Finite (Aut X) ↔ Finite (X ⟶ X) :=
  (Aut.isoEquiv.trans (Groupoid.isoEquivHom X X)).finite_iff

/-- In a groupoid, the automorphism group of an object is trivial exactly when its type of
endomorphisms is. -/
theorem subsingleton_aut_iff_subsingleton_hom {C : Type*} [Groupoid C] (X : C) :
    Subsingleton (Aut X) ↔ Subsingleton (X ⟶ X) :=
  (Aut.isoEquiv.trans (Groupoid.isoEquivHom X X)).subsingleton_congr

end CategoryTheory.Groupoid

end
