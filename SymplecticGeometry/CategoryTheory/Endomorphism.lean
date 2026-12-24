/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Basic.Finite.Defs

/-!
# Automorphism groups under faithful and full functors

A faithful functor `F` embeds the automorphism group of an object `X` into that of `F.obj X`:
`CategoryTheory.Functor.mapAut_injective`.

A full and faithful functor `F` maps the automorphism group of `X` isomorphically onto that of
`F.obj X` (`CategoryTheory.Functor.FullyFaithful.autMulEquivOfFullyFaithful`), so `F.obj X` has a
finite automorphism group exactly when `X` has
(`CategoryTheory.Functor.FullyFaithful.finite_aut_iff`), and likewise for a trivial one
(`CategoryTheory.Functor.FullyFaithful.subsingleton_aut_iff`).
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- A faithful functor `F` is injective on the automorphisms of an object `X`: the homomorphism
`F.mapAut X` from the automorphism group of `X` to that of `F.obj X` is injective. -/
theorem mapAut_injective (F : C ⥤ D) [F.Faithful] (X : C) : Function.Injective (F.mapAut X) :=
  fun _ _ h ↦ Aut.ext (F.mapIso_injective congr(($h).asIso))

end CategoryTheory.Functor

namespace CategoryTheory.Functor.FullyFaithful

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}

/-- A full and faithful functor `F` keeps the finiteness of automorphism groups: `F.obj X` has a
finite automorphism group exactly when `X` has. -/
theorem finite_aut_iff (hF : F.FullyFaithful) (X : C) :
    Finite (Aut (F.obj X)) ↔ Finite (Aut X) :=
  (hF.autMulEquivOfFullyFaithful X).toEquiv.finite_iff.symm

/-- A full and faithful functor `F` keeps the triviality of automorphism groups: `F.obj X` has a
trivial automorphism group exactly when `X` has. -/
theorem subsingleton_aut_iff (hF : F.FullyFaithful) (X : C) :
    Subsingleton (Aut (F.obj X)) ↔ Subsingleton (Aut X) :=
  (hF.autMulEquivOfFullyFaithful X).toEquiv.subsingleton_congr.symm

end CategoryTheory.Functor.FullyFaithful

end
