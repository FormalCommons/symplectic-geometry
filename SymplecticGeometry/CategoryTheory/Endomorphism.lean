/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism

/-!
# Automorphism groups under a faithful functor

A faithful functor `F` embeds the automorphism group of an object `X` into that of `F.obj X`:
`CategoryTheory.Functor.mapAut_injective`.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- A faithful functor `F` is injective on the automorphisms of an object `X`: the homomorphism
`F.mapAut X` from the automorphism group of `X` to that of `F.obj X` is injective. -/
theorem mapAut_injective (F : C ⥤ D) [F.Faithful] (X : C) : Function.Injective (F.mapAut X) :=
  fun _ _ h ↦ Aut.ext (F.mapIso_injective congr(($h).asIso))

end CategoryTheory.Functor

end
