/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Generators of a free `ℤ`-module of rank one

A basis of a `ℤ`-module indexed by `Unit` is a generator of a free module of rank one. Two such
generators differ by a unit of `ℤ`, so they are equal or opposite
(`Module.Basis.apply_unit_eq_or_eq_neg`).
-/

public section

namespace Module.Basis

/-- **The generators of a free `ℤ`-module of rank one are `± g`.** For two bases `b` and `b'`
indexed by `Unit` of a `ℤ`-module, `b' ()` is `b ()` or `-b ()`. -/
theorem apply_unit_eq_or_eq_neg {L : Type*} [AddCommGroup L] [Module ℤ L]
    (b b' : Basis Unit ℤ L) : b' () = b () ∨ b' () = -b () := by
  obtain rfl : ‹Module ℤ L› = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  have h₁ : b' () = b.repr (b' ()) () • b () := by
    simpa using (b.sum_repr (b' ())).symm
  have h₂ : b () = b'.repr (b ()) () • b' () := by
    simpa using (b'.sum_repr (b ())).symm
  have hmul : b'.repr (b ()) () * b.repr (b' ()) () = 1 := by
    have h := congrArg (fun x ↦ b.repr x ()) (h₂.trans (congrArg _ h₁))
    simpa [smul_smul] using h.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmul with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl (by rw [h₁, h, one_smul])
  · exact .inr (by rw [h₁, h, neg_one_smul])

end Module.Basis

end
