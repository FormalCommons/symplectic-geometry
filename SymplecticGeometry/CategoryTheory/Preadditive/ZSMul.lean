/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Unit multiples of isomorphisms

In a preadditive category, the morphisms between two objects form an abelian group, so they can be
multiplied by integers. This file proves that `r • f` is an isomorphism when `f` is one and `r` is a
unit of `ℤ`, that is `r = ±1`; its inverse is `r • inv f`.

## Main results

* `CategoryTheory.IsIso.zsmul_of_isUnit`: a unit multiple of an isomorphism is an isomorphism.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] {X Y : C}

/-- In a preadditive category, `r • f` is an isomorphism when `f` is one and `r` is a unit of `ℤ`.
Its inverse is `r • inv f`. -/
theorem IsIso.zsmul_of_isUnit {r : ℤ} (hr : IsUnit r) (f : X ⟶ Y) [IsIso f] :
    IsIso (r • f) := by
  have h : r * r = 1 := Int.isUnit_mul_self hr
  exact ⟨r • inv f, by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, h],
    by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, h]⟩

end CategoryTheory

end
