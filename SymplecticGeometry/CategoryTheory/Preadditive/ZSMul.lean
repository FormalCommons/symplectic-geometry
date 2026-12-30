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
unit of `ℤ`, that is `r = ±1`; its inverse is `r • inv f`. The proof applies Mathlib's action
of `ℤˣ` on isomorphisms (`CategoryTheory.Preadditive.smul_iso_hom`) to `asIso f`. Conversely, for
every `r : ℤ`, `f` is an isomorphism when `r • f` is one, with inverse `r • inv (r • f)`.

## Main results

* `CategoryTheory.IsIso.zsmul_of_isUnit`: a unit multiple of an isomorphism is an isomorphism.
* `CategoryTheory.IsIso.of_isIso_zsmul`: if an integer multiple of `f` is an isomorphism, then so
  is `f`.
* `CategoryTheory.isIso_zsmul_iff`: for a unit `r` of `ℤ`, `r • f` is an isomorphism if and only if
  `f` is one.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] {X Y : C}

/-- In a preadditive category, `r • f` is an isomorphism when `f` is one and `r` is a unit of `ℤ`.
Its inverse is `r • inv f`. -/
theorem IsIso.zsmul_of_isUnit {r : ℤ} (hr : IsUnit r) (f : X ⟶ Y) [IsIso f] :
    IsIso (r • f) := by
  rw [← hr.unit_spec, ← Units.smul_def, ← asIso_hom f, ← Preadditive.smul_iso_hom]
  infer_instance

/-- In a preadditive category, if `r • f` is an isomorphism for some `r : ℤ`, then so is `f`, with
inverse `r • inv (r • f)`. No hypothesis on `r` is needed. -/
theorem IsIso.of_isIso_zsmul (r : ℤ) (f : X ⟶ Y) [IsIso (r • f)] : IsIso f :=
  ⟨r • inv (r • f), by simp [Preadditive.comp_zsmul, ← Preadditive.zsmul_comp],
    by simp [Preadditive.zsmul_comp, ← Preadditive.comp_zsmul]⟩

/-- In a preadditive category, for a unit `r` of `ℤ`, `r • f` is an isomorphism if and only if `f`
is one. The hypothesis on `r` is needed only for the reverse implication: in abelian groups,
`2 • 𝟙 ℤ` is not an isomorphism. -/
theorem isIso_zsmul_iff {r : ℤ} (hr : IsUnit r) (f : X ⟶ Y) : IsIso (r • f) ↔ IsIso f :=
  ⟨fun _ ↦ IsIso.of_isIso_zsmul r f, fun _ ↦ IsIso.zsmul_of_isUnit hr f⟩

end CategoryTheory

end
