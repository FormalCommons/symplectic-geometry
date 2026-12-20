/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The colimit injections of modules span the colimit

The point of a colimit cocone of modules is spanned by the images of its injections
(`ModuleCat.iSup_range_ι_eq_top`): the quotient by their span vanishes on every injection, so
it vanishes.
-/

public section

open CategoryTheory Limits

namespace ModuleCat

/-- The images of the injections of a colimit cocone of modules span its point. -/
theorem iSup_range_ι_eq_top {R : Type*} [Ring R] {J : Type*} [Category* J]
    {F : J ⥤ ModuleCat R} {c : Cocone F} (hc : IsColimit c) :
    ⨆ j, LinearMap.range (c.ι.app j).hom = (⊤ : Submodule R c.pt) := by
  set N : Submodule R c.pt := ⨆ j, LinearMap.range (c.ι.app j).hom
  have h : (ofHom N.mkQ : c.pt ⟶ of R (c.pt ⧸ N)) = 0 := hc.hom_ext fun j ↦ by
    ext x
    simpa using Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ x)
  exact eq_top_iff.2 fun x _ ↦ (Submodule.Quotient.mk_eq_zero N).1 congr(($h).hom x)

end ModuleCat
