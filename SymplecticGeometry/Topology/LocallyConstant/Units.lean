/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Units of locally constant functions

A locally constant function to a monoid is a unit of the monoid of locally constant functions
exactly when each of its values is a unit (`LocallyConstant.isUnit_iff`): the pointwise inverse
is again locally constant.
-/

public section

namespace LocallyConstant

variable {Y M : Type*} [TopologicalSpace Y] [Monoid M]

/-- A locally constant function to a monoid is a unit of the monoid of locally constant functions
exactly when each of its values is a unit. -/
theorem isUnit_iff {f : LocallyConstant Y M} : IsUnit f ↔ ∀ y, IsUnit (f y) := by
  classical
  refine ⟨fun h y ↦ h.map (FunLike.evalMonoidHom (LocallyConstant Y M) y),
    fun h ↦ isUnit_iff_exists.2 ?_⟩
  refine ⟨f.map fun m ↦ if hm : IsUnit m then ((hm.unit⁻¹ : Mˣ) : M) else 1, ?_, ?_⟩ <;>
    ext y <;> simp [h y]

end LocallyConstant

end
