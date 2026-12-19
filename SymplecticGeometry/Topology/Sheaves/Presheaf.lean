/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Presheaf

/-!
# Restriction maps of presheaves on a space

Since the category of open subsets of a space is thin, the restriction maps of a presheaf along
`U ⟶ V` and back along `V ⟶ U` compose to the identity (`TopCat.Presheaf.map_comp_map_eq_id`).
This cancels restrictions along equalities of opens whose objects are written in two ways that
`rw` and `simp` do not identify, such as through a pushforward and through preimages.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace TopCat.Presheaf

/-- Restricting the sections of a presheaf along `i : U ⟶ V` and then back along `j : V ⟶ U`
is the identity. -/
@[reassoc]
theorem map_comp_map_eq_id {X : TopCat.{u}} {C : Type*} [Category* C] (P : X.Presheaf C)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (j : V ⟶ U) : P.map i ≫ P.map j = 𝟙 _ := by
  rw [← P.map_comp, Subsingleton.elim (i ≫ j) (𝟙 U), P.map_id]

end TopCat.Presheaf

end
