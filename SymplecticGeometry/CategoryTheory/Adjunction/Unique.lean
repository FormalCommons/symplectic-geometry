/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The isomorphism between two left adjoints, through a unit and a counit

For two left adjoints `F ⊣ G` and `F' ⊣ G` of the same functor, Mathlib's
`CategoryTheory.Adjunction.leftAdjointUniq` is a natural isomorphism `F ≅ F'`. Its component at an
object `x` is the image under `F` of the unit `x ⟶ G (F' x)` of the second adjunction, followed by
the counit `F (G (F' x)) ⟶ F' x` of the first:
`CategoryTheory.Adjunction.map_unit_app_comp_counit_app_eq_leftAdjointUniq_hom_app`. Mathlib
describes this component only through `homEquiv` (`Adjunction.homEquiv_leftAdjointUniq_hom_app`),
from which the proof follows.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D]

/-- For adjunctions `F ⊣ G` and `F' ⊣ G`, the component at `x` of the isomorphism `F ≅ F'` of the
uniqueness of left adjoints is `F` applied to the unit `x ⟶ G (F' x)` of `F' ⊣ G`, followed by the
counit `F (G (F' x)) ⟶ F' x` of `F ⊣ G`. -/
theorem map_unit_app_comp_counit_app_eq_leftAdjointUniq_hom_app {F F' : C ⥤ D} {G : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G) (x : C) :
    F.map (adj2.unit.app x) ≫ adj1.counit.app (F'.obj x) =
      (adj1.leftAdjointUniq adj2).hom.app x := by
  apply (adj1.homEquiv x (F'.obj x)).injective
  simp [homEquiv_unit]

end CategoryTheory.Adjunction
