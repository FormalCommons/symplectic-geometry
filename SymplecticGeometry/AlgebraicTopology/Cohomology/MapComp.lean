/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Maps induced on singular cohomology by composites, on classes

Tau Ceti's `TopCat.singularCohomologyMap_comp` says that the map `Hⁿ(Z) ⟶ Hⁿ(X)` induced by a
composite `f ≫ g` of continuous maps is the composite of the induced maps, as an equality of
morphisms of `ModuleCat k`. This file states it on a class, in the form of Tau Ceti's
`TopPair.singularCohomologyMap_comp_apply` for maps of pairs, so that a proof can rewrite with
it directly instead of passing through `ConcreteCategory.comp_apply`.

## Main results

* `TopCat.singularCohomologyMap_comp_apply`: `(f ≫ g)^* x = f^* (g^* x)` on a class `x`.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*}
  [Ring k] [Linear k C] {M : C}

/-- `TopCat.singularCohomologyMap_comp` evaluated at a class: the map induced on singular
cohomology by a composite of continuous maps sends a class `x` to the image of `x` under the
two induced maps in turn. -/
lemma singularCohomologyMap_comp_apply {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : Z.singularCohomology R k M n) :
    TopCat.singularCohomologyMap (f ≫ g) n x =
      TopCat.singularCohomologyMap f n (TopCat.singularCohomologyMap g n x) := by
  rw [singularCohomologyMap_comp, ConcreteCategory.comp_apply]

end TopCat

end
