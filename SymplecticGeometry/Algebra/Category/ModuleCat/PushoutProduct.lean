/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import SymplecticGeometry.Algebra.Category.ModuleCat.Projective
import SymplecticGeometry.CategoryTheory.Monoidal.PushoutProduct

/-!
# Pushout-products of monomorphisms of modules with projective cokernel

For a commutative ring `R` and monomorphisms `f : A ⟶ B` and `g : X ⟶ Y` in `ModuleCat R`
whose cokernels are projective, the pushout-product `(Arrow.mk f □ Arrow.mk g).hom`, the map
from the pushout of `f ▷ X` and `A ◁ g` to `B ⊗ Y`, has projective cokernel
(`ModuleCat.projective_cokernel_pushoutProduct_hom`). It is a monomorphism by
`CategoryTheory.MonoidalCategory.mono_pushoutProduct_hom`, which holds in any abelian monoidal
category whose tensor product is additive in each variable.

The cokernel is `cokernel f ⊗ cokernel g`
(`CategoryTheory.MonoidalCategory.cokernelPushoutProductHomIso`), which is projective by
`ModuleCat.projective_tensorObj`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §7.4, where the
  statement is used without proof.
* [M. Hovey, *Model categories*][Hovey1999], §4.2, for the pushout-product.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] {A B X Y : ModuleCat.{u} R} (f : A ⟶ B) (g : X ⟶ Y)
  [Mono f] [Mono g] [Projective (cokernel f)] [Projective (cokernel g)]

/-- The cokernel of the pushout-product of two monomorphisms of modules with projective
cokernels is projective. -/
theorem projective_cokernel_pushoutProduct_hom :
    Projective (cokernel (Arrow.mk f □ Arrow.mk g).hom) :=
  Projective.of_iso (cokernelPushoutProductHomIso f g).symm inferInstance

end ModuleCat

end
