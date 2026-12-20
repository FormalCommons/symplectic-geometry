/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import SymplecticGeometry.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import SymplecticGeometry.CategoryTheory.Monoidal.PushoutProduct

/-!
# Pushout-products of monomorphisms of modules with projective cokernel

For a commutative ring `R` and monomorphisms `f : A ⟶ B` and `g : X ⟶ Y` in `ModuleCat R`
whose cokernels are projective, the pushout-product `(Arrow.mk f □ Arrow.mk g).hom`, the map
from the pushout of `f ▷ X` and `A ◁ g` to `B ⊗ Y`, is again a monomorphism with projective
cokernel (`ModuleCat.mono_pushoutProduct_hom`, `ModuleCat.projective_cokernel_pushoutProduct_hom`).

Both short exact sequences `A ⟶ B ⟶ cokernel f` and `X ⟶ Y ⟶ cokernel g` split, since their
third terms are projective, so `CategoryTheory.ShortComplex.Splitting.pushoutProduct` splits the
sequence whose first map is the pushout-product and whose second map is
`cokernel.π f ⊗ₘ cokernel.π g`. Hence the pushout-product is a monomorphism, and its cokernel is
`cokernel f ⊗ cokernel g` (`ModuleCat.cokernelPushoutProductHomIso`), which is projective by
`ModuleCat.projective_tensorObj`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §7.4, where the
  statement is used without proof.
* [M. Hovey, *Model categories*][Hovey1999], §4.2, for the pushout-product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] {A B X Y : ModuleCat.{u} R} (f : A ⟶ B) (g : X ⟶ Y)
  [Mono f] [Mono g] [Projective (cokernel f)] [Projective (cokernel g)]

/-- The splitting of the short complex whose first map is the pushout-product of `f` and `g` and
whose second map is `cokernel.π f ⊗ₘ cokernel.π g`. -/
private def pushoutProductSplitting :
    (ShortComplex.pushoutProduct (S₁ := .mk f (cokernel.π f) (by simp))
      (S₂ := .mk g (cokernel.π g) (by simp))
      (Functor.PushoutObjObj.ofHasPushout _ f g)).Splitting :=
  .pushoutProduct (ShortComplex.ShortExact.splittingOfProjective
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) })
    (ShortComplex.ShortExact.splittingOfProjective
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel g) })
    _

/-- The pushout-product of two monomorphisms of modules with projective cokernels is a
monomorphism. -/
theorem mono_pushoutProduct_hom : Mono (Arrow.mk f □ Arrow.mk g).hom :=
  (pushoutProductSplitting f g).mono_f

/-- The cokernel of the pushout-product of two monomorphisms of modules with projective
cokernels is the tensor product of their cokernels. -/
def cokernelPushoutProductHomIso :
    cokernel (Arrow.mk f □ Arrow.mk g).hom ≅ cokernel f ⊗ cokernel g :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (pushoutProductSplitting f g).gIsCokernel

@[reassoc (attr := simp)]
lemma π_cokernelPushoutProductHomIso_hom :
    cokernel.π (Arrow.mk f □ Arrow.mk g).hom ≫ (cokernelPushoutProductHomIso f g).hom =
      cokernel.π f ⊗ₘ cokernel.π g :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom _ Limits.WalkingParallelPair.one

/-- The cokernel of the pushout-product of two monomorphisms of modules with projective
cokernels is projective. -/
theorem projective_cokernel_pushoutProduct_hom :
    Projective (cokernel (Arrow.mk f □ Arrow.mk g).hom) :=
  Projective.of_iso (cokernelPushoutProductHomIso f g).symm inferInstance

end ModuleCat

end
