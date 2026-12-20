/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import SymplecticGeometry.Algebra.Homology.Monoidal.PushoutProduct
import TauCeti.CategoryTheory.GradedObject.Module

/-!
# Tensor products and pushout-products of degreewise projective complexes

If two homological complexes of modules over a commutative ring are projective in each degree, so
is their tensor product (`HomologicalComplex.projective_tensorObj_X`). The statement is about
`HomologicalComplex.tensorObj K L`, which is also the underlying object of `K ⊗ L` for Mathlib's
monoidal structure on complexes, so the lemma applies to `(K ⊗ L).X n` as it is.

With `HomologicalComplex.cokernelPushoutProductHomFIso`, it follows that the pushout-product of
two morphisms of complexes of modules that are monomorphisms with projective cokernels in each
degree has projective cokernels in each degree
(`HomologicalComplex.projective_cokernel_pushoutProduct_hom_f`); it is a monomorphism in each
degree by `HomologicalComplex.mono_pushoutProduct_hom_f`.

In degree `n` the tensor product is the coproduct of the modules `K.X p ⊗ L.X q` with
`c.π c c (p, q) = n`, a coproduct of projective modules. The proof adapts that of Tau Ceti's
`CategoryTheory.GradedObject.projective_tensorObj`, which treats the convolution of graded modules
in the same way, through Tau Ceti's `CategoryTheory.GradedObject.projective_mapObj`; the modules
live in the universe of the ring, as that lemma asks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §7.4
* [M. Hovey, *Model categories*][Hovey1999], §4.2, for the pushout-product.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R]

section TensorObj

variable {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

/-- The tensor product of two complexes of modules that are projective in each degree is projective
in each degree. -/
lemma projective_tensorObj_X (K L : HomologicalComplex (ModuleCat.{u} R) c) [HasTensor K L]
    [∀ n, Module.Projective R (K.X n)] [∀ n, Module.Projective R (L.X n)] (n : I) :
    Module.Projective R ((tensorObj K L).X n) :=
  -- As in Tau Ceti's `GradedObject.projective_tensorObj`, each summand of the total complex is
  -- definitionally the tensor product of modules `K.X p ⊗[R] L.X q`.
  have (pq : I × I) : Module.Projective R
      (((((curriedTensor (ModuleCat R)).mapBifunctorHomologicalComplex c c).obj K).obj
        L).toGradedObject pq) :=
    inferInstanceAs (Module.Projective R (K.X pq.1 ⊗[R] L.X pq.2))
  GradedObject.projective_mapObj _ (c.π c c) n

end TensorObj

section PushoutProduct

-- The degrees live in `Type`, where instance search finds the instances that Mathlib's monoidal
-- structure on complexes of `ModuleCat.{u} R` asks for.
variable {I : Type} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

/-- If two morphisms of complexes of modules over a commutative ring are monomorphisms with
projective cokernels in each degree, the cokernel of their pushout-product is projective in each
degree. Together with `HomologicalComplex.mono_pushoutProduct_hom_f`, the pushout-product is a
monomorphism with projective cokernel in each degree. -/
theorem projective_cokernel_pushoutProduct_hom_f {A B X Y : HomologicalComplex (ModuleCat.{u} R) c}
    (f : A ⟶ B) (g : X ⟶ Y) [∀ n, Mono (f.f n)] [∀ n, Mono (g.f n)]
    [∀ n, Projective (cokernel (f.f n))] [∀ n, Projective (cokernel (g.f n))] (n : I) :
    Projective (cokernel ((Arrow.mk f □ Arrow.mk g).hom.f n)) :=
  have (p : I) : Projective ((cokernel f).X p) := projective_cokernel_X f p
  have (p : I) : Projective ((cokernel g).X p) := projective_cokernel_X g p
  have : Module.Projective R ((cokernel f ⊗ cokernel g).X n) :=
    projective_tensorObj_X (cokernel f) (cokernel g) n
  Projective.of_iso (cokernelPushoutProductHomFIso f g n).symm inferInstance

end PushoutProduct

end HomologicalComplex

end
