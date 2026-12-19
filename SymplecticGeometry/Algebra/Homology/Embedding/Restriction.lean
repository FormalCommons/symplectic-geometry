/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Colimits and the restriction of homological complexes along an embedding

For an embedding `e : c.Embedding c'` of complex shapes, the restriction functor
`e.restrictionFunctor C` takes the term of degree `e.f i` of a complex as the term of degree `i`.
Colimits of homological complexes are computed degreewise, so the restriction functor preserves
every colimit that `C` has (`ComplexShape.Embedding.preservesColimitsOfShape_restrictionFunctor`);
in particular it preserves coproducts.
-/

public section

open CategoryTheory Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  [e.IsRelIff] (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The term of degree `i` of the restriction of a complex along `e` is its term of degree
`e.f i`, naturally in the complex. -/
-- Exposed so that `simps!` can state its components `restrictionFunctorCompEvalIso_hom_app` and
-- `restrictionFunctorCompEvalIso_inv_app`.
@[expose, simps!]
noncomputable def restrictionFunctorCompEvalIso (i : ι) :
    e.restrictionFunctor C ⋙ HomologicalComplex.eval C c i ≅
      HomologicalComplex.eval C c' (e.f i) :=
  NatIso.ofComponents (fun K ↦ K.restrictionXIso e rfl) fun φ ↦ by
    simp [HomologicalComplex.restrictionXIso]

/-- Restriction along an embedding of complex shapes preserves the colimits that `C` has, since
colimits of homological complexes are computed degreewise. -/
instance preservesColimitsOfShape_restrictionFunctor {J : Type*} [Category* J]
    [HasColimitsOfShape J C] : PreservesColimitsOfShape J (e.restrictionFunctor C) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i ↦
    preservesColimitsOfShape_of_natIso (e.restrictionFunctorCompEvalIso C i).symm

end ComplexShape.Embedding
