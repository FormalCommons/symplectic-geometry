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

/-- Restriction along an embedding of complex shapes preserves the colimits that `C` has, since
colimits of homological complexes are computed degreewise. -/
instance preservesColimitsOfShape_restrictionFunctor {J : Type*} [Category* J]
    [HasColimitsOfShape J C] : PreservesColimitsOfShape J (e.restrictionFunctor C) :=
  -- Restricting and then evaluating in degree `i` is, by definition, evaluating in degree `e.f i`;
  -- Mathlib states no isomorphism between the two functors.
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i ↦
    inferInstanceAs (PreservesColimitsOfShape J (HomologicalComplex.eval C c' (e.f i)))

end ComplexShape.Embedding
