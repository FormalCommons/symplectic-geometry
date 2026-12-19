/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Extension by zero: degreewise monomorphisms and limits

Extending a chain map along an embedding of complex shapes `e` keeps it a monomorphism in each
degree (`HomologicalComplex.mono_extendMap_f`): in a degree `e.f i` the extended map is the map in
degree `i`, up to isomorphisms, and in the other degrees its source is zero. The proof is the
degreewise step of Tau Ceti's `HomologicalComplex.mono_extendMap_of_mono_f`, which concludes that
the extended map is a monomorphism of complexes.

Extension by zero also preserves the limits of every shape that the category has
(`ComplexShape.Embedding.extendFunctor`): in a degree `e.f i` it is evaluation in degree `i`,
and in the other degrees it is zero. The proof is that of Tau Ceti's instance for colimits, in
`TauCeti.Algebra.Homology.Embedding.MapExtend`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {K L : HomologicalComplex C c} (φ : K ⟶ L)

/-- Extension along an embedding of complex shapes keeps chain maps monomorphisms in each
degree. -/
lemma mono_extendMap_f [∀ i, Mono (φ.f i)] (i' : ι') : Mono ((extendMap φ e).f i') := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    rw [extendMap_f φ e hi]
    infer_instance
  · simp only [not_exists] at hi'
    exact ⟨fun g h _ ↦ (K.isZero_extend_X e i' hi').eq_of_tgt g h⟩

end HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {J : Type*} [Category* J] [HasLimitsOfShape J C]

/-- Extension by zero along an embedding of complex shapes preserves limits: in a degree `e.f i`
it is evaluation in degree `i`, and in the other degrees it is zero. -/
instance : PreservesLimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun i' ↦ by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · exact Functor.preservesLimitsOfShape_of_isZero _
        (Functor.isZero _ fun K ↦ K.isZero_extend_X e i' fun i h ↦ hi' ⟨i, h⟩) _

end ComplexShape.Embedding

end
