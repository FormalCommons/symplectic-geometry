/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.InternalHomComplex.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.Algebra.Homology.Monoidal.Braiding

/-!
# The closed monoidal structure on cochain complexes

Let `C` be a closed monoidal preadditive category with countable products, and consider
`CochainComplex C ℤ` with Mathlib's totalized monoidal structure
`HomologicalComplex.monoidalCategory`. Tau Ceti's tensor–Hom adjunction
`TauCeti.tensorLeftInternalHomComplexAdjunction K`, for each complex `K`, makes
`CochainComplex C ℤ` a closed monoidal category (`CochainComplex.monoidalClosed`), with the
internal Hom complex as internal Hom. The lemmas `CochainComplex.ihom_obj`,
`CochainComplex.ihom_map`, `CochainComplex.ihom_adjunction`, `CochainComplex.monoidalClosed_curry`
and `CochainComplex.monoidalClosed_uncurry` identify Mathlib's `ihom`, `curry` and `uncurry` with
Tau Ceti's internal Hom complex and its currying equivalence
`TauCeti.tensorObjInternalHomComplexHomEquiv`. Only `ihom_obj` is a simp lemma. In the others the
two sides have types that agree only after unfolding `ihom K`, so they are rewrite lemmas: used by
`simp`, they would leave goals on which Mathlib's simp lemmas for `curry` and `uncurry` no longer
apply.

As a consequence, Mathlib's generic instances show that tensoring on the left with a fixed complex
`K` preserves all colimits, since `tensorLeft K` is a left adjoint.

Tensoring on the right needs more. Tau Ceti's Koszul braiding `TauCeti.koszulBraidedCategory`
braids `CochainComplex C ℤ` when `C` is braided and, in addition,
`∀ X, PreservesColimit (Functor.empty C) ((curriedTensor C).obj X)` and
`GradedObject.HasTensor₄ObjExt` hold. Under these extra hypotheses, Mathlib's instance for braided
closed categories makes `tensorRight K` a left adjoint too, so it also preserves all colimits. This
file passes on neither instance: a user who needs `tensorRight K` must import both
`Mathlib.CategoryTheory.Monoidal.Closed.Braided` and `TauCeti.Algebra.Homology.Monoidal.Braiding`.
The `example` at the end checks both preservations for complexes of modules over a commutative
ring, `CochainComplex (ModuleCat R) ℤ`.

## Main results

* `CochainComplex.monoidalClosed`: `CochainComplex C ℤ` is closed monoidal.
* `CochainComplex.ihom_obj`, `CochainComplex.monoidalClosed_curry`: its internal Hom is the
  internal Hom complex, and currying is Tau Ceti's `tensorObjInternalHomComplexHomEquiv`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w w' v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalClosed C] [HasCountableProducts C] [HasZeroObject C]
  [∀ (X Y : GradedObject ℤ C), GradedObject.HasTensor X Y]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X Y Z]

/-- Cochain complexes over a closed monoidal preadditive category with countable products form a
closed monoidal category: the right adjoint of tensoring on the left with `K` is the internal Hom
complex out of `K`. -/
instance monoidalClosed : MonoidalClosed (CochainComplex C ℤ) where
  -- `tensorLeft K` is definitionally `((curriedTensor C).map₂HomologicalComplex _ _ _).obj K`,
  -- the left adjoint of Tau Ceti's adjunction (see `TauCeti/Algebra/Homology/Monoidal/Basic.lean`).
  closed K := ⟨_, TauCeti.tensorLeftInternalHomComplexAdjunction K⟩

variable (K L : CochainComplex C ℤ)

/-- The internal Hom `(ihom K).obj L` of cochain complexes is the internal Hom complex
`K.internalHomComplex L`. -/
@[simp]
lemma ihom_obj : (ihom K).obj L = K.internalHomComplex L := (rfl)

/-- On morphisms, `ihom K` is postcomposition on the internal Hom complex. -/
lemma ihom_map {L₁ L₂ : CochainComplex C ℤ} (g : L₁ ⟶ L₂) :
    (ihom K).map g = TauCeti.internalHomComplexPostcomp K g := (rfl)

/-- The adjunction between `tensorLeft K` and `ihom K` is Tau Ceti's tensor–Hom adjunction. -/
lemma ihom_adjunction :
    ihom.adjunction K = TauCeti.tensorLeftInternalHomComplexAdjunction K := (rfl)

variable {K L} {M : CochainComplex C ℤ}

/-- Currying a morphism `K ⊗ L ⟶ M` of cochain complexes is Tau Ceti's currying equivalence. -/
lemma monoidalClosed_curry (f : K ⊗ L ⟶ M) :
    MonoidalClosed.curry f = TauCeti.tensorObjInternalHomComplexHomEquiv K L M f := by
  -- After `rw [ihom_adjunction]`, rewriting with `tensorLeftInternalHomComplexAdjunction_homEquiv`
  -- finds no occurrence: the adjunction has type `tensorLeft K ⊣ ihom K` here and
  -- `map₂HomologicalComplex … ⊣ internalHomComplexFunctor …` there, equal only after unfolding.
  -- `exact` matches the two up to that unfolding.
  rw [← MonoidalClosed.homEquiv_apply_eq]
  exact congrArg (· f) (TauCeti.tensorLeftInternalHomComplexAdjunction_homEquiv K L M)

/-- Uncurrying a morphism `L ⟶ (ihom K).obj M` of cochain complexes is the inverse of Tau Ceti's
currying equivalence. -/
lemma monoidalClosed_uncurry (g : L ⟶ (ihom K).obj M) :
    MonoidalClosed.uncurry g = (TauCeti.tensorObjInternalHomComplexHomEquiv K L M).symm g := by
  rw [← MonoidalClosed.eq_curry_iff, monoidalClosed_curry]
  exact (Equiv.apply_symm_apply _ g).symm

end CochainComplex

example (R : Type u) [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : Type w)
    [Category.{w'} J] :
    PreservesColimitsOfShape J (tensorLeft K) ∧ PreservesColimitsOfShape J (tensorRight K) :=
  ⟨inferInstance, inferInstance⟩
