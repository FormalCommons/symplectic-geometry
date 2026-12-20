/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.Algebra.Homology.InternalHomComplex.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import TauCeti.Algebra.Homology.Monoidal.Braiding

/-!
# The closed monoidal structure on cochain complexes

Let `C` be a closed monoidal preadditive category with countable products, and consider
`CochainComplex C ℤ` with Mathlib's totalized monoidal structure
`HomologicalComplex.monoidalCategory`. Tau Ceti's tensor–Hom adjunction
`TauCeti.tensorLeftInternalHomComplexAdjunction K`, for each complex `K`, makes
`CochainComplex C ℤ` a closed monoidal category (`CochainComplex.monoidalClosed`), with the
internal Hom complex as internal Hom.

As a consequence, Mathlib's generic instances show that tensoring on the left with a fixed complex
`K` preserves all colimits, since `tensorLeft K` is a left adjoint. When `C` is moreover braided,
Tau Ceti's Koszul braiding `TauCeti.koszulBraidedCategory` braids `CochainComplex C ℤ`, and
Mathlib's instance for braided closed categories (`Mathlib/CategoryTheory/Monoidal/Closed/Braided`)
makes `tensorRight K` a left adjoint too, so it also preserves all colimits. The `example` at the
end checks both for complexes of modules over a commutative ring, `CochainComplex (ModuleCat R) ℤ`.

## Main results

* `CochainComplex.monoidalClosed`: `CochainComplex C ℤ` is closed monoidal.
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

end CochainComplex

example (R : Type u) [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : Type w)
    [Category.{w'} J] :
    PreservesColimitsOfShape J (tensorLeft K) ∧ PreservesColimitsOfShape J (tensorRight K) :=
  ⟨inferInstance, inferInstance⟩
