/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.InternalHomComplex.Adjunction
public import TauCeti.Algebra.Homology.Monoidal.Braiding
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Tensoring cochain complexes preserves colimits in each variable

Let `C` be a closed monoidal preadditive category with countable products, and consider
`CochainComplex C ℤ` with Mathlib's totalized monoidal structure
`HomologicalComplex.monoidalCategory`. Tau Ceti's tensor–Hom adjunction
`TauCeti.tensorLeftInternalHomComplexAdjunction` makes tensoring on the left with a fixed complex
`K` a left adjoint, so `tensorLeft K` preserves all colimits
(`CochainComplex.preservesColimitsOfSize_tensorLeft`). When `C` is moreover braided, Tau Ceti's
Koszul braiding `TauCeti.koszulBraidedCategory` identifies `tensorRight K` with `tensorLeft K`, so
`tensorRight K` preserves all colimits too (`CochainComplex.preservesColimitsOfSize_tensorRight`).

All of this applies to complexes of modules over a commutative ring,
`CochainComplex (ModuleCat R) ℤ`.

## Main results

* `CochainComplex.isLeftAdjoint_tensorLeft`: `tensorLeft K` is a left adjoint.
* `CochainComplex.preservesColimitsOfSize_tensorLeft`: `tensorLeft K` preserves all colimits.
* `CochainComplex.preservesColimitsOfSize_tensorRight`: `tensorRight K` preserves all colimits,
  for a braided coefficient category.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w w' v u

namespace CochainComplex

section Left

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalClosed C] [HasCountableProducts C] [HasZeroObject C]
  [∀ (X Y : GradedObject ℤ C), GradedObject.HasTensor X Y]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X Y Z]

/-- Tensoring cochain complexes on the left with a fixed complex `K` is a left adjoint, with right
adjoint the internal Hom complex out of `K`. -/
instance isLeftAdjoint_tensorLeft (K : CochainComplex C ℤ) : (tensorLeft K).IsLeftAdjoint :=
  -- `tensorLeft K` is definitionally `((curriedTensor C).map₂HomologicalComplex _ _ _).obj K`,
  -- the left adjoint of Tau Ceti's adjunction (see `TauCeti/Algebra/Homology/Monoidal/Basic.lean`).
  ⟨_, ⟨TauCeti.tensorLeftInternalHomComplexAdjunction K⟩⟩

/-- Tensoring cochain complexes on the left with a fixed complex preserves all colimits. -/
instance preservesColimitsOfSize_tensorLeft (K : CochainComplex C ℤ) :
    PreservesColimitsOfSize.{w, w'} (tensorLeft K) :=
  (Adjunction.ofIsLeftAdjoint (tensorLeft K)).leftAdjoint_preservesColimits

end Left

section Right

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalClosed C] [HasCountableProducts C] [HasZeroObject C]
  [BraidedCategory C]
  [∀ (X Y : GradedObject ℤ C), GradedObject.HasTensor X Y]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ (W X Y Z : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt W X Y Z]

/-- Tensoring cochain complexes on the right with a fixed complex preserves all colimits, when the
coefficient category is braided. -/
instance preservesColimitsOfSize_tensorRight (K : CochainComplex C ℤ) :
    PreservesColimitsOfSize.{w, w'} (tensorRight K) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight K)

end Right

example (R : Type u) [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : Type w)
    [Category.{w'} J] :
    PreservesColimitsOfShape J (tensorLeft K) ∧ PreservesColimitsOfShape J (tensorRight K) :=
  ⟨inferInstance, inferInstance⟩

end CochainComplex
