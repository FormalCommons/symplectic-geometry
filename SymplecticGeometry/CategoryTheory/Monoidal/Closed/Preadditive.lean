/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.IsoUnit
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# The internal hom of a closed preadditive monoidal category is additive

In a closed monoidal category `C` that is preadditive, with additive tensor products
(`MonoidalPreadditive C`), the internal hom functor `ihom X` is additive for every object `X`.
It is the right adjoint of `tensorLeft X`, which is additive, so this is an instance of
`CategoryTheory.Adjunction.right_adjoint_additive`.

This covers in particular `ModuleCat R` for a commutative ring `R`.

When `X` is isomorphic to the unit `𝟙_ C`, the functor `ihom X` is isomorphic to the identity
(`MonoidalClosed.unitNatIsoOfIsoUnit`), so it preserves and reflects the exactness of short
complexes.

Precomposition `MonoidalClosed.pre f` is additive in `f` too: it commutes with integer multiples
(`CategoryTheory.MonoidalClosed.pre_zsmul`): this is Tau Ceti's
`CategoryTheory.MonoidalClosed.pre_app_smul` for its `ℤ`-linear structure
`CategoryTheory.MonoidalPreadditive.monoidalLinearInt`, stated for natural transformations.

## Main declarations

* `CategoryTheory.ihom_additive`: the functor `ihom X` is additive.
* `CategoryTheory.MonoidalClosed.pre_zsmul`: `pre (n • f) = n • pre f`.
* `CategoryTheory.ShortComplex.exact_map_ihom_iff_of_iso_unit`: for `X ≅ 𝟙_ C`, the image of a
  short complex under `ihom X` is exact if and only if the short complex is.
-/

public section

namespace CategoryTheory

open MonoidalCategory MonoidalClosed

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [MonoidalClosed C]

/-- In a closed monoidal preadditive category, the internal hom functor `ihom X` is additive, as
the right adjoint of the additive functor `tensorLeft X`. -/
instance ihom_additive (X : C) : (ihom X).Additive :=
  (ihom.adjunction X).right_adjoint_additive

/-- Precomposition with an integer multiple `n • f` is `n` times precomposition with `f`. -/
@[simp]
theorem MonoidalClosed.pre_zsmul {A B : C} (n : ℤ) (f : B ⟶ A) :
    pre (n • f) = n • pre f := by
  let := MonoidalPreadditive.monoidalLinearInt (C := C)
  ext X : 2
  rw [NatTrans.app_zsmul]
  exact pre_app_smul n f X

/-- For an object `X` isomorphic to the unit, the image of a short complex `S` under `ihom X` is
exact if and only if `S` is, since `ihom X` is then isomorphic to the identity functor. -/
theorem ShortComplex.exact_map_ihom_iff_of_iso_unit {X : C} (e : X ≅ 𝟙_ C) (S : ShortComplex C) :
    (S.map (ihom X)).Exact ↔ S.Exact :=
  ShortComplex.exact_iff_of_iso (S.mapNatIso (unitNatIsoOfIsoUnit e)).symm

end CategoryTheory

end
