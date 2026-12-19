/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Products of homological complexes

Homological complexes in a category with products of a given size have products of that size,
computed degreewise (`HomologicalComplex.hasProducts_of_hasProducts`). Mathlib gives the limits
of each shape separately; this instance packages them as `Limits.HasProducts`, which Tau Ceti's
Čech complexes ask for. Tau Ceti's `TauCeti.CategoryTheory.hasProducts_cochainComplex` is the
case of `ℤ`-indexed cochain complexes.
-/

public section

open CategoryTheory Limits

universe w

namespace HomologicalComplex

/-- Homological complexes in a category with products have products, computed degreewise. -/
instance hasProducts_of_hasProducts {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} [HasProducts.{w} C] :
    HasProducts.{w} (HomologicalComplex C c) where

end HomologicalComplex

end
