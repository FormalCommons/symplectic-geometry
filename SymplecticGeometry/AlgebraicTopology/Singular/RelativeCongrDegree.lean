/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Changes of degree in relative singular homology

For an equality of degrees `m = n`, `TopPair.singularHomologyCongrDegreeIso` identifies the
relative singular homology of a pair in degree `m` with that in degree `n`. This file shows that
these identifications commute with the maps of relative singular homology induced by maps of
pairs.

## Main results

* `TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom`,
  `TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_inv`: the change of degree is
  natural in maps of pairs.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] {P P' : TopPair.{w}} (f : P ⟶ P') (R : C) {m n : ℕ}

/-- The change of degree `TopPair.singularHomologyCongrDegreeIso` from `m` to `n` commutes with
the map of relative singular homology induced by a map of pairs. -/
@[reassoc]
theorem singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom (h : m = n) :
    P.singularHomologyMap f R m ≫ (P'.singularHomologyCongrDegreeIso R h).hom =
      (P.singularHomologyCongrDegreeIso R h).hom ≫ P.singularHomologyMap f R n := by
  subst h
  simp

/-- The change of degree `TopPair.singularHomologyCongrDegreeIso` from `n` back to `m` commutes
with the map of relative singular homology induced by a map of pairs. -/
@[reassoc]
theorem singularHomologyMap_comp_singularHomologyCongrDegreeIso_inv (h : m = n) :
    P.singularHomologyMap f R n ≫ (P'.singularHomologyCongrDegreeIso R h).inv =
      (P.singularHomologyCongrDegreeIso R h).inv ≫ P.singularHomologyMap f R m := by
  subst h
  simp

end TopPair

end
