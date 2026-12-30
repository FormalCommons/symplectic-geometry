/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Cycles of complexes of modules given by an element

For a homological complex `K` of modules, Mathlib's `HomologicalComplex.cyclesMk`, built for
complexes in any concrete category, and Tau Ceti's `HomologicalComplex.moduleCatCyclesMk`, built
for complexes of modules, give the same cycle of an element whose differential vanishes
(`HomologicalComplex.cyclesMk_eq_moduleCatCyclesMk`). The library states its results with Tau
Ceti's; this lemma reads a cycle that a Mathlib lemma, such as
`CategoryTheory.ShortComplex.ShortExact.δ_apply`, produces in that form.
-/

public section

open CategoryTheory

universe u v

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c) {i : ι}

/-- Mathlib's `cyclesMk` and Tau Ceti's `moduleCatCyclesMk` give the same cycle of a complex of
modules. -/
theorem cyclesMk_eq_moduleCatCyclesMk (x : K.X i) (j : ι) (hj : c.next i = j)
    (hx : K.d i j x = 0) :
    K.cyclesMk x j hj hx = K.moduleCatCyclesMk x j hj hx := by
  apply K.moduleCat_iCycles_injective i
  rw [iCycles_moduleCatCyclesMk]
  exact i_cyclesMk (C := ModuleCat R) _ _ _ _ _

end HomologicalComplex

end
