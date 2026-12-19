/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphisms and finite biproducts

A finite biproduct of quasi-isomorphisms of homological complexes is a quasi-isomorphism
(`HomologicalComplex.quasiIso_biproduct_map`): homology is an additive functor, so it preserves
finite biproducts, and on homology the biproduct of the maps becomes the biproduct of their maps
on homology.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C] {ι : Type*}
  {c : ComplexShape ι} {J : Type} [Finite J] {K L : J → HomologicalComplex C c}
  [HasBiproduct K] [HasBiproduct L]

/-- A finite biproduct of quasi-isomorphisms of homological complexes is a quasi-isomorphism. -/
instance quasiIso_biproduct_map (f : ∀ j, K j ⟶ L j) [∀ j, QuasiIso (f j)] :
    QuasiIso (biproduct.map f) := by
  have := Fintype.ofFinite J
  refine (quasiIso_iff _).2 fun i ↦ (quasiIsoAt_iff_isIso_homologyMap _ i).2 ?_
  let F := homologyFunctor C c i
  have hfac : F.map (biproduct.map f) ≫ (F.mapBiproduct L).hom =
      (F.mapBiproduct K).hom ≫ biproduct.map fun j ↦ F.map (f j) := by
    refine biproduct.hom_ext _ _ fun j ↦ ?_
    -- `F.mapBiproduct` and `biproduct.lift_π` find the biproduct of `F.obj ∘ L` by two instances
    -- that agree only after unfolding, so `rw` does not match them.
    erw [Category.assoc, Functor.mapBiproduct_hom, biproduct.lift_π, ← Functor.map_comp,
      biproduct.map_π, Functor.map_comp, Category.assoc, biproduct.map_π, Functor.mapBiproduct_hom,
      biproduct.lift_π_assoc]
  have (j : J) : IsIso (F.map (f j)) := (quasiIsoAt_iff_isIso_homologyMap (f j) i).1 inferInstance
  have : IsIso (F.map (biproduct.map f) ≫ (F.mapBiproduct L).hom) := by
    rw [hfac]
    exact IsIso.comp_isIso' inferInstance (biproduct.mapIso fun j ↦ asIso (F.map (f j))).isIso_hom
  exact IsIso.of_isIso_comp_right (F.map (biproduct.map f)) (F.mapBiproduct L).hom

end HomologicalComplex
