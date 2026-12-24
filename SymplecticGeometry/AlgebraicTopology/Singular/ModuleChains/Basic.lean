/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# Moving singular homology classes into the group of the singular homology functor

Tau Ceti's element-level interface for singular homology with coefficients in a ring `k`
(`TauCeti.singularChains`, `ContinuousMap.singularHomologyMap`, the kernel classes of
`HomologicalComplex.moduleCatKerHomologyClass`) lives in `((singularChains k).obj X).homology n`,
while Tau Ceti's Hurewicz and torus classes live in the object
`((singularHomologyFunctor (ModuleCat k) n).obj (ModuleCat.of k k)).obj X` of the singular homology
functor. The two objects are equal (`TauCeti.singularHomologyFunctor_obj_obj`), so the morphism
`eqToHom` of that equation moves classes from the first group to the second. This file gives the
two equations that let proofs pass between the groups by rewriting:

* `TauCeti.eqToHom_singularHomologyFunctor_obj_obj_symm_apply`: the morphism `eqToHom` of the
  equation sends a class to itself, read in the group of the functor;
* `ContinuousMap.singularHomologyFunctor_map_hom_apply`: the map of the functor on a class of
  `homology n` is Tau Ceti's `ContinuousMap.singularHomologyMap` followed by `eqToHom`.

The first is Tau Ceti's `TauCeti.eqToHom_apply_heq` for this equation, read as an equation.
-/

public section

open CategoryTheory AlgebraicTopology

universe u

namespace TauCeti

variable (k : Type u) [Ring k]

/-- The morphism `eqToHom` of the equation `TauCeti.singularHomologyFunctor_obj_obj` sends a class
of `((singularChains k).obj X).homology i` to the same class, read in the group of the singular
homology functor. -/
theorem eqToHom_singularHomologyFunctor_obj_obj_symm_apply (X : TopCat.{u}) (i : ℕ)
    (c : ((singularChains k).obj X).homology i) :
    (eqToHom (singularHomologyFunctor_obj_obj k X i).symm).hom c = c :=
  eq_of_heq (eqToHom_apply_heq _ c)

end TauCeti

namespace ContinuousMap

open TauCeti

variable (k : Type u) [Ring k] (n : ℕ)

/-- The map of the singular homology functor on a class `c` of
`((singularChains k).obj (TopCat.of Y)).homology n` is the class
`ContinuousMap.singularHomologyMap k n g c`, moved into the group of the functor by the morphism
`eqToHom` of `TauCeti.singularHomologyFunctor_obj_obj`. -/
theorem singularHomologyFunctor_map_hom_apply {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (c : ((singularChains k).obj (TopCat.of Y)).homology n) :
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
        (TopCat.ofHom g)).hom c =
      (eqToHom (singularHomologyFunctor_obj_obj k (TopCat.of Z) n).symm).hom
        (singularHomologyMap k n g c) :=
  -- The left side is `singularHomologyMap k n g c` by definition
  -- (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`), read in the group of the
  -- functor. This lemma and `eqToHom_singularHomologyFunctor_obj_obj_symm_apply` identify the two
  -- readings once, so that other proofs can rewrite with them.
  (eqToHom_singularHomologyFunctor_obj_obj_symm_apply k _ n _).symm

end ContinuousMap

end
