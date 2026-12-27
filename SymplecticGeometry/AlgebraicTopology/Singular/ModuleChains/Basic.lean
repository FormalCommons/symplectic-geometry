/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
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

For a morphism `f : X ⟶ Y` of `TopCat` that need not be `TopCat.ofHom` of a continuous map,
`TauCeti.singularHomologyFunctor_map_hom_eqToHom_apply` gives the map of the functor along `f`
on the classes moved by `eqToHom`: it is `HomologicalComplex.homologyMap` of the chain map of `f`.

The file also defines the class map on which the library builds its classes of singular cycles:

* `SymplecticGeometry.singularKerHomologyClass k X n`: the `k`-linear map that sends an element of
  the kernel of the boundary map `((singularChains k).obj X).d (n + 1) n` to its class in the group
  of the singular homology functor in degree `n + 1`, Tau Ceti's
  `HomologicalComplex.moduleCatKerHomologyClass` followed by `eqToHom`
  (`SymplecticGeometry.singularKerHomologyClass_def`). Every class is the class of a cycle
  (`SymplecticGeometry.singularKerHomologyClass_surjective`), two cycles have the same class
  exactly when their difference is the boundary of an `(n + 2)`-chain
  (`SymplecticGeometry.singularKerHomologyClass_eq_singularKerHomologyClass_iff`), and the map of
  the functor along a morphism of spaces sends the class of a cycle to the class of its push-forward
  (`SymplecticGeometry.singularHomologyFunctor_map_singularKerHomologyClass`).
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

/-- The map of the singular homology functor along a morphism `f : X ⟶ Y` sends the class `c` of
`((singularChains k).obj X).homology i`, moved into the group of the functor by `eqToHom`, to the
class `HomologicalComplex.homologyMap ((singularChains k).map f) i c`, moved likewise. -/
theorem singularHomologyFunctor_map_hom_eqToHom_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (i : ℕ)
    (c : ((singularChains k).obj X).homology i) :
    (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map f).hom
        ((eqToHom (singularHomologyFunctor_obj_obj k X i).symm).hom c) =
      (eqToHom (singularHomologyFunctor_obj_obj k Y i).symm).hom
        ((HomologicalComplex.homologyMap ((singularChains k).map f) i).hom c) := by
  rw [eqToHom_singularHomologyFunctor_obj_obj_symm_apply,
    eqToHom_singularHomologyFunctor_obj_obj_symm_apply]
  -- Once both `eqToHom`s are gone, the two sides agree by the definition of the functor's map:
  -- Tau Ceti states this equation only for `TopCat.ofHom` of a continuous map
  -- (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`).
  rfl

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

namespace SymplecticGeometry

open TauCeti

variable (k : Type u) [Ring k] (X : TopCat.{u}) (n : ℕ)

/-- The class of a singular `(n + 1)`-cycle with coefficients in `k`: the linear map from the
kernel of the boundary map `((singularChains k).obj X).d (n + 1) n` to the group of the singular
homology functor in degree `n + 1` that sends a cycle to its homology class. -/
noncomputable def singularKerHomologyClass :
    LinearMap.ker (((singularChains k).obj X).d (n + 1) n).hom →ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj (ModuleCat.of k k)).obj X :=
  (eqToHom (singularHomologyFunctor_obj_obj k X (n + 1)).symm).hom ∘ₗ
    ((singularChains k).obj X).moduleCatKerHomologyClass (by simp)

/-- The class map is Tau Ceti's kernel class map `HomologicalComplex.moduleCatKerHomologyClass`
into `((singularChains k).obj X).homology (n + 1)`, followed by the morphism `eqToHom` of the
equation `TauCeti.singularHomologyFunctor_obj_obj`. -/
theorem singularKerHomologyClass_def :
    singularKerHomologyClass k X n =
      (eqToHom (singularHomologyFunctor_obj_obj k X (n + 1)).symm).hom ∘ₗ
        ((singularChains k).obj X).moduleCatKerHomologyClass (by simp) :=
  (rfl)

variable {k X n}

/-- The class of a cycle `z` is its class `HomologicalComplex.moduleCatKerHomologyClass` in
`((singularChains k).obj X).homology (n + 1)`, read in the group of the singular homology
functor. -/
theorem singularKerHomologyClass_apply
    (z : LinearMap.ker (((singularChains k).obj X).d (n + 1) n).hom) :
    singularKerHomologyClass k X n z =
      ((singularChains k).obj X).moduleCatKerHomologyClass (by simp) z := by
  rw [singularKerHomologyClass_def, LinearMap.comp_apply,
    eqToHom_singularHomologyFunctor_obj_obj_symm_apply]

/-- **Every class is the class of a cycle**: the class map is onto the group of the singular
homology functor in degree `n + 1`. -/
theorem singularKerHomologyClass_surjective :
    Function.Surjective (singularKerHomologyClass k X n) := by
  rw [singularKerHomologyClass_def, LinearMap.coe_comp]
  exact ((ModuleCat.epi_iff_surjective _).1 inferInstance).comp
    (HomologicalComplex.moduleCatKerHomologyClass_surjective _ _)

/-- **The class of a cycle vanishes exactly when the cycle is a boundary**, the boundary of a
singular `(n + 2)`-chain. -/
theorem singularKerHomologyClass_eq_zero_iff
    (z : LinearMap.ker (((singularChains k).obj X).d (n + 1) n).hom) :
    singularKerHomologyClass k X n z = 0 ↔
      ∃ b : ((singularChains k).obj X).X (n + 2),
        ((singularChains k).obj X).d (n + 2) (n + 1) b = z := by
  rw [singularKerHomologyClass_def, LinearMap.comp_apply,
    map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance),
    HomologicalComplex.moduleCatKerHomologyClass_apply,
    HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ (m := n + 2)
      (ChainComplex.prev ℕ (n + 1)),
    HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- **Two cycles have the same class exactly when they differ by a boundary**: the classes of
`z` and `z'` agree if and only if `z - z'` is the boundary of a singular `(n + 2)`-chain. -/
theorem singularKerHomologyClass_eq_singularKerHomologyClass_iff
    (z z' : LinearMap.ker (((singularChains k).obj X).d (n + 1) n).hom) :
    singularKerHomologyClass k X n z = singularKerHomologyClass k X n z' ↔
      ∃ b : ((singularChains k).obj X).X (n + 2),
        ((singularChains k).obj X).d (n + 2) (n + 1) b = z - z' := by
  rw [← sub_eq_zero, ← map_sub, singularKerHomologyClass_eq_zero_iff, Submodule.coe_sub]

/-- **The class map is natural**: the map of the singular homology functor along a morphism
`f : X ⟶ Y` of topological spaces sends the class of a cycle `z` to the class of its push-forward
along `f`. -/
theorem singularHomologyFunctor_map_singularKerHomologyClass {Y : TopCat.{u}} (f : X ⟶ Y)
    (z : LinearMap.ker (((singularChains k).obj X).d (n + 1) n).hom) :
    (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj (ModuleCat.of k k)).map f).hom
        (singularKerHomologyClass k X n z) =
      singularKerHomologyClass k Y n
        ⟨((singularChains k).map f).f (n + 1) z,
          HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ _
            (LinearMap.mem_ker.1 z.property)⟩ := by
  rw [singularKerHomologyClass_def, singularKerHomologyClass_def, LinearMap.comp_apply,
    LinearMap.comp_apply, singularHomologyFunctor_map_hom_eqToHom_apply,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass]

end SymplecticGeometry

end
