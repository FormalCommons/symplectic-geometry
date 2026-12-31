/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import SymplecticGeometry.Algebra.Category.ModuleCat.ULift
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Homology of complexes of modules under universe lifts and restriction of scalars, on classes

The universe lift `ModuleCat.uliftFunctor R` and the restriction of scalars
`ModuleCat.restrictScalars f` are exact, so they commute with the homology of complexes, through
Tau Ceti's `CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`. This file says
what these identifications do to the class of a cycle. In the namespace `HomologicalComplex`:

* `uliftFunctor_mapHomologicalComplexCompHomologyFunctorIso_inv_app_up_homologyπ`:
  the universe lift `ULift.up` of the class of a cycle `z` of `K` goes to the class of any cycle
  of the lifted complex whose underlying chain is `ULift.up` of that of `z`;
* `restrictScalars_mapHomologicalComplexCompHomologyFunctorIso_hom_app_homologyπ`:
  the class of a cycle of the restricted complex goes to the class of any cycle of `K` with the
  same underlying chain. It is the inverse form of Tau Ceti's
  `HomologicalComplex.homologyMap_restrictScalars_homologyπ`, from which it follows.

The proof of the first follows the first steps of the proof of Tau Ceti's
`HomologicalComplex.homologyMap_restrictScalars_homologyπ`, with the universe lift in place of the
restriction of scalars.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι}

/-- The inverse of the identification of the homology of the universe lift of a complex `K` of
modules with the universe lift of the homology of `K` sends `ULift.up` of the class of a cycle `z`
to the class of any cycle `y` of the lifted complex whose underlying chain is `ULift.up` of that
of `z`. -/
theorem uliftFunctor_mapHomologicalComplexCompHomologyFunctorIso_inv_app_up_homologyπ
    (R : Type w) [Ring R] (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) (z : K.cycles i)
    (y : (((ModuleCat.uliftFunctor.{u} R).mapHomologicalComplex c).obj K).cycles i)
    (h : (((ModuleCat.uliftFunctor.{u} R).mapHomologicalComplex c).obj K).iCycles i y =
      ULift.up (K.iCycles i z)) :
    ((ModuleCat.uliftFunctor.{u} R).mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K
        (ULift.up (K.homologyπ i z)) =
      (((ModuleCat.uliftFunctor.{u} R).mapHomologicalComplex c).obj K).homologyπ i y := by
  -- Tau Ceti's lemma has `(uliftFunctor R).map (K.homologyπ i) (ULift.up z)` on the left, which
  -- is `ULift.up (K.homologyπ i z)` by `ModuleCat.uliftFunctor_map_up`.
  refine ((congrArg _ (ModuleCat.uliftFunctor_map_up (K.homologyπ i) z)).symm.trans
    (Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_apply
      (ModuleCat.uliftFunctor.{u} R) c i K (ULift.up z))).trans (congrArg _ ?_)
  refine moduleCat_iCycles_injective
    (((ModuleCat.uliftFunctor.{u} R).mapHomologicalComplex c).obj K) i ?_
  -- As above, `(uliftFunctor R).map (K.iCycles i) (ULift.up z)` is `ULift.up (K.iCycles i z)`.
  exact (Functor.mapCyclesIso_inv_comp_iCycles_apply (ModuleCat.uliftFunctor.{u} R) c i K
    (ULift.up z)).trans ((ModuleCat.uliftFunctor_map_up (K.iCycles i) z).trans h.symm)

/-- The identification of the homology of the restriction of scalars along `f : R →+* T` of a
complex `K` of `T`-modules with the restriction of scalars of the homology of `K` sends the class
of a cycle `z` of the restricted complex to the class of any cycle `y` of `K` with the same
underlying chain. -/
theorem restrictScalars_mapHomologicalComplexCompHomologyFunctorIso_hom_app_homologyπ
    {R : Type u} {T : Type v} [Ring R] [Ring T] (f : R →+* T)
    (K : HomologicalComplex (ModuleCat.{w} T) c) (i : ι)
    (z : (((ModuleCat.restrictScalars.{w} f).mapHomologicalComplex c).obj K).cycles i)
    (y : K.cycles i)
    (h : K.iCycles i y =
      (((ModuleCat.restrictScalars.{w} f).mapHomologicalComplex c).obj K).iCycles i z) :
    ((ModuleCat.restrictScalars.{w} f).mapHomologicalComplexCompHomologyFunctorIso c i).hom.app K
        ((((ModuleCat.restrictScalars.{w} f).mapHomologicalComplex c).obj K).homologyπ i z) =
      K.homologyπ i y := by
  rw [← homologyMap_restrictScalars_homologyπ f K (𝟙 _) i y z
    (by rw [h, id_f, ModuleCat.id_apply]), homologyMap_id]
  exact Iso.inv_hom_id_app_apply _ _ _

end HomologicalComplex
