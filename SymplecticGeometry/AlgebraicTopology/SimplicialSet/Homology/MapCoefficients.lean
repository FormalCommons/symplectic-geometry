/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Zeroth homology of a simplicial set along a functor of coefficients

Let `F : C ⥤ D` be an additive functor that preserves coproducts and homology, and let `R : C`.
For a simplicial set `X`, `F` applied to the homology of `X` with coefficients in `R` is the
homology of `X` with coefficients in `F R`: first commute `F` with the homology of the chain complex
(`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`), then apply Mathlib's
identification of chain complexes `SSet.chainComplexFunctorObjCompMapIso`. This file shows that in
degree zero this identification sends `F` applied to the class of a vertex to the class of that
vertex (`SSet.map_ιHomology₀_comp_homologyMap_chainComplexFunctorObjCompMapIso_hom`), and so carries
the augmentation for `F R` to `F` applied to the augmentation for `R`
(`SSet.homologyMap_chainComplexFunctorObjCompMapIso_hom_homology₀ε`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

open CategoryTheory Limits Simplicial

namespace SSet

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [F.PreservesHomology] (R : C) {X : SSet.{w}}

/-- The identification of `F` applied to the zeroth homology of `X` with coefficients in `R` with
the zeroth homology with coefficients in `F R` sends `F` applied to the class of a vertex `x` to
the class of `x`. -/
@[reassoc]
lemma map_ιHomology₀_comp_homologyMap_chainComplexFunctorObjCompMapIso_hom (x : X _⦋0⦌) :
    F.map (ιHomology₀ R x) ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) 0).inv.app (X.chainComplex R) ≫
        HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).hom.app X) 0 =
      ιHomology₀ (F.obj R) x := by
  rw [ιHomology₀_def, ιHomology₀_def, F.map_comp, Category.assoc,
    Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (HomologicalComplex.iCycles _ 0), Category.assoc, Category.assoc,
    HomologicalComplex.cyclesMap_i, Functor.mapCyclesIso_inv_comp_iCycles_assoc,
    ← F.map_comp_assoc, HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
  exact map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f X F x

/-- The identification of `F` applied to the zeroth homology of `X` with coefficients in `R` with
the zeroth homology with coefficients in `F R`, followed by the augmentation for `F R`, is `F`
applied to the augmentation for `R`. -/
@[reassoc]
lemma homologyMap_chainComplexFunctorObjCompMapIso_hom_homology₀ε :
    (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) 0).inv.app (X.chainComplex R) ≫
        HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).hom.app X) 0 ≫
        X.homology₀ε (F.obj R) =
      F.map (X.homology₀ε R) := by
  -- The first two maps are the components of an isomorphism `e`; cancel it and compare the two
  -- sides on the classes of vertices.
  let e := ((F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) 0).app
      (X.chainComplex R)).symm ≪≫
    HomologicalComplex.homologyMapIso ((chainComplexFunctorObjCompMapIso F R).app X) 0
  have he : e.hom = (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) 0).inv.app
      (X.chainComplex R) ≫
      HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).hom.app X) 0 := by
    simp [e]
  rw [← Category.assoc, ← he, ← Iso.eq_inv_comp]
  ext x
  rw [ιHomology₀_homology₀ε, ← map_ιHomology₀_comp_homologyMap_chainComplexFunctorObjCompMapIso_hom,
    ← he, Category.assoc, e.hom_inv_id_assoc, ← F.map_comp, ιHomology₀_homology₀ε, F.map_id]

/-- The identification of `F` applied to the homology of a simplicial set with coefficients in `R`
with the homology with coefficients in `F R` is natural in the simplicial set. -/
@[reassoc]
lemma map_homologyMap_comp_homologyMap_chainComplexFunctorObjCompMapIso_hom {Y : SSet.{w}}
    (f : X ⟶ Y) (n : ℕ) :
    F.map (SSet.homologyMap f R n) ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app (Y.chainComplex R) ≫
        HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).hom.app Y) n =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app (X.chainComplex R) ≫
        HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).hom.app X) n ≫
        SSet.homologyMap f (F.obj R) n := by
  have := ((Functor.isoWhiskerLeft ((chainComplexFunctor C).obj R)
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).symm ≪≫
    Functor.isoWhiskerRight (chainComplexFunctorObjCompMapIso F R)
      (HomologicalComplex.homologyFunctor D (.down ℕ) n)).hom.naturality f)
  simpa using this

end SSet

end
