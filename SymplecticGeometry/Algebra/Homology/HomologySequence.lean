/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Exact functors and the connecting morphism of homology

An exact functor `F` between abelian categories carries a short exact sequence `S` of homological
complexes to a short exact sequence, and its homology to the homology of the image
(`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`). This file shows that these
identifications carry `F` applied to the connecting morphism of `S` to the connecting morphism of
the image of `S` (`CategoryTheory.ShortComplex.ShortExact.map_δ`).
-/

public section

open CategoryTheory Category Limits

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D)
  [F.Additive] [F.PreservesHomology] {ι : Type*} {c : ComplexShape ι}

/-- The class of a cycle `z` of `K`, carried along `F`, is the class of the cycle `F z` of the
image of `K`. -/
lemma liftCycles_homologyπ_mapHomologicalComplexCompHomologyFunctorIso_hom_app
    (K : HomologicalComplex C c) {A : C} {i j : ι} (z : A ⟶ K.X i) (hj : c.next i = j)
    (hz : z ≫ K.d i j = 0) :
    ((F.mapHomologicalComplex c).obj K).liftCycles (F.map z) j hj
        (by rw [Functor.mapHomologicalComplex_obj_d, ← F.map_comp, hz, F.map_zero]) ≫
      ((F.mapHomologicalComplex c).obj K).homologyπ i ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app K =
      F.map (K.liftCycles z j hj hz ≫ K.homologyπ i) := by
  rw [F.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app, F.map_comp,
    ← assoc]
  congr 1
  rw [← cancel_mono (F.map (K.iCycles i)), assoc, ← F.map_comp, liftCycles_i]
  -- `K.iCycles i` is the inclusion of the cycles of the short complex `K.sc i`
  exact (congrArg (_ ≫ ·) ((K.sc i).mapCyclesIso_hom_iCycles F)).trans (liftCycles_i _ _ _ _ _)

end HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {ι : Type*}
  {c : ComplexShape ι} {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
  (i j : ι) (hij : c.Rel i j)

/-- An exact functor carries the connecting morphism of a short exact sequence `S` of complexes
to the connecting morphism of the image of `S`, under the identifications of the homology of the
images with the images of the homology. -/
lemma map_δ :
    (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app S.X₃ ≫ F.map (hS.δ i j hij) =
      (hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso c j).hom.app S.X₁ := by
  have hS' := hS.map_of_exact (F.mapHomologicalComplex c)
  have := hS.epi_g
  -- the refinement of the cycles of `S.X₃` on which they lift to `S.X₂`
  let P := pullback (S.g.f i) (S.X₃.iCycles i)
  have hd : (pullback.fst (S.g.f i) (S.X₃.iCycles i) ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
    rw [assoc, ← S.g.comm, pullback.condition_assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hex := (hS.map_of_exact (HomologicalComplex.eval C c j)).exact
  have := (hS.map_of_exact (HomologicalComplex.eval C c j)).mono_f
  let x₁ : P ⟶ S.X₁.X j := hex.lift _ hd
  have hx₁ : x₁ ≫ S.f.f j = pullback.fst _ _ ≫ S.X₂.d i j := hex.lift_f _ hd
  let x₃ : P ⟶ S.X₃.X i := pullback.snd _ _ ≫ S.X₃.iCycles i
  have hx₃ : x₃ ≫ S.X₃.d i j = 0 := by
    simp only [x₃, assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hj : c.next i = j := c.next_eq' hij
  have key := hS.δ_eq i j hij x₃ hx₃ (pullback.fst _ _) pullback.condition x₁ hx₁ (c.next j) rfl
  have key' := hS'.δ_eq i j hij (F.map x₃)
    (by
      dsimp
      rw [← F.map_comp, hx₃, F.map_zero])
    (F.map (pullback.fst _ _))
    (by
      dsimp
      rw [← F.map_comp, pullback.condition])
    (F.map x₁)
    (by
      dsimp
      rw [← F.map_comp, ← F.map_comp, hx₁])
    (c.next j) rfl
  have hl : S.X₃.liftCycles x₃ j hj hx₃ = pullback.snd _ _ := by
    rw [← cancel_mono (S.X₃.iCycles i), HomologicalComplex.liftCycles_i]
  have : Epi (S.X₃.liftCycles x₃ j hj hx₃ ≫ S.X₃.homologyπ i) := by
    rw [hl]
    infer_instance
  rw [← cancel_epi ((F.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app S.X₃),
    Iso.inv_hom_id_app_assoc,
    ← cancel_epi (F.map (S.X₃.liftCycles x₃ j hj hx₃ ≫ S.X₃.homologyπ i)), ← F.map_comp, assoc, key,
    ← HomologicalComplex.liftCycles_homologyπ_mapHomologicalComplexCompHomologyFunctorIso_hom_app
      F S.X₃ x₃ hj hx₃,
    ← HomologicalComplex.liftCycles_homologyπ_mapHomologicalComplexCompHomologyFunctorIso_hom_app
      F S.X₁ x₁ rfl,
    assoc, assoc, Iso.hom_inv_id_app_assoc]
  exact ((reassoc_of% key') _).symm

end CategoryTheory.ShortComplex.ShortExact

end
