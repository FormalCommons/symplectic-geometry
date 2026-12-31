/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Homology of extensions under a functor that preserves homology

Let `F : C ⥤ D` be an additive functor between abelian categories that preserves homology, `K` a
complex of shape `c` and `e : c.Embedding c'`. In a degree `j' = e.f j`, there are two ways to
identify `F` applied to the homology of the extension `K.extend e` with the homology in degree `j`
of `F(K)`: apply `F` to Mathlib's `HomologicalComplex.extendHomologyIso` and then commute `F` with
homology (`Functor.mapHomologicalComplexCompHomologyFunctorIso`), or commute `F` with homology
first, then use Tau Ceti's `HomologicalComplex.mapExtendIso` and `extendHomologyIso` for `F(K)`.
They agree (`HomologicalComplex.mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend`);
the same holds on cycles
(`HomologicalComplex.mapCyclesIso_inv_cyclesMap_mapExtendIso_hom_extendCyclesIso_hom`).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
  (K : HomologicalComplex C c) (e : c.Embedding c') {j : ι} {j' : ι'} (hj : e.f j = j')

/-- On cycles in degree `j' = e.f j`, the comparison of `F` applied to the cycles of `K.extend e`
with the cycles of `(F K).extend e`, through Tau Ceti's `HomologicalComplex.mapExtendIso`, is `F`
applied to Mathlib's `HomologicalComplex.extendCyclesIso`. -/
@[reassoc]
lemma mapCyclesIso_inv_cyclesMap_mapExtendIso_hom_extendCyclesIso_hom :
    (((K.extend e).sc j').mapCyclesIso F).inv ≫ cyclesMap (mapExtendIso F K e).hom j' ≫
        (((F.mapHomologicalComplex c).obj K).extendCyclesIso e hj).hom =
      F.map (K.extendCyclesIso e hj).hom ≫ ((K.sc j).mapCyclesIso F).inv := by
  rw [← cancel_mono (((F.mapHomologicalComplex c).obj K).iCycles j)]
  simp only [Category.assoc, extendCyclesIso_hom_iCycles, cyclesMap_i_assoc,
    mapExtendIso_hom_f F K e hj, Iso.inv_hom_id, Category.comp_id]
  have h₁ : (((K.extend e).sc j').mapCyclesIso F).inv ≫
      ((F.mapHomologicalComplex c').obj (K.extend e)).iCycles j' =
        F.map ((K.extend e).iCycles j') := by
    rw [Iso.inv_comp_eq]
    exact (ShortComplex.mapCyclesIso_hom_iCycles ((K.extend e).sc j') F).symm
  have h₂ : ((K.sc j).mapCyclesIso F).inv ≫ ((F.mapHomologicalComplex c).obj K).iCycles j =
      F.map (K.iCycles j) := by
    rw [Iso.inv_comp_eq]
    exact (ShortComplex.mapCyclesIso_hom_iCycles (K.sc j) F).symm
  rw [reassoc_of% h₁, h₂, ← F.map_comp, ← F.map_comp, extendCyclesIso_hom_iCycles]

/-- In a degree `j' = e.f j`, commuting `F` with the homology of `K.extend e` and then
identifying the homology of `F(K.extend e) ≅ (F K).extend e` with that of `F K` in degree `j` is
`F` applied to Mathlib's `HomologicalComplex.extendHomologyIso`, followed by commuting `F` with
the homology of `K`. -/
@[reassoc]
lemma mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend :
    (F.mapHomologicalComplexCompHomologyFunctorIso c' j').inv.app (K.extend e) ≫
        homologyMap (mapExtendIso F K e).hom j' ≫
          (((F.mapHomologicalComplex c).obj K).extendHomologyIso e hj).hom =
      F.map (K.extendHomologyIso e hj).hom ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso c j).inv.app K := by
  rw [← cancel_epi (F.map ((K.extend e).homologyπ j')),
    Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc,
    homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom, ← F.map_comp_assoc,
    homologyπ_extendHomologyIso_hom, F.map_comp_assoc,
    Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app,
    mapCyclesIso_inv_cyclesMap_mapExtendIso_hom_extendCyclesIso_hom_assoc]

end HomologicalComplex

end
