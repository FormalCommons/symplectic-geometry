/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.ExtendTotal
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.FlagComplexMappingCone
public import SymplecticGeometry.Algebra.Homology.TotalComplex.MappingCone

/-!
# Flag totals of interval diagrams of cochain complexes commute with mapping cones

Let `φ : A ⟶ B` be a map of interval diagrams of cochain complexes on a finite partially ordered
set `S` (Pardon, Definition A.7.1), whose values are strictly supported in degrees `≤ N`. Tau
Ceti's flag total `TauCeti.IntervalDiagram.total` is formed on chain complexes indexed by `ℕ`; as
in Tau Ceti's `TopCat.KPresheaf.intervalDiagramTotal`, a cochain complex is read in the degrees
`N - •` by restriction along `ComplexShape.embeddingUpIntLE N`, and the total is extended back to
`ℤ`. This file shows that this extended flag total commutes with mapping cones: the extended flag
total of the interval diagram of pointwise mapping cones,
`CategoryTheory.NatTrans.mappingConeFunctor φ`, is isomorphic to the mapping cone of the extended
map of flag totals induced by `φ` (`TauCeti.IntervalDiagram.extendTotalMappingConeIso`). The
flag totals model homotopy colimits over finite partially ordered sets (Pardon, Appendix A.7),
so this says that such homotopy colimits commute with mapping cones, at the level of the models.

The isomorphism is a composite of results proved elsewhere:

* `TauCeti.IntervalDiagram.flagFlipBicomplexTotalIso` identifies each extended flag total with the
  total complex of the flipped flag bicomplex, a bicomplex over `ℤ × ℤ` whose outer index is the
  cochain degree; it needs the values strictly supported in degrees `≤ N`, which holds for the
  mapping cones because it holds for the values of `A` and `B`
  (`CochainComplex.isStrictlyLE_mappingCone`);
* the flipped flag bicomplex of the pointwise mapping cones is the mapping cone, in the outer
  index, of the map of flipped flag bicomplexes
  (`TauCeti.IntervalDiagram.flagFlipBicomplexMappingConeIso`), from
  `TauCeti.IntervalDiagram.flagComplexMappingConeIso` and Mathlib's
  `CochainComplex.mappingCone.mapHomologicalComplexIso` for the extension functor;
* Tau Ceti's `HomologicalComplex₂.totalMappingConeIso` commutes the total complex with mapping
  cones in the outer index.

Each step is compatible with the inclusions `mappingCone.inr` and natural for commutative squares
of maps of interval diagrams, and so is the composite.

## Main definitions

* `TauCeti.IntervalDiagram.flagFlipBicomplexMappingConeIso`: the flipped flag bicomplex of the
  pointwise mapping cones as the mapping cone of the map of flipped flag bicomplexes.
* `TauCeti.IntervalDiagram.extendTotalMappingConeIso`: the extended flag total of the pointwise
  mapping cones as the mapping cone of the extended map of flag totals.

## Main results

* `TauCeti.IntervalDiagram.extendMap_totalMap_mappingConeInr_comp_extendTotalMappingConeIso_hom`:
  the extended map of flag totals induced by the inclusions `mappingCone.inr (φ.app I)`, followed
  by the isomorphism, is the inclusion `mappingCone.inr` of the extended map of flag totals.
* `TauCeti.IntervalDiagram.extendTotalMappingConeIso_hom_naturality`: the isomorphism is natural
  for commutative squares of maps of interval diagrams.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite CochainComplex ComplexShape

universe w v u

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C] [HasCoproducts.{w} C] {A B : IntervalDiagram S (CochainComplex C ℤ)}
  (φ : A ⟶ B)

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts hasZeroObject_of_hasInitial_object

section Bicomplex

/-- The flipped flag bicomplex of the interval diagram of pointwise mapping cones of `φ` is the
mapping cone, in the outer (cochain) index, of the map of flipped flag bicomplexes induced by
`φ`. It is the extension along `embeddingUpIntLE 0` of `flagComplexMappingConeIso`, followed by
the identification `CochainComplex.mappingCone.mapHomologicalComplexIso` of mapping cones after
the extension functor. -/
def flagFlipBicomplexMappingConeIso :
    flagFlipBicomplex (NatTrans.mappingConeFunctor φ) ≅
      mappingCone ((flagFlipBicomplexFunctor S C).map φ) :=
  (((embeddingUpIntLE 0).extendFunctor C).mapHomologicalComplex _).mapIso
      (flagComplexMappingConeIso φ) ≪≫
    mappingCone.mapHomologicalComplexIso _ _

/-- `flagFlipBicomplexMappingConeIso` is the extension of `flagComplexMappingConeIso` followed by
`CochainComplex.mappingCone.mapHomologicalComplexIso`. -/
lemma flagFlipBicomplexMappingConeIso_hom :
    (flagFlipBicomplexMappingConeIso φ).hom =
      (((embeddingUpIntLE 0).extendFunctor C).mapHomologicalComplex _).map
          (flagComplexMappingConeIso φ).hom ≫
        (mappingCone.mapHomologicalComplexIso _ _).hom :=
  (rfl)

/-- The map of flipped flag bicomplexes induced by the inclusions `mappingCone.inr (φ.app I)`,
followed by `flagFlipBicomplexMappingConeIso`, is the inclusion `mappingCone.inr`. -/
@[reassoc]
lemma flagFlipBicomplexFunctor_map_mappingConeInr_comp_flagFlipBicomplexMappingConeIso_hom :
    (flagFlipBicomplexFunctor S C).map (X := B) (Y := NatTrans.mappingConeFunctor φ)
        (NatTrans.mappingConeInrShortComplex φ).f ≫ (flagFlipBicomplexMappingConeIso φ).hom =
      mappingCone.inr ((flagFlipBicomplexFunctor S C).map φ) := by
  have h := congrArg (((embeddingUpIntLE 0).extendFunctor C).mapHomologicalComplex (up ℤ)).map
    ((Iso.comp_inv_eq _).1 (inr_flagComplexMappingConeIso_inv φ)).symm
  -- The source of `(mappingConeInrShortComplex φ).f` is `B` and its target
  -- `mappingConeFunctor φ` only after unfolding `mappingConeInrShortComplex`, so the composite in
  -- `h` is split up to that unfolding.
  erw [Functor.map_comp] at h
  rw [flagFlipBicomplexMappingConeIso_hom]
  exact ((reassoc_of% h) _).trans (mappingCone.map_inr _ _)

/-- The isomorphism `flagFlipBicomplexMappingConeIso` is natural for commutative squares
`φ ≫ β = α ≫ φ'` of maps of interval diagrams: it intertwines the map of flipped flag bicomplexes
induced by the maps of mapping cones `NatTrans.mappingConeFunctorMap α β comm` with the map of
mapping cones induced by the maps of flipped flag bicomplexes of `α` and `β`. -/
@[reassoc]
lemma flagFlipBicomplexMappingConeIso_hom_naturality
    {A' B' : IntervalDiagram S (CochainComplex C ℤ)} {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B')
    (comm : φ ≫ β = α ≫ φ') :
    (flagFlipBicomplexFunctor S C).map (NatTrans.mappingConeFunctorMap α β comm) ≫
        (flagFlipBicomplexMappingConeIso φ').hom =
      (flagFlipBicomplexMappingConeIso φ).hom ≫
        mappingCone.map _ _ ((flagFlipBicomplexFunctor S C).map α)
          ((flagFlipBicomplexFunctor S C).map β)
          (by simp only [← Functor.map_comp, comm]) := by
  have h := congrArg (((embeddingUpIntLE 0).extendFunctor C).mapHomologicalComplex (up ℤ)).map
    (flagComplexMappingConeIso_hom_naturality φ α β comm)
  -- The middle objects of the composites in `h` are the flipped flag complexes of
  -- `mappingConeFunctor φ` and `mappingConeFunctor φ'` written through `flagComplexFunctor`,
  -- which `Functor.map_comp` sees only up to unfolding.
  erw [Functor.map_comp, Functor.map_comp] at h
  rw [flagFlipBicomplexMappingConeIso_hom, flagFlipBicomplexMappingConeIso_hom]
  exact ((reassoc_of% h) _).trans ((_ ≫= mappingCone.map_map_comp_mapHomologicalComplexIso_hom
    _ _ _ _ _ _).trans (Category.assoc _ _ _).symm)

end Bicomplex

/-- The values of the interval diagram of pointwise mapping cones of `φ` are strictly supported
in degrees `≤ N` when those of `A` and `B` are. -/
instance isStrictlyLE_mappingConeFunctor_obj (N : ℤ) [∀ I, (A.obj I).IsStrictlyLE N]
    [∀ I, (B.obj I).IsStrictlyLE N] (I : (NonemptyInterval S)ᵒᵖ) :
    ((NatTrans.mappingConeFunctor φ).obj I).IsStrictlyLE N :=
  isStrictlyLE_mappingCone (φ.app I) N N N

/-- For finite `S`, the mapping cone of the map of flipped flag bicomplexes induced by `φ` has a
total complex, since it is isomorphic to the flipped flag bicomplex of the pointwise mapping
cones (`flagFlipBicomplexMappingConeIso`). -/
instance [Finite S] :
    HomologicalComplex₂.HasTotal (mappingCone ((flagFlipBicomplexFunctor S C).map φ)) (up ℤ) :=
  HomologicalComplex₂.hasTotal_of_iso (flagFlipBicomplexMappingConeIso φ) _

section Total

variable [Finite S] (N : ℤ) [∀ I, (A.obj I).IsStrictlyLE N] [∀ I, (B.obj I).IsStrictlyLE N]

/-- **Flag totals commute with mapping cones.** For a map `φ : A ⟶ B` of interval diagrams of
cochain complexes on a finite partially ordered set, with values strictly supported in degrees
`≤ N`, the flag total of the interval diagram of pointwise mapping cones, read in the degrees
`N - •` and extended back to `ℤ`, is the mapping cone of the extension of the map of flag
totals induced by `φ`, read in the same degrees. It is the composite of
`flagFlipBicomplexTotalIso` for the pointwise mapping cones, the total of
`flagFlipBicomplexMappingConeIso`, the inverse of Tau Ceti's
`HomologicalComplex₂.totalMappingConeIso`, and the isomorphism of mapping cones induced by the
inverses of `flagFlipBicomplexTotalIso` for `A` and `B`. -/
def extendTotalMappingConeIso :
    (total (NatTrans.mappingConeFunctor φ ⋙ (embeddingUpIntLE N).restrictionFunctor C)).extend
        (embeddingUpIntLE N) ≅
      mappingCone (HomologicalComplex.extendMap
        (totalMap (Functor.whiskerRight φ ((embeddingUpIntLE N).restrictionFunctor C)))
        (embeddingUpIntLE N)) :=
  flagFlipBicomplexTotalIso (NatTrans.mappingConeFunctor φ) N ≪≫
    HomologicalComplex₂.total.mapIso (flagFlipBicomplexMappingConeIso φ) (up ℤ) ≪≫
    (HomologicalComplex₂.totalMappingConeIso ((flagFlipBicomplexFunctor S C).map φ)).symm ≪≫
    mappingCone.mapIso (flagFlipBicomplexTotalIso A N).symm (flagFlipBicomplexTotalIso B N).symm
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
        flagFlipBicomplexTotalIso_hom_naturality, Iso.inv_hom_id_assoc])

/-- `extendTotalMappingConeIso` as the composite of its four steps. -/
lemma extendTotalMappingConeIso_hom :
    (extendTotalMappingConeIso φ N).hom =
      (flagFlipBicomplexTotalIso (NatTrans.mappingConeFunctor φ) N).hom ≫
        HomologicalComplex₂.total.map (flagFlipBicomplexMappingConeIso φ).hom (up ℤ) ≫
        (HomologicalComplex₂.totalMappingConeIso ((flagFlipBicomplexFunctor S C).map φ)).inv ≫
        mappingCone.map _ _ (flagFlipBicomplexTotalIso A N).inv (flagFlipBicomplexTotalIso B N).inv
          (by rw [Iso.comp_inv_eq, Category.assoc, flagFlipBicomplexTotalIso_hom_naturality,
            Iso.inv_hom_id_assoc]) :=
  (rfl)

/-- **Compatibility of `extendTotalMappingConeIso` with `mappingCone.inr`.** The extended map of
flag totals induced by the natural transformation `B ⟶ NatTrans.mappingConeFunctor φ` with
components `mappingCone.inr (φ.app I)`, followed by `extendTotalMappingConeIso`, is the inclusion
`mappingCone.inr` of the extended map of flag totals induced by `φ`. -/
@[reassoc]
lemma extendMap_totalMap_mappingConeInr_comp_extendTotalMappingConeIso_hom :
    HomologicalComplex.extendMap (totalMap (Functor.whiskerRight (G := B)
        (H := NatTrans.mappingConeFunctor φ) (NatTrans.mappingConeInrShortComplex φ).f
        ((embeddingUpIntLE N).restrictionFunctor C))) (embeddingUpIntLE N) ≫
        (extendTotalMappingConeIso φ N).hom =
      mappingCone.inr (HomologicalComplex.extendMap
        (totalMap (Functor.whiskerRight φ ((embeddingUpIntLE N).restrictionFunctor C)))
        (embeddingUpIntLE N)) := by
  have h := flagFlipBicomplexTotalIso_hom_naturality (A := B)
    (B := NatTrans.mappingConeFunctor φ) (NatTrans.mappingConeInrShortComplex φ).f N
  have h₂ := congrArg (HomologicalComplex₂.total.map · (up ℤ))
    (flagFlipBicomplexFunctor_map_mappingConeInr_comp_flagFlipBicomplexMappingConeIso_hom φ)
  rw [HomologicalComplex₂.total.map_comp] at h₂
  rw [extendTotalMappingConeIso_hom]
  rw [reassoc_of% h, reassoc_of% h₂, ← HomologicalComplex₂.totalMappingConeIso_inr,
    Category.assoc, Iso.hom_inv_id_assoc]
  ext n : 1
  simp

/-- **Naturality of `extendTotalMappingConeIso`.** For a commutative square `φ ≫ β = α ≫ φ'` of
maps of interval diagrams with values strictly supported in degrees `≤ N`, the extended map of
flag totals induced by the maps of mapping cones `NatTrans.mappingConeFunctorMap α β comm`
corresponds, under `extendTotalMappingConeIso`, to the map of mapping cones induced by the
extended maps of flag totals of `α` and `β`. -/
@[reassoc]
lemma extendTotalMappingConeIso_hom_naturality {A' B' : IntervalDiagram S (CochainComplex C ℤ)}
    {φ' : A' ⟶ B'} [∀ I, (A'.obj I).IsStrictlyLE N] [∀ I, (B'.obj I).IsStrictlyLE N]
    (α : A ⟶ A') (β : B ⟶ B') (comm : φ ≫ β = α ≫ φ') :
    HomologicalComplex.extendMap (totalMap (Functor.whiskerRight
        (NatTrans.mappingConeFunctorMap α β comm) ((embeddingUpIntLE N).restrictionFunctor C)))
        (embeddingUpIntLE N) ≫ (extendTotalMappingConeIso φ' N).hom =
      (extendTotalMappingConeIso φ N).hom ≫
        mappingCone.map _ _
          (HomologicalComplex.extendMap
            (totalMap (Functor.whiskerRight α ((embeddingUpIntLE N).restrictionFunctor C)))
            (embeddingUpIntLE N))
          (HomologicalComplex.extendMap
            (totalMap (Functor.whiskerRight β ((embeddingUpIntLE N).restrictionFunctor C)))
            (embeddingUpIntLE N))
          (by simp only [← HomologicalComplex.extendMap_comp, ← totalMap_comp,
            ← Functor.whiskerRight_comp, comm]) := by
  rw [extendTotalMappingConeIso_hom, extendTotalMappingConeIso_hom,
    flagFlipBicomplexTotalIso_hom_naturality_assoc, ← HomologicalComplex₂.total.map_comp_assoc,
    flagFlipBicomplexMappingConeIso_hom_naturality, HomologicalComplex₂.total.map_comp,
    Category.assoc, Category.assoc, ← HomologicalComplex₂.totalMappingConeIso_inv_naturality_assoc,
    ← mappingCone.map_comp]
  simp only [Category.assoc]
  rw [← mappingCone.map_comp]
  congr 3
  congr 1
  · rw [Iso.comp_inv_eq, Category.assoc, flagFlipBicomplexTotalIso_hom_naturality,
      Iso.inv_hom_id_assoc]
  · rw [Iso.comp_inv_eq, Category.assoc, flagFlipBicomplexTotalIso_hom_naturality,
      Iso.inv_hom_id_assoc]

end Total

end TauCeti.IntervalDiagram
