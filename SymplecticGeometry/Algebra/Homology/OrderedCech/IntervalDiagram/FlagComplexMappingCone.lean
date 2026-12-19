/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import TauCeti.CategoryTheory.Exact.HomologicalComplex
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Flag complexes of pointwise mapping cones

TODO
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset CochainComplex

universe w v u

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C] [HasCoproducts.{w} C] {A B : IntervalDiagram S (CochainComplex C ℤ)}
  (φ : A ⟶ B)

/-- deg p -/
def flagComplexMappingConeXIso (p : ℕ) :
    (flagComplex (NatTrans.mappingConeFunctor φ)).X p ≅ mappingCone ((flagComplexMap φ).f p) :=
  mappingCone.coproductIso
    (fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
      φ.app (op (flagInterval s.2.1)))
    (fun s ↦ (flagComplexι_flagComplexMap_f φ s.2.1 s.2.2).symm)
    (A.isColimitFlagComplexCofan p) (B.isColimitFlagComplexCofan p)
    (isColimitFlagComplexCofan (NatTrans.mappingConeFunctor φ) p)

@[reassoc (attr := simp)]
lemma flagComplexι_flagComplexMappingConeXIso_hom {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι (NatTrans.mappingConeFunctor φ) hs hp ≫ (flagComplexMappingConeXIso φ p).hom =
      mappingCone.map _ _ (A.flagComplexι hs hp) (B.flagComplexι hs hp)
        (flagComplexι_flagComplexMap_f φ hs hp).symm :=
  mappingCone.inj_coproductIso_hom
    (fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
      φ.app (op (flagInterval s.2.1)))
    (fun s ↦ (flagComplexι_flagComplexMap_f φ s.2.1 s.2.2).symm)
    (A.isColimitFlagComplexCofan p) (B.isColimitFlagComplexCofan p)
    (isColimitFlagComplexCofan (NatTrans.mappingConeFunctor φ) p) ⟨s, hs, hp⟩

/-- deg p, second form -/
def flagComplexMappingConeEvalIso (p : ℕ) :
    (flagComplex (NatTrans.mappingConeFunctor φ)).X p ≅
      ((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (mappingCone
          ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
            (flagComplexMap φ))) :=
  flagComplexMappingConeXIso φ p ≪≫
    (mappingCone.mapHomologicalComplexIso
      ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap φ))
      (HomologicalComplex.eval C (ComplexShape.down ℕ) p)).symm

example (i j : ℕ) (h : j + 1 = i) :
    (flagComplexMappingConeEvalIso φ i).hom ≫
      (NatTrans.mapHomologicalComplex (HomologicalComplex.dNatTrans C _ i j) _).app
        (mappingCone ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ)
          (ComplexShape.up ℤ)).map (flagComplexMap φ))) =
    (flagComplex (NatTrans.mappingConeFunctor φ)).d i j ≫
      (flagComplexMappingConeEvalIso φ j).hom := by
  subst h
  have key := mappingCone.mapHomologicalComplexIso_hom_naturality
    ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
      (flagComplexMap φ)) (HomologicalComplex.dNatTrans C (ComplexShape.down ℕ) (j + 1) j)
  rw [← Iso.inv_comp_eq] at key
  refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
  simp only [flagComplexMappingConeEvalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc, key, flagComplexι_flagComplexMappingConeXIso_hom_assoc]
  rw [flagComplexι_d_assoc]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc,
    flagComplexι_flagComplexMappingConeXIso_hom]
  ext n : 1
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · simp [flagComplexι_d]
    sorry
  · simp [flagComplexι_d]
    sorry

end TauCeti.IntervalDiagram
