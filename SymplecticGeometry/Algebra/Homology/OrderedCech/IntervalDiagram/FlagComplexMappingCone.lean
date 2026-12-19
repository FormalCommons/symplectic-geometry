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

/-- summand incl -/
def mappingConeFlagComplexι {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s)
    (hp : #s = p + 1) :
    mappingCone (φ.app (op (flagInterval hs))) ⟶
      (flagComplex (NatTrans.mappingConeFunctor φ)).X p :=
  flagComplexι (NatTrans.mappingConeFunctor φ) hs hp

lemma mappingConeFlagComplex_hom_ext {p : ℕ} {Y : CochainComplex C ℤ}
    {f g : (flagComplex (NatTrans.mappingConeFunctor φ)).X p ⟶ Y}
    (h : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (hp : #s = p + 1),
      mappingConeFlagComplexι φ hs hp ≫ f = mappingConeFlagComplexι φ hs hp ≫ g) : f = g :=
  flagComplex_hom_ext _ h

@[reassoc]
lemma mappingConeFlagComplexι_d {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s)
    (hp : #s = p + 1 + 1) :
    mappingConeFlagComplexι φ hs hp ≫ (flagComplex (NatTrans.mappingConeFunctor φ)).d (p + 1) p =
      ∑ i : s, ((-1 : ℤ) ^ #{j ∈ s | j < i.val}) •
        mappingCone.map _ _
          (A.map (homOfLE (flagInterval_mono hs (hs.erase (by omega) i.val)
            (erase_subset _ _))).op)
          (B.map (homOfLE (flagInterval_mono hs (hs.erase (by omega) i.val)
            (erase_subset _ _))).op) (φ.naturality _).symm ≫
          mappingConeFlagComplexι φ (hs.erase (by omega) i.val)
            (by rw [card_erase_of_mem i.property, hp, Nat.add_sub_cancel]) :=
  flagComplexι_d _ hs hp

/-- deg p -/
def flagComplexMappingConeXIso (p : ℕ) :
    (flagComplex (NatTrans.mappingConeFunctor φ)).X p ≅
      mappingCone (((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
            (flagComplexMap φ))) :=
  mappingCone.coproductIso
    (fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
      φ.app (op (flagInterval s.2.1)))
    (fun s ↦ (flagComplexι_flagComplexMap_f φ s.2.1 s.2.2).symm)
    (A.isColimitFlagComplexCofan p) (B.isColimitFlagComplexCofan p)
    (isColimitFlagComplexCofan (NatTrans.mappingConeFunctor φ) p)

@[reassoc (attr := simp)]
lemma mappingConeFlagComplexι_flagComplexMappingConeXIso_hom {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    mappingConeFlagComplexι φ hs hp ≫ (flagComplexMappingConeXIso φ p).hom =
      mappingCone.map (φ.app (op (flagInterval hs)))
        (((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
            ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
              (flagComplexMap φ)))
        (A.flagComplexι hs hp) (B.flagComplexι hs hp)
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

lemma flagComplexMappingConeEvalIso_hom_comm (i j : ℕ) (h : j + 1 = i) :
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
  refine mappingConeFlagComplex_hom_ext _ fun s hs hp ↦ ?_
  simp only [flagComplexMappingConeEvalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc, mappingConeFlagComplexι_flagComplexMappingConeXIso_hom_assoc, key]
  rw [mappingConeFlagComplexι_d_assoc]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc,
    mappingConeFlagComplexι_flagComplexMappingConeXIso_hom, ← mappingCone.map_comp]
  ext n : 1
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · have hA := congrArg (fun f ↦ HomologicalComplex.Hom.f f (n + 1)) (A.flagComplexι_d hs hp)
    simp at hA
    simp [hA, Preadditive.comp_sum, Preadditive.sum_comp]
  · have hB := congrArg (fun f ↦ HomologicalComplex.Hom.f f n) (B.flagComplexι_d hs hp)
    simp at hB
    simp [hB, Preadditive.comp_sum, Preadditive.sum_comp]

/-- main iso -/
def flagComplexMappingConeIso :
    HomologicalComplex₂.flip (flagComplex (NatTrans.mappingConeFunctor φ)) ≅
      mappingCone ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ)
        (ComplexShape.up ℤ)).map (flagComplexMap φ)) :=
  (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).mapIso
    (HomologicalComplex.Hom.isoOfComponents (flagComplexMappingConeEvalIso φ)
      (fun i j h ↦ flagComplexMappingConeEvalIso_hom_comm φ i j h) :
        flagComplex (NatTrans.mappingConeFunctor φ) ≅
          HomologicalComplex₂.flip (mappingCone ((HomologicalComplex₂.flipFunctor C
            (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map (flagComplexMap φ))))

end TauCeti.IntervalDiagram

namespace CategoryTheory.NatTrans

open CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type*} [Category* D] {F G : D ⥤ CochainComplex C ℤ} (τ : F ⟶ G)

/-- inr nat -/
@[expose, simps]
def mappingConeFunctorInr : G ⟶ mappingConeFunctor τ where
  app X := mappingCone.inr (τ.app X)
  naturality _ _ f := (mappingCone.triangleMap _ _ _ _ (τ.naturality f).symm).comm₂.symm

variable {τ} {F' G' : D ⥤ CochainComplex C ℤ} {τ' : F' ⟶ G'} (α : F ⟶ F') (β : G ⟶ G')
  (comm : τ ≫ β = α ≫ τ')

/-- map nat -/
@[expose, simps]
def mappingConeFunctorMap : mappingConeFunctor τ ⟶ mappingConeFunctor τ' where
  app X := mappingCone.map (τ.app X) (τ'.app X) (α.app X) (β.app X)
    (by simpa using congr_app comm X)
  naturality X Y f := by
    refine Eq.trans (mappingCone.map_comp (comm := (τ.naturality f).symm) ..).symm
      (Eq.trans ?_ (mappingCone.map_comp (comm' := (τ'.naturality f).symm) ..))
    congr 1 <;> simp

end CategoryTheory.NatTrans

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C] [HasCoproducts.{w} C] {A B : IntervalDiagram S (CochainComplex C ℤ)}
  (φ : A ⟶ B)

lemma flagComplexMap_mappingConeFunctorInr_f_comp (p : ℕ) :
    (flagComplexMap (NatTrans.mappingConeFunctorInr φ)).f p ≫
        (flagComplexMappingConeEvalIso φ p).hom =
      ((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (mappingCone.inr ((HomologicalComplex₂.flipFunctor C
          (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map (flagComplexMap φ))) := by
  rw [flagComplexMappingConeEvalIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    Iso.comp_inv_eq, mappingCone.map_inr, ← Iso.eq_comp_inv]
  refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
  exact (flagComplexι_flagComplexMap_f _ hs hp).trans
    (mappingCone.inj_inr_coproductIso_inv
      (fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
        φ.app (op (flagInterval s.2.1)))
      (fun s ↦ (flagComplexι_flagComplexMap_f φ s.2.1 s.2.2).symm)
      (A.isColimitFlagComplexCofan p) (B.isColimitFlagComplexCofan p)
      (isColimitFlagComplexCofan (NatTrans.mappingConeFunctor φ) p) ⟨s, hs, hp⟩).symm

@[reassoc]
lemma inr_flagComplexMappingConeIso_inv :
    mappingCone.inr ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ)
        (ComplexShape.up ℤ)).map (flagComplexMap φ)) ≫ (flagComplexMappingConeIso φ).inv =
      (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap (NatTrans.mappingConeFunctorInr φ)) := by
  rw [Iso.comp_inv_eq]
  ext n p : 2
  exact congrArg (fun f ↦ f.f n) (flagComplexMap_mappingConeFunctorInr_f_comp φ p).symm


@[reassoc]
lemma mappingConeFlagComplexι_flagComplexMap_f {A' B' : IntervalDiagram S (CochainComplex C ℤ)}
    {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (comm : φ ≫ β = α ≫ φ') {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    mappingConeFlagComplexι φ hs hp ≫
        (flagComplexMap (NatTrans.mappingConeFunctorMap α β comm)).f p =
      mappingCone.map _ _ (α.app (op (flagInterval hs))) (β.app (op (flagInterval hs)))
        (by simpa using NatTrans.congr_app comm (op (flagInterval hs))) ≫
        mappingConeFlagComplexι φ' hs hp :=
  flagComplexι_flagComplexMap_f _ hs hp

variable {A' B' : IntervalDiagram S (CochainComplex C ℤ)} {φ' : A' ⟶ B'} (α : A ⟶ A')
  (β : B ⟶ B')

lemma flipFlagComplexMap_comm (comm : φ ≫ β = α ≫ φ') :
    (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap φ) ≫
      (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap β) =
    (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap α) ≫
      (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap φ') := by
  simp only [← Functor.map_comp, ← flagComplexMap_comp, comm]

lemma flagComplexMap_mappingConeFunctorMap_f_comp (comm : φ ≫ β = α ≫ φ') (p : ℕ) :
    (flagComplexMap (NatTrans.mappingConeFunctorMap α β comm)).f p ≫
        (flagComplexMappingConeEvalIso φ' p).hom =
      (flagComplexMappingConeEvalIso φ p).hom ≫
        ((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (mappingCone.map _ _ _ _ (flipFlagComplexMap_comm φ α β comm)) := by
  refine mappingConeFlagComplex_hom_ext φ fun s hs hp ↦ ?_
  simp only [flagComplexMappingConeEvalIso, Iso.trans_hom, Iso.symm_hom,
    mappingConeFlagComplexι_flagComplexMap_f_assoc,
    mappingConeFlagComplexι_flagComplexMappingConeXIso_hom_assoc,
    mappingConeFlagComplexι_flagComplexMappingConeXIso_hom, ← mappingCone.map_comp_assoc]
  ext n : 1
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · have h₁ := congrArg (fun f ↦ HomologicalComplex.Hom.f f p)
      (mappingCone.inl_v_map_f _ _ _ _ (flipFlagComplexMap_comm φ α β comm) (n + 1) n (by omega))
    have h₂ := congrArg (fun f ↦ HomologicalComplex.Hom.f f (n + 1))
      (flagComplexι_flagComplexMap_f α hs hp)
    simp only [HomologicalComplex.comp_f, HomologicalComplex₂.flipFunctor_map_f_f] at h₁ h₂
    simp [mappingCone.mapHomologicalComplexIso,
      mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl, h₁, reassoc_of% h₂]
  · have h₁ := congrArg (fun f ↦ HomologicalComplex.Hom.f f p)
      (mappingCone.inr_f_map_f _ _ _ _ (flipFlagComplexMap_comm φ α β comm) n)
    have h₂ := congrArg (fun f ↦ HomologicalComplex.Hom.f f n)
      (flagComplexι_flagComplexMap_f β hs hp)
    simp only [HomologicalComplex.comp_f, HomologicalComplex₂.flipFunctor_map_f_f] at h₁ h₂
    simp [mappingCone.mapHomologicalComplexIso,
      mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl, h₁, reassoc_of% h₂]

end TauCeti.IntervalDiagram
