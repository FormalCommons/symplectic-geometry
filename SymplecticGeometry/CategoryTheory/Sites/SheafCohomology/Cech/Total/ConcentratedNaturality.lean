/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Concentrated
import TauCeti.Algebra.Homology.Embedding.MapExtend
import all TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Basic
import all TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Concentrated

/-!
# Naturality of the Čech hypercohomology of complexes concentrated in one degree

Tau Ceti identifies the Čech hypercohomology of a presheaf of complexes `P` concentrated in a
degree `k` with the Čech cohomology of its presheaf `P ⋙ eval k` of degree `k` terms
(`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`), through the identification
`TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero` of its total Čech complex on each family.
This file shows that both identifications are natural in `P`:
`TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero_hom_naturality` and
`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero_hom_naturality`. It also describes the
inverse of `TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero` in each degree: it sends the
Čech cochains of degree `p` of `P ⋙ eval k` to the term of bidegree `(p, k)` of the total
complex, with the sign `(-1) ^ (p * k)` of the flip of the bicomplex
(`TauCeti.CategoryTheory.extendXIso_inv_comp_cechTotalComplexIsoOfIsZero_inv_f`).

The naturality of the row comparison `TauCeti.CategoryTheory.extendedCechRowIso` comes from
Tau Ceti's `HomologicalComplex.mapExtendIso_hom_naturality` and the naturality of
`TauCeti.CategoryTheory.cechComplexFunctorMapIso`. The other two proofs follow those of Tau
Ceti's `TauCeti.CategoryTheory.cechTotalComplexMap_comp_cechTotalComplexIsoOfIsZero_hom` and
`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`, which show the compatibility of the same
identifications with the maps induced by refinements of families, with a morphism of
coefficients in place of a refinement. Tau Ceti does not expose the bodies of
`TauCeti.CategoryTheory.extendedCechRowIso` and
`TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero`, so this file imports their modules with
`import all`.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (total Čech complexes of complexes of
  presheaves).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex₂

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasZeroObject A] [HasProducts.{w} A]

section FixedFamily

variable {ι : Type w} (U : ι → C) {P P' : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ P')

/-- The row comparison `extendedCechRowIso` is natural in the presheaf of complexes. -/
@[reassoc]
lemma extendedCechRowIso_hom_naturality (q : ℤ) :
    ((flipFunctor A (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap ((cechComplexFunctor U).map α)
        ComplexShape.embeddingUpNat)).f q ≫ (extendedCechRowIso U P' q).hom =
      (extendedCechRowIso U P q).hom ≫ HomologicalComplex.extendMap
        ((cechComplexFunctor U).map
          (Functor.whiskerRight α (HomologicalComplex.eval A (ComplexShape.up ℤ) q)))
          ComplexShape.embeddingUpNat := by
  -- the row of the extended bicomplex in degree `q` is the image of the extension under `eval q`
  have hf : ((flipFunctor A (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap ((cechComplexFunctor U).map α)
        ComplexShape.embeddingUpNat)).f q =
      ((HomologicalComplex.eval A (ComplexShape.up ℤ) q).mapHomologicalComplex _).map
        (HomologicalComplex.extendMap ((cechComplexFunctor U).map α)
          ComplexShape.embeddingUpNat) := by
    ext; simp
  simp only [hf, extendedCechRowIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.mapExtendIso_hom_naturality_assoc, Category.assoc,
    ComplexShape.Embedding.extendFunctor_map, ← HomologicalComplex.extendMap_comp]
  congr 2
  exact (cechComplexFunctorMapIso U
    (HomologicalComplex.eval A (ComplexShape.up ℤ) q)).hom.naturality α

variable [HasCoproducts.{0} A] (k : ℤ) (hP : ∀ X q, q ≠ k → IsZero ((P.obj X).X q))
  (hP' : ∀ X q, q ≠ k → IsZero ((P'.obj X).X q))

/-- The comparison `cechTotalComplexIsoOfIsZero` is natural in the presheaf of complexes. -/
@[reassoc]
lemma cechTotalComplexIsoOfIsZero_hom_naturality :
    (cechTotalComplexFunctor U).map α ≫ (cechTotalComplexIsoOfIsZero U P' k hP').hom =
      (cechTotalComplexIsoOfIsZero U P k hP).hom ≫
        (HomologicalComplex.extendMap ((cechComplexFunctor U).map
          (Functor.whiskerRight α (HomologicalComplex.eval A (ComplexShape.up ℤ) k)))
            ComplexShape.embeddingUpNat)⟦-k⟧' := by
  simp only [cechTotalComplexIsoOfIsZero, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    cechTotalComplexFunctor_map, total_map_totalFlipIso_inv_assoc, Category.assoc]
  rw [shiftIsoTotalOfIsZero_inv_naturality_assoc, ← Functor.map_comp,
    extendedCechRowIso_hom_naturality, Functor.map_comp]

/-- In total degree `n = p + k`, the inverse of `cechTotalComplexIsoOfIsZero` sends the Čech
cochains of degree `p` of the presheaf `P ⋙ eval k` to the term of bidegree `(p, k)` of the
Čech bicomplex, through the comparison `cechComplexFunctorMapIso`, with the sign `(-1) ^ (p * k)`.
-/
lemma extendXIso_inv_comp_cechTotalComplexIsoOfIsZero_inv_f (p : ℕ) (n : ℤ) (h : p + k = n) :
    (((cechComplexFunctor U).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k)).extendXIso
        ComplexShape.embeddingUpNat (i := p) rfl).inv ≫
        (CochainComplex.shiftFunctorObjXIso
          (((cechComplexFunctor U).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k)).extend
            ComplexShape.embeddingUpNat) (-k) n p (by omega)).inv ≫
        (cechTotalComplexIsoOfIsZero U P k hP).inv.f n =
      ((p : ℤ) * k).negOnePow • (((cechComplexFunctorMapIso U
          (HomologicalComplex.eval A (ComplexShape.up ℤ) k)).inv.app P).f p ≫
        (((cechComplexFunctor U).obj P).extendXIso ComplexShape.embeddingUpNat
          (i := p) rfl).inv.f k ≫
        ιTotal (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat)
          (ComplexShape.up ℤ) p k n h) := by
  simp only [cechTotalComplexIsoOfIsZero, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f', shiftIsoTotalOfIsZero_hom_f,
    CochainComplex.shiftFunctorObjXIso, Category.assoc]
  -- the index `n + -k` of the row is `p` only propositionally
  have key (q : ℤ) (hq : q = p) (h' : k + q = n) :
      (((cechComplexFunctor U).obj
          (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k)).extendXIso
          ComplexShape.embeddingUpNat (i := p) rfl).inv ≫
        (HomologicalComplex.XIsoOfEq _ hq).inv ≫ (extendedCechRowIso U P k).inv.f q ≫
        ((HomologicalComplex₂.flipFunctor A (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj
          (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat)).ιTotal
          (ComplexShape.up ℤ) k q n h' ≫
        (totalFlipIso (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat)
          (ComplexShape.up ℤ)).hom.f n =
      ((p : ℤ) * k).negOnePow • (((cechComplexFunctorMapIso U
          (HomologicalComplex.eval A (ComplexShape.up ℤ) k)).inv.app P).f p ≫
        (((cechComplexFunctor U).obj P).extendXIso ComplexShape.embeddingUpNat
          (i := p) rfl).inv.f k ≫
        ιTotal (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat)
          (ComplexShape.up ℤ) p k n h) := by
    subst hq
    have hrow : (((cechComplexFunctor U).obj
          (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k)).extendXIso
          ComplexShape.embeddingUpNat (i := p) rfl).inv ≫ (extendedCechRowIso U P k).inv.f p =
        ((cechComplexFunctorMapIso U
          (HomologicalComplex.eval A (ComplexShape.up ℤ) k)).inv.app P).f p ≫
        (((cechComplexFunctor U).obj P).extendXIso ComplexShape.embeddingUpNat
          (i := p) rfl).inv.f k := by
      have e := congrArg (fun f ↦ f.f (p : ℤ)) (extendedCechRowIso U P k).inv_hom_id
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at e
      rw [← cancel_mono ((extendedCechRowIso U P k).hom.f p), Category.assoc, e,
        extendedCechRowIso_hom_f]
      simp only [HomologicalComplex.eval_map, ← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id,
        HomologicalComplex.id_f, Category.id_comp, ← NatTrans.comp_app, Category.assoc,
        NatTrans.id_app]
      erw [Category.comp_id]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv]
    erw [Category.id_comp]
    simp only [reassoc_of% hrow, HomologicalComplex₂.flipFunctor_obj]
    rw [ιTotal_totalFlipIso_f_hom]
    simp
  exact key (n + -k) (by omega) (by omega)

end FixedFamily

variable [HasCoproducts.{0} A] [CategoryWithHomology A] {J : Type t} [Preorder J]
  (E : J → FormalCoproduct.{w} C) (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i))
  [HasColimitsOfShape J A] {P P' : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ P') (k : ℤ)
  (hP : ∀ X q, q ≠ k → IsZero ((P.obj X).X q)) (hP' : ∀ X q, q ≠ k → IsZero ((P'.obj X).X q))
  (n : ℤ) (m : ℕ) (h : k + m = n)

/-- The comparison `cechHypercohomologyIsoOfIsZero` of the Čech hypercohomology of a complex
concentrated in degree `k` with the Čech cohomology of its degree `k` terms is natural in the
presheaf of complexes. -/
@[reassoc]
lemma cechHypercohomologyIsoOfIsZero_hom_naturality :
    (cechHypercohomology A E hE n).map α ≫
        (cechHypercohomologyIsoOfIsZero E hE P' k hP' n m h).hom =
      (cechHypercohomologyIsoOfIsZero E hE P k hP n m h).hom ≫
        (cechCohomology A E hE m).map
          (Functor.whiskerRight α (HomologicalComplex.eval A (ComplexShape.up ℤ) k)) := by
  ext j
  rw [← NatTrans.naturality_assoc, cechHypercohomologyι_app_cechHypercohomologyIsoOfIsZero_hom,
    cechHypercohomologyι_app_cechHypercohomologyIsoOfIsZero_hom_assoc]
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
  rw [← HomologicalComplex.homologyMap_comp_assoc,
    cechTotalComplexIsoOfIsZero_hom_naturality _ _ _ hP,
    HomologicalComplex.homologyMap_comp_assoc,
    CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app_assoc]
  congr 2
  erw [HomologicalComplex.extendHomologyIso_hom_naturality_assoc]
  exact (congrArg (_ ≫ ·) ((cechCohomologyι E hE m j).naturality _)).trans
    (Category.assoc _ _ _).symm

end TauCeti.CategoryTheory
