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
`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero_hom_naturality`.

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
