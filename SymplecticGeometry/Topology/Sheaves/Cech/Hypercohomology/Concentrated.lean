/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Concentrated
public import TauCeti.Topology.Sheaves.Cech.Cofinal
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.Cofinal
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Čech hypercohomology of a complex concentrated in one degree, on one cover

Let `P` be a presheaf of cochain complexes on a space `X` whose values vanish outside the degree
`k`. Tau Ceti's `TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero` identifies its Čech
hypercohomology in degree `k + m` with the Čech cohomology in degree `m` of the presheaf
`P ⋙ eval k` of its degree `k` terms, and
`TauCeti.CategoryTheory.cechHypercohomologyι_app_cechHypercohomologyIsoOfIsZero_hom` describes it
on the structure map of a point-neighbourhood cover.

This file describes it on the image of the total Čech cohomology of any `u`-small open cover `U`
(`TauCeti.Topology.toCechHypercohomology_app_comp_cechHypercohomologyIsoOfIsZero_hom`): there it is
induced by Tau Ceti's `TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero` on `U`, followed by
the identifications of the cohomology of a shifted and of an extended complex, and by
`toCechCohomology` of `U`. The proof passes through a point-neighbourhood cover refining `U`, as
the proof of Tau Ceti's private
`homologyMap_cechTotalComplexMap_comp_homologyCechTotalComplexIsoOfIsZero_hom` does for a raw
refinement of families.

## Main results

* `TauCeti.Topology.toCechHypercohomology_app_comp_cechHypercohomologyIsoOfIsZero_hom`: the
  isomorphism `cechHypercohomologyIsoOfIsZero` on the classes of a small open cover.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (total Čech complexes of complexes of
  presheaves).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe v' u u'

namespace TauCeti.Topology

variable {X : TopCat.{u}} (A : Type u') [Category.{v'} A] [Preadditive A] [HasZeroObject A]
  [HasProducts.{u} A] [HasCoproducts.{0} A] [CategoryWithHomology A]
  [HasColimitsOfShape (PointOpenCover X) A]

/-- **`cechHypercohomologyIsoOfIsZero` on one cover.** Let `P` be a presheaf of complexes whose
values vanish outside the degree `k`, and let `U` be a `u`-small open cover. On the cohomology in
degree `n = k + m` of the total Čech complex of `P` on `U`, the map `toCechHypercohomology`
followed by Tau Ceti's `TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero` is the map induced
by `TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero` on `U`, followed by the identifications of
the cohomology of the shifted and extended Čech complex of `P ⋙ eval k` with the cohomology in
degree `m` of its Čech complex, and by `toCechCohomology` of `U`. -/
@[reassoc]
lemma toCechHypercohomology_app_comp_cechHypercohomologyIsoOfIsZero_hom {ι : Type u}
    (U : ι → Opens X) (hU : IsOpenCover U) (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ) (k : ℤ)
    (hP : ∀ V q, q ≠ k → IsZero ((P.obj V).X q)) (n : ℤ) (m : ℕ) (h : k + m = n) :
    (toCechHypercohomology A n U hU).app P ≫
        (TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero PointOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) P k hP n m h).hom =
      HomologicalComplex.homologyMap
          (TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero U P k hP).hom n ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso (-k) n m
          (by omega)).hom.app _ ≫
        (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (j := m) rfl).hom ≫
        (toCechCohomology A m U hU).app (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) := by
  obtain ⟨V, ⟨φ⟩⟩ := PointOpenCover.exists_refinement U hU
  rw [← homologyMap_cechTotalComplexMap_comp_toCechHypercohomology_app A n φ hU V.isOpenCover,
    toCechHypercohomology_opens, Category.assoc,
    TauCeti.CategoryTheory.cechHypercohomologyι_app_cechHypercohomologyIsoOfIsZero_hom,
    ← toCechCohomology_opens, ← HomologicalComplex.homologyMap_comp_assoc,
    TauCeti.CategoryTheory.cechTotalComplexMap_comp_cechTotalComplexIsoOfIsZero_hom,
    HomologicalComplex.homologyMap_comp_assoc,
    CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app_assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality_assoc,
    homologyMap_cechComplexMap_comp_toCechCohomology_app]

end TauCeti.Topology
