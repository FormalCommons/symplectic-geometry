/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.Augmentation
public import SymplecticGeometry.Algebra.Homology.Embedding.Extend
public import SymplecticGeometry.Algebra.Homology.HomologicalComplexLimits
public import SymplecticGeometry.Algebra.Homology.TotalComplex.Extend
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.Presheaf
public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.SmallRows
import SymplecticGeometry.Topology.Sheaves.Cech.Hypercohomology.Augmentation
import TauCeti.Topology.Sets.Opens

/-!
# The total Čech complex and the Čech hypercohomology of the presheaf of twisted cochains

For a local system `L` on a space `Y` and a family `U : ι → Opens Y`, Mathlib's Čech complex
`CategoryTheory.cechComplexFunctor U` of the presheaf of cochain complexes
`V ↦ C^•(V; L|V)` has, in Čech degree `p`, the product over tuples `a` of the cochains of the
categorical product `∏ᶜ fun j ↦ U (a j)` in `Opens Y`. The library's double complex
`TauCeti.LocalCoefficientSystem.cechSingularBicomplex L U` takes the cochains of the intersections
`TauCeti.TopCat.openCoverTupleIntersection U a` instead. The two open sets have the same points
(Tau Ceti's `TauCeti.TopCat.coe_piObj_eq_openCoverTupleIntersection`), so the two double complexes
are isomorphic.
This file builds that isomorphism, extends it to the totals over `ℤ` that Tau Ceti's Čech
hypercohomology uses, and deduces that the total Čech augmentation of the presheaf of `ℤ`-indexed
cochain complexes is a quasi-isomorphism for every family that covers `Y`. Passing to the colimit
over the point-neighbourhood covers, singular cohomology with values in `L` is the Čech
hypercohomology of that presheaf, with no hypothesis on `Y`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cechComplexRestrictCochainComplexPresheafIso L U`: Mathlib's
  Čech complex of `TauCeti.LocalCoefficientSystem.restrictCochainComplexPresheaf L` is
  `cechSingularBicomplex L U`, with the identification of the cochains of the categorical product
  with those of the intersection as components.
* `TauCeti.LocalCoefficientSystem.cechTotalComplexRestrictIntCochainComplexPresheafIso L U`: Tau
  Ceti's total Čech complex `TauCeti.CategoryTheory.cechTotalComplexFunctor U` of the presheaf of
  `ℤ`-indexed cochain complexes `TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheaf L`
  is the extension to `ℤ` of `cechSingularTotal L U`. It combines the isomorphism above, Tau Ceti's
  change of coefficients `TauCeti.CategoryTheory.cechComplexFunctorMapIso` for extension by zero,
  and the comparison of totals `HomologicalComplex₂.totalExtendIso`. On each summand it is given by
  `ιTotal_cechTotalComplexRestrictIntCochainComplexPresheafIso_hom_f`.
* `TauCeti.LocalCoefficientSystem.cohomologyIsoCechHypercohomology L n`: `H^n(Y; L)` is the Čech
  hypercohomology `TauCeti.Topology.cechHypercohomology` in degree `n` of the presheaf of
  `ℤ`-indexed cochain complexes, through Tau Ceti's comparison
  `TauCeti.Topology.cechHypercohomologyAugmentation`.

## Main results

* `restrictCochainComplexTopIso_hom_comp_cechAugmentation_f_zero_comp`, in the namespace
  `TauCeti.LocalCoefficientSystem`: the first isomorphism takes Tau Ceti's Čech augmentation, from
  the cochains of `⊤`, to `cechSingularCoaugmentation L U`, from the cochains of `Y`.
* `restrictIntCochainComplexPresheafObjTopIso_inv_comp_cechTotalComplexAugmentation_comp`, in the
  namespace `TauCeti.LocalCoefficientSystem`: the isomorphism of totals takes Tau Ceti's
  augmentation `TauCeti.CategoryTheory.cechTotalComplexAugmentation` to the extension of
  `cechSingularAugmentation L U`, through the identification
  `TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheafObjTopIso` of the value on `⊤`.
* `quasiIso_cechTotalComplexAugmentation_restrictIntCochainComplexPresheaf`, in the namespace
  `TauCeti.LocalCoefficientSystem`: for a family `U` that covers `Y`, the total Čech augmentation is
  a quasi-isomorphism. It follows from `quasiIso_cechSingularAugmentation` and Mathlib's
  `HomologicalComplex.quasiIso_extendMap_iff`. Tau Ceti's
  `TauCeti.CategoryTheory.quasiIso_cechTotalComplexAugmentation` does not apply here, since the rows
  of the augmented Čech complex of all cochains are not exact; only those of the cochains on
  simplices small for `U` are.
* `isIso_cechHypercohomologyAugmentation_restrictIntCochainComplexPresheaf`, in the namespace
  `TauCeti.LocalCoefficientSystem`: Tau Ceti's comparison
  `TauCeti.Topology.cechHypercohomologyAugmentation` is an isomorphism for this presheaf in every
  degree. Every point-neighbourhood cover covers `Y`, so this follows from the result above and
  from `TauCeti.Topology.isIso_cechHypercohomologyAugmentation`.
* `TauCeti.LocalCoefficientSystem.cohomologyIsoCechHypercohomology_hom_naturality`: the
  isomorphism is natural in `L`, by Tau Ceti's
  `TauCeti.Topology.cechHypercohomologyAugmentation_naturality`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H, for cohomology with
  local coefficients.
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §8, for the
  analogous Čech–de Rham double complex of an open cover.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti TauCeti.TopCat
  TauCeti.CategoryTheory

universe u v w

namespace TauCeti.LocalCoefficientSystem

section Comparison

variable {R : Type u} [Ring R] {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R Y)
variable {ι : Type v} (U : ι → Opens Y)

/-- The term of Čech degree `n` of the isomorphism `cechComplexRestrictCochainComplexPresheafIso`:
on the factor of each tuple `a`, the identification of the cochains of the categorical product
`∏ᶜ fun j ↦ U (a j)` with those of the intersection `openCoverTupleIntersection U a`. -/
private def cechComplexRestrictCochainComplexPresheafXIso (n : ℕ) :
    ((cechComplexFunctor U).obj (restrictCochainComplexPresheaf L)).X n ≅
      (cechSingularBicomplex L U).X n :=
  cechXIso U (restrictCochainComplexPresheaf L) n ≪≫
    (Pi.mapIso fun a ↦ eqToIso
      (congrArg L.restrictCochainComplex (coe_piObj_eq_openCoverTupleIntersection U a))) ≪≫
    eqToIso (cechSingularBicomplex_X L U n).symm

@[reassoc]
private lemma cechComplexRestrictCochainComplexPresheafXIso_hom_π (n : ℕ)
    (a : Fin (n + 1) → ι) :
    (cechComplexRestrictCochainComplexPresheafXIso L U n).hom ≫ cechSingularBicomplexπ L U n a =
      (cechXIso U (restrictCochainComplexPresheaf L) n).hom ≫ Pi.π _ a ≫
        eqToHom
          (congrArg L.restrictCochainComplex (coe_piObj_eq_openCoverTupleIntersection U a)) := by
  rw [cechComplexRestrictCochainComplexPresheafXIso, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, Category.assoc, cechSingularBicomplexπ_eq, eqToIso.hom, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact congrArg _ (Pi.map_π (fun a ↦ eqToHom (congrArg L.restrictCochainComplex
    (coe_piObj_eq_openCoverTupleIntersection U a))) a)

/-- Mathlib's Čech complex of the presheaf `V ↦ C^•(V; L|V)` for the family `U` is the
Čech–singular double complex `cechSingularBicomplex L U`: on the factor of each tuple, the
isomorphism identifies the cochains of the categorical product of the selected members with
those of their intersection. -/
def cechComplexRestrictCochainComplexPresheafIso :
    (cechComplexFunctor U).obj (restrictCochainComplexPresheaf L) ≅ cechSingularBicomplex L U :=
  HomologicalComplex.Hom.isoOfComponents (cechComplexRestrictCochainComplexPresheafXIso L U)
    fun n m h ↦ by
      obtain rfl : n + 1 = m := h
      refine cechSingularBicomplex_hom_ext L U fun b ↦ ?_
      rw [Category.assoc, Category.assoc, cechSingularBicomplex_d_π,
        cechComplexRestrictCochainComplexPresheafXIso_hom_π,
        cechComplexFunctor_obj_d_comp_cechXIso_hom_π_assoc, Preadditive.sum_comp,
        Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        cechComplexRestrictCochainComplexPresheafXIso_hom_π_assoc]
      simp only [Category.assoc]
      exact congrArg (fun f ↦ (-1 : ℤ) ^ (m : ℕ) • ((cechXIso U _ n).hom ≫
        Pi.π (fun a ↦ (restrictCochainComplexPresheaf L).obj (op (∏ᶜ fun j ↦ U (a j))))
          (b ∘ m.succAbove) ≫ f))
        (subsetCochainComplexPullback_comp_eqToHom L
          (coe_piObj_eq_openCoverTupleIntersection U b)
          (coe_piObj_eq_openCoverTupleIntersection U (b ∘ m.succAbove)) _ _).symm

/-- The component of `cechComplexRestrictCochainComplexPresheafIso` in Čech degree `n`, on the
factor of a tuple `a`, is the identification of the cochains of the categorical product of the
selected members with those of their intersection. -/
@[reassoc]
lemma cechComplexRestrictCochainComplexPresheafIso_hom_f_π (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexRestrictCochainComplexPresheafIso L U).hom.f n ≫ cechSingularBicomplexπ L U n a =
      (cechXIso U (restrictCochainComplexPresheaf L) n).hom ≫ Pi.π _ a ≫
        eqToHom
          (congrArg L.restrictCochainComplex (coe_piObj_eq_openCoverTupleIntersection U a)) :=
  cechComplexRestrictCochainComplexPresheafXIso_hom_π L U n a

/-- The isomorphism `cechComplexRestrictCochainComplexPresheafIso` takes Tau Ceti's Čech
augmentation, from the cochains of `⊤`, to the coaugmentation `cechSingularCoaugmentation L U`,
from the cochains of `Y`, through the identification `restrictCochainComplexTopIso L`. -/
lemma restrictCochainComplexTopIso_hom_comp_cechAugmentation_f_zero_comp :
    (restrictCochainComplexTopIso L).hom ≫ (HomologicalComplex.singleObjXSelf _ 0 _).inv ≫
        (cechAugmentation U isTerminalTop (restrictCochainComplexPresheaf L)).f 0 ≫
          (cechComplexRestrictCochainComplexPresheafIso L U).hom.f 0 =
      cechSingularCoaugmentation L U := by
  refine (whisker_eq _ (Category.assoc _ _ _)).symm.trans ?_
  refine cechSingularBicomplex_hom_ext L U fun a ↦ ?_
  have h₀ : ((HomologicalComplex.singleObjXSelf _ 0 _).inv ≫
      (cechAugmentation U isTerminalTop (restrictCochainComplexPresheaf L)).f 0) ≫
        Pi.π (fun a : Fin 1 → ι ↦ (restrictCochainComplexPresheaf L).obj
          (op (∏ᶜ fun j ↦ U (a j)))) a =
        (restrictCochainComplexPresheaf L).map (isTerminalTop.from (∏ᶜ fun j ↦ U (a j))).op :=
    -- `singleObjXSelf` of `up ℕ` in degree `0` is the identity (`CochainComplex.single₀ObjXSelf`).
    (Category.assoc _ _ _).trans ((_ ≫= cechAugmentation_f_zero_comp_π U isTerminalTop _ a).trans
      (Category.id_comp _))
  rw [Category.assoc, Category.assoc, cechComplexRestrictCochainComplexPresheafIso_hom_f_π,
    cechSingularCoaugmentation_π, cechXIso_hom_π_assoc]
  refine (_ ≫= ((Category.assoc _ _ _).symm.trans (h₀ =≫ _))).trans ?_
  rw [restrictCochainComplexPresheaf_map, restrictCochainComplexTopIso_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((cochainComplexPullback_comp_subsetCochainComplexPullback L _ =≫ _).trans
      (cochainComplexPullback_subtypeVal_comp_eqToHom L
        (coe_piObj_eq_openCoverTupleIntersection U a)))

/-- `restrictCochainComplexTopIso_hom_comp_cechAugmentation_f_zero_comp`, with its composite
right-associated and followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the object between `singleObjXSelf` and the
-- augmentation is spelled differently as the target of the one and the source of the other, so
-- the `simp only [Category.assoc]` step of `@[reassoc]` does not match and leaves it nested.
lemma restrictCochainComplexTopIso_hom_comp_cechAugmentation_f_zero_comp_assoc
    {Z : CochainComplex (ModuleCat.{max v w} R) ℕ} (h : _ ⟶ Z) :
    (restrictCochainComplexTopIso L).hom ≫ (HomologicalComplex.singleObjXSelf _ 0 _).inv ≫
        (cechAugmentation U isTerminalTop (restrictCochainComplexPresheaf L)).f 0 ≫
          (cechComplexRestrictCochainComplexPresheafIso L U).hom.f 0 ≫ h =
      cechSingularCoaugmentation L U ≫ h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (Category.assoc _ _ _))))).symm.trans
    (eq_whisker (restrictCochainComplexTopIso_hom_comp_cechAugmentation_f_zero_comp L U) h)

/-- Mathlib's Čech complex of the presheaf of `ℤ`-indexed cochain complexes
`V ↦ C^•(V; L|V)` is `cechSingularBicomplex L U` with each column extended by zero to `ℤ`: Tau
Ceti's `cechComplexFunctorMapIso` for the extension functor, which preserves products, followed
by `cechComplexRestrictCochainComplexPresheafIso`. -/
def cechComplexRestrictIntCochainComplexPresheafIso :
    (cechComplexFunctor U).obj (restrictIntCochainComplexPresheaf L) ≅
      ((ComplexShape.embeddingUpNat.extendFunctor _).mapHomologicalComplex _).obj
        (cechSingularBicomplex L U) :=
  ((cechComplexFunctorMapIso U (ComplexShape.embeddingUpNat.extendFunctor _)).app
      (restrictCochainComplexPresheaf L)).symm ≪≫
    ((ComplexShape.embeddingUpNat.extendFunctor _).mapHomologicalComplex _).mapIso
      (cechComplexRestrictCochainComplexPresheafIso L U)

/-- In each Čech degree, `cechComplexRestrictIntCochainComplexPresheafIso` is the inverse of Tau
Ceti's change of coefficients followed by the extension to `ℤ` of
`cechComplexRestrictCochainComplexPresheafIso`. -/
lemma cechComplexRestrictIntCochainComplexPresheafIso_hom_f (p : ℕ) :
    (cechComplexRestrictIntCochainComplexPresheafIso L U).hom.f p =
      ((cechComplexFunctorMapIso U
          (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{max v w} R))).app
          (restrictCochainComplexPresheaf L)).inv.f p ≫
        HomologicalComplex.extendMap ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p)
          ComplexShape.embeddingUpNat :=
  (rfl)

/-- Tau Ceti's total Čech complex of the presheaf of `ℤ`-indexed cochain complexes
`V ↦ C^•(V; L|V)` for the family `U` is the extension to `ℤ` of the total complex
`cechSingularTotal L U` of the Čech–singular double complex. -/
def cechTotalComplexRestrictIntCochainComplexPresheafIso :
    (cechTotalComplexFunctor U).obj (restrictIntCochainComplexPresheaf L) ≅
      (cechSingularTotal L U).extend ComplexShape.embeddingUpNat :=
  HomologicalComplex₂.total.mapIso
      ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
        (cechComplexRestrictIntCochainComplexPresheafIso L U)) (ComplexShape.up ℤ) ≪≫
    ((cechSingularBicomplex L U).totalExtendIso
      ComplexShape.areTotalCompatible_embeddingUpNat).symm

/-- The isomorphism `cechTotalComplexRestrictIntCochainComplexPresheafIso` is the total of the
extension to `ℤ` of `cechComplexRestrictIntCochainComplexPresheafIso`, followed by the inverse of
the comparison of totals `HomologicalComplex₂.totalExtendIso`. -/
lemma cechTotalComplexRestrictIntCochainComplexPresheafIso_hom :
    (cechTotalComplexRestrictIntCochainComplexPresheafIso L U).hom =
      HomologicalComplex₂.total.map (HomologicalComplex.extendMap
          (cechComplexRestrictIntCochainComplexPresheafIso L U).hom ComplexShape.embeddingUpNat)
          (ComplexShape.up ℤ) ≫
        ((cechSingularBicomplex L U).totalExtendIso
          ComplexShape.areTotalCompatible_embeddingUpNat).inv :=
  (rfl)

/-- On the summand of bidegree `(p, q)` of the total complex over `ℤ` (written `(p', q')`,
of total degree `n'`), `cechTotalComplexRestrictIntCochainComplexPresheafIso` is the term
`((cechComplexRestrictIntCochainComplexPresheafIso L U).hom.f p).f q'`, between the
identifications of the bidegree `(p, q)` terms of the two extensions to `ℤ` with the
`ℕ`-indexed terms, followed by the inclusion of the summand of bidegree `(p, q)` of
`cechSingularTotal L U`. -/
@[reassoc]
lemma ιTotal_cechTotalComplexRestrictIntCochainComplexPresheafIso_hom_f (p q n : ℕ)
    (h : p + q = n) {p' q' n' : ℤ} (hp : (p : ℤ) = p') (hq : (q : ℤ) = q') (hn : (n : ℤ) = n') :
    HomologicalComplex₂.ιTotal (((cechComplexFunctor U).obj
        (restrictIntCochainComplexPresheaf L)).extend ComplexShape.embeddingUpNat)
        (ComplexShape.up ℤ) p' q' n' (by simp [← hp, ← hq, ← hn, ← h]) ≫
      (cechTotalComplexRestrictIntCochainComplexPresheafIso L U).hom.f n' =
    (((cechComplexFunctor U).obj (restrictIntCochainComplexPresheaf L)).extendXIso
        ComplexShape.embeddingUpNat hp).hom.f q' ≫
      ((cechComplexRestrictIntCochainComplexPresheafIso L U).hom.f p).f q' ≫
      (((cechSingularBicomplex L U).X p).extendXIso ComplexShape.embeddingUpNat hq).hom ≫
      (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p q n h ≫
      ((cechSingularTotal L U).extendXIso ComplexShape.embeddingUpNat hn).inv := by
  subst hp hq hn
  rw [cechTotalComplexRestrictIntCochainComplexPresheafIso_hom]
  -- `erw`: the extension to `ℤ` of the columns and then of the rows of `cechSingularBicomplex L U`
  -- is its image under `HomologicalComplex₂.extendFunctor` only after unfolding that functor
  erw [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc,
    HomologicalComplex₂.ιTotal_totalExtendIso_inv_f ComplexShape.areTotalCompatible_embeddingUpNat
      _ (n := n) rfl p q rfl rfl]
  rw [one_smul, ← HomologicalComplex₂.extendXIso_inv_f_extendMap_f_f_extendFunctorObjXXIso_hom_assoc
    (e₁ := ComplexShape.embeddingUpNat) (e₂ := ComplexShape.embeddingUpNat) (i' := (p : ℤ))
    (j' := (q : ℤ)) _ _ rfl rfl, HomologicalComplex.hom_inv_id_f_assoc]
  -- `rw [Category.assoc]` does not see the composite, whose middle term is the same object
  -- written in the two forms above
  exact (Category.assoc _ _ _).symm

/-- On the column of Čech degree zero, `cechComplexRestrictIntCochainComplexPresheafIso` takes
Tau Ceti's Čech augmentation to the extension to `ℤ` of `cechSingularCoaugmentation L U`. -/
private lemma restrictIntCochainComplexPresheafObjTopIso_inv_comp_cechAugmentation_f_zero_comp :
    (restrictIntCochainComplexPresheafObjTopIso L).inv ≫
        ((HomologicalComplex.singleObjXSelf _ 0 _).inv ≫
          (cechAugmentation U isTerminalTop (restrictIntCochainComplexPresheaf L)).f 0) ≫
        (cechComplexRestrictIntCochainComplexPresheafIso L U).hom.f 0 =
      HomologicalComplex.extendMap (cechSingularCoaugmentation L U)
        ComplexShape.embeddingUpNat := by
  have h₁ := map_cechAugmentation_f_zero_comp_cechComplexFunctorMapIso U
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{max v w} R)) isTerminalTop
    (restrictCochainComplexPresheaf L)
  have h₂ : ((HomologicalComplex.singleObjXSelf _ 0 _).inv ≫
      (cechAugmentation U isTerminalTop (restrictIntCochainComplexPresheaf L)).f 0) ≫
        ((cechComplexFunctorMapIso U (ComplexShape.embeddingUpNat.extendFunctor _)).app
          (restrictCochainComplexPresheaf L)).inv.f 0 =
      (ComplexShape.embeddingUpNat.extendFunctor _).map
        ((HomologicalComplex.singleObjXSelf _ 0 _).inv ≫
          (cechAugmentation U isTerminalTop (restrictCochainComplexPresheaf L)).f 0) := by
    have h₃ : (ComplexShape.embeddingUpNat.extendFunctor _).map
        ((HomologicalComplex.singleObjXSelf _ 0 _).inv ≫
          (cechAugmentation U isTerminalTop (restrictCochainComplexPresheaf L)).f 0) ≫
        ((cechComplexFunctorMapIso U (ComplexShape.embeddingUpNat.extendFunctor _)).app
          (restrictCochainComplexPresheaf L)).hom.f 0 =
        (HomologicalComplex.singleObjXSelf _ 0 _).inv ≫
          (cechAugmentation U isTerminalTop (restrictIntCochainComplexPresheaf L)).f 0 := by
      rw [Functor.map_comp, Category.assoc, Iso.app_hom, h₁]
      simp only [CochainComplex.single₀ObjXSelf, Iso.refl_inv]
      exact (CategoryTheory.Functor.map_id _ _ =≫ _).trans
        ((Category.id_comp _).trans (Category.id_comp _).symm)
    refine (h₃ =≫ _).symm.trans
      ((Category.assoc _ _ _).trans ((_ ≫= ?_).trans (Category.comp_id _)))
    exact (HomologicalComplex.comp_f _ _ 0).symm.trans
      ((congrArg (fun f ↦ HomologicalComplex.Hom.f f 0) (Iso.hom_inv_id _)).trans
        (HomologicalComplex.id_f _ 0))
  refine (_ ≫= ((_ ≫= cechComplexRestrictIntCochainComplexPresheafIso_hom_f L U 0).trans
    ((Category.assoc _ _ _).symm.trans (h₂ =≫ _)))).trans ?_
  rw [restrictIntCochainComplexPresheafObjTopIso_inv,
    ← restrictCochainComplexTopIso_hom_comp_cechAugmentation_f_zero_comp L U]
  simp only [ComplexShape.Embedding.extendFunctor_map, HomologicalComplex.extendMap_comp]
  exact _ ≫= ((Category.assoc _ _ _).trans (_ ≫= (HomologicalComplex.extendMap_comp _ _ _).symm))

/-- The isomorphism `cechTotalComplexRestrictIntCochainComplexPresheafIso` takes Tau Ceti's
augmentation of the total Čech complex, from the cochains of `⊤`, to the extension to `ℤ` of
the augmentation `cechSingularAugmentation L U`, from the cochains of `Y`, through the
identification `restrictIntCochainComplexPresheafObjTopIso L`. -/
@[reassoc]
theorem restrictIntCochainComplexPresheafObjTopIso_inv_comp_cechTotalComplexAugmentation_comp :
    (restrictIntCochainComplexPresheafObjTopIso L).inv ≫
        cechTotalComplexAugmentation U isTerminalTop (restrictIntCochainComplexPresheaf L) ≫
          (cechTotalComplexRestrictIntCochainComplexPresheafIso L U).hom =
      HomologicalComplex.extendMap (cechSingularAugmentation L U) ComplexShape.embeddingUpNat := by
  have key : ((restrictIntCochainComplexPresheafObjTopIso L).inv ≫
      cechTotalComplexAugmentation U isTerminalTop (restrictIntCochainComplexPresheaf L)) ≫
        HomologicalComplex₂.total.map (HomologicalComplex.extendMap
          (cechComplexRestrictIntCochainComplexPresheafIso L U).hom ComplexShape.embeddingUpNat)
          (ComplexShape.up ℤ) =
      HomologicalComplex.extendMap (cechSingularAugmentation L U) ComplexShape.embeddingUpNat ≫
        ((cechSingularBicomplex L U).totalExtendIso
          ComplexShape.areTotalCompatible_embeddingUpNat).hom := by
    rw [cechSingularAugmentation_eq,
      HomologicalComplex₂.extendMap_totalCoaugmentation_comp_totalExtendIso_hom, Category.assoc,
      cechTotalComplexAugmentation_def, HomologicalComplex₂.totalCoaugmentationUpInt_total_map,
      HomologicalComplex₂.comp_totalCoaugmentationUpInt]
    congr 1
    rw [cechTotalComplexAugmentationColumn_def,
      HomologicalComplex.extendMap_f _ _ (i := 0) (i' := (0 : ℤ)) rfl,
      HomologicalComplex₂.extendColumnMap_def,
      ← restrictIntCochainComplexPresheafObjTopIso_inv_comp_cechAugmentation_f_zero_comp L U]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [cechTotalComplexRestrictIntCochainComplexPresheafIso_hom]
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ((key =≫ _).trans
    ((Category.assoc _ _ _).trans ((_ ≫= Iso.hom_inv_id _).trans (Category.comp_id _)))))

end Comparison

/-- **The total Čech augmentation of the presheaf of twisted cochains is a quasi-isomorphism.**
For a local system `L` on `Y` and a family `U` of open sets that covers `Y`, Tau Ceti's
augmentation from the cochains of `⊤` to the total Čech complex of the presheaf of `ℤ`-indexed
cochain complexes `V ↦ C^•(V; L|V)` is a quasi-isomorphism. -/
theorem quasiIso_cechTotalComplexAugmentation_restrictIntCochainComplexPresheaf
    {R : Type u} [Ring R] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} R Y)
    {ι : Type u} (U : ι → Opens Y)
    (hU : ⋃ i, (U i : Set Y) = Set.univ) :
    QuasiIso
      (cechTotalComplexAugmentation U isTerminalTop (restrictIntCochainComplexPresheaf L)) := by
  have := quasiIso_cechSingularAugmentation L U hU
  have h := (HomologicalComplex.quasiIso_extendMap_iff (cechSingularAugmentation L U)
    ComplexShape.embeddingUpNat).2 this
  rw [← restrictIntCochainComplexPresheafObjTopIso_inv_comp_cechTotalComplexAugmentation_comp,
    quasiIso_iff_comp_left] at h
  exact (quasiIso_iff_comp_right _ _).1 h

section Hypercohomology

variable {R : Type u} [Ring R] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} R Y)

/-- **The comparison into Čech hypercohomology is an isomorphism for twisted cochains.** For a
local system `L` on any space `Y`, Tau Ceti's comparison from the cohomology of the value on `⊤`
to the Čech hypercohomology of the presheaf of `ℤ`-indexed cochain complexes `V ↦ C^•(V; L|V)`
is an isomorphism in every degree. -/
theorem isIso_cechHypercohomologyAugmentation_restrictIntCochainComplexPresheaf (n : ℤ) :
    IsIso (Topology.cechHypercohomologyAugmentation (restrictIntCochainComplexPresheaf L) n) :=
  Topology.isIso_cechHypercohomologyAugmentation _ n fun W ↦ by
    have := quasiIso_cechTotalComplexAugmentation_restrictIntCochainComplexPresheaf L W.opens
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, W.mem_opens x⟩)
    infer_instance

/-- **Singular cohomology with values in a local system is Čech hypercohomology.** The
singular cohomology `H^n(Y; L)` of any space `Y` with values in a local system `L` is
isomorphic to the Čech hypercohomology in degree `n` of the presheaf of `ℤ`-indexed cochain
complexes `V ↦ C^•(V; L|V)`, through Tau Ceti's comparison
`TauCeti.Topology.cechHypercohomologyAugmentation`. -/
def cohomologyIsoCechHypercohomology (n : ℕ) :
    cohomology L n ≅
      (Topology.cechHypercohomology Y (ModuleCat.{u} R) n).obj
        (restrictIntCochainComplexPresheaf L) :=
  have := isIso_cechHypercohomologyAugmentation_restrictIntCochainComplexPresheaf L n
  (restrictIntCochainComplexPresheafTopHomologyIso L n).symm ≪≫
    asIso (Topology.cechHypercohomologyAugmentation (restrictIntCochainComplexPresheaf L) n)

lemma cohomologyIsoCechHypercohomology_hom (n : ℕ) :
    (cohomologyIsoCechHypercohomology L n).hom =
      (restrictIntCochainComplexPresheafTopHomologyIso L n).inv ≫
        Topology.cechHypercohomologyAugmentation (restrictIntCochainComplexPresheaf L) n :=
  (rfl)

/-- The isomorphism `cohomologyIsoCechHypercohomology` is natural in the local system: it takes
the change of coefficients `cohomologyCoefficientMap η` to the map of Čech hypercohomology given
by `restrictIntCochainComplexPresheafMap η`. -/
@[reassoc]
lemma cohomologyIsoCechHypercohomology_hom_naturality
    {K : LocalCoefficientSystem.{u, u, u} R Y} (η : L ⟶ K) (n : ℕ) :
    cohomologyCoefficientMap η n ≫ (cohomologyIsoCechHypercohomology K n).hom =
      (cohomologyIsoCechHypercohomology L n).hom ≫
        (Topology.cechHypercohomology Y (ModuleCat.{u} R) n).map
          (restrictIntCochainComplexPresheafMap η) := by
  have h : cohomologyCoefficientMap η n ≫
      (restrictIntCochainComplexPresheafTopHomologyIso K n).inv =
      (restrictIntCochainComplexPresheafTopHomologyIso L n).inv ≫
        HomologicalComplex.homologyMap ((restrictIntCochainComplexPresheafMap η).app (op ⊤)) n := by
    rw [Iso.eq_inv_comp, ← restrictIntCochainComplexPresheafTopHomologyIso_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [cohomologyIsoCechHypercohomology_hom, cohomologyIsoCechHypercohomology_hom,
    Category.assoc, Topology.cechHypercohomologyAugmentation_naturality, reassoc_of% h]

end Hypercohomology

end TauCeti.LocalCoefficientSystem
