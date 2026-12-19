/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.FlatSections
public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Hypercohomology
import SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.FunctorMap
import SymplecticGeometry.Topology.Sheaves.Cech.Hypercohomology.Augmentation

/-!
# Čech cohomology of flat sections and singular cohomology with local coefficients

Let `Y` be a paracompact normal (for instance paracompact Hausdorff), locally contractible space
and `L` a local system of `k`-modules on `Y`. This file defines the isomorphism
`TauCeti.LocalCoefficientSystem.cechSingularIso L hY n` from the Čech cohomology in degree `n` of
the sheaf of flat sections of `L` to the singular cohomology `H^n(Y; L)`. Both sides are the Čech
hypercohomology in degree `n` of the presheaf of cochain complexes `V ↦ C^•(V; L|V)`: the first by
`TauCeti.LocalCoefficientSystem.cechHypercohomologyIsoCechCohomologyFlatSections`, which uses that
`Y` is locally contractible, and the second by
`TauCeti.LocalCoefficientSystem.cohomologyIsoCechHypercohomology`, which holds on every space.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cechSingularIso L hY n`: the composite of the inverses of these
  two isomorphisms.
* `TauCeti.LocalCoefficientSystem.flatSectionsToRestrictCochainsZero L`: the inclusion of the flat
  sections of `L` over each open `V` into the singular `0`-cochains of `V`, as a morphism of
  presheaves.
* `TauCeti.LocalCoefficientSystem.cechFlatSectionsToCechSingularTotal L U`: for a family `U` of
  opens, the chain map from the Čech complex of the flat sections on `U` to the total complex
  `cechSingularTotal L U`, which includes the flat sections over each intersection into its
  singular `0`-cochains. It is the preimage, under Mathlib's fully faithful extension from `ℕ` to
  `ℤ` (`ComplexShape.Embedding.fullyFaithfulExtendFunctor`), of the map that
  `TauCeti.Topology.cechComplexHomologyZeroToCechTotalComplex` gives for the cochain presheaf.

## Main results

* `TauCeti.LocalCoefficientSystem.cechSingularIso_hom` and
  `TauCeti.LocalCoefficientSystem.cechSingularIso_inv`: the two directions as composites.
* `TauCeti.LocalCoefficientSystem.cechSingularIso_hom_naturality`: the isomorphism is natural in
  the local system; it takes the map of Čech cohomology given by the morphism of sheaves of flat
  sections `flatSectionsMap η` to the change of coefficients `cohomologyCoefficientMap η n`.
* `extendMap_cechFlatSectionsToCechSingularTotal` and
  `extendXIso_inv_comp_extendMap_cechFlatSectionsToCechSingularTotal_f`, in the namespace
  `TauCeti.LocalCoefficientSystem`: the chain map over `ℤ`, and its component in each Čech degree.
* `TauCeti.LocalCoefficientSystem.cechFlatSectionsToCechSingularTotal_f`: the component of the
  chain map in Čech degree `p` itself, without the extension to `ℤ`: the Čech map of
  `flatSectionsToRestrictCochainsZero L`, followed by the change of coefficients for evaluation in
  degree `0` (`TauCeti.CategoryTheory.cechComplexFunctorMapIso`), the comparison
  `cechComplexRestrictCochainComplexPresheafIso L U` and the inclusion of the bidegree `(p, 0)`
  term into `cechSingularTotal L U`. The step on coefficients uses the behaviour of the
  coefficient comparison under composition and natural transformations of functors, from
  `SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.FunctorMap`.
* `toCechCohomology_app_comp_cechSingularIso_hom_comp_homologyMap_cechSingularAugmentation`, in
  the namespace `TauCeti.LocalCoefficientSystem`: for a `u`-small open cover `U`, a Čech class on
  `U`, sent to the Čech cohomology of `Y`, then by `cechSingularIso` and then by the augmentation
  `cechSingularAugmentation L U`, is the class of its image under the chain map. The proof
  combines the description of
  `TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero` on one cover with
  `restrictIntCochainComplexPresheafObjTopIso_inv_comp_cechTotalComplexAugmentation_comp` and
  `TauCeti.Topology.homologyMap_cechTotalComplexAugmentation_comp_toCechHypercohomology_app`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H (cohomology with
  local coefficients).
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §8, for the
  analogous comparison of Čech and de Rham cohomology through a double complex.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti.CategoryTheory

universe u

namespace TauCeti.LocalCoefficientSystem

section ChainMap

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} k Y)
  {ι : Type u} (U : ι → Opens Y)

/-- The chain map from the Čech complex on `U` of the sheaf of flat sections of `L` to the total
complex `cechSingularTotal L U`. In Čech degree `p`, on the factor of each tuple, it includes the
flat sections over the intersection into its singular `0`-cochains with values in `L`, in
bidegree `(p, 0)`. It is defined through the extension to `ℤ`, which is fully faithful: there it
is the Čech map of `restrictIntCochainComplexPresheafHomologyZeroIso L`, followed by
`TauCeti.Topology.cechComplexHomologyZeroToCechTotalComplex` for the presheaf of cochains
`restrictIntCochainComplexPresheaf L` and by `cechTotalComplexRestrictIntCochainComplexPresheafIso`
(`extendMap_cechFlatSectionsToCechSingularTotal`). -/
def cechFlatSectionsToCechSingularTotal :
    (cechComplexFunctor U).obj L.flatSectionsSheaf.presheaf ⟶ cechSingularTotal L U :=
  (ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor (ModuleCat.{u} k)).preimage
    (HomologicalComplex.extendMap ((cechComplexFunctor U).map
        (restrictIntCochainComplexPresheafHomologyZeroIso L).inv) ComplexShape.embeddingUpNat ≫
      Topology.cechComplexHomologyZeroToCechTotalComplex (restrictIntCochainComplexPresheaf L) U ≫
      (cechTotalComplexRestrictIntCochainComplexPresheafIso L U).hom)

/-- The extension to `ℤ` of `cechFlatSectionsToCechSingularTotal L U` is the Čech map of
`restrictIntCochainComplexPresheafHomologyZeroIso L`, followed by
`TauCeti.Topology.cechComplexHomologyZeroToCechTotalComplex` and by
`cechTotalComplexRestrictIntCochainComplexPresheafIso L U`. -/
lemma extendMap_cechFlatSectionsToCechSingularTotal :
    HomologicalComplex.extendMap (cechFlatSectionsToCechSingularTotal L U)
        ComplexShape.embeddingUpNat =
      HomologicalComplex.extendMap ((cechComplexFunctor U).map
          (restrictIntCochainComplexPresheafHomologyZeroIso L).inv) ComplexShape.embeddingUpNat ≫
        Topology.cechComplexHomologyZeroToCechTotalComplex (restrictIntCochainComplexPresheaf L) U ≫
        (cechTotalComplexRestrictIntCochainComplexPresheafIso L U).hom :=
  (ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor (ModuleCat.{u} k)).map_preimage _

/-- The component in Čech degree `p` of `cechFlatSectionsToCechSingularTotal L U`, extended to
`ℤ`: the Čech map of `restrictIntCochainComplexPresheafHomologyZeroIso L`, then that of the
inclusion `TauCeti.Topology.homologyZeroToEvalZero` of `H^0` into the cochains of degree `0`,
then the inclusion of the bidegree `(p, 0)` term into Tau Ceti's total Čech complex of
`restrictIntCochainComplexPresheaf L`, and last the isomorphism
`cechTotalComplexRestrictIntCochainComplexPresheafIso`. -/
lemma extendXIso_inv_comp_extendMap_cechFlatSectionsToCechSingularTotal_f (p : ℕ) :
    (((cechComplexFunctor U).obj L.flatSectionsSheaf.presheaf).extendXIso
        ComplexShape.embeddingUpNat (i := p) rfl).inv ≫
        (HomologicalComplex.extendMap (cechFlatSectionsToCechSingularTotal L U)
          ComplexShape.embeddingUpNat).f p =
      ((cechComplexFunctor U).map (restrictIntCochainComplexPresheafHomologyZeroIso L).inv).f p ≫
        ((cechComplexFunctor U).map
          (Topology.homologyZeroToEvalZero (restrictIntCochainComplexPresheaf L))).f p ≫
        ((cechComplexFunctorMapIso U (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0)).inv.app
          (restrictIntCochainComplexPresheaf L)).f p ≫
        (((cechComplexFunctor U).obj (restrictIntCochainComplexPresheaf L)).extendXIso
          ComplexShape.embeddingUpNat (i := p) rfl).inv.f 0 ≫
        HomologicalComplex₂.ιTotal
          (((cechComplexFunctor U).obj (restrictIntCochainComplexPresheaf L)).extend
            ComplexShape.embeddingUpNat) (ComplexShape.up ℤ) p 0 p (by simp) ≫
        (cechTotalComplexRestrictIntCochainComplexPresheafIso L U).hom.f p := by
  rw [extendMap_cechFlatSectionsToCechSingularTotal, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ _ (i := p) (i' := (p : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% Topology.extendXIso_inv_comp_cechComplexHomologyZeroToCechTotalComplex_f]

/-- The inclusion of the flat sections of `L` over each open `V` into the singular `0`-cochains of
`V` with values in `L|V`, as a morphism of presheaves: the identification of the flat sections
with `H^0` of the extension to `ℤ` of the cochain complex of `V`
(`restrictIntCochainComplexPresheafHomologyZeroIso L`), followed by the inclusion of `H^0` into the
cochains of degree `0` (`TauCeti.Topology.homologyZeroToEvalZero`) and by the identification of the
degree `0` term of the extension with that of the complex (Mathlib's
`ComplexShape.Embedding.extendFunctorCompEvalIso`). -/
def flatSectionsToRestrictCochainsZero :
    L.flatSectionsSheaf.presheaf ⟶
      restrictCochainComplexPresheaf L ⋙ HomologicalComplex.eval _ (ComplexShape.up ℕ) 0 :=
  (restrictIntCochainComplexPresheafHomologyZeroIso L).inv ≫
    Topology.homologyZeroToEvalZero (restrictIntCochainComplexPresheaf L) ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (restrictCochainComplexPresheaf L)
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0) (i' := 0)
        rfl).hom

/-- On an open `V`, `flatSectionsToRestrictCochainsZero L` is the inverse of
`restrictIntCochainComplexPresheafHomologyZeroIso L`, then the inclusion
`CochainComplex.homologyToX` of `H^0` into the degree `0` term of the extended complex, then
`HomologicalComplex.extendXIso` in degree `0`. -/
lemma flatSectionsToRestrictCochainsZero_app (V : (Opens Y)ᵒᵖ) :
    (flatSectionsToRestrictCochainsZero L).app V =
      (restrictIntCochainComplexPresheafHomologyZeroIso L).inv.app V ≫
        ((restrictIntCochainComplexPresheaf L).obj V).homologyToX 0 ≫
        ((L.restrictCochainComplex (V.unop : Set Y)).extendXIso ComplexShape.embeddingUpNat
          (i := 0) rfl).hom := by
  simp only [flatSectionsToRestrictCochainsZero, NatTrans.comp_app,
    Topology.homologyZeroToEvalZero_app]
  -- the associator is the identity, and the components of `extendFunctorCompEvalIso` are the
  -- isomorphisms `extendXIso`
  rfl

/-- The step on coefficients of `cechFlatSectionsToCechSingularTotal_f`: for a presheaf `P` of
`ℕ`-indexed cochain complexes, the change of coefficients for evaluation in degree `0` of the
extension of `P` to `ℤ`, then that for the extension, in degree `0`, is the Čech map of the
identification of the degree `0` terms, followed by the change of coefficients for evaluation in
degree `0` of `P`. -/
private lemma cechComplexFunctorMapIso_inv_app_f_comp_extend_eval_zero
    (P : (Opens Y)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} k) ℕ) (p : ℕ) :
    ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ)
        0)).inv.app (P ⋙ ComplexShape.embeddingUpNat.extendFunctor _)).f p ≫
      (((cechComplexFunctorMapIso U (ComplexShape.embeddingUpNat.extendFunctor
          (ModuleCat.{u} k))).app P).inv.f p).f 0 ≫
      ((((cechComplexFunctor U).obj P).X p).extendXIso ComplexShape.embeddingUpNat
        (i := 0) rfl).hom =
    ((cechComplexFunctor U).map (Functor.whiskerLeft P
        (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0) (i' := 0)
          rfl).hom)).f p ≫
      ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ)
        0)).inv.app P).f p := by
  have h₁ := cechComplexFunctorMap_app_f_naturality U
    (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0) (i' := 0)
      rfl).hom P p
  have h₂ := cechComplexFunctorMap_comp_app_f U
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} k))
    (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ) 0) P p
  rw [← cancel_mono (((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
      (ComplexShape.up ℕ) 0)).hom.app P).f p),
    ← cancel_epi (((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
      (ComplexShape.up ℤ) 0)).hom.app (P ⋙ ComplexShape.embeddingUpNat.extendFunctor _)).f p)]
  simp only [Category.assoc, ← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f,
    Iso.inv_hom_id_app, Iso.hom_inv_id_app, HomologicalComplex.id_f, Category.id_comp]
  erw [Category.comp_id, HomologicalComplex.comp_f]
  rw [cechComplexFunctorMapIso_hom, cechComplexFunctorMapIso_hom]
  have h₃ : ((((cechComplexFunctor U).obj P).X p).extendXIso ComplexShape.embeddingUpNat
      (i := 0) rfl).hom ≫ ((cechComplexFunctorMap U (HomologicalComplex.eval (ModuleCat.{u} k)
        (ComplexShape.up ℕ) 0)).app P).f p =
      (((cechComplexFunctorMap U (ComplexShape.embeddingUpNat.extendFunctor
        (ModuleCat.{u} k))).app P).f p).f 0 ≫
      ((cechComplexFunctorMap U (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ)
        0)).app (P ⋙ ComplexShape.embeddingUpNat.extendFunctor _)).f p ≫
      ((cechComplexFunctor U).map (Functor.whiskerLeft P
        (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0) (i' := 0)
          rfl).hom)).f p :=
    -- the components of `extendFunctorCompEvalIso` are the isomorphisms `extendXIso`
    h₁.trans (by rw [h₂, Category.assoc]; rfl)
  erw [h₃, ← HomologicalComplex.comp_f_assoc]
  rw [← cechComplexFunctorMapIso_hom, ← Iso.app_hom, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f]
  exact Category.id_comp _

/-- **The chain map `cechFlatSectionsToCechSingularTotal` on the factors.** In Čech degree `p`,
`cechFlatSectionsToCechSingularTotal L U` is the Čech map of the inclusion
`flatSectionsToRestrictCochainsZero L` of the flat sections into the singular `0`-cochains,
followed by the change of coefficients `TauCeti.CategoryTheory.cechComplexFunctorMapIso` for
evaluation in degree `0`, by the component of `cechComplexRestrictCochainComplexPresheafIso L U`,
which goes from the categorical products of the members of `U` to their intersections, and by the
inclusion of the bidegree `(p, 0)` term of `cechSingularBicomplex L U` into its total complex. -/
lemma cechFlatSectionsToCechSingularTotal_f (p : ℕ) :
    (cechFlatSectionsToCechSingularTotal L U).f p =
      ((cechComplexFunctor U).map (flatSectionsToRestrictCochainsZero L)).f p ≫
        ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℕ) 0)).inv.app (restrictCochainComplexPresheaf L)).f p ≫
        ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p).f 0 ≫
        (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p 0 p (by simp) := by
  have h := HomologicalComplex.extendMap_f (cechFlatSectionsToCechSingularTotal L U)
    ComplexShape.embeddingUpNat (i := p) (i' := (p : ℤ)) rfl
  replace h : (cechFlatSectionsToCechSingularTotal L U).f p =
      (((cechComplexFunctor U).obj L.flatSectionsSheaf.presheaf).extendXIso
        ComplexShape.embeddingUpNat (i := p) rfl).inv ≫
        (HomologicalComplex.extendMap (cechFlatSectionsToCechSingularTotal L U)
          ComplexShape.embeddingUpNat).f p ≫
        ((cechSingularTotal L U).extendXIso ComplexShape.embeddingUpNat (i := p) rfl).hom := by
    rw [h]; simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h, reassoc_of% extendXIso_inv_comp_extendMap_cechFlatSectionsToCechSingularTotal_f]
  rw [flatSectionsToRestrictCochainsZero, Functor.map_comp, Functor.map_comp,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc]
  congr 2
  rw [cechTotalComplexRestrictIntCochainComplexPresheafIso_hom]
  -- `erw`: the extension of the columns and then of the rows of `cechSingularBicomplex L U` is
  -- `HomologicalComplex₂.extendFunctor` of it only after unfolding
  erw [HomologicalComplex.comp_f, Category.assoc, HomologicalComplex₂.ιTotal_map_assoc]
  rw [HomologicalComplex.extendMap_f _ _ (i := p) (i' := (p : ℤ)) rfl]
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp]
  erw [HomologicalComplex₂.ιTotal_totalExtendIso_inv_f_assoc
    ComplexShape.areTotalCompatible_embeddingUpNat _ (n := p) rfl p 0 rfl rfl]
  simp only [one_smul, HomologicalComplex₂.extendFunctorObjXXIso_hom,
    cechComplexRestrictIntCochainComplexPresheafIso_hom_f, HomologicalComplex.comp_f]
  rw [HomologicalComplex.extendMap_f _ _ (i := 0) (i' := 0) rfl]
  repeat erw [Category.assoc]
  erw [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp]
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  erw [reassoc_of% cechComplexFunctorMapIso_inv_app_f_comp_extend_eval_zero U
    (restrictCochainComplexPresheaf L) p]
  -- the associator is the identity
  congr 4

/-- The step on total complexes of
`toCechCohomology_app_comp_cechSingularIso_hom_comp_homologyMap_cechSingularAugmentation`: on the
total Čech cohomology of a `u`-small open cover `U`, the map `toCechHypercohomology` of `U`, the
inverse of `cohomologyIsoCechHypercohomology` and the map induced by `cechSingularAugmentation L U`
compose to the map induced by `cechTotalComplexRestrictIntCochainComplexPresheafIso L U`, once the
cohomology of the extension to `ℤ` is identified with that of `cechSingularTotal L U`. -/
private lemma toCechHypercohomology_app_comp_cohomologyIsoCechHypercohomology_inv_comp
    (hU : IsOpenCover U) (n : ℕ) :
    (Topology.toCechHypercohomology (ModuleCat.{u} k) n U hU).app
        (restrictIntCochainComplexPresheaf L) ≫
        (cohomologyIsoCechHypercohomology L n).inv ≫
        HomologicalComplex.homologyMap (cechSingularAugmentation L U) n =
      HomologicalComplex.homologyMap (cechTotalComplexRestrictIntCochainComplexPresheafIso L U).hom
          n ≫
        ((cechSingularTotal L U).extendHomologyIso ComplexShape.embeddingUpNat rfl).hom := by
  have := quasiIso_cechTotalComplexAugmentation_restrictIntCochainComplexPresheaf L U
    hU.iSup_set_eq_univ
  have h : Topology.cechHypercohomologyAugmentation (restrictIntCochainComplexPresheaf L) n ≫
      (cohomologyIsoCechHypercohomology L n).inv =
        (restrictIntCochainComplexPresheafTopHomologyIso L n).hom := by
    rw [Iso.comp_inv_eq, cohomologyIsoCechHypercohomology_hom, Iso.hom_inv_id_assoc]
  -- the augmentation along `U` is an isomorphism on cohomology, so it can be cancelled
  rw [← cancel_epi (HomologicalComplex.homologyMap
    ((restrictIntCochainComplexPresheafObjTopIso L).inv ≫
      cechTotalComplexAugmentation U isTerminalTop (restrictIntCochainComplexPresheaf L)) n),
    HomologicalComplex.homologyMap_comp, Category.assoc,
    Topology.homologyMap_cechTotalComplexAugmentation_comp_toCechHypercohomology_app_assoc,
    reassoc_of% h, restrictIntCochainComplexPresheafTopHomologyIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, Iso.inv_hom_id, HomologicalComplex.homologyMap_id,
    Category.id_comp, Category.assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, Category.assoc,
    restrictIntCochainComplexPresheafObjTopIso_inv_comp_cechTotalComplexAugmentation_comp,
    HomologicalComplex.extendHomologyIso_hom_naturality]

end ChainMap

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} k Y)
  [ParacompactSpace Y] [NormalSpace Y]

/-- **Čech cohomology of flat sections is singular cohomology with local coefficients.** On a
paracompact normal, locally contractible space `Y`, for instance a paracompact Hausdorff locally
contractible space, and for a local system `L` of `k`-modules, the Čech cohomology in degree `n`
of the sheaf of flat sections of `L` is isomorphic to the singular cohomology `H^n(Y; L)`. -/
def cechSingularIso (hY : LocallyContractibleSpace Y) (n : ℕ) :
    (Topology.cechCohomology Y (ModuleCat.{u} k) n).obj L.flatSectionsSheaf.presheaf ≅
      cohomology L n :=
  (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).symm ≪≫
    (cohomologyIsoCechHypercohomology L n).symm

lemma cechSingularIso_hom (hY : LocallyContractibleSpace Y) (n : ℕ) :
    (cechSingularIso L hY n).hom =
      (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).inv ≫
        (cohomologyIsoCechHypercohomology L n).inv :=
  (rfl)

lemma cechSingularIso_inv (hY : LocallyContractibleSpace Y) (n : ℕ) :
    (cechSingularIso L hY n).inv =
      (cohomologyIsoCechHypercohomology L n).hom ≫
        (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).hom :=
  (rfl)

/-- The isomorphism `cechSingularIso` is natural in the local system: for a morphism
`η : L ⟶ K` of local systems, it takes the map of Čech cohomology given by the morphism of
sheaves of flat sections to the change of coefficients `cohomologyCoefficientMap η n`. -/
@[reassoc]
lemma cechSingularIso_hom_naturality (hY : LocallyContractibleSpace Y)
    {K : LocalCoefficientSystem.{u, u, u} k Y} (η : L ⟶ K) (n : ℕ) :
    (Topology.cechCohomology Y (ModuleCat.{u} k) n).map (flatSectionsMap η).hom ≫
        (cechSingularIso K hY n).hom =
      (cechSingularIso L hY n).hom ≫ cohomologyCoefficientMap η n := by
  rw [← cancel_epi (cechSingularIso L hY n).inv, Iso.inv_hom_id_assoc, cechSingularIso_inv,
    cechSingularIso_hom, Category.assoc,
    ← cechHypercohomologyIsoCechCohomologyFlatSections_hom_naturality_assoc,
    ← cohomologyIsoCechHypercohomology_hom_naturality_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

section Cover

variable {ι : Type u} (U : ι → Opens Y)

/-- **`cechSingularIso` on one cover.** Let `U` be a `u`-small open cover of a paracompact
normal, locally contractible space `Y`. A class of degree `n` in the Čech cohomology of the sheaf
of flat sections of `L` on `U`, sent by `toCechCohomology` to the Čech cohomology on `Y`, then by
`cechSingularIso` to `H^n(Y; L)`, and then by the augmentation `cechSingularAugmentation L U` to
the cohomology of the total complex `cechSingularTotal L U`, gives the image of the class under
the chain map `cechFlatSectionsToCechSingularTotal L U`. Since that augmentation is a
quasi-isomorphism (`quasiIso_cechSingularAugmentation`), this determines `cechSingularIso` on the
image of the Čech cohomology of `U`. -/
@[reassoc]
theorem toCechCohomology_app_comp_cechSingularIso_hom_comp_homologyMap_cechSingularAugmentation
    (hY : LocallyContractibleSpace Y) (hU : IsOpenCover U) (n : ℕ) :
    (Topology.toCechCohomology (ModuleCat.{u} k) n U hU).app L.flatSectionsSheaf.presheaf ≫
        (cechSingularIso L hY n).hom ≫
        HomologicalComplex.homologyMap (cechSingularAugmentation L U) n =
      HomologicalComplex.homologyMap (cechFlatSectionsToCechSingularTotal L U) n := by
  rw [← cancel_epi (((cechComplexFunctor U).obj L.flatSectionsSheaf.presheaf).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) rfl).hom,
    ← HomologicalComplex.extendHomologyIso_hom_naturality,
    extendMap_cechFlatSectionsToCechSingularTotal, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  dsimp only [ComplexShape.embeddingUpNat_f]
  simp only [Category.assoc]
  rw [← toCechHypercohomology_app_comp_cohomologyIsoCechHypercohomology_inv_comp L U hU,
    cechSingularIso_hom, cechHypercohomologyIsoCechCohomologyFlatSections_inv]
  simp only [Category.assoc]
  open TauCeti.Topology in
  rw [← NatTrans.naturality_assoc, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    ← HomologicalComplex.extendHomologyIso_hom_naturality_assoc,
    ← homologyMap_cechComplexHomologyZeroToCechTotalComplex_comp_toCechHypercohomology_app_assoc]

end Cover

end TauCeti.LocalCoefficientSystem
