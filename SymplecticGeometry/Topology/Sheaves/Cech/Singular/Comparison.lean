/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.FlatSections
public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Hypercohomology
import SymplecticGeometry.Topology.Sheaves.Cech.HypercohomologyAugmentation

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
  have hU' : ⋃ i, (U i : Set Y) = Set.univ := by
    simpa [IsOpenCover, ← SetLike.coe_set_eq] using hU
  have := quasiIso_cechTotalComplexAugmentation_restrictIntCochainComplexPresheaf L U hU'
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
