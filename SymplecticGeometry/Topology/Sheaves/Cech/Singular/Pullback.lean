/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Comparison
public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Functoriality
public import TauCeti.Topology.Sheaves.Cech.Functoriality
import SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.FunctorMap

/-!
# The Čech–singular comparison commutes with pullback

Let `f : X ⟶ Y` be a continuous map, `L` a local system of `k`-modules on `Y` and `U` a family of
opens of `Y`. This file shows that the chain map
`TauCeti.LocalCoefficientSystem.cechFlatSectionsToCechSingularTotal`, from the Čech complex of the
sheaf of flat sections to the total complex of the twisted Čech–singular double complex, commutes
with pullback along `f`. On the Čech side, pullback is Tau Ceti's
`TopCat.Hom.cechComplexPullback` for the morphism of sheaves of flat sections
`TauCeti.LocalCoefficientSystem.flatSectionsPullbackMap f`, to the family of preimages
`fun i ↦ (Opens.map f).obj (U i)`; on the singular side it is
`TauCeti.LocalCoefficientSystem.cechSingularTotalPullback`. Both composites send a flat section `s`
of `L` over the intersection of a tuple of members of `U` to the singular `0`-cochain
`σ ↦ s (f (σ 0))` over the intersection of their preimages, in bidegree `(p, 0)`.

From this square it deduces that the isomorphism `TauCeti.LocalCoefficientSystem.cechSingularIso`
from the Čech cohomology of flat sections to singular cohomology with local coefficients is
natural in the space, for paracompact normal, locally contractible `X` and `Y`.

## Main results

* `TauCeti.LocalCoefficientSystem.cechComplexPullback_comp_cechFlatSectionsToCechSingularTotal`:
  the square of chain maps commutes. The proof compares the two sides on each tuple, through
  `cechFlatSectionsToCechSingularTotal_f`, and reduces the comparison to the naturality of the
  inclusion of flat sections into `0`-cochains,
  `flatSectionsToRestrictCochainsZero_app_comp_restrictCochainComplexPullback_f`.
* `TauCeti.LocalCoefficientSystem.cechCohomologyPullback_comp_cechSingularIso_hom`:
  `cechSingularIso` takes Tau Ceti's pullback of Čech cohomology `TopCat.Hom.cechCohomologyPullback`
  along `f`, for `flatSectionsPullbackMap f`, to the pullback `cohomologyPullback f L n` of
  singular cohomology. By `cechCohomology_obj_hom_ext` it is checked after `toCechCohomology` of
  each small open cover `U` of `Y`. There both sides are composed with the map on cohomology of
  the augmentation `cechSingularAugmentation` of the preimage cover, an isomorphism by
  `quasiIso_cechSingularAugmentation`; then
  `toCechCohomology_app_comp_cechSingularIso_hom_comp_homologyMap_cechSingularAugmentation` on
  both covers, `TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback` and
  `cochainComplexPullback_comp_cechSingularAugmentation` turn the two sides into the maps on
  cohomology of the two composites of the square above.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H (cohomology with
  local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory TauCeti.TopCat

universe u

namespace TauCeti.LocalCoefficientSystem

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} k Y)
  {ι : Type u} (U : ι → Opens Y)

/-- The component of `cechFlatSectionsToCechSingularTotal_f` on the factor of the tuple `a` in
bidegree `(p, 0)`: the factor of `a` of the Čech cochain, sent to the `0`-cochains of the
categorical product of the selected members, read on their intersection. -/
private lemma cechFlatSectionsToCechSingularTotal_f_aux_π (p : ℕ) (a : Fin (p + 1) → ι) :
    ((cechComplexFunctor U).map (flatSectionsToRestrictCochainsZero L)).f p ≫
        ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℕ) 0)).inv.app (restrictCochainComplexPresheaf L)).f p ≫
        ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p).f 0 ≫
        (cechSingularBicomplexπ L U p a).f 0 =
      Pi.π _ a ≫ (flatSectionsToRestrictCochainsZero L).app (op (∏ᶜ fun j ↦ U (a j))) ≫
        (eqToHom (congrArg L.restrictCochainComplex
          (coe_piObj_eq_openCoverTupleIntersection U a))).f 0 := by
  have h₁ : ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p).f 0 ≫
      (cechSingularBicomplexπ L U p a).f 0 =
        (Pi.π _ a : ((cechComplexFunctor U).obj (restrictCochainComplexPresheaf L)).X p ⟶ _).f 0 ≫
          (eqToHom (congrArg L.restrictCochainComplex
            (coe_piObj_eq_openCoverTupleIntersection U a))).f 0 := by
    rw [← HomologicalComplex.comp_f, cechComplexRestrictCochainComplexPresheafIso_hom_f_π,
      cechXIso_hom_π_assoc]
    exact HomologicalComplex.comp_f _ _ _
  rw [h₁]
  exact (_ ≫= cechComplexFunctorMapIso_inv_app_f_comp_map_π_assoc U _ _ p a _).trans
    (cechComplexFunctor_map_f_π_assoc U _ (flatSectionsToRestrictCochainsZero L) p a _)

/-- On one tuple `b`, pullback of flat sections along `f` followed by their inclusion into the
`0`-cochains over the intersection of the preimages is the inclusion into the `0`-cochains over
the intersection of the members of `U` followed by `restrictCochainComplexPullback`, up to the
identifications `coe_piObj_eq_openCoverTupleIntersection` of the categorical products with the
intersections. -/
private lemma flatSectionsPullbackMap_comp_flatSectionsToRestrictCochainsZero_π {X : TopCat.{u}}
    (f : X ⟶ Y) {p : ℕ} (b : Fin (p + 1) → ι) :
    (L.flatSectionsPullbackMap f).hom.app (op (∏ᶜ fun j ↦ U (b j))) ≫
        ((pullback f.hom).obj L).flatSectionsSheaf.presheaf.map
          (inv (piComparison (Opens.map f) fun j ↦ U (b j))).op ≫
        (flatSectionsToRestrictCochainsZero ((pullback f.hom).obj L)).app
          (op (∏ᶜ fun j ↦ (Opens.map f).obj (U (b j)))) ≫
        (eqToHom (congrArg ((pullback f.hom).obj L).restrictCochainComplex
          (coe_piObj_eq_openCoverTupleIntersection (fun i ↦ (Opens.map f).obj (U i)) b))).f 0 =
      (flatSectionsToRestrictCochainsZero L).app (op (∏ᶜ fun j ↦ U (b j))) ≫
        (eqToHom (congrArg L.restrictCochainComplex
          (coe_piObj_eq_openCoverTupleIntersection U b))).f 0 ≫
        (restrictCochainComplexPullback L f
          (openCoverTupleIntersection_subset_preimage_of_le (U := U) (f := f) (r := id)
            (fun _ ↦ le_rfl) b)).f 0 := by
  have hle : (∏ᶜ fun j ↦ (Opens.map f).obj (U (b j))) ≤
      (Opens.map f).obj (∏ᶜ fun j ↦ U (b j)) := (inv (piComparison (Opens.map f) _)).le
  have h₁ := flatSectionsToRestrictCochainsZero_app_comp_restrictCochainComplexPullback_f_assoc
    L f _ _ hle ((eqToHom (congrArg ((pullback f.hom).obj L).restrictCochainComplex
      (coe_piObj_eq_openCoverTupleIntersection (fun i ↦ (Opens.map f).obj (U i)) b))).f 0)
  have h₂ := congrArg (fun φ ↦ φ.f 0) (restrictCochainComplexPullback_comp_eqToHom L f
    (coe_piObj_eq_openCoverTupleIntersection U b)
    (coe_piObj_eq_openCoverTupleIntersection (fun i ↦ (Opens.map f).obj (U i)) b)
    (fun _ hx ↦ hle hx)
    (openCoverTupleIntersection_subset_preimage_of_le (U := U) (f := f) (r := id)
      (fun _ ↦ le_rfl) b))
  simp only [HomologicalComplex.comp_f] at h₂
  -- `inv (piComparison _ _)` and `homOfLE hle` are morphisms of the poset `Opens X`, so they
  -- agree, and the sheaf of flat sections of the pullback is read through the pushforward
  exact ((_ ≫= h₂).symm.trans h₁).symm

/-- The square of `cechComplexPullback_comp_cechFlatSectionsToCechSingularTotal` in bidegree
`(p, 0)`: pulling a Čech `p`-cochain of flat sections back along `f` and then reading it as a
`0`-cochain on each intersection of preimages agrees with reading it as a `0`-cochain on each
intersection of members of `U` and then pulling the singular cochains back along `f`. -/
private lemma cechComplexPullback_comp_cechFlatSectionsToCechSingularTotal_f_aux
    {X : TopCat.{u}} (f : X ⟶ Y) (p : ℕ) :
    (TopCat.Hom.cechComplexPullback f U (L.flatSectionsPullbackMap f).hom).f p ≫
        ((cechComplexFunctor (fun i ↦ (Opens.map f).obj (U i))).map
          (flatSectionsToRestrictCochainsZero ((pullback f.hom).obj L))).f p ≫
        ((cechComplexFunctorMapIso (fun i ↦ (Opens.map f).obj (U i))
          (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) 0)).inv.app
            (restrictCochainComplexPresheaf ((pullback f.hom).obj L))).f p ≫
        ((cechComplexRestrictCochainComplexPresheafIso ((pullback f.hom).obj L)
          (fun i ↦ (Opens.map f).obj (U i))).hom.f p).f 0 =
      ((cechComplexFunctor U).map (flatSectionsToRestrictCochainsZero L)).f p ≫
        ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℕ) 0)).inv.app (restrictCochainComplexPresheaf L)).f p ≫
        ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p).f 0 ≫
        ((cechSingularBicomplexPullback L U (fun i ↦ (Opens.map f).obj (U i)) f id
          (fun _ ↦ le_rfl)).f p).f 0 := by
  refine cechSingularBicomplex_X_X_hom_ext _ _ fun b ↦ ?_
  simp only [Category.assoc]
  rw [cechFlatSectionsToCechSingularTotal_f_aux_π, ← HomologicalComplex.comp_f,
    cechSingularBicomplexPullback_π, HomologicalComplex.comp_f,
    reassoc_of% cechFlatSectionsToCechSingularTotal_f_aux_π]
  refine (Category.assoc _ _ _).symm.trans (((TopCat.Hom.cechComplexPullback_f_π f U
    (L.flatSectionsPullbackMap f).hom p b) =≫ _).trans ?_)
  -- the projections of the Čech terms agree with `Pi.π` only up to unfolding, so the steps are
  -- composed as terms
  exact (Category.assoc _ _ _).trans ((_ ≫= Category.assoc _ _ _).trans
    ((_ ≫= flatSectionsPullbackMap_comp_flatSectionsToRestrictCochainsZero_π L U f b).trans
      ((Category.assoc _ _ _).trans (_ ≫= Category.assoc _ _ _)).symm))

/-- **The Čech–singular chain map commutes with pullback.** For a continuous map `f : X ⟶ Y`,
pulling a Čech cochain of flat sections of `L` on `U` back along `f` to the family of preimages
(Tau Ceti's `TopCat.Hom.cechComplexPullback` for `flatSectionsPullbackMap f`) and then including
it into the total complex for the pullback of `L` is the same as including it into
`cechSingularTotal L U` and then pulling the singular cochains back along `f`
(`cechSingularTotalPullback`). -/
@[reassoc]
theorem cechComplexPullback_comp_cechFlatSectionsToCechSingularTotal {X : TopCat.{u}}
    (f : X ⟶ Y) :
    TopCat.Hom.cechComplexPullback f U (L.flatSectionsPullbackMap f).hom ≫
        cechFlatSectionsToCechSingularTotal ((pullback f.hom).obj L)
          (fun i ↦ (Opens.map f).obj (U i)) =
      cechFlatSectionsToCechSingularTotal L U ≫
        cechSingularTotalPullback L U (fun i ↦ (Opens.map f).obj (U i)) f id
          (fun _ ↦ le_rfl) := by
  ext p : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, cechFlatSectionsToCechSingularTotal_f,
    cechFlatSectionsToCechSingularTotal_f]
  simp only [Category.assoc, ιTotal_cechSingularTotalPullback]
  have key := cechComplexPullback_comp_cechFlatSectionsToCechSingularTotal_f_aux L U f p
  simp only [← Category.assoc] at key ⊢
  exact key =≫ _

section Naturality

variable {X : TopCat.{u}} [ParacompactSpace X] [NormalSpace X] [ParacompactSpace Y] [NormalSpace Y]

/-- `cechCohomologyPullback_comp_cechSingularIso_hom` after the structure map `toCechCohomology`
of one `u`-small open cover `U` of `Y`. Both sides are compared after the map on cohomology of the
augmentation of the preimage cover, which is an isomorphism: there they become the maps on
cohomology of the two composites of
`cechComplexPullback_comp_cechFlatSectionsToCechSingularTotal`. -/
private lemma toCechCohomology_app_comp_cechCohomologyPullback_comp_cechSingularIso_hom
    (f : X ⟶ Y) (hX : LocallyContractibleSpace X) (hY : LocallyContractibleSpace Y) (n : ℕ)
    (hU : IsOpenCover U) :
    (Topology.toCechCohomology (ModuleCat.{u} k) n U hU).app L.flatSectionsSheaf.presheaf ≫
        f.cechCohomologyPullback n (L.flatSectionsPullbackMap f).hom ≫
        (cechSingularIso ((pullback f.hom).obj L) hX n).hom =
      (Topology.toCechCohomology (ModuleCat.{u} k) n U hU).app L.flatSectionsSheaf.presheaf ≫
        (cechSingularIso L hY n).hom ≫ cohomologyPullback f L n := by
  have := quasiIso_cechSingularAugmentation ((pullback f.hom).obj L)
    (fun i ↦ (Opens.map f).obj (U i)) (hU.comap f.hom).iSup_set_eq_univ
  rw [← cancel_mono (HomologicalComplex.homologyMap (cechSingularAugmentation
      ((pullback f.hom).obj L) (fun i ↦ (Opens.map f).obj (U i))) n)]
  simp only [Category.assoc]
  -- The steps are composed as terms: the type of `flatSectionsPullbackMap f` is a pushforward of
  -- sheaves, `cechComplexPullback` expects one of presheaves, and the preimage cover appears both
  -- through `Opens.map` and through `Opens.comap`; these agree only up to unfolding, so `rw`
  -- cannot abstract the motive.
  refine (_root_.TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback_assoc f n
    (L.flatSectionsPullbackMap f).hom U hU _).trans ?_
  refine (HomologicalComplex.homologyMap
    (TopCat.Hom.cechComplexPullback f U (L.flatSectionsPullbackMap f).hom) n ≫=
      toCechCohomology_app_comp_cechSingularIso_hom_comp_homologyMap_cechSingularAugmentation
        ((pullback f.hom).obj L) _ hX (hU.comap f.hom) n).trans
    (((HomologicalComplex.homologyMap_comp _ _ n).symm.trans (congrArg
      (HomologicalComplex.homologyMap · n)
        (cechComplexPullback_comp_cechFlatSectionsToCechSingularTotal L U f))).trans ?_)
  rw [cohomologyPullback_eq, ← HomologicalComplex.homologyMap_comp]
  refine Eq.trans ?_ (_ ≫= _ ≫= congrArg (HomologicalComplex.homologyMap · n)
    (cochainComplexPullback_comp_cechSingularAugmentation L U _ f id (fun _ ↦ le_rfl))).symm
  exact (HomologicalComplex.homologyMap_comp _ _ n).trans
    ((toCechCohomology_app_comp_cechSingularIso_hom_comp_homologyMap_cechSingularAugmentation_assoc
      L U hY hU n _).symm.trans (_ ≫= _ ≫= (HomologicalComplex.homologyMap_comp _ _ n).symm))

/-- **`cechSingularIso` is natural in the space.** Let `f : X ⟶ Y` be a continuous map of
paracompact normal (for instance paracompact Hausdorff), locally contractible spaces and `L` a
local system of `k`-modules on `Y`. Then `cechSingularIso` takes Tau Ceti's pullback of Čech
cohomology along `f`, for the morphism of sheaves of flat sections `flatSectionsPullbackMap f`, to
the pullback `cohomologyPullback f L n` of singular cohomology with coefficients in `L`. -/
@[reassoc]
theorem cechCohomologyPullback_comp_cechSingularIso_hom (f : X ⟶ Y)
    (hX : LocallyContractibleSpace X) (hY : LocallyContractibleSpace Y) (n : ℕ) :
    f.cechCohomologyPullback n (L.flatSectionsPullbackMap f).hom ≫
        (cechSingularIso ((pullback f.hom).obj L) hX n).hom =
      (cechSingularIso L hY n).hom ≫ cohomologyPullback f L n :=
  cechCohomology_obj_hom_ext fun V ↦ by
    -- the structure map of a point-neighbourhood cover is `toCechCohomology` of its family of
    -- opens only up to unfolding the colimit diagram
    rw [← Topology.toCechCohomology_opens _ n V]
    exact toCechCohomology_app_comp_cechCohomologyPullback_comp_cechSingularIso_hom L V.opens f hX
      hY n V.isOpenCover

end Naturality

end TauCeti.LocalCoefficientSystem
