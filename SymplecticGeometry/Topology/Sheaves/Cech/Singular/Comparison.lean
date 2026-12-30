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
* `cechComplexFunctor_map_flatSectionsToRestrictCochainsZero_f_comp_cechSingularBicomplexπ`, in
  the namespace `TauCeti.LocalCoefficientSystem`: that component without the inclusion into the
  total complex, on the factor of one tuple `a` in bidegree `(p, 0)`: the factor at `a` of the
  Čech cochain, included into the `0`-cochains over the categorical product of the members
  `U (a j)` and read on their intersection.
* `cochainComplexEval₀_flatSectionsToRestrictCochainsZero_app_apply`, in the namespace
  `TauCeti.LocalCoefficientSystem`: the `0`-cochain given by a flat section `s` takes the value
  `s x` at each point `x`, through
  `TauCeti.LocalCoefficientSystem.flatSectionsToRestrictCochainsZero_app_eq_comp_iCycles`, which
  describes the inclusion through the `0`-cocycles.
* `flatSectionsToRestrictCochainsZero_app_comp_restrictCochainComplexPullback_f`, in the namespace
  `TauCeti.LocalCoefficientSystem`: the inclusion of flat sections into `0`-cochains commutes with
  pullback along a continuous map `f`, from an open `V` to an open contained in its preimage. Both
  sides are compared value by value at the points, by Tau Ceti's `cochainComplex_zero_ext`.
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

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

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

lemma flatSectionsToRestrictCochainsZero_def :
    flatSectionsToRestrictCochainsZero L =
      (restrictIntCochainComplexPresheafHomologyZeroIso L).inv ≫
        Topology.homologyZeroToEvalZero (restrictIntCochainComplexPresheaf L) ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (restrictCochainComplexPresheaf L)
          (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0)
            (i' := 0) rfl).hom :=
  (rfl)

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
  rw [flatSectionsToRestrictCochainsZero_def, NatTrans.comp_app, NatTrans.comp_app,
    Topology.homologyZeroToEvalZero_app]
  -- the last two factors compose as natural transformations of
  -- `restrictCochainComplexPresheaf L ⋙ extendFunctor ⋙ eval` only up to unfolding
  -- `restrictIntCochainComplexPresheaf L`
  exact _ ≫= _ ≫= (NatTrans.comp_app _ _ V).trans (by
    rw [Functor.associator_hom_app, Functor.whiskerLeft_app,
      ComplexShape.Embedding.extendFunctorCompEvalIso_hom_app]
    -- `(restrictCochainComplexPresheaf L).obj V` is `L.restrictCochainComplex V`
    -- (`restrictCochainComplexPresheaf_obj`), which cannot be rewritten inside `extendXIso`
    exact Category.id_comp _)

/-- On an open `V`, `flatSectionsToRestrictCochainsZero L` is the identification
`restrictCohomologyPresheafZeroIso L` of the flat sections over `V` with `H^0(V; L|V)`, followed by
the identification of `H^0` with the `0`-cocycles and by the inclusion of the cocycles into the
`0`-cochains. -/
lemma flatSectionsToRestrictCochainsZero_app_eq_comp_iCycles (V : Opens Y) :
    (flatSectionsToRestrictCochainsZero L).app (op V) =
      (restrictCohomologyPresheafZeroIso L).inv.app (op V) ≫
        (L.restrictCochainComplex (V : Set Y)).isoHomologyπ₀.inv ≫
        (L.restrictCochainComplex (V : Set Y)).iCycles 0 := by
  rw [flatSectionsToRestrictCochainsZero_app, restrictIntCochainComplexPresheafHomologyZeroIso_def,
    Iso.trans_inv, NatTrans.comp_app]
  -- `rw [Category.assoc]` fails here: the objects in the middle agree only up to unfolding
  -- `restrictIntCochainComplexPresheaf L` and the cast of the degree `0 : ℕ` to `ℤ`
  refine (Category.assoc _ _ _).trans (_ ≫= ?_)
  rw [← cancel_epi ((restrictIntCochainComplexPresheafHomologyIso L 0).hom.app (op V)),
    Iso.hom_inv_id_app_assoc, restrictIntCochainComplexPresheafHomologyIso_hom_app]
  exact CochainComplex.homologyToX_extend_comp_extendXIso_hom _

/-- **The value of `flatSectionsToRestrictCochainsZero` at a point.** The singular `0`-cochain
of an open `V` given by a flat section `s` of `L` over `V` takes, on the singular `0`-simplex at a
point `x` of `V`, the value of `s` at `x`. -/
-- Not `@[simp]` or `@[simp↓]`: the element on the left is a cochain of `V` only by unfolding
-- `restrictCochainComplexPresheaf`. As a post lemma it never matches; as a pre-simp lemma it
-- rewrites, but `simp` then cannot close the goal it leaves.
lemma cochainComplexEval₀_flatSectionsToRestrictCochainsZero_app_apply (V : Opens Y)
    (s : L.flatSectionsSheaf.presheaf.obj (op V)) (x : V) :
    cochainComplexEval₀ _ x ((flatSectionsToRestrictCochainsZero L).app (op V) s) = s.val x := by
  rw [flatSectionsToRestrictCochainsZero_app_eq_comp_iCycles]
  have h := cohomology₀Eval_restrictCohomologyPresheafZeroIso_inv_app_apply L (op V) s x
  rw [cohomology₀Eval_def (R := k)] at h
  -- `h` is the goal with the composite applied one map at a time
  exact h

/-- **`flatSectionsToRestrictCochainsZero` commutes with pullback.** Let `f : X ⟶ Y` be a
continuous map, `V` an open of `Y` and `W` an open of `X` contained in the preimage of `V`.
Including the flat sections of `L` over `V` into the singular `0`-cochains of `V` and pulling the
cochains back along `f` to `W` is the same as pulling the flat sections back along `f`
(`flatSectionsPullbackMap`) to the preimage of `V`, restricting them to `W`, and including them
into the singular `0`-cochains of `W` with values in the pullback of `L`. -/
lemma flatSectionsToRestrictCochainsZero_app_comp_restrictCochainComplexPullback_f
    {X : TopCat.{u}} (f : X ⟶ Y) (V : Opens Y) (W : Opens X) (h : W ≤ (Opens.map f).obj V) :
    (flatSectionsToRestrictCochainsZero L).app (op V) ≫
        (restrictCochainComplexPullback L f (A := (V : Set Y)) (B := (W : Set X))
          (fun _ hx ↦ h hx)).f 0 =
      (L.flatSectionsPullbackMap f).hom.app (op V) ≫
        ((pullback f.hom).obj L).flatSectionsSheaf.presheaf.map (homOfLE h).op ≫
        (flatSectionsToRestrictCochainsZero ((pullback f.hom).obj L)).app (op W) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ cochainComplex_zero_ext _ fun x ↦ ?_)
  rw [cochainComplexEval₀_def]
  refine (restrictCochainComplexPullback_eval (L := L) f _ 0 _ _).trans ?_
  have h1 := cochainComplexEval₀_flatSectionsToRestrictCochainsZero_app_apply L V s
    (TopCat.restrictMapsTo f (fun _ hx ↦ h hx) x)
  have h2 := cochainComplexEval₀_flatSectionsToRestrictCochainsZero_app_apply
    ((pullback f.hom).obj L) W
    (((pullback f.hom).obj L).flatSectionsSheaf.presheaf.map (homOfLE h).op
      ((L.flatSectionsPullbackMap f).hom.app (op V) s)) x
  rw [cochainComplexEval₀_def] at h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  -- the restriction maps of `L.flatSectionsSheaf.presheaf` are `flatSubmoduleRestrict` once
  -- `flatSectionsSheaf` is unfolded
  exact (flatSectionsPullbackMap_hom_app_apply_coe L f (op V) s (Set.inclusion h x)).symm.trans
    (flatSubmoduleRestrict_apply (L := (pullback f.hom).obj L) (SetLike.coe_subset_coe.2 h) _
      x).symm

/-- `flatSectionsToRestrictCochainsZero_app_comp_restrictCochainComplexPullback_f`
followed by a further morphism `h'`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
lemma flatSectionsToRestrictCochainsZero_app_comp_restrictCochainComplexPullback_f_assoc
    {X : TopCat.{u}} (f : X ⟶ Y) (V : Opens Y) (W : Opens X) (h : W ≤ (Opens.map f).obj V)
    {Z : ModuleCat.{u} k} (h' : _ ⟶ Z) :
    (flatSectionsToRestrictCochainsZero L).app (op V) ≫
        (restrictCochainComplexPullback L f (A := (V : Set Y)) (B := (W : Set X))
          (fun _ hx ↦ h hx)).f 0 ≫ h' =
      (L.flatSectionsPullbackMap f).hom.app (op V) ≫
        ((pullback f.hom).obj L).flatSectionsSheaf.presheaf.map (homOfLE h).op ≫
        (flatSectionsToRestrictCochainsZero ((pullback f.hom).obj L)).app (op W) ≫ h' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (flatSectionsToRestrictCochainsZero_app_comp_restrictCochainComplexPullback_f
      L f V W h) h').trans
      ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))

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
  rw [h, reassoc_of% extendXIso_inv_comp_extendMap_cechFlatSectionsToCechSingularTotal_f,
    ιTotal_cechTotalComplexRestrictIntCochainComplexPresheafIso_hom_f_assoc L U p 0 p rfl
      (q' := 0) rfl rfl rfl, HomologicalComplex.inv_hom_id_f_assoc, Iso.inv_hom_id,
    Category.comp_id, flatSectionsToRestrictCochainsZero_def, Functor.map_comp, Functor.map_comp,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc]
  refine _ ≫= _ ≫= ?_
  rw [cechComplexRestrictIntCochainComplexPresheafIso_hom_f]
  -- the same equation with `restrictIntCochainComplexPresheaf L` unfolded, so that the factors
  -- compose without unfolding it
  have key : ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
        (ComplexShape.up ℤ) 0)).inv.app (restrictCochainComplexPresheaf L ⋙
          ComplexShape.embeddingUpNat.extendFunctor _)).f p ≫
      (((cechComplexFunctorMapIso U (ComplexShape.embeddingUpNat.extendFunctor
          (ModuleCat.{u} k))).app (restrictCochainComplexPresheaf L)).inv.f p ≫
        HomologicalComplex.extendMap ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p)
          ComplexShape.embeddingUpNat).f 0 ≫
      (((cechSingularBicomplex L U).X p).extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).hom ≫
      (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p 0 p (by simp) =
    ((cechComplexFunctor U).map ((Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (restrictCochainComplexPresheaf L)
          (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0) (i' := 0)
            rfl).hom)).f p ≫
      ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℕ) 0)).inv.app (restrictCochainComplexPresheaf L)).f p ≫
      ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p).f 0 ≫
      (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p 0 p (by simp) := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ _ (i := 0) (i' := 0) rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hα : (Functor.associator (restrictCochainComplexPresheaf L)
        (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} k))
        (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ) 0)).hom ≫
          Functor.whiskerLeft (restrictCochainComplexPresheaf L)
            (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0)
              (i' := 0) rfl).hom =
        Functor.whiskerLeft (restrictCochainComplexPresheaf L)
          (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0)
            (i' := 0) rfl).hom := by
      refine NatTrans.ext (funext fun V ↦ ?_)
      rw [NatTrans.comp_app, Functor.associator_hom_app]
      exact Category.id_comp _
    have h := cechComplexFunctorMap_app_f_comp_map_whiskerLeft U
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} k))
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ) 0)
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) 0)
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0) (i' := 0)
        rfl).hom (restrictCochainComplexPresheaf L) p
    rw [HomologicalComplex.eval_map, ComplexShape.Embedding.extendFunctorCompEvalIso_hom_app] at h
    have core : ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℤ) 0)).inv.app (restrictCochainComplexPresheaf L ⋙
            ComplexShape.embeddingUpNat.extendFunctor _)).f p ≫
        (((cechComplexFunctorMapIso U (ComplexShape.embeddingUpNat.extendFunctor
          (ModuleCat.{u} k))).app (restrictCochainComplexPresheaf L)).inv.f p).f 0 ≫
        ((((cechComplexFunctor U).obj (restrictCochainComplexPresheaf L)).X p).extendXIso
          ComplexShape.embeddingUpNat (i := 0) rfl).hom =
      ((cechComplexFunctor U).map (Functor.whiskerLeft (restrictCochainComplexPresheaf L)
          (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{u} k) (i := 0)
            (i' := 0) rfl).hom)).f p ≫
        ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℕ) 0)).inv.app (restrictCochainComplexPresheaf L)).f p := by
      rw [← cancel_epi (((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℤ) 0)).hom.app (restrictCochainComplexPresheaf L ⋙
            ComplexShape.embeddingUpNat.extendFunctor _)).f p),
        ← cancel_epi ((((cechComplexFunctorMapIso U (ComplexShape.embeddingUpNat.extendFunctor
          (ModuleCat.{u} k))).app (restrictCochainComplexPresheaf L)).hom.f p).f 0),
        ← cancel_mono (((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℕ) 0)).hom.app (restrictCochainComplexPresheaf L)).f p)]
      simp only [Category.assoc, ← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f,
        Iso.hom_inv_id_app, Iso.inv_hom_id_app, Iso.hom_inv_id, HomologicalComplex.id_f,
        Category.id_comp]
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.id_f,
        Iso.app_hom, cechComplexFunctorMapIso_hom, cechComplexFunctorMapIso_hom,
        cechComplexFunctorMapIso_hom]
      exact h.symm.trans (_ ≫= _ ≫= (Category.comp_id _).symm)
    rw [hα, reassoc_of% core]
  exact key

/-- **The factors of `cechFlatSectionsToCechSingularTotal_f`.** The right side of
`cechFlatSectionsToCechSingularTotal_f` without its last factor, the inclusion into the total
complex, followed by the projection `cechSingularBicomplexπ L U p a` onto the factor of the
tuple `a` in bidegree `(p, 0)`, is the projection of the Čech cochain onto its factor at `a`,
followed by the inclusion `flatSectionsToRestrictCochainsZero L` of the flat sections over the
categorical product of the members `U (a j)` into its singular `0`-cochains, read on their
intersection through `TopCat.coe_piObj_eq_openCoverTupleIntersection`. -/
lemma cechComplexFunctor_map_flatSectionsToRestrictCochainsZero_f_comp_cechSingularBicomplexπ
    (p : ℕ) (a : Fin (p + 1) → ι) :
    ((cechComplexFunctor U).map (flatSectionsToRestrictCochainsZero L)).f p ≫
        ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℕ) 0)).inv.app (restrictCochainComplexPresheaf L)).f p ≫
        ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p).f 0 ≫
        (cechSingularBicomplexπ L U p a).f 0 =
      Pi.π _ a ≫ (flatSectionsToRestrictCochainsZero L).app (op (∏ᶜ fun j ↦ U (a j))) ≫
        (eqToHom (congrArg L.restrictCochainComplex
          (TopCat.coe_piObj_eq_openCoverTupleIntersection U a))).f 0 := by
  have h₁ : ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p).f 0 ≫
      (cechSingularBicomplexπ L U p a).f 0 =
        (Pi.π _ a : ((cechComplexFunctor U).obj (restrictCochainComplexPresheaf L)).X p ⟶ _).f 0 ≫
          (eqToHom (congrArg L.restrictCochainComplex
            (TopCat.coe_piObj_eq_openCoverTupleIntersection U a))).f 0 := by
    rw [← HomologicalComplex.comp_f, cechComplexRestrictCochainComplexPresheafIso_hom_f_π,
      cechXIso_hom_π_assoc]
    exact HomologicalComplex.comp_f _ _ _
  rw [h₁]
  exact (_ ≫= cechComplexFunctorMapIso_inv_app_f_comp_map_π_assoc U _ _ p a _).trans
    (cechComplexFunctor_map_f_π_assoc U _ (flatSectionsToRestrictCochainsZero L) p a _)

/-- `cechComplexFunctor_map_flatSectionsToRestrictCochainsZero_f_comp_cechSingularBicomplexπ`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite on the right is
-- spelled differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the right side as `(_ ≫ _) ≫ h`.
lemma cechComplexFunctor_map_flatSectionsToRestrictCochainsZero_f_comp_cechSingularBicomplexπ_assoc
    (p : ℕ) (a : Fin (p + 1) → ι) {Z : ModuleCat.{u} k} (h : _ ⟶ Z) :
    ((cechComplexFunctor U).map (flatSectionsToRestrictCochainsZero L)).f p ≫
        ((cechComplexFunctorMapIso U (HomologicalComplex.eval (ModuleCat.{u} k)
          (ComplexShape.up ℕ) 0)).inv.app (restrictCochainComplexPresheaf L)).f p ≫
        ((cechComplexRestrictCochainComplexPresheafIso L U).hom.f p).f 0 ≫
        (cechSingularBicomplexπ L U p a).f 0 ≫ h =
      Pi.π _ a ≫ (flatSectionsToRestrictCochainsZero L).app (op (∏ᶜ fun j ↦ U (a j))) ≫
        (eqToHom (congrArg L.restrictCochainComplex
          (TopCat.coe_piObj_eq_openCoverTupleIntersection U a))).f 0 ≫ h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (Category.assoc _ _ _))))).symm.trans <|
    (eq_whisker
      (cechComplexFunctor_map_flatSectionsToRestrictCochainsZero_f_comp_cechSingularBicomplexπ L
        U p a) h).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))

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
