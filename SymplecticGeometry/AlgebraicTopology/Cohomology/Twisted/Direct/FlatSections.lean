/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Zero
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.Presheaf
public import SymplecticGeometry.Topology.Sheaves.FlatSections

/-!
# Zeroth cohomology of the open sets of a space and flat sections

For a local system `L` of `R`-modules on a space `X` and a subset `A ⊆ X`, a flat section of `L`
over `A` (`TauCeti.LocalCoefficientSystem.flatSubmodule L A`) is the same as a compatible family
of elements of the fibres of the restriction `L|A` over the fundamental groupoid of `A`, so the
flat sections over `A` form a limit cone over `L|A`
(`TauCeti.LocalCoefficientSystem.isLimitFlatSubmoduleCone`); both the cone and its lift come from
the correspondence `TauCeti.LocalCoefficientSystem.constHomEquivFlatSubmodule` between cones and
linear maps into the flat sections. Tau Ceti's
`TauCeti.LocalCoefficientSystem.isLimitCohomology₀Cone` shows that `H^0(A; L|A)`, with the values
of a class at the points, is a limit cone too, so taking a class to the family of its values is an
isomorphism `H^0(A; L|A) ≅ flatSubmodule L A`
(`TauCeti.LocalCoefficientSystem.cohomology₀IsoFlatSubmodule`), for every space and every subset.
The value of a class at a point is that of a cocycle representing it
(`TauCeti.LocalCoefficientSystem.cohomology₀Eval_def`).

These isomorphisms commute with restriction to smaller open sets
(`TauCeti.LocalCoefficientSystem.restrictCohomologyPresheaf_map_cohomology₀Eval`), so on
the open sets they form an isomorphism of presheaves from `V ↦ H^0(V; L|V)`
(`TauCeti.LocalCoefficientSystem.restrictCohomologyPresheaf L 0`) to the presheaf of flat
sections, `TauCeti.LocalCoefficientSystem.restrictCohomologyPresheafZeroIso`, natural in `L`
(`TauCeti.LocalCoefficientSystem.restrictCohomologyPresheafZeroIso_hom_naturality`). Composed
with the identification of the cohomology of the `ℤ`-indexed cochain complexes in degree `0` with
`H^0(V; L|V)`, it identifies the degree-`0` cohomology presheaf of
`TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheaf L` with the flat sections
(`TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheafHomologyZeroIso`). Since the
presheaf of flat sections is a sheaf, the sheafification of `V ↦ H^0(V; L|V)` is the sheaf of flat
sections (`TauCeti.LocalCoefficientSystem.sheafifyRestrictCohomologyPresheafZeroIso`). Its
composite with the unit of sheafification is the isomorphism of presheaves
(`TauCeti.LocalCoefficientSystem.toSheafify_sheafifyRestrictCohomologyPresheafZeroIso_hom_hom`). The
sheafification of the morphism of presheaves is an isomorphism, as Tau Ceti's
`TauCeti.Topology.isIso_cechCohomology_map_of_isIso_sheafification` asks. This is the input in
degree zero of the comparison of Čech and singular cohomology with values in `L`.

The fibres of `L` lie in universe `max v w` for `X : TopCat.{v}`, as Tau Ceti's description of
zeroth cohomology asks; both presheaves then take values in `ModuleCat.{max v w} R`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H (cohomology with
  local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- The flat sections of `L` over a subset `A`, as a cone over the restriction of `L` to `A`:
its component at a point of `A` is the value of a flat section there. -/
-- Exposed, so that other files see the elements of the cone point as flat sections.
@[expose] def flatSubmoduleCone (A : Set X) :
    Cone ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L) where
  pt := ModuleCat.of R (L.flatSubmodule A)
  π := (L.constHomEquivFlatSubmodule A _).symm LinearMap.id

@[simp]
lemma flatSubmoduleCone_pt (A : Set X) :
    (flatSubmoduleCone L A).pt = ModuleCat.of R (L.flatSubmodule A) :=
  rfl

-- A pre-simp lemma, as in `SymplecticGeometry.Topology.Sheaves.FlatSections`: `simp` rewrites
-- the fibres of the restricted system in the types of its left-hand side.
-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp↓]
lemma flatSubmoduleCone_π_app_apply (A : Set X) (x : FundamentalGroupoid (TopCat.of ↥A))
    (s : L.flatSubmodule A) :
    @Eq (L.obj ⟨x.as.val⟩) ((flatSubmoduleCone L A).π.app x s) (s.val x.as) :=
  L.constHomEquivFlatSubmodule_symm_apply_app A (ModuleCat.of R (L.flatSubmodule A))
    LinearMap.id x s

/-- **Flat sections are the limit of the restricted system.** The flat sections of `L` over `A`
form a limit cone over the restriction of `L` to `A`. -/
def isLimitFlatSubmoduleCone (A : Set X) : IsLimit (flatSubmoduleCone L A) where
  lift c := ModuleCat.ofHom (L.constHomEquivFlatSubmodule A c.pt c.π)
  fac c x := by
    ext m
    exact (flatSubmoduleCone_π_app_apply L A x _).trans
      (L.constHomEquivFlatSubmodule_apply_coe A c.pt c.π m x.as)
  uniq c f hf := by
    ext m
    exact Subtype.ext <| funext fun x ↦ (flatSubmoduleCone_π_app_apply L A _ (f m)).symm.trans <|
      (ConcreteCategory.congr_hom (hf (FundamentalGroupoid.mk x)) m).trans
        (L.constHomEquivFlatSubmodule_apply_coe A c.pt c.π m x).symm

/-- The value at `x` of a class in zeroth cohomology is the value at `x` of the `0`-cocycle that
represents it: Tau Ceti's `cohomology₀Eval` is the identification of `H^0` with the cycles in
degree `0`, followed by the inclusion of the cycles and by evaluation at `x`. -/
lemma cohomology₀Eval_def (x : X) :
    cohomology₀Eval L x = (cochainComplex L).isoHomologyπ₀.inv ≫ (cochainComplex L).iCycles 0 ≫
      ModuleCat.ofHom (cochainComplexEval₀ L x) := by
  rw [← cancel_epi ((cochainComplex L).homologyπ 0), homologyπ_cohomology₀Eval]
  exact (Iso.hom_inv_id_assoc _ _).symm

/-- The zeroth cohomology of a subset `A` with values in the restriction of `L` is the module of
flat sections of `L` over `A`: a class goes to the family of its values at the points of `A`. -/
def cohomology₀IsoFlatSubmodule (A : Set X) :
    ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).cohomology 0 ≅
      ModuleCat.of R (L.flatSubmodule A) :=
  (isLimitCohomology₀Cone _).conePointUniqueUpToIso (isLimitFlatSubmoduleCone L A)

/-- The value at `x` of the flat section given by a class is the value of the class at `x`. -/
-- Not `@[simp]`: the types in its left-hand side contain projections, such as the carrier of
-- `ModuleCat.of R (L.flatSubmodule A)`, that `simp` reduces in the goal but not in the keys of a
-- lemma, so `simp` would never try it.
lemma cohomology₀IsoFlatSubmodule_hom_apply_coe (A : Set X)
    (c : ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).cohomology 0)
    (x : A) :
    ((cohomology₀IsoFlatSubmodule L A).hom c).val x = cohomology₀Eval _ x c :=
  (flatSubmoduleCone_π_app_apply L A (FundamentalGroupoid.mk x) _).symm.trans <|
    ConcreteCategory.congr_hom ((isLimitCohomology₀Cone _).conePointUniqueUpToIso_hom_comp
      (isLimitFlatSubmoduleCone L A) (FundamentalGroupoid.mk x)) c

/-- The value at `x` of the class given by a flat section `s` is `s x`. -/
-- A pre-simp lemma, as in `SymplecticGeometry.Topology.Sheaves.FlatSections`: `simp` rewrites
-- the fibres of the restricted system in the types of its left-hand side.
-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp↓]
lemma cohomology₀Eval_cohomology₀IsoFlatSubmodule_inv_apply (A : Set X)
    (s : L.flatSubmodule A) (x : A) :
    @Eq (L.obj ⟨x.val⟩)
      (cohomology₀Eval ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L) x
        ((cohomology₀IsoFlatSubmodule L A).inv s))
      (s.val x) := by
  rw [← cohomology₀IsoFlatSubmodule_hom_apply_coe, Iso.inv_hom_id_apply]

/-- Restricting a class in zeroth cohomology from an open set `W` to an open set `V ≤ W` and
evaluating at a point of `V` gives the value of the class at that point. -/
lemma restrictCohomologyPresheaf_map_cohomology₀Eval {V W : Opens X} (h : V ≤ W) (x : V) :
    (restrictCohomologyPresheaf L 0).map (homOfLE h).op ≫
        cohomology₀Eval
          ((pullback (X := TopCat.of ↥(V : Set X)) (ContinuousMap.subtypeVal _)).obj L) x =
      cohomology₀Eval ((pullback (X := TopCat.of ↥(W : Set X)) (ContinuousMap.subtypeVal _)).obj L)
        (Set.inclusion (SetLike.coe_subset_coe.2 h) x) := by
  rw [restrictCohomologyPresheaf_map_eq]
  -- The restrictions of `L` to `V` through `W` and directly agree only up to unfolding, so the
  -- steps are composed by `Eq.trans` rather than by rewriting the goal.
  have h1 := cohomologyCoefficientMap_cohomology₀Eval _
    ((pullbackCompIso (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 h))).hom
      (TopCat.ofHom (ContinuousMap.subtypeVal (W : Set X))).hom).inv.app L) x
  rw [pullbackCompIso_inv_app_app] at h1
  have h2 := cohomologyPullback_cohomology₀Eval
    ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal (W : Set X))).hom).obj L)
    (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 h))) x
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h1.trans (Category.comp_id _))).trans h2)

/-- `TauCeti.LocalCoefficientSystem.restrictCohomologyPresheaf_map_cohomology₀Eval` followed by a
further morphism `h'`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
lemma restrictCohomologyPresheaf_map_cohomology₀Eval_assoc {V W : Opens X} (h : V ≤ W) (x : V)
    {Z : ModuleCat.{max v w} R} (h' : L.obj ⟨x.val⟩ ⟶ Z) :
    (restrictCohomologyPresheaf L 0).map (homOfLE h).op ≫
        cohomology₀Eval
          ((pullback (X := TopCat.of ↥(V : Set X)) (ContinuousMap.subtypeVal _)).obj L) x ≫ h' =
      cohomology₀Eval ((pullback (X := TopCat.of ↥(W : Set X)) (ContinuousMap.subtypeVal _)).obj L)
        (Set.inclusion (SetLike.coe_subset_coe.2 h) x) ≫ h' :=
  (Category.assoc _ _ _).symm.trans <|
    eq_whisker (restrictCohomologyPresheaf_map_cohomology₀Eval L h x) h'

/-- **Zeroth cohomology of the open sets is the presheaf of flat sections.** The presheaf
`V ↦ H^0(V; L|V)` is isomorphic to the presheaf of flat sections of `L`, by taking a class over
`V` to the family of its values at the points of `V`. -/
def restrictCohomologyPresheafZeroIso :
    restrictCohomologyPresheaf L 0 ≅ L.flatSectionsPresheaf :=
  NatIso.ofComponents (fun V ↦ cohomology₀IsoFlatSubmodule L (V.unop : Set X)) fun {V W} i ↦ by
    ext c
    refine Subtype.ext <| funext fun x ↦ ?_
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    have hx := restrictCohomologyPresheaf_map_cohomology₀Eval L (leOfHom i.unop) x
    -- Restriction of flat sections evaluates at the inclusion of `x`, by definition.
    exact (cohomology₀IsoFlatSubmodule_hom_apply_coe L _ _ x).trans <|
      (ConcreteCategory.congr_hom hx c).trans <|
        (cohomology₀IsoFlatSubmodule_hom_apply_coe L _ c _).symm.trans <|
          (flatSubmoduleRestrict_apply (SetLike.coe_subset_coe.2 (leOfHom i.unop))
            ((cohomology₀IsoFlatSubmodule L _).hom c) x).symm.trans
            (congrArg (fun s ↦ s.val x) (flatSectionsPresheaf_map_apply L i _).symm)

/-- The value at `x` of the flat section given by a class `c` over `V` is the value of `c` at
`x`. -/
-- A pre-simp lemma, as in `SymplecticGeometry.Topology.Sheaves.FlatSections`: `simp` rewrites
-- the fibres of the restricted system in the types of its left-hand side.
-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp↓]
lemma restrictCohomologyPresheafZeroIso_hom_app_apply_coe (V : (Opens X)ᵒᵖ)
    (c : (restrictCohomologyPresheaf L 0).obj V) (x : V.unop) :
    @Eq (((pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).obj L).obj ⟨x⟩)
      (((restrictCohomologyPresheafZeroIso L).hom.app V c).val x) (cohomology₀Eval _ x c) :=
  cohomology₀IsoFlatSubmodule_hom_apply_coe L _ c x

/-- The value at `x` of the class given by a flat section `s` over `V` is `s x`. -/
-- A pre-simp lemma, as in `SymplecticGeometry.Topology.Sheaves.FlatSections`: `simp` rewrites
-- the fibres of the restricted system in the types of its left-hand side.
-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp↓]
lemma cohomology₀Eval_restrictCohomologyPresheafZeroIso_inv_app_apply (V : (Opens X)ᵒᵖ)
    (s : L.flatSectionsPresheaf.obj V) (x : V.unop) :
    @Eq (L.obj ⟨x.val⟩)
      (cohomology₀Eval
        ((pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).obj L) x
        ((restrictCohomologyPresheafZeroIso L).inv.app V s))
      (s.val x) :=
  cohomology₀Eval_cohomology₀IsoFlatSubmodule_inv_apply L _ s x

/-- The isomorphism `restrictCohomologyPresheafZeroIso` is natural in the local system: it takes
the change of coefficients on `V ↦ H^0(V; L|V)` to the map of flat sections. -/
lemma restrictCohomologyPresheafZeroIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) :
    restrictCohomologyPresheafMap η 0 ≫ (restrictCohomologyPresheafZeroIso K).hom =
      (restrictCohomologyPresheafZeroIso L).hom ≫ (flatSectionsMap η).hom := by
  ext V c
  refine Subtype.ext <| funext fun x ↦ ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  have h := ConcreteCategory.congr_hom (cohomologyCoefficientMap_cohomology₀Eval _
    (η := (pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).map η) x) c
  simp only [restrictCohomologyPresheafZeroIso_hom_app_apply_coe, restrictCohomologyPresheafMap_app]
  -- the map of flat sections applies `η` at each point, and the component of the pullback of
  -- `η` at `x` is that of `η`
  refine h.trans ?_
  erw [flatSectionsMap_hom_app_apply, flatSubmoduleMap_apply,
    restrictCohomologyPresheafZeroIso_hom_app_apply_coe, ConcreteCategory.comp_apply,
    pullback_map_app]

/-- `LocalCoefficientSystem.restrictCohomologyPresheafZeroIso_hom_naturality` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
lemma restrictCohomologyPresheafZeroIso_hom_naturality_assoc
    {K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K)
    {Z : (Opens X)ᵒᵖ ⥤ ModuleCat R} (h : _ ⟶ Z) :
    restrictCohomologyPresheafMap η 0 ≫ (restrictCohomologyPresheafZeroIso K).hom ≫ h =
      (restrictCohomologyPresheafZeroIso L).hom ≫ (flatSectionsMap η).hom ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (restrictCohomologyPresheafZeroIso_hom_naturality L η) h).trans
      (Category.assoc _ _ _)

/-- The cohomology presheaf in degree `0` of the presheaf of `ℤ`-indexed cochain complexes
`V ↦ C^•(V; L|V)` is the presheaf of the sheaf of flat sections of `L`: the identification of the
cohomology of each extended complex with `H^0(V; L|V)`, followed by
`restrictCohomologyPresheafZeroIso L`. -/
def restrictIntCochainComplexPresheafHomologyZeroIso :
    restrictIntCochainComplexPresheaf L ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅
      L.flatSectionsSheaf.presheaf :=
  restrictIntCochainComplexPresheafHomologyIso L 0 ≪≫ restrictCohomologyPresheafZeroIso L

/-- The isomorphism `restrictIntCochainComplexPresheafHomologyZeroIso L` is the isomorphism
`restrictIntCochainComplexPresheafHomologyIso L 0` followed by
`restrictCohomologyPresheafZeroIso L`. -/
lemma restrictIntCochainComplexPresheafHomologyZeroIso_def :
    restrictIntCochainComplexPresheafHomologyZeroIso L =
      restrictIntCochainComplexPresheafHomologyIso L 0 ≪≫ restrictCohomologyPresheafZeroIso L :=
  (rfl)

/-- The sheafification of the presheaf `V ↦ H^0(V; L|V)` is the sheaf of flat sections of `L`:
the sheafification of `restrictCohomologyPresheafZeroIso`, followed by the identification of the
sheafification of a sheaf with itself. -/
def sheafifyRestrictCohomologyPresheafZeroIso
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{max v w} R)] :
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{max v w} R)).obj
        (restrictCohomologyPresheaf L 0) ≅ L.flatSectionsSheaf :=
  (presheafToSheaf _ _).mapIso
      (restrictCohomologyPresheafZeroIso L ≪≫ eqToIso (flatSectionsSheaf_presheaf L).symm) ≪≫
    (sheafificationIso L.flatSectionsSheaf).symm

/-- The unit of sheafification followed by `sheafifyRestrictCohomologyPresheafZeroIso` is
`restrictCohomologyPresheafZeroIso`, followed by the identification of the presheaf of flat
sections with the presheaf underlying the sheaf of flat sections. -/
@[reassoc (attr := simp)]
lemma toSheafify_sheafifyRestrictCohomologyPresheafZeroIso_hom_hom
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{max v w} R)] :
    toSheafify _ _ ≫ (sheafifyRestrictCohomologyPresheafZeroIso L).hom.hom =
      (restrictCohomologyPresheafZeroIso L).hom ≫ eqToHom (flatSectionsSheaf_presheaf L).symm := by
  simp only [sheafifyRestrictCohomologyPresheafZeroIso, Functor.mapIso_trans, sheafificationIso,
    isoSheafify_hom, isoSheafify_inv, Iso.symm_mk, Iso.trans_assoc, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom, ObjectProperty.FullSubcategory.comp_hom,
    sheafifyMap_sheafifyLift, Category.comp_id, toSheafify_sheafifyLift]

/-- The value at `x` of the section of the sheaf of flat sections given by the image of a class
`c` over `V` in the sheafification is the value of `c` at `x`. -/
-- A pre-simp lemma, as in `SymplecticGeometry.Topology.Sheaves.FlatSections`: `simp` rewrites
-- the fibres of the restricted system in the types of its left-hand side.
-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp↓]
lemma sheafifyRestrictCohomologyPresheafZeroIso_hom_hom_app_toSheafify_apply_coe
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{max v w} R)] (V : (Opens X)ᵒᵖ)
    (c : (restrictCohomologyPresheaf L 0).obj V) (x : V.unop) :
    @Eq (((pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).obj L).obj ⟨x⟩)
      (((sheafifyRestrictCohomologyPresheafZeroIso L).hom.hom.app V
        ((toSheafify (Opens.grothendieckTopology X) (restrictCohomologyPresheaf L 0)).app V c)).val
          x)
      (cohomology₀Eval _ x c) := by
  rw [← ModuleCat.comp_apply, ← NatTrans.comp_app,
    toSheafify_sheafifyRestrictCohomologyPresheafZeroIso_hom_hom]
  -- The `eqToHom` of the `rfl`-equation `flatSectionsSheaf_presheaf` is the identity by
  -- definition; `eqToHom_refl` does not match, since the two sides differ syntactically.
  exact restrictCohomologyPresheafZeroIso_hom_app_apply_coe L V c x

end TauCeti.LocalCoefficientSystem
