/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientation
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pushforward

/-!
# The boundary map of the orientation sheaf of a regular locus

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1), `I` a finite set of indices and `N = regLocusDim I`. The regular locus of the
boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`, Pardon, Definition 3.2.3) at `I`
consists of the points of `X_I^reg` that lie on the boundary `∂X_I`; write
`j_I : 𝒜.boundaryAtlas.regLocus I → 𝒜.regLocus I` for its inclusion. This file defines the boundary
map of the orientation sheaf (Pardon, Definition A.6.2) of `X_I^reg`, with its charts
`regLocusChartedSpace I`, as a morphism of sheaves on `X_I^reg` into the pushforward along `j_I`
of the orientation sheaf of the regular locus of the boundary atlas. It is the map on `X_I^reg`
from which the boundary map of the orientation sheaf of the charts `V_I` (Pardon, Section 4.1) is
built, by restriction to `Z_I`, a twist and the passage to `Γ_I`-invariants.

Where `f = halfSpaceFunctionalOrZero N` is nonzero, that is where `N ≥ 1`, the map is
`SymplecticGeometry.orientationSheafBoundaryMap`, into the pushforward of the orientation sheaf of
the manifold boundary `∂X_I^reg` along its inclusion into `X_I^reg`, followed by the identification
`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryOrientationSheafIso` of that sheaf with the
orientation sheaf of the regular locus of the boundary atlas, through the factorization of the
inclusion `∂X_I^reg → X_I^reg` as `regLocusBoundaryHomeomorph` followed by `j_I`. Where `N = 0`
the model has no boundary, the regular locus of the boundary atlas is empty, and the map is zero.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryAtlasInclusion I`: the inclusion `j_I`.
  The inclusion of `∂X_I^reg` into `X_I^reg` factors through it
  (`regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion`), and it commutes with the
  actions of `Γ_I` (`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryAtlasInclusion_act`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryMap k I`: the boundary map,
  with its value in each case (`regLocusOrientationSheafBoundaryMap_of_ne_zero`,
  `regLocusOrientationSheafBoundaryMap_of_eq_zero`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryMap_app_germ`: its germs at
  boundary points, through those of `orientationSheafBoundaryMap` and the stalk isomorphisms
  `regLocusBoundaryOrientationStalkIso`.
* `TauCeti.ImplicitAtlasWithBoundary.isHom_regLocusOrientationSheafBoundaryMap`: the boundary map
  is `Γ_I`-equivariant, from the equivariant structure of the orientation sheaf of `X_I^reg` to
  the pushforward along `j_I` (`SymplecticGeometry.EquivariantStructure.pushforward`) of that of
  the regular locus of the boundary atlas.

## Implementation notes

The equivariance is checked on germs at the points of the regular locus of the boundary atlas.
There it follows from the germ lemma of the map, the naturality of `orientationSheafBoundaryMap`
under homeomorphisms (`SymplecticGeometry.orientationSheafBoundaryMap_germ_homeomorph`) and the
equivariance of the stalk comparison with the boundary atlas
(`TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryOrientationStalkIso_hom_comp_act`). In the
case `regLocusDim I = 0` the map is zero and the claim is immediate.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2, and Section 4.1.
-/

public section

noncomputable section

open Set Topology CategoryTheory TopologicalSpace Opposite

open scoped Manifold

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- A point of the regular locus of the boundary atlas at `I` lies in the regular locus `X_I^reg`
of `𝒜`. -/
theorem coe_mem_regLocus_of_mem_regLocus_boundaryAtlas (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    ((y : 𝒜.boundary I) : T I) ∈ 𝒜.regLocus I := by
  have e : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I =
      𝒜.boundaryAtlas.regLocus I := by
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary]
  have hy : (y : 𝒜.boundary I) ∈ 𝒜.boundaryAtlas.regLocus I := e ▸ y.property
  rwa [regLocus_boundaryAtlas] at hy

/-- **The inclusion `j_I`** of the regular locus of the boundary atlas at `I` into the regular
locus `X_I^reg` of `𝒜`, sending a point to itself in `T I`. -/
def regLocusBoundaryAtlasInclusion (I : Finset A) :
    C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I, 𝒜.regLocus I) where
  toFun y := ⟨(y : 𝒜.boundary I), 𝒜.coe_mem_regLocus_of_mem_regLocus_boundaryAtlas I y⟩
  continuous_toFun := by fun_prop

/-- The inclusion `j_I` sends a point to itself. -/
@[simp]
theorem coe_regLocusBoundaryAtlasInclusion_apply (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    (𝒜.regLocusBoundaryAtlasInclusion I y : T I) = (y : 𝒜.boundary I) :=
  (rfl)

/-- Where `f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, `j_I` sends the image of a
point `x` of the manifold boundary of `X_I^reg` under `regLocusBoundaryHomeomorph` back to `x`. -/
@[simp]
theorem regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :
    𝒜.regLocusBoundaryAtlasInclusion I (𝒜.regLocusBoundaryHomeomorph I hf x) = x := by
  ext
  simp

/-- **The inclusion of `∂X_I^reg` factors through `j_I`.** Where
`f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, the homeomorphism
`regLocusBoundaryHomeomorph` of the manifold boundary of `X_I^reg` onto the regular locus of the
boundary atlas, followed by `j_I`, is the inclusion of the manifold boundary into `X_I^reg`. -/
theorem regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    TopCat.ofHom (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap ≫
        TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) =
      TopCat.ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocus I))) := by
  ext x
  simp

/-- **The inclusion `j_I` is equivariant**: it intertwines the action of `g ∈ Γ_I` on the regular
locus of the boundary atlas with its action on `X_I^reg`. -/
theorem regLocusBoundaryAtlasInclusion_act (I : Finset A) (g : (α : I) → Γ α)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    𝒜.regLocusBoundaryAtlasInclusion I
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g y) =
      𝒜.regLocusAct I g (𝒜.regLocusBoundaryAtlasInclusion I y) := by
  ext
  simp

variable (k : Type w) [Ring k]

/-- The orientation sheaf of `X_I^reg` for the model `modelWithCornersHalfSpaceOrSelf
(regLocusDim I)` of its charts is that for the half-space model of
`halfSpaceFunctionalOrZero (regLocusDim I)`, where this functional is nonzero
(`halfSpaceModelWithCorners_halfSpaceFunctionalOrZero`). -/
theorem orientationSheaf_regLocus_halfSpaceModelWithCorners (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) =
      orientationSheaf k (𝒜.regLocus I)
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]

open Classical in
/-- **The boundary map of the orientation sheaf of `X_I^reg`**, a morphism of sheaves on
`X_I^reg`, for its charts `regLocusChartedSpace I`, from its orientation sheaf to the pushforward
along `j_I` of the orientation sheaf of the regular locus of the boundary atlas. Where
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0` it is `orientationSheafBoundaryMap` followed by the
identification `regLocusBoundaryOrientationSheafIso`
(`regLocusOrientationSheafBoundaryMap_of_ne_zero`); otherwise `regLocusDim I = 0`, the regular
locus of the boundary atlas is empty, and it is zero
(`regLocusOrientationSheafBoundaryMap_of_eq_zero`). -/
def regLocusOrientationSheafBoundaryMap (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  if hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0 then
    eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf) ≫
      orientationSheafBoundaryMap k (𝒜.regLocus I) hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
      (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
        (𝒜.regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion I hf)).inv.app _ ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).map
        (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom
  else 0

open Classical in
theorem regLocusOrientationSheafBoundaryMap_def (I : Finset A) :
    𝒜.regLocusOrientationSheafBoundaryMap k I =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      if hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0 then
        eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf) ≫
          orientationSheafBoundaryMap k (𝒜.regLocus I) hf
            (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
          (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion I hf)).inv.app _ ≫
          (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).map
            (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom
      else 0 :=
  (rfl)

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the boundary map of the orientation
sheaf of `X_I^reg` is `orientationSheafBoundaryMap` followed by the pushforward along `j_I` of
`regLocusBoundaryOrientationSheafIso`. -/
theorem regLocusOrientationSheafBoundaryMap_of_ne_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusOrientationSheafBoundaryMap k I =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf) ≫
        orientationSheafBoundaryMap k (𝒜.regLocus I) hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) ≫
        (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion I hf)).inv.app _ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).map
          (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom := by
  rw [regLocusOrientationSheafBoundaryMap_def, dite_eq_left hf]

/-- Where `halfSpaceFunctionalOrZero (regLocusDim I) = 0`, that is where `regLocusDim I = 0`, the
boundary map of the orientation sheaf of `X_I^reg` is zero. -/
theorem regLocusOrientationSheafBoundaryMap_of_eq_zero (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0) :
    𝒜.regLocusOrientationSheafBoundaryMap k I = 0 := by
  rw [regLocusOrientationSheafBoundaryMap_def, dite_eq_right (not_not.2 hf)]

/-- **The boundary map of the orientation sheaf of `X_I^reg` on germs.** Let
`f = halfSpaceFunctionalOrZero (regLocusDim I)` be nonzero, `x` a point of the manifold boundary of
`X_I^reg` and `s` a section of the orientation sheaf of `X_I^reg` over an open `U ∋ x`. The germ at
`x` of the image of `s` under the boundary map, a section of the orientation sheaf of the regular
locus of the boundary atlas over `j_I⁻¹ U`, is the germ at `x` of the image of `s` under
`orientationSheafBoundaryMap`, a section of the orientation sheaf of `∂X_I^reg` charted on
`ker f`, sent to the regular locus of the boundary atlas by the stalk isomorphism
`regLocusBoundaryOrientationStalkIso`. The section `s` is first read for the half-space model of
`f`, through `orientationSheaf_regLocus_halfSpaceModelWithCorners`. -/
@[reassoc]
theorem regLocusOrientationSheafBoundaryMap_app_germ (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (U : Opens (𝒜.regLocus I))
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
    (hx : (x : 𝒜.regLocus I) ∈ U) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (𝒜.regLocusOrientationSheafBoundaryMap k I).hom.app (op U) ≫
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
          ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj U)
          (𝒜.regLocusBoundaryHomeomorph I hf x)
          (Opens.mem_map.2 (by simpa using hx)) =
      (eqToHom (𝒜.orientationSheaf_regLocus_halfSpaceModelWithCorners k I hf)).hom.app (op U) ≫
        (orientationSheafBoundaryMap k (𝒜.regLocus I) hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom.app (op U) ≫
        (orientationSheaf k
            (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
              (𝒜.regLocus I))
            𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
              ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.germ
          ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U) x hx ≫
        (𝒜.regLocusBoundaryOrientationStalkIso k I hf x).hom := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  have hP := TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom
    (C := ModuleCat.{w} k) (𝒜.regLocusBoundaryHomeomorph_comp_regLocusBoundaryAtlasInclusion I hf)
    (orientationSheaf k
      (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
      𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
        ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))) U
  simp only [TopCat.Sheaf.pushforwardObjObjIso_hom_def] at hP
  -- the identities are those of objects that agree only after unfolding the pushforward
  replace hP := ((Category.comp_id _).symm.trans hP).trans (Category.id_comp _)
  rw [𝒜.regLocusOrientationSheafBoundaryMap_of_ne_zero k I hf,
    ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
  -- the composites meet at objects that agree only after unfolding the pushforward, where
  -- `simp only [Category.assoc]` does not see them
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ (𝒜.germ_regLocusBoundaryOrientationStalkIso_hom k I hf
    ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj U) x
    (Opens.mem_map.2 (by simpa using hx))).symm).trans ?_
  refine (eq_whisker hP _).trans ?_
  -- `Sheaf.presheaf` is the abbreviation `Sheaf.obj`, which `rw` does not see through
  exact TopCat.Presheaf.germ_res'_assoc _ _ _ _ _

/-- A step of `isHom_regLocusOrientationSheafBoundaryMap`: the isomorphism of `g` of the
pushforward along `j_I` of the equivariant structure of the boundary atlas, followed by the germ at
`σ_g y`, is the germ at `y` followed by the stalk isomorphism of `σ_g`. -/
private theorem pushforward_iso_hom_app_germ (I : Finset A) (g : (α : I) → Γ α)
    (V : Opens (TopCat.of (𝒜.regLocus I)))
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
    (hy : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g y ∈
      (Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj V)
    (hy' : y ∈ (Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj
      ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V)) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure
          k I).pushforward (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
        (𝒜.regLocusBoundaryAtlasInclusion_act I) |>.iso g).hom.app (op V) ≫
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
          ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj V)
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g y) hy =
      (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
          ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj
            ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj
              V)) y hy' ≫
        (orientationSheafStalkIsoOfIsHomeomorph k
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I g).toContinuousMap
          (Homeomorph.isHomeomorph _) y).hom := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  rw [EquivariantStructure.pushforward_iso_hom_app, TopCat.Sheaf.pushforwardObjObjIso_hom_def,
    TopCat.Sheaf.pushforwardObjObjIso_inv_def, regLocusOrientationSheafEquivariantStructure_def,
    orientationSheafEquivariantStructure_iso, Functor.mapIso_hom]
  -- `erw`: the identities are those of the sections of the pushforward, which agree with the
  -- sections of the orientation sheaf only after unfolding the pushforward
  erw [Category.id_comp, Category.comp_id]
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ (germ_orientationSheafStalkIsoOfIsHomeomorph_hom k _ _
    _ (Homeomorph.isHomeomorph _) _ y hy).symm).trans ?_
  exact TopCat.Presheaf.germ_res'_assoc _ _ _ _ _

/-- A step of `isHom_regLocusOrientationSheafBoundaryMap`: the transport of the orientation sheaf
of `X_I^reg` along the action of `g` commutes with the change of model `m' = m`. -/
private theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_comp_eqToHom (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : I) → Γ α)
    (V : Opens (TopCat.of (𝒜.regLocus I)))
    (m' : ModelWithCorners ℝ _ _)
    (hm : m' = (halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) :
    letI := 𝒜.regLocusChartedSpace I
    (orientationSheafPushforwardIsoOfIsHomeomorph k m' m' (𝒜.regLocusAct I g).toContinuousMap
        (Homeomorph.isHomeomorph _)).hom.hom.app (op V) ≫
      (eqToHom (congrArg (fun m₀ ↦ orientationSheaf k (𝒜.regLocus I) m₀) hm)).hom.app (op V) =
    (eqToHom (congrArg (fun m₀ ↦ orientationSheaf k (𝒜.regLocus I) m₀) hm)).hom.app
        (op ((Opens.map (actionHom (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) g)).obj V)) ≫
      (orientationSheafPushforwardIsoOfIsHomeomorph k
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
        (𝒜.regLocusAct I g).toContinuousMap (Homeomorph.isHomeomorph _)).hom.hom.app (op V) := by
  subst hm
  simp

/-- A step of `isHom_regLocusOrientationSheafBoundaryMap`:
`orientationSheafBoundaryMap_germ_homeomorph`
for the action of `g` on `X_I^reg`, with the homeomorphism that the lemma builds from
`regLocusAct I g` replaced by any `ψ` equal to it. -/
private theorem orientationSheafBoundaryMap_germ_regLocusAct (I : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : I) → Γ α)
    (V : Opens (TopCat.of (𝒜.regLocus I)))
    (x : letI := 𝒜.regLocusChartedSpace I
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I))
    (ψ : 𝒜.regLocus I ≃ₜ 𝒜.regLocus I)
    (hψ : (Homeomorph.isHomeomorph (𝒜.regLocusAct I g)).homeomorph
      (𝒜.regLocusAct I g).toContinuousMap = ψ)
    (hV : 𝒜.regLocusAct I g (x : 𝒜.regLocus I) ∈ V)
    (hz : letI := 𝒜.regLocusChartedSpace I
      ((ψ.restrictModelWithCornersBoundary
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) rfl x :
          _) : 𝒜.regLocus I) ∈ V) :
    letI := 𝒜.regLocusChartedSpace I
    (orientationSheafBoundaryMap k (𝒜.regLocus I) hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom.app
        (op ((Opens.map (TopCat.ofHom (𝒜.regLocusAct I g).toContinuousMap)).obj V)) ≫
      (orientationSheaf k
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocus I))
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj
          ((Opens.map (TopCat.ofHom (𝒜.regLocusAct I g).toContinuousMap)).obj V)) x hV ≫
      (orientationSheafStalkIsoOfIsHomeomorph k
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
        (ψ.restrictModelWithCornersBoundary
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
          rfl).toContinuousMap
        (Homeomorph.isHomeomorph _) x).hom =
    (orientationSheafPushforwardIsoOfIsHomeomorph k
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
        (𝒜.regLocusAct I g).toContinuousMap (Homeomorph.isHomeomorph _)).hom.hom.app (op V) ≫
      (orientationSheafBoundaryMap k (𝒜.regLocus I) hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom.app (op V) ≫
      (orientationSheaf k
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocus I))
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))).presheaf.germ
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj V)
        (ψ.restrictModelWithCornersBoundary
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
          ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) rfl x)
        hz := by
  let := 𝒜.regLocusChartedSpace I
  subst hψ
  exact orientationSheafBoundaryMap_germ_homeomorph k hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
    (𝒜.regLocusAct I g).toContinuousMap (Homeomorph.isHomeomorph _) V x hz

/-- **The boundary map of the orientation sheaf of `X_I^reg` is `Γ_I`-equivariant**, from the
equivariant structure `regLocusOrientationSheafEquivariantStructure` of the orientation sheaf of
`X_I^reg` to the pushforward along the equivariant inclusion `j_I`
(`regLocusBoundaryAtlasInclusion_act`) of that of the regular locus of the boundary atlas. -/
theorem isHom_regLocusOrientationSheafBoundaryMap (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    EquivariantStructure.IsHom (𝒜.regLocusOrientationSheafEquivariantStructure k I)
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure
          k I).pushforward (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
        (𝒜.regLocusBoundaryAtlasInclusion_act I))
      (𝒜.regLocusOrientationSheafBoundaryMap k I) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  by_cases hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0
  · rw [𝒜.regLocusOrientationSheafBoundaryMap_of_eq_zero k I hf]
    refine ⟨fun g ↦ NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)⟩
    have h0 : ∀ {P Q : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (𝒜.regLocus I))},
        (0 : P ⟶ Q).hom = 0 := rfl
    rw [h0, NatTrans.comp_app, NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app',
      NatTrans.app_zero, NatTrans.app_zero, Limits.zero_comp, Limits.comp_zero]
  set F₂ := orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
    (modelWithCornersHalfSpaceOrSelf (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
  set b := 𝒜.regLocusBoundaryHomeomorph I hf
  set σ := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I
  refine ⟨fun g ↦ NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app']
  -- Both sides are sections of `F₂` over `j⁻¹ V`; compare their germs at the points
  -- `σ_g (b x)`, which are all the points since `σ_g` and `b` are homeomorphisms.
  have ext : ∀ {W : Opens (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)}
      {Z : ModuleCat.{w} k} (α β : Z ⟶ F₂.obj.obj (op W)),
      (∀ x hx, α ≫ F₂.presheaf.germ W (σ g (b x)) hx = β ≫ F₂.presheaf.germ W (σ g (b x)) hx) →
        α = β := by
    intro W Z α β h
    refine ConcreteCategory.hom_ext _ _ fun s ↦ TopCat.Presheaf.section_ext F₂ _ _ _ fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x, σ g (b x) = y := ⟨b.symm ((σ g).symm y), by simp⟩
    simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (h x hy) s
  refine ext _ _ fun x hx ↦ ?_
  set j := TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I)
  set W' := (Opens.map (actionHom (𝒜.regLocusAct I) g)).obj V
  have h1 : b x ∈ (Opens.map j).obj W' :=
    Opens.mem_map.2 (Opens.mem_map.2
      (𝒜.regLocusBoundaryAtlasInclusion_act I g (b x) ▸ Opens.mem_map.1 hx))
  have hW' : (x : 𝒜.regLocus I) ∈ W' :=
    (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf x) ▸
      Opens.mem_map.1 h1
  -- the germ of the left side, through the germ lemma of the map at `x`
  have hL := (Category.assoc _ _ _).trans
    ((whisker_eq _ (𝒜.pushforward_iso_hom_app_germ k I g V (b x) hx h1)).trans
      (𝒜.regLocusOrientationSheafBoundaryMap_app_germ_assoc k I hf W' x hW' _))
  have hS := 𝒜.regLocusBoundaryOrientationStalkIso_hom_comp_act k I hf g x
  have e := 𝒜.regLocusBoundaryHomeomorph_act I hf g x
  set x' := (𝒜.regLocusAct I g).restrictModelWithCornersBoundary
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) rfl x
  have hx' : b x' ∈ (Opens.map j).obj V := by
    rw [e]
    exact hx
  have hV : (x' : 𝒜.regLocus I) ∈ V :=
    (𝒜.regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply I hf x') ▸
      Opens.mem_map.1 hx'
  -- the germ of the right side at `σ_g (b x) = b x'`, through the germ lemma of the map at `x'`
  refine hL.trans ?_
  refine Eq.trans ?_ (whisker_eq _ (F₂.presheaf.germ_comp_eqToHom_stalk e _ hx'))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (whisker_eq _ (Category.assoc _ _ _))
  refine Eq.trans ?_ (whisker_eq _ (eq_whisker
    (𝒜.regLocusOrientationSheafBoundaryMap_app_germ k I hf V x' hV) _).symm)
  simp only [Category.assoc]
  rw [regLocusOrientationSheafEquivariantStructure_def, orientationSheafEquivariantStructure_iso,
    Functor.mapIso_hom]
  refine Eq.trans ?_ ((reassoc_of%
    (𝒜.orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_comp_eqToHom k I hf g V _
      (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf).symm)) _).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _).symm)))
  -- the naturality of `orientationSheafBoundaryMap` under the action of `g`
  have hG := 𝒜.orientationSheafBoundaryMap_germ_regLocusAct k I hf g V x _
    (Homeomorph.ext fun _ ↦ rfl) hV hV
  have hG' := fun {Z : ModuleCat.{w} k} (h : _ ⟶ Z) ↦ (eq_whisker hG h).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))
  -- `erw`: the opens of `hG'` are those of `TopCat.of (𝒜.regLocus I)` and those of the goal are
  -- those of `𝒜.regLocus I`, which agree only after unfolding `TopCat.of`
  erw [← hG' ((𝒜.regLocusBoundaryOrientationStalkIso k I hf x').hom ≫
    eqToHom (congrArg F₂.presheaf.stalk e))]
  refine Eq.trans ?_ (whisker_eq _
    ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm)
  -- the equivariance of the stalk comparison with the boundary atlas
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ hS)))
  exact whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))

end TauCeti.ImplicitAtlasWithBoundary

end
