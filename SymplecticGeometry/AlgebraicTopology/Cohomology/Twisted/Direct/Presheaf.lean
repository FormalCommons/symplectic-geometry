/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Topology.Sets.Opens
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.SubsetPullback

/-!
# The presheaves of twisted singular cochains and cohomology

For a local system `L` of `R`-modules on a space `X`, this file makes the singular cochains of
the open sets of `X` with values in the restriction of `L` into a presheaf of cochain complexes,
`TauCeti.LocalCoefficientSystem.restrictCochainComplexPresheaf L`, which sends `V` to
`C^•(V; L|V)` and whose restriction maps are Tau Ceti's
`TauCeti.LocalCoefficientSystem.subsetCochainComplexPullback`. Its cohomology in degree `q` is
the presheaf `TauCeti.LocalCoefficientSystem.restrictCohomologyPresheaf L q`, `V ↦ H^q(V; L|V)`.

The values lie in `ModuleCat.{max v w} R` for `X : TopCat.{v}` and fibres of `L` in universe
`w`; when `R`, `X` and the fibres all live in one universe `u`, this is `ModuleCat.{u} R`, which
is what Tau Ceti's Čech cohomology of presheaves on `X` takes.

## Main results

* `restrictCochainComplexPresheaf_obj`, `restrictCochainComplexPresheaf_map`,
  `restrictCohomologyPresheaf_obj`, `restrictCohomologyPresheaf_map`: the values and the
  restriction maps.
* `restrictCohomologyPresheaf_map_eq`: the restriction map from `W` to `V ≤ W` is Tau Ceti's
  `TauCeti.LocalCoefficientSystem.cohomologyPullback` along the inclusion `V ↪ W`, followed by
  the identification of the pullback of `L|W` with `L|V`. This makes the homotopy invariance of
  `cohomologyPullback` available for the restriction maps.
* `restrictCochainComplexPresheafMap η` and `restrictCohomologyPresheafMap η q`: the morphisms
  of presheaves given by a morphism `η : L ⟶ K` of local systems, with their identity and
  composition lemmas.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Cambridge University Press, 2002, Section 3.H (cohomology with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R X)

/-- The presheaf of singular cochain complexes `V ↦ C^•(V; L|V)` on the open sets of `X`, with
the restriction of cochains as restriction maps. -/
@[expose] def restrictCochainComplexPresheaf :
    (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{max v w} R) ℕ where
  obj V := L.restrictCochainComplex (V.unop : Set X)
  map f := L.subsetCochainComplexPullback (SetLike.coe_subset_coe.2 (leOfHom f.unop))
  map_id _ := subsetCochainComplexPullback_refl L _
  map_comp _ _ := (subsetCochainComplexPullback_comp L _ _).symm

@[simp]
lemma restrictCochainComplexPresheaf_obj (V : (Opens X)ᵒᵖ) :
    (restrictCochainComplexPresheaf L).obj V = L.restrictCochainComplex (V.unop : Set X) :=
  rfl

@[simp]
lemma restrictCochainComplexPresheaf_map {V W : (Opens X)ᵒᵖ} (f : V ⟶ W) :
    (restrictCochainComplexPresheaf L).map f =
      L.subsetCochainComplexPullback (SetLike.coe_subset_coe.2 (leOfHom f.unop)) :=
  rfl

/-- The presheaf of singular cohomology `V ↦ H^q(V; L|V)` on the open sets of `X`, with values
in the restriction of `L`: the cohomology in degree `q` of `restrictCochainComplexPresheaf L`. -/
@[expose] def restrictCohomologyPresheaf (q : ℕ) : (Opens X)ᵒᵖ ⥤ ModuleCat.{max v w} R :=
  restrictCochainComplexPresheaf L ⋙ HomologicalComplex.homologyFunctor _ _ q

lemma restrictCohomologyPresheaf_def (q : ℕ) :
    restrictCohomologyPresheaf L q =
      restrictCochainComplexPresheaf L ⋙ HomologicalComplex.homologyFunctor _ _ q :=
  rfl

@[simp]
lemma restrictCohomologyPresheaf_obj (q : ℕ) (V : (Opens X)ᵒᵖ) :
    (restrictCohomologyPresheaf L q).obj V =
      (L.restrictCochainComplex (V.unop : Set X)).homology q :=
  rfl

@[simp]
lemma restrictCohomologyPresheaf_map (q : ℕ) {V W : (Opens X)ᵒᵖ} (f : V ⟶ W) :
    (restrictCohomologyPresheaf L q).map f =
      HomologicalComplex.homologyMap
        (L.subsetCochainComplexPullback (SetLike.coe_subset_coe.2 (leOfHom f.unop))) q :=
  rfl

/-- The restriction map of `restrictCohomologyPresheaf L q` from `W` to `V ≤ W` is the pullback
of cohomology along the inclusion of `V` into `W`, followed by the coefficient map that
identifies the pullback of `L|W` to `V` with `L|V`. -/
lemma restrictCohomologyPresheaf_map_eq (q : ℕ) {V W : Opens X} (h : V ≤ W) :
    (restrictCohomologyPresheaf L q).map (homOfLE h).op =
      cohomologyPullback (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 h))) _ q ≫
        cohomologyCoefficientMap
          ((pullbackCompIso
            (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 h))).hom
            (TopCat.ofHom (ContinuousMap.subtypeVal (W : Set X))).hom).inv.app L) q := by
  rw [cohomologyPullback_eq, cohomologyCoefficientMap_eq, ← HomologicalComplex.homologyMap_comp,
    ← subsetCochainComplexPullback_eq]
  exact restrictCohomologyPresheaf_map L q _

section CoefficientMap

variable {L} {K N : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (θ : K ⟶ N)

/-- The morphism of presheaves of cochain complexes given by a morphism `η : L ⟶ K` of local
systems: on `V`, the coefficient map of the restriction of `η` to `V`. -/
def restrictCochainComplexPresheafMap :
    restrictCochainComplexPresheaf L ⟶ restrictCochainComplexPresheaf K where
  app V := cochainComplexCoefficientMap
    ((pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).map η)
  naturality _ _ f := (subsetCochainComplexPullback_coefficient_naturality η
    (SetLike.coe_subset_coe.2 (leOfHom f.unop))).symm

@[simp]
lemma restrictCochainComplexPresheafMap_app (V : (Opens X)ᵒᵖ) :
    (restrictCochainComplexPresheafMap η).app V = cochainComplexCoefficientMap
      ((pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).map η) :=
  (rfl)

variable (L) in
@[simp]
lemma restrictCochainComplexPresheafMap_id :
    restrictCochainComplexPresheafMap (𝟙 L) = 𝟙 _ := by
  ext V : 2
  rw [restrictCochainComplexPresheafMap_app, NatTrans.id_app]
  exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
    (cochainComplexCoefficientMap_id _)

@[simp, reassoc]
lemma restrictCochainComplexPresheafMap_comp :
    restrictCochainComplexPresheafMap (η ≫ θ) =
      restrictCochainComplexPresheafMap η ≫ restrictCochainComplexPresheafMap θ := by
  ext V : 2
  rw [NatTrans.comp_app, restrictCochainComplexPresheafMap_app,
    restrictCochainComplexPresheafMap_app, restrictCochainComplexPresheafMap_app]
  exact (congrArg _ (CategoryTheory.Functor.map_comp _ _ _)).trans
    (cochainComplexCoefficientMap_comp _ _)

/-- The morphism of presheaves `V ↦ H^q(V; L|V)` given by a morphism `η : L ⟶ K` of local
systems: on `V`, the map of cohomology induced by the restriction of `η` to `V`. -/
def restrictCohomologyPresheafMap (q : ℕ) :
    restrictCohomologyPresheaf L q ⟶ restrictCohomologyPresheaf K q :=
  Functor.whiskerRight (restrictCochainComplexPresheafMap η) _

@[simp]
lemma restrictCohomologyPresheafMap_app (q : ℕ) (V : (Opens X)ᵒᵖ) :
    (restrictCohomologyPresheafMap η q).app V = cohomologyCoefficientMap
      ((pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).map η) q := by
  rw [restrictCohomologyPresheafMap, Functor.whiskerRight_app,
    HomologicalComplex.homologyFunctor_map, restrictCochainComplexPresheafMap_app]
  exact (cohomologyCoefficientMap_eq _ q).symm

variable (L) in
@[simp]
lemma restrictCohomologyPresheafMap_id (q : ℕ) :
    restrictCohomologyPresheafMap (𝟙 L) q = 𝟙 _ := by
  ext V : 2
  rw [restrictCohomologyPresheafMap_app, NatTrans.id_app]
  exact (congrArg (cohomologyCoefficientMap · q) (CategoryTheory.Functor.map_id _ _)).trans
    (cohomologyCoefficientMap_id _ q)

@[simp, reassoc]
lemma restrictCohomologyPresheafMap_comp (q : ℕ) :
    restrictCohomologyPresheafMap (η ≫ θ) q =
      restrictCohomologyPresheafMap η q ≫ restrictCohomologyPresheafMap θ q := by
  ext V : 2
  rw [NatTrans.comp_app, restrictCohomologyPresheafMap_app, restrictCohomologyPresheafMap_app,
    restrictCohomologyPresheafMap_app]
  exact (congrArg (cohomologyCoefficientMap · q) (CategoryTheory.Functor.map_comp _ _ _)).trans
    (cohomologyCoefficientMap_comp _ _ q)

end CoefficientMap

end TauCeti.LocalCoefficientSystem

end
