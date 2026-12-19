/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Topology.Sets.Opens
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.SubsetPullback
public import Mathlib.Topology.Homotopy.LocallyContractible
import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.Point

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
* `isZero_restrictCohomologyPresheaf_obj_bot`: the value on the empty open set is zero.
* `restrictCohomologyPresheaf_map_eq_zero_of_nullhomotopic`: in positive degree, the restriction
  map from `W` to `V` vanishes when the inclusion of `V` into `W` is null-homotopic.
* `exists_restrictCohomologyPresheaf_map_eq_zero`: on a locally contractible space, every section
  in positive degree restricts to zero on a neighbourhood of each point of its domain.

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

/-- The value of `restrictCohomologyPresheaf L q` on the empty open set is zero. -/
lemma isZero_restrictCohomologyPresheaf_obj_bot (q : ℕ) :
    Limits.IsZero ((restrictCohomologyPresheaf L q).obj (op ⊥)) :=
  haveI : IsEmpty (TopCat.of ↥((⊥ : Opens X) : Set X)) := ⟨fun ⟨_, hx⟩ ↦ by simp at hx⟩
  isZero_cohomology_of_isEmpty _ q

end TauCeti.LocalCoefficientSystem

/-! ### Vanishing of restrictions in positive degree -/

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} R Y)

/-- If the inclusion of an open set `V` into an open set `W ⊇ V` is null-homotopic, then the
restriction map of `restrictCohomologyPresheaf L q` from `W` to `V` is zero in every positive
degree `q`. -/
theorem restrictCohomologyPresheaf_map_eq_zero_of_nullhomotopic {V W : Opens Y} (h : V ≤ W)
    (hVW : (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 h)).Nullhomotopic) {q : ℕ}
    (hq : q ≠ 0) : (restrictCohomologyPresheaf L q).map (homOfLE h).op = 0 :=
  (restrictCohomologyPresheaf_map_eq L q h).trans <| (congrArg (· ≫ _)
    (cohomologyPullback_eq_zero_of_nullhomotopic
      (f := TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 h))) hVW _ hq)).trans
    Limits.zero_comp

/-- On a locally contractible space, every section of `restrictCohomologyPresheaf L q` in a
positive degree `q` vanishes near each point of its domain: for `s` over `W` and `x ∈ W` there
is an open `V ≤ W` containing `x` to which `s` restricts to zero. -/
theorem exists_restrictCohomologyPresheaf_map_eq_zero (hY : LocallyContractibleSpace Y)
    {q : ℕ} (hq : q ≠ 0) (W : Opens Y) (s : (restrictCohomologyPresheaf L q).obj (op W)) (x : Y)
    (hx : x ∈ W) : ∃ (V : Opens Y) (hVW : V ≤ W), x ∈ V ∧
      (restrictCohomologyPresheaf L q).map (homOfLE hVW).op s = 0 := by
  obtain ⟨N, hNW, hN, hnull⟩ := hY x W (W.isOpen.mem_nhds hx)
  have hVW : (⟨interior N, isOpen_interior⟩ : Opens Y) ≤ W := interior_subset.trans hNW
  refine ⟨_, hVW, mem_interior_iff_mem_nhds.2 hN, ?_⟩
  rw [restrictCohomologyPresheaf_map_eq_zero_of_nullhomotopic L hVW
    (hnull.comp_left (ContinuousMap.inclusion interior_subset)) hq]
  -- `simp` does not see through the `ConcreteCategory.hom` of `ModuleCat` here.
  exact LinearMap.zero_apply s

end TauCeti.LocalCoefficientSystem

end
