/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Topology.Sets.Opens
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.SubsetPullback
public import Mathlib.Topology.Homotopy.LocallyContractible
import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.Point
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic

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

Tau Ceti's Čech hypercohomology takes presheaves of `ℤ`-indexed complexes, so the file also
extends `restrictCochainComplexPresheaf L` by zero to negative degrees, along Mathlib's
`ComplexShape.embeddingUpNat`: this is
`TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheaf L`.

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
* `restrictIntCochainComplexPresheaf_obj`, `restrictIntCochainComplexPresheaf_map`,
  `restrictIntCochainComplexPresheaf_map_f`: the values and the restriction maps of the
  `ℤ`-indexed presheaf, also in each degree `n : ℕ` through `HomologicalComplex.extendXIso`;
  `isZero_restrictIntCochainComplexPresheaf_obj_X`: it vanishes in negative degrees.
* `restrictIntCochainComplexPresheafMap η`: the morphism of `ℤ`-indexed presheaves given by a
  morphism `η` of local systems, with its identity and composition lemmas.
* `restrictIntCochainComplexPresheafHomologyIso L q`: on every open, the cohomology of the
  `ℤ`-indexed presheaf in degree `(q : ℤ)` is that of `restrictCohomologyPresheaf L q`, naturally
  in the open and in `L`.
* `restrictIntCochainComplexPresheafObjTopIso`: the value of the `ℤ`-indexed presheaf on `⊤` is
  the extension of `L.cochainComplex`, through `restrictCochainComplexTopIso`, which identifies
  the cochains of `X` with those of `⊤`; and
  `restrictIntCochainComplexPresheafTopHomologyIso L n`: its cohomology there in degree `(n : ℤ)`
  is `H^n(X; L)`, by Mathlib's `HomologicalComplex.extendHomologyIso`. Both are natural in `L`.
* `isZero_restrictCohomologyPresheaf_obj_bot`: the value on the empty open set is zero.
* `restrictCohomologyPresheaf_map_eq_zero_of_nullhomotopic`: in positive degree, the restriction
  map from `W` to `V` vanishes when the inclusion of `V` into `W` is null-homotopic.
* `exists_restrictCohomologyPresheaf_map_eq_zero`: on a locally contractible space, every section
  in positive degree restricts to zero on a neighbourhood of each point of its domain.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H (cohomology with
  local coefficients).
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

-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp]
lemma restrictCochainComplexPresheaf_map {V W : (Opens X)ᵒᵖ} (f : V ⟶ W) :
    @Eq (L.restrictCochainComplex (V.unop : Set X) ⟶ L.restrictCochainComplex (W.unop : Set X))
      ((restrictCochainComplexPresheaf L).map f)
      (L.subsetCochainComplexPullback (SetLike.coe_subset_coe.2 (leOfHom f.unop))) :=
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

-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp]
lemma restrictCohomologyPresheaf_map (q : ℕ) {V W : (Opens X)ᵒᵖ} (f : V ⟶ W) :
    @Eq ((L.restrictCochainComplex (V.unop : Set X)).homology q ⟶
        (L.restrictCochainComplex (W.unop : Set X)).homology q)
      ((restrictCohomologyPresheaf L q).map f)
      (HomologicalComplex.homologyMap
        (L.subsetCochainComplexPullback (SetLike.coe_subset_coe.2 (leOfHom f.unop))) q) :=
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

-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp]
lemma restrictCochainComplexPresheafMap_app (V : (Opens X)ᵒᵖ) :
    @Eq (L.restrictCochainComplex (V.unop : Set X) ⟶ K.restrictCochainComplex (V.unop : Set X))
      ((restrictCochainComplexPresheafMap η).app V)
      (cochainComplexCoefficientMap
        ((pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).map η)) :=
  (rfl)

variable (L) in
@[simp]
lemma restrictCochainComplexPresheafMap_id :
    restrictCochainComplexPresheafMap (𝟙 L) = 𝟙 _ := by
  ext V : 2
  rw [restrictCochainComplexPresheafMap_app, NatTrans.id_app]
  exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
    (cochainComplexCoefficientMap_id _)

@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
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

-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp]
lemma restrictCohomologyPresheafMap_app (q : ℕ) (V : (Opens X)ᵒᵖ) :
    @Eq ((L.restrictCochainComplex (V.unop : Set X)).homology q ⟶
        (K.restrictCochainComplex (V.unop : Set X)).homology q)
      ((restrictCohomologyPresheafMap η q).app V)
      (cohomologyCoefficientMap
        ((pullback (X := TopCat.of ↥(V.unop : Set X)) (ContinuousMap.subtypeVal _)).map η) q) := by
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

@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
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

/-! ### The presheaf of `ℤ`-indexed cochain complexes -/

/-- The presheaf of singular cochain complexes `V ↦ C^•(V; L|V)` on the open sets of `X`, indexed
by `ℤ`: the extension of `restrictCochainComplexPresheaf L` by zero to negative degrees, along
`ComplexShape.embeddingUpNat`. -/
@[expose] def restrictIntCochainComplexPresheaf :
    (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{max v w} R) ℤ :=
  restrictCochainComplexPresheaf L ⋙ ComplexShape.embeddingUpNat.extendFunctor _

lemma restrictIntCochainComplexPresheaf_def :
    restrictIntCochainComplexPresheaf L =
      restrictCochainComplexPresheaf L ⋙ ComplexShape.embeddingUpNat.extendFunctor _ :=
  (rfl)

@[simp]
lemma restrictIntCochainComplexPresheaf_obj (V : (Opens X)ᵒᵖ) :
    (restrictIntCochainComplexPresheaf L).obj V =
      (L.restrictCochainComplex (V.unop : Set X)).extend ComplexShape.embeddingUpNat :=
  (rfl)

-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp]
lemma restrictIntCochainComplexPresheaf_map {V W : (Opens X)ᵒᵖ} (f : V ⟶ W) :
    @Eq ((L.restrictCochainComplex (V.unop : Set X)).extend ComplexShape.embeddingUpNat ⟶
        (L.restrictCochainComplex (W.unop : Set X)).extend ComplexShape.embeddingUpNat)
      ((restrictIntCochainComplexPresheaf L).map f)
      (HomologicalComplex.extendMap
        (L.subsetCochainComplexPullback (SetLike.coe_subset_coe.2 (leOfHom f.unop)))
        ComplexShape.embeddingUpNat) :=
  (rfl)

/-- In a degree `n : ℕ`, the restriction map of `restrictIntCochainComplexPresheaf L` is that of
`restrictCochainComplexPresheaf L`, through the identifications `HomologicalComplex.extendXIso`
of the terms in degree `(n : ℤ)` with those in degree `n`. -/
lemma restrictIntCochainComplexPresheaf_map_f {V W : (Opens X)ᵒᵖ} (f : V ⟶ W) (n : ℕ) :
    ((restrictIntCochainComplexPresheaf L).map f).f n =
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl).hom ≫
        ((restrictCochainComplexPresheaf L).map f).f n ≫
          (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl).inv :=
  HomologicalComplex.extendMap_f _ _ rfl

/-- The presheaf `restrictIntCochainComplexPresheaf L` vanishes in negative degrees. -/
lemma isZero_restrictIntCochainComplexPresheaf_obj_X (V : (Opens X)ᵒᵖ) (q : ℤ) (hq : q < 0) :
    Limits.IsZero (((restrictIntCochainComplexPresheaf L).obj V).X q) :=
  HomologicalComplex.isZero_extend_X _ _ q fun n hn ↦ by
    simp only [ComplexShape.embeddingUpNat_f] at hn
    omega

section CoefficientMap

variable {L} {K N : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (θ : K ⟶ N)

/-- The morphism of presheaves of `ℤ`-indexed cochain complexes given by a morphism `η : L ⟶ K`
of local systems: the extension of `restrictCochainComplexPresheafMap η` to `ℤ`. -/
def restrictIntCochainComplexPresheafMap :
    restrictIntCochainComplexPresheaf L ⟶ restrictIntCochainComplexPresheaf K :=
  Functor.whiskerRight (restrictCochainComplexPresheafMap η) _

-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp]
lemma restrictIntCochainComplexPresheafMap_app (V : (Opens X)ᵒᵖ) :
    @Eq (((restrictCochainComplexPresheaf L).obj V).extend ComplexShape.embeddingUpNat ⟶
        ((restrictCochainComplexPresheaf K).obj V).extend ComplexShape.embeddingUpNat)
      ((restrictIntCochainComplexPresheafMap η).app V)
      (HomologicalComplex.extendMap ((restrictCochainComplexPresheafMap η).app V)
        ComplexShape.embeddingUpNat) :=
  (rfl)

variable (L) in
@[simp]
lemma restrictIntCochainComplexPresheafMap_id :
    restrictIntCochainComplexPresheafMap (𝟙 L) = 𝟙 _ := by
  ext V : 2
  rw [restrictIntCochainComplexPresheafMap_app, restrictCochainComplexPresheafMap_id,
    NatTrans.id_app, NatTrans.id_app]
  exact HomologicalComplex.extendMap_id _ _

@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
lemma restrictIntCochainComplexPresheafMap_comp :
    restrictIntCochainComplexPresheafMap (η ≫ θ) =
      restrictIntCochainComplexPresheafMap η ≫ restrictIntCochainComplexPresheafMap θ := by
  ext V : 2
  rw [NatTrans.comp_app, restrictIntCochainComplexPresheafMap_app,
    restrictIntCochainComplexPresheafMap_app, restrictIntCochainComplexPresheafMap_app,
    restrictCochainComplexPresheafMap_comp, NatTrans.comp_app]
  exact HomologicalComplex.extendMap_comp _ _ _

end CoefficientMap

/-- The values of `restrictIntCochainComplexPresheaf L` vanish in negative degrees. -/
instance isStrictlyGE_restrictIntCochainComplexPresheaf_obj (V : (Opens X)ᵒᵖ) :
    ((restrictIntCochainComplexPresheaf L).obj V).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ 0).2 fun i hi ↦
    isZero_restrictIntCochainComplexPresheaf_obj_X L V i hi

/-- In a degree `q : ℕ`, the cohomology presheaf of `restrictIntCochainComplexPresheaf L` is
`V ↦ H^q(V; L|V)`: Tau Ceti's `ComplexShape.Embedding.extendFunctorCompHomologyFunctorIso`,
whiskered by `restrictCochainComplexPresheaf L`, which is Mathlib's
`HomologicalComplex.extendHomologyIso` on each open. -/
def restrictIntCochainComplexPresheafHomologyIso (q : ℕ) :
    restrictIntCochainComplexPresheaf L ⋙ HomologicalComplex.homologyFunctor _ _ (q : ℤ) ≅
      restrictCohomologyPresheaf L q :=
  Functor.isoWhiskerLeft (restrictCochainComplexPresheaf L)
    (ComplexShape.embeddingUpNat.extendFunctorCompHomologyFunctorIso _ rfl)

@[simp]
lemma restrictIntCochainComplexPresheafHomologyIso_hom_app (q : ℕ) (V : (Opens X)ᵒᵖ) :
    (restrictIntCochainComplexPresheafHomologyIso L q).hom.app V =
      ((L.restrictCochainComplex (V.unop : Set X)).extendHomologyIso
        ComplexShape.embeddingUpNat rfl).hom :=
  ComplexShape.Embedding.extendFunctorCompHomologyFunctorIso_hom_app _ _ _ _

/-- The identification `restrictIntCochainComplexPresheafHomologyIso` is natural in the local
system. -/
@[reassoc]
lemma restrictIntCochainComplexPresheafHomologyIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (q : ℕ) :
    Functor.whiskerRight (restrictIntCochainComplexPresheafMap η)
        (HomologicalComplex.homologyFunctor _ _ (q : ℤ)) ≫
        (restrictIntCochainComplexPresheafHomologyIso K q).hom =
      (restrictIntCochainComplexPresheafHomologyIso L q).hom ≫
        restrictCohomologyPresheafMap η q := by
  ext V : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, restrictIntCochainComplexPresheafHomologyIso_hom_app,
    restrictIntCochainComplexPresheafHomologyIso_hom_app]
  exact HomologicalComplex.extendHomologyIso_hom_naturality _ _ _

/-! ### The value on the whole space -/

/-- The value of `restrictIntCochainComplexPresheaf L` on `⊤` is the extension to `ℤ` of the
cochain complex of `X` with values in `L`. -/
def restrictIntCochainComplexPresheafObjTopIso :
    (restrictIntCochainComplexPresheaf L).obj (op ⊤) ≅
      L.cochainComplex.extend ComplexShape.embeddingUpNat :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (restrictCochainComplexTopIso L).symm

@[simp]
lemma restrictIntCochainComplexPresheafObjTopIso_hom :
    (restrictIntCochainComplexPresheafObjTopIso L).hom =
      HomologicalComplex.extendMap (restrictCochainComplexTopIso L).inv
        ComplexShape.embeddingUpNat :=
  (rfl)

@[simp]
lemma restrictIntCochainComplexPresheafObjTopIso_inv :
    (restrictIntCochainComplexPresheafObjTopIso L).inv =
      HomologicalComplex.extendMap (restrictCochainComplexTopIso L).hom
        ComplexShape.embeddingUpNat :=
  (rfl)

/-- The identification `restrictIntCochainComplexPresheafObjTopIso` is natural in the local
system. -/
@[reassoc]
lemma restrictIntCochainComplexPresheafObjTopIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) :
    (restrictIntCochainComplexPresheafMap η).app (op ⊤) ≫
        (restrictIntCochainComplexPresheafObjTopIso K).hom =
      (restrictIntCochainComplexPresheafObjTopIso L).hom ≫
        HomologicalComplex.extendMap (cochainComplexCoefficientMap η)
          ComplexShape.embeddingUpNat := by
  have h : HomologicalComplex.extendMap (cochainComplexCoefficientMap η)
        ComplexShape.embeddingUpNat ≫ (restrictIntCochainComplexPresheafObjTopIso K).inv =
      (restrictIntCochainComplexPresheafObjTopIso L).inv ≫
        (restrictIntCochainComplexPresheafMap η).app (op ⊤) := by
    rw [restrictIntCochainComplexPresheafObjTopIso_inv,
      restrictIntCochainComplexPresheafObjTopIso_inv, restrictIntCochainComplexPresheafMap_app,
      restrictCochainComplexPresheafMap_app]
    -- The middle object of each side is `(restrictIntCochainComplexPresheaf _).obj (op ⊤)`,
    -- which `extendMap_comp` sees as an extension only through
    -- `restrictIntCochainComplexPresheaf_obj`; `rw` cannot use that lemma inside the types.
    exact (HomologicalComplex.extendMap_comp _ _ _).symm.trans
      ((congrArg (HomologicalComplex.extendMap · ComplexShape.embeddingUpNat)
        (restrictCochainComplexTopIso_hom_naturality L η)).trans
      (HomologicalComplex.extendMap_comp _ _ _))
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The cohomology in degree `(n : ℤ)` of the value of `restrictIntCochainComplexPresheaf L` on
`⊤` is the singular cohomology `H^n(X; L)`. -/
def restrictIntCochainComplexPresheafTopHomologyIso (n : ℕ) :
    ((restrictIntCochainComplexPresheaf L).obj (op ⊤)).homology (n : ℤ) ≅ cohomology L n :=
  HomologicalComplex.homologyMapIso (restrictIntCochainComplexPresheafObjTopIso L) _ ≪≫
    L.cochainComplex.extendHomologyIso ComplexShape.embeddingUpNat rfl

@[simp]
lemma restrictIntCochainComplexPresheafTopHomologyIso_hom (n : ℕ) :
    (restrictIntCochainComplexPresheafTopHomologyIso L n).hom =
      HomologicalComplex.homologyMap (restrictIntCochainComplexPresheafObjTopIso L).hom (n : ℤ) ≫
        (L.cochainComplex.extendHomologyIso ComplexShape.embeddingUpNat rfl).hom :=
  (rfl)

/-- The identification `restrictIntCochainComplexPresheafTopHomologyIso` is natural in the local
system. -/
@[reassoc]
lemma restrictIntCochainComplexPresheafTopHomologyIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (n : ℕ) :
    HomologicalComplex.homologyMap ((restrictIntCochainComplexPresheafMap η).app (op ⊤)) n ≫
        (restrictIntCochainComplexPresheafTopHomologyIso K n).hom =
      (restrictIntCochainComplexPresheafTopHomologyIso L n).hom ≫
        cohomologyCoefficientMap η n := by
  rw [restrictIntCochainComplexPresheafTopHomologyIso_hom,
    restrictIntCochainComplexPresheafTopHomologyIso_hom, cohomologyCoefficientMap_eq,
    ← HomologicalComplex.homologyMap_comp_assoc,
    restrictIntCochainComplexPresheafObjTopIso_hom_naturality,
    HomologicalComplex.homologyMap_comp_assoc, Category.assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality]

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
