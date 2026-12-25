/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Embedding.CochainComplex
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.MappingCone
public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram
import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Vertex

/-!
# Flag totals of interval diagrams of K-presheaves commute with mapping cones

Let `φ : D ⟶ D'` be a map of interval diagrams, on a finite partially ordered set `S`, of
K-presheaves of cochain complexes on `X` (Pardon, Appendix A.7), whose values on every compact set
are strictly supported in degrees `≤ N`. This file builds the interval diagram of K-presheaves of
pointwise mapping cones, `TopCat.KPresheaf.intervalDiagramMappingCone φ`, with values
`NatTrans.mappingConeFunctor (φ.app I)`, and shows that Tau Ceti's flag total
`TopCat.KPresheaf.intervalDiagramTotal` commutes with mapping cones: the flag total of the cone
diagram is isomorphic, as a K-presheaf, to the mapping cone of the map of flag totals
`TopCat.KPresheaf.intervalDiagramTotalMap N φ`
(`TopCat.KPresheaf.intervalDiagramTotalMappingConeIso`).

On each compact set `K`, the isomorphism is the one of interval diagrams of cochain complexes,
`TauCeti.IntervalDiagram.extendTotalMappingConeIso`, for the map of diagrams
`I ↦ (φ.app I).app K`; it commutes with the restrictions in `K` by the naturality of that
isomorphism for commutative squares
(`TauCeti.IntervalDiagram.extendTotalMappingConeIso_hom_naturality`).

## Main definitions

* `TopCat.KPresheaf.intervalDiagramMappingCone`: the interval diagram of K-presheaves of
  pointwise mapping cones of a map of interval diagrams of K-presheaves.
* `TopCat.KPresheaf.intervalDiagramMappingConeInr`: the inclusion of the target diagram into the
  cone diagram, given at each interval by `mappingCone.inr`.
* `TopCat.KPresheaf.intervalDiagramTotalMappingConeIso`: the flag total of the cone diagram as
  the mapping cone of the map of flag totals.
* `TopCat.KPresheaf.intervalDiagramTotalMapIso`: the isomorphism of flag totals induced by an
  isomorphism of interval diagrams.

## Main results

* `TopCat.KPresheaf.intervalDiagramTotalMap_inr_comp_intervalDiagramTotalMappingConeIso_hom`:
  the map of flag totals induced by the inclusion of the target diagram into the cone diagram,
  followed by the isomorphism, is the inclusion `mappingCone.inr` of the map of flag totals.

The component of the map of flag totals on a compact set is described by
`TopCat.KPresheaf.intervalDiagramTotalMap_app_eq_extendMap`, from
`SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Vertex`. The instance
`CochainComplex.isStrictlyLE_comp_evaluation_obj_obj`, from
`SymplecticGeometry.Algebra.Homology.Embedding.CochainComplex`, carries the bound `≤ N` on the
values to the diagrams on each compact set.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace CochainComplex ComplexShape TauCeti

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {S : Type w'} [PartialOrder S] {D D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)}
  (φ : D ⟶ D')

section Diagram

-- The body is exposed so that, on each compact set, the cone diagram is definitionally the
-- interval diagram of pointwise mapping cones of cochain complexes that
-- `TauCeti.IntervalDiagram.extendTotalMappingConeIso` takes.
/-- The interval diagram of K-presheaves of pointwise mapping cones of a map `φ : D ⟶ D'` of
interval diagrams of K-presheaves of cochain complexes: its value on an interval `I` is the
K-presheaf `K ↦ mappingCone ((φ.app I).app K)`, and its arrows are the maps of mapping cones
induced by the arrows of `D` and `D'`. -/
@[expose]
def intervalDiagramMappingCone : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X) where
  obj I := NatTrans.mappingConeFunctor (φ.app I)
  map f := NatTrans.mappingConeFunctorMap (D.map f) (D'.map f) (φ.naturality f).symm
  map_id I := by simp only [CategoryTheory.Functor.map_id, NatTrans.mappingConeFunctorMap_id]
  map_comp f g := by
    simp only [CategoryTheory.Functor.map_comp]
    exact NatTrans.mappingConeFunctorMap_comp ..

/-- The value of the cone diagram on an interval `I` is the mapping cone functor of `φ.app I`. -/
@[simp]
lemma intervalDiagramMappingCone_obj (I : (NonemptyInterval S)ᵒᵖ) :
    (intervalDiagramMappingCone φ).obj I = NatTrans.mappingConeFunctor (φ.app I) :=
  (rfl)

/-- The arrows of the cone diagram are the maps of mapping cones induced by the arrows of `D` and
`D'`. -/
-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `D.map e.hom ≫ D.map e.inv = 𝟙 _`, for `D = intervalDiagramMappingCone φ`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side, which is that of the left side only up to unfolding, so
-- that `simp only` with this lemma proves its statement. A goal stated in the type of the left
-- side is left at `b = b` after the rewrite, since `simp` closes that only in the type of `b`;
-- `rw` closes it.
lemma intervalDiagramMappingCone_map {I J : (NonemptyInterval S)ᵒᵖ} (f : I ⟶ J) :
    Eq (α := NatTrans.mappingConeFunctor (φ.app I) ⟶ NatTrans.mappingConeFunctor (φ.app J))
      ((intervalDiagramMappingCone φ).map f)
      (NatTrans.mappingConeFunctorMap (D.map f) (D'.map f) (φ.naturality f).symm) :=
  (rfl)

/-- The inclusion of `D'` into the interval diagram of pointwise mapping cones of `φ`: at an
interval `I`, the inclusion `D'[I] ⟶ mappingConeFunctor (φ.app I)` given on each compact set by
`mappingCone.inr`. -/
def intervalDiagramMappingConeInr : D' ⟶ intervalDiagramMappingCone φ where
  app I := NatTrans.mappingConeInr (φ.app I)
  naturality _ _ f :=
    (NatTrans.mappingConeInr_comp_mappingConeFunctorMap _ _ (φ.naturality f).symm).symm

/-- The component of `intervalDiagramMappingConeInr φ` at an interval `I` and a compact set `K`
is `mappingCone.inr ((φ.app I).app K)`. -/
-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `𝟙 _ ≫ x = x`, for the left side `x`, which it
-- proves while this lemma is untagged.
-- Stated in the type of the right side, as `intervalDiagramMappingCone_map` is.
lemma intervalDiagramMappingConeInr_app_app (I : (NonemptyInterval S)ᵒᵖ)
    (K : (Compacts X)ᵒᵖ) :
    Eq (α := (D'.obj I).obj K ⟶ mappingCone ((φ.app I).app K))
      (((intervalDiagramMappingConeInr φ).app I).app K) (mappingCone.inr ((φ.app I).app K)) :=
  (rfl)

end Diagram

section Total

variable [HasCoproducts.{w'} C] [Finite S] (N : ℤ) [∀ I K, ((D.obj I).obj K).IsStrictlyLE N]
  [∀ I K, ((D'.obj I).obj K).IsStrictlyLE N]

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts hasZeroObject_of_hasInitial_object

omit [HasBinaryBiproducts C] [Finite S] in
/-- An isomorphism `e : D₁ ≅ D₂` of interval diagrams of K-presheaves of cochain complexes induces
an isomorphism of flag totals, formed at `N`, given by the maps of flag totals induced by `e.hom`
and `e.inv`. -/
def intervalDiagramTotalMapIso {D₁ D₂ : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)}
    (e : D₁ ≅ D₂) : intervalDiagramTotal D₁ N ≅ intervalDiagramTotal D₂ N where
  hom := intervalDiagramTotalMap N e.hom
  inv := intervalDiagramTotalMap N e.inv
  hom_inv_id := by rw [← intervalDiagramTotalMap_comp, e.hom_inv_id, intervalDiagramTotalMap_id]
  inv_hom_id := by rw [← intervalDiagramTotalMap_comp, e.inv_hom_id, intervalDiagramTotalMap_id]

omit [HasBinaryBiproducts C] [Finite S] in
/-- The map `(intervalDiagramTotalMapIso N e).hom` is the map of flag totals induced by
`e.hom`. -/
@[simp]
theorem intervalDiagramTotalMapIso_hom
    {D₁ D₂ : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (e : D₁ ≅ D₂) :
    (intervalDiagramTotalMapIso N e).hom = intervalDiagramTotalMap N e.hom :=
  (rfl)

omit [HasBinaryBiproducts C] [Finite S] in
/-- The inverse of `intervalDiagramTotalMapIso N e` is the map of flag totals induced by `e.inv`. -/
@[simp]
theorem intervalDiagramTotalMapIso_inv
    {D₁ D₂ : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (e : D₁ ≅ D₂) :
    (intervalDiagramTotalMapIso N e).inv = intervalDiagramTotalMap N e.inv :=
  (rfl)

/-- The isomorphism `intervalDiagramTotalMappingConeIso` on a compact set `K`:
`TauCeti.IntervalDiagram.extendTotalMappingConeIso` for the map `I ↦ (φ.app I).app K` of interval
diagrams of cochain complexes, followed by the identification of its target with the mapping cone
of the component at `K` of the map of flag totals (`intervalDiagramTotalMap_app_eq_extendMap`). -/
private def intervalDiagramTotalMappingConeIsoApp (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotal (intervalDiagramMappingCone φ) N).obj K ≅
      (NatTrans.mappingConeFunctor (intervalDiagramTotalMap N φ)).obj K :=
  -- The source is, by definition of `intervalDiagramTotal` and `intervalDiagramMappingCone`, the
  -- source of `extendTotalMappingConeIso`.
  IntervalDiagram.extendTotalMappingConeIso (Functor.whiskerRight φ ((evaluation _ _).obj K)) N ≪≫
    mappingCone.mapIso (Iso.refl _) (Iso.refl _)
      (by
        rw [intervalDiagramTotalMap_app_eq_extendMap]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)

private lemma intervalDiagramTotalMappingConeIsoApp_hom (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotalMappingConeIsoApp φ N K).hom =
      (IntervalDiagram.extendTotalMappingConeIso
        (Functor.whiskerRight φ ((evaluation _ _).obj K)) N).hom ≫
        mappingCone.map _ _ (𝟙 _) (𝟙 _) (by
          rw [intervalDiagramTotalMap_app_eq_extendMap]
          exact (Category.comp_id _).trans (Category.id_comp _).symm) :=
  (rfl)

/-- **Flag totals of interval diagrams of K-presheaves commute with mapping cones.** For a map
`φ : D ⟶ D'` of interval diagrams of K-presheaves of cochain complexes on a finite partially
ordered set, whose values on every compact set are strictly supported in degrees `≤ N`, the flag
total of the interval diagram of pointwise mapping cones, formed at `N`, is isomorphic as a
K-presheaf to the mapping cone of the map of flag totals induced by `φ`. On each compact set `K`
it is `TauCeti.IntervalDiagram.extendTotalMappingConeIso` for the map of interval diagrams of
cochain complexes `I ↦ (φ.app I).app K` (`intervalDiagramTotalMappingConeIso_hom_app`). -/
def intervalDiagramTotalMappingConeIso :
    intervalDiagramTotal (intervalDiagramMappingCone φ) N ≅
      NatTrans.mappingConeFunctor (intervalDiagramTotalMap N φ) :=
  NatIso.ofComponents (intervalDiagramTotalMappingConeIsoApp φ N) fun {K L} h ↦ by
    have := IntervalDiagram.extendTotalMappingConeIso_hom_naturality
      (Functor.whiskerRight φ ((evaluation _ _).obj K)) N
      (φ' := Functor.whiskerRight φ ((evaluation _ _).obj L))
      (Functor.whiskerLeft D ((evaluation _ _).map h))
      (Functor.whiskerLeft D' ((evaluation _ _).map h)) (by ext I : 2; simp)
    -- The restriction of the flag total of the cone diagram is by definition
    -- (`intervalDiagramTotal`, `intervalDiagramMappingCone`) the map of extended flag totals on
    -- the left of `this`.
    replace this : (intervalDiagramTotal (intervalDiagramMappingCone φ) N).map h ≫
        (IntervalDiagram.extendTotalMappingConeIso
          (Functor.whiskerRight φ ((evaluation _ _).obj L)) N).hom =
        (IntervalDiagram.extendTotalMappingConeIso
          (Functor.whiskerRight φ ((evaluation _ _).obj K)) N).hom ≫ mappingCone.map _ _ _ _ _ :=
      this
    rw [intervalDiagramTotalMappingConeIsoApp_hom, intervalDiagramTotalMappingConeIsoApp_hom,
      NatTrans.mappingConeFunctor_map]
    refine (Category.assoc _ _ _).symm.trans ((this =≫ _).trans ?_)
    refine (Category.assoc _ _ _).trans ((_ ≫= ?_).trans (Category.assoc _ _ _).symm)
    refine (mappingCone.map_comp ..).symm.trans (Eq.trans ?_ (mappingCone.map_comp ..))
    -- Up to the identities, both sides are the restrictions of the flag totals of `D` and `D'`,
    -- which are by definition (`intervalDiagramTotal`) these maps of extended flag totals.
    congr 1 <;> (rw [Category.comp_id]; exact (Category.id_comp _).symm)

/-- On a compact set `K`, `intervalDiagramTotalMappingConeIso` is the isomorphism
`TauCeti.IntervalDiagram.extendTotalMappingConeIso` of the map of interval diagrams of cochain
complexes `I ↦ (φ.app I).app K`, followed by the identity of the mapping cone. -/
lemma intervalDiagramTotalMappingConeIso_hom_app (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotalMappingConeIso φ N).hom.app K =
      (IntervalDiagram.extendTotalMappingConeIso
        (Functor.whiskerRight φ ((evaluation _ _).obj K)) N).hom ≫
        mappingCone.map _ _ (𝟙 _) (𝟙 _)
          (by
        rw [intervalDiagramTotalMap_app_eq_extendMap]
        exact (Category.comp_id _).trans (Category.id_comp _).symm) :=
  (rfl)

/-- **Compatibility of `intervalDiagramTotalMappingConeIso` with `mappingCone.inr`.** The map of
flag totals induced by the inclusion `intervalDiagramMappingConeInr φ` of `D'` into the cone
diagram, followed by `intervalDiagramTotalMappingConeIso`, is the inclusion `mappingCone.inr` of
the map of flag totals induced by `φ`, on every compact set. -/
@[reassoc]
lemma intervalDiagramTotalMap_inr_comp_intervalDiagramTotalMappingConeIso_hom :
    intervalDiagramTotalMap N (intervalDiagramMappingConeInr φ) ≫
        (intervalDiagramTotalMappingConeIso φ N).hom =
      NatTrans.mappingConeInr (intervalDiagramTotalMap N φ) := by
  ext K : 2
  have := IntervalDiagram.extendMap_totalMap_mappingConeInr_comp_extendTotalMappingConeIso_hom
    (Functor.whiskerRight φ ((evaluation _ _).obj K)) N
  rw [NatTrans.comp_app, intervalDiagramTotalMappingConeIso_hom_app,
    NatTrans.mappingConeInr_app, intervalDiagramTotalMap_app_eq_extendMap]
  -- The map of interval diagrams of cochain complexes induced at `K` by
  -- `intervalDiagramMappingConeInr φ` is by definition the inclusion in `this`.
  erw [reassoc_of% this]
  -- `mappingCone.map` is by definition a `mappingCone.desc` whose restriction along `inr` is the
  -- identity followed by `inr`.
  exact (mappingCone.inr_desc ..).trans (Category.id_comp _)

end Total

end TopCat.KPresheaf
