/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCylinder
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.PartialModule
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Boundary
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalObjMap
public import TauCeti.Algebra.Homology.Monoidal.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import SymplecticGeometry.Algebra.Category.ModuleCat.Colimits
import SymplecticGeometry.Algebra.Homology.ModelCategory.Projective
import SymplecticGeometry.Algebra.Homology.TopDegreeColimits
import TauCeti.CategoryTheory.ObjectProperty.Resolving.Basic

/-!
# The boundary colimit of a flow module, and cofibrant flow modules

For a flow module `W` in a monoidal category `C`, a predicate `empty` on the objects of `C` and a
triple `t`, the boundary colimit of `W` at `t` is the colimit of the objects `W.totalObj s` over
the strata `s` of `W` at `t` other than the top stratum, along the maps `FlowModule.stratumMap`
between them [Pardon2016, §7.4]. The total maps
`FlowModule.totalMap W s : W.totalObj s ⟶ W.obj t` are compatible with these maps, so they induce
the boundary inclusion from the boundary colimit to `W.obj t`. The boundary strata
(`FlowModule.boundaryStrata`), and the order of factors `FlowModule.factorLT` along which the
cofibrant replacement is built, are defined in `FlowCategory/Stratum/Boundary.lean`.

For flow modules of cochain complexes of modules over a commutative ring, with `IsZero` as the
predicate `empty`, a flow module is cofibrant [Pardon2016, §7.4] when every object is projective
in each degree, and in each degree every boundary inclusion is a monomorphism, that is an
injective linear map, with projective cokernel.

## Main definitions and results

* `FlowModule.boundaryDiagram W empty t`: the functor `s ↦ W.totalObj s` on the boundary strata,
  the restriction of `FlowModule.totalObjFunctor W t`.
* `FlowModule.boundaryColimit W empty t`: its colimit, with the extensionality lemma
  `FlowModule.boundaryColimit.hom_ext` for maps out of it.
* `FlowModule.boundaryInclusion W empty t : W.boundaryColimit empty t ⟶ W.obj t`, induced by the
  total maps; `FlowModule.ι_boundaryInclusion` says that it restricts to `FlowModule.totalMap`
  on every boundary stratum.
* `FlowModule.boundaryProd W empty h`, `FlowModule.boundaryFace W empty h`: for `W` with zero
  morphisms, the maps from the sources of a product map or a face map into `t` to the boundary
  colimit, by the colimit injection at the boundary stratum that
  `FlowModule.prod_top_mem_boundaryStrata` or `FlowModule.face_top_mem_boundaryStrata` gives
  where the sources lie in the support, and `0` elsewhere.
  `FlowModule.boundaryProd_comp_boundaryInclusion` and
  `FlowModule.boundaryFace_comp_boundaryInclusion`: followed by the boundary inclusion, they give
  the product map and the face map of `W` whose sources lie in the support.
  `FlowModule.face_whiskerRight_boundaryProd` and `FlowModule.whiskerLeft_face_boundaryProd`:
  the identities `FlowModule.prod_face_left` and `FlowModule.prod_face_right` for these maps,
  where the outer sources lie in the support; both sides are the colimit injection at a boundary
  stratum of codimension two. `FlowModule.stratumMap_comp_colimit_ι`: the colimit injections
  commute with the maps between boundary strata.
  `FlowModule.boundaryProd_assoc`: the maps `FlowModule.boundaryProd` are associative, on
  triples in the support.
* `FlowModule.face_comp_boundaryFace`: a face map followed by `FlowModule.boundaryFace` is the
  colimit injection at the face of a face of a top stratum, by
  `FlowModule.stratumMap_face_face_top`; so `FlowModule.face_comp_boundaryFace_eq`, the
  face–face identity of `FlowModule.boundaryFace`, follows from `Stratum.face_face`.
* `FlowModule.boundaryColimitMap f hf t`: the map between boundary colimits induced by a map of
  flow modules `f : W ⟶ W'` with `W.support empty ⊆ W'.support empty`, from the maps
  `FlowModule.totalObjMap f s`; `FlowModule.ι_boundaryColimitMap` gives it on the colimit
  injections, `FlowModule.boundaryColimitMap_boundaryInclusion` says that it commutes with the
  boundary inclusions, and `FlowModule.boundaryColimitMap_id` and
  `FlowModule.boundaryColimitMap_comp` that it is functorial.
* `FlowModule.iSup_range_homologyMap_ι_boundaryColimit`: for flow modules of cochain complexes of
  modules whose objects along the boundary strata are strictly bounded above by `n`, the homology
  of the boundary colimit in degree `n` is spanned by the images of the homology of these
  objects.
* `FlowModule.IsCofibrant W`: the cofibrant flow modules of cochain complexes of modules, and
  `FlowModule.isCofibrant_of_isZero`: a flow module whose objects are all zero is cofibrant.
* `FlowModule.IsCofibrant.projective_boundaryColimit`: the boundary colimits of a cofibrant flow
  module are projective in each degree, as the first terms of split short exact sequences.
* `FlowModule.IsCofibrant.hasLiftingProperty_boundaryInclusion`: at a triple whose object is
  bounded above, the boundary inclusion of a cofibrant flow module has the left lifting property
  with respect to every epimorphism of complexes that is a quasi-isomorphism, by
  `CochainComplex.hasLiftingProperty_of_isStrictlyLE`. These lifts are those of the inductive
  steps of [Pardon2016, Proposition 7.5.5].

### One step of the cofibrant replacement

The cofibrant replacement of `W` [Pardon2016, §7.4] is built one triple at a time. A step starts
from a partial flow module `M` on a set `S` of triples with a map `f : M ⟶ W` on `S`
(`PartialFlowModule.Hom M (W.toPartial S)`), and adds a triple `t`.

* `FlowModule.isFactorConvex_of_subset_support`: a set of triples in the support of `W` that
  contains the predecessors of its triples in the order `FlowModule.factorLT` is factor-convex.
* `FlowModule.IsNextTriple W S t`: the conditions on `S` and `t` that the recursion over
  `FlowModule.factorLT W IsZero` supplies. Under them `S` and `insert t S` are factor-convex
  (`FlowModule.IsNextTriple.isFactorConvex`, `FlowModule.IsNextTriple.isFactorConvex_insert`),
  and the boundary strata at `t` of the extension by zero of `M` have their factors in `S`
  (`FlowModule.IsNextTriple.mem_of_mem_boundaryStrata`), as the support of that extension lies
  in the support of `W` (`PartialFlowModule.support_extend_subset`, in
  `FlowCategory/PartialModule.lean`).
* `PartialFlowModule.Hom.extendApp f`: the maps from the objects of `M.extend hS` to those of
  `W`, which commute with the product and face maps on `S`
  (`PartialFlowModule.Hom.isHomOn_extendApp`), and are those of `f` on `S`
  (`PartialFlowModule.Hom.extendObjIso_inv_comp_extendApp`).
* `PartialFlowModule.Hom.boundaryMap f hS empty t hT`: the map from the boundary colimit of
  `M.extend hS` at `t` to `W.obj t` that is, on each boundary stratum, the map
  `FlowModule.totalObjFamilyMap` of these maps followed by the total map of `W`
  (`PartialFlowModule.Hom.ι_boundaryMap`). The object of the new triple is the mapping cylinder
  `CochainComplex.mappingCylinder` of this map, with its projection
  `CochainComplex.mappingCylinder.π` to `W.obj t`.
* `PartialFlowModule.Hom.cylinderProd` and `PartialFlowModule.Hom.cylinderFace`: the product
  and face maps into the new triple, the maps `FlowModule.boundaryProd` and
  `FlowModule.boundaryFace` of the extension by zero of `M` followed by
  `CochainComplex.mappingCylinder.ι₀`, so zero where a source lies off the support.
  `PartialFlowModule.Hom.face_whiskerRight_cylinderProd` and
  `PartialFlowModule.Hom.whiskerLeft_face_cylinderProd`: they satisfy the identities
  `FlowModule.prod_face_left` and `FlowModule.prod_face_right` with the maps of the extension by
  zero of `M`, at all triples.
  `PartialFlowModule.Hom.cylinderProd_assoc`: these product maps are associative, as those of a
  flow module are.
  `PartialFlowModule.Hom.face_comp_cylinderFace_eq`: the face–face identity of
  `PartialFlowModule.Hom.cylinderFace`.
* `FlowModule.IsNextTriple.ne_of_isProd` and `FlowModule.IsNextTriple.ne_of_isFace`: the new
  triple is a source of no product or face map whose triples lie in `insert t S`, since it would
  precede the target (`FlowModule.IsNextTriple.mem_of_factorLT_of_mem_insert`) and so lie in `S`.
* `PartialFlowModule.Hom.cylinderInsertData f hT`: the mapping cylinder with the maps
  `PartialFlowModule.Hom.cylinderProd` and `PartialFlowModule.Hom.cylinderFace`, as the data
  `PartialFlowModule.InsertData` that adds `t` to `M`; and
  `PartialFlowModule.Hom.extendCylinder f hT`, the partial flow module on `insert t S` that it
  gives, which restricts to `M` on `S` (`PartialFlowModule.Hom.restrict_extendCylinder`) and
  has the mapping cylinder at `t` (`PartialFlowModule.Hom.extendCylinder_obj_self`), with
  the maps `PartialFlowModule.Hom.cylinderProd` and `PartialFlowModule.Hom.cylinderFace` into it
  (`PartialFlowModule.Hom.extendCylinder_prod_self`,
  `PartialFlowModule.Hom.extendCylinder_face_self`), read through the identifications
  `PartialFlowModule.Hom.extendCylinderObjIso` and
  `PartialFlowModule.Hom.extendCylinderObjSelfIso` of its objects.
* `PartialFlowModule.Hom.cylinderInsertData_prod_π` and
  `PartialFlowModule.Hom.cylinderInsertData_face_π`: the product and face maps into the cylinder,
  followed by its projection `CochainComplex.mappingCylinder.π` to `W.obj t`, are those of `W`
  after `f`. Hence `PartialFlowModule.Hom.extendCylinderHom f hT`, the map from
  `PartialFlowModule.Hom.extendCylinder f hT` to `W` on `insert t S`, built by
  `PartialFlowModule.InsertData.toPartialFlowModuleHom`: it is `f` on `S`
  (`PartialFlowModule.Hom.extendCylinderHom_app_of_mem`) and the projection of the cylinder at
  `t` (`PartialFlowModule.Hom.extendCylinderHom_app_self`).

## Implementation notes

The boundary colimit is taken under a `HasColimit` hypothesis on its diagram, which is indexed
by a type in the universe of the generators. Mathlib's monoidal structure on cochain complexes of
modules (`HomologicalComplex.monoidalCategory`) asks for modules in the universe of the ring, so
these colimits exist whenever that universe contains the one of the generators; the example at
the end of the file takes both the same. `FlowModule.IsCofibrant` takes the hypothesis for every
triple.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (W : FlowModule P C) (empty : C → Prop) (t : Triple P)

/-! ### The boundary colimit -/

/-- The objects of a flow module `W` along its boundary strata at `t`: the restriction of
`FlowModule.totalObjFunctor W t` to the poset `FlowModule.boundaryStrata W empty t`. -/
-- An `abbrev` with explicit fields, so that its objects are `W.totalObj s.val` at reducible
-- transparency, and `simp` can reassociate composites through them.
noncomputable abbrev boundaryDiagram : W.boundaryStrata empty t ⥤ C where
  obj s := W.totalObj s.val
  map f := W.stratumMap (leOfHom f)

/-- The boundary colimit of a flow module `W` at a triple `t` [Pardon2016, §7.4]: the colimit of
the objects `W.totalObj s` over the strata `s` of `W` at `t` other than the top stratum. -/
noncomputable abbrev boundaryColimit [HasColimit (W.boundaryDiagram empty t)] : C :=
  colimit (W.boundaryDiagram empty t)

variable {W empty t} in
/-- Two maps out of the boundary colimit are equal when they agree on every boundary stratum. -/
@[ext]
theorem boundaryColimit.hom_ext [HasColimit (W.boundaryDiagram empty t)] {X : C}
    {f g : W.boundaryColimit empty t ⟶ X}
    (h : ∀ s, colimit.ι (W.boundaryDiagram empty t) s ≫ f =
      colimit.ι (W.boundaryDiagram empty t) s ≫ g) : f = g :=
  colimit.hom_ext h

variable {W empty t} in
/-- For boundary strata `s ≤ s'`, the map of `W` from `s` to `s'` followed by the colimit
injection at `s'` is the colimit injection at `s`. -/
@[reassoc (attr := simp)]
theorem stratumMap_comp_colimit_ι [HasColimit (W.boundaryDiagram empty t)] {s s' : Stratum t}
    (hs : s ∈ W.boundaryStrata empty t) (hs' : s' ∈ W.boundaryStrata empty t) (hle : s ≤ s') :
    W.stratumMap hle ≫ colimit.ι (W.boundaryDiagram empty t) ⟨s', hs'⟩ =
      colimit.ι (W.boundaryDiagram empty t) ⟨s, hs⟩ :=
  colimit.w (W.boundaryDiagram empty t) (homOfLE (Subtype.mk_le_mk.2 hle))

/-- The boundary inclusion of a flow module `W` at a triple `t`: the map from the boundary colimit
to `W.obj t` that restricts to the total map `FlowModule.totalMap W s` on every boundary stratum
`s`. -/
noncomputable def boundaryInclusion [HasColimit (W.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ⟶ W.obj t :=
  colimit.desc _
    { pt := W.obj t
      ι :=
        { app s := W.totalMap s.val
          naturality _ _ f := by
            simp only [Functor.const_obj_map]
            exact (W.stratumMap_comp_totalMap (leOfHom f)).trans (Category.comp_id _).symm } }

/-- The boundary inclusion restricts to the total map on every boundary stratum. -/
@[reassoc (attr := simp)]
theorem ι_boundaryInclusion [HasColimit (W.boundaryDiagram empty t)]
    (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ W.boundaryInclusion empty t = W.totalMap s.val :=
  colimit.ι_desc _ _

/-! ### The product and face maps through the boundary inclusion -/

section ProdFace

variable {W empty t} [HasZeroMorphisms C] [HasColimit (W.boundaryDiagram empty t)]
  {t₁ t₂ t' : Triple P} {k : ℕ}

variable (W empty) in
open Classical in
/-- The map from the source of the product map of `h : t.IsProd t₁ t₂` to the boundary colimit
of `W` at `t`: for `t₁` and `t₂` in the support of `W`, the identification of
`W.obj t₁ ⊗ W.obj t₂` with the object along the boundary stratum
`Stratum.prod h (top t₁) (top t₂)`, followed by the colimit injection there; and `0` otherwise. -/
noncomputable def boundaryProd (h : t.IsProd t₁ t₂) :
    W.obj t₁ ⊗ W.obj t₂ ⟶ W.boundaryColimit empty t :=
  if hm : t₁ ∈ W.support empty ∧ t₂ ∈ W.support empty then
    (W.obj t₁ ◁ (ρ_ (W.obj t₂)).inv) ≫ eqToHom (W.totalObj_prod_top h).symm ≫
      colimit.ι (W.boundaryDiagram empty t) ⟨_, prod_top_mem_boundaryStrata h hm.1 hm.2⟩
  else 0

variable (W empty) in
open Classical in
/-- The map from the source of the face map of `h : t.IsFace k t'` to the boundary colimit of `W`
at `t`: for `t'` in the support of `W`, the identification of `W.obj t'` with the object along the
boundary stratum `(top t').face h`, followed by the colimit injection there; and `0` otherwise. -/
noncomputable def boundaryFace (h : t.IsFace k t') : W.obj t' ⟶ W.boundaryColimit empty t :=
  if hm : t' ∈ W.support empty then
    (W.totalObjTopIso t').inv ≫ eqToHom (W.totalObj_face h (Stratum.top t')).symm ≫
      colimit.ι (W.boundaryDiagram empty t) ⟨_, face_top_mem_boundaryStrata h hm⟩
  else 0

theorem boundaryProd_of_mem (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty)
    (h₂ : t₂ ∈ W.support empty) :
    W.boundaryProd empty h = (W.obj t₁ ◁ (ρ_ (W.obj t₂)).inv) ≫
      eqToHom (W.totalObj_prod_top h).symm ≫
        colimit.ι (W.boundaryDiagram empty t) ⟨_, prod_top_mem_boundaryStrata h h₁ h₂⟩ :=
  dite_eq_left ⟨h₁, h₂⟩

theorem boundaryProd_of_notMem (h : t.IsProd t₁ t₂)
    (hm : ¬(t₁ ∈ W.support empty ∧ t₂ ∈ W.support empty)) : W.boundaryProd empty h = 0 :=
  dite_eq_right hm

theorem boundaryFace_of_mem (h : t.IsFace k t') (h' : t' ∈ W.support empty) :
    W.boundaryFace empty h = (W.totalObjTopIso t').inv ≫
      eqToHom (W.totalObj_face h (Stratum.top t')).symm ≫
        colimit.ι (W.boundaryDiagram empty t) ⟨_, face_top_mem_boundaryStrata h h'⟩ :=
  dite_eq_left h'

theorem boundaryFace_of_notMem (h : t.IsFace k t') (h' : t' ∉ W.support empty) :
    W.boundaryFace empty h = 0 :=
  dite_eq_right h'

/-- The product map of `h : t.IsProd t₁ t₂`, for `t₁` and `t₂` in the support of `W`, factors
through the boundary inclusion at `t`, by `FlowModule.boundaryProd`. -/
@[reassoc]
theorem boundaryProd_comp_boundaryInclusion (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty)
    (h₂ : t₂ ∈ W.support empty) :
    W.boundaryProd empty h ≫ W.boundaryInclusion empty t = W.prod h := by
  rw [boundaryProd_of_mem h h₁ h₂, Category.assoc, Category.assoc, ι_boundaryInclusion,
    totalMap_prod_top]
  simp

/-- The face map of `h : t.IsFace k t'`, for `t'` in the support of `W`, factors through the
boundary inclusion at `t`, by `FlowModule.boundaryFace`. -/
@[reassoc]
theorem boundaryFace_comp_boundaryInclusion (h : t.IsFace k t') (h' : t' ∈ W.support empty) :
    W.boundaryFace empty h ≫ W.boundaryInclusion empty t = W.face h := by
  rw [boundaryFace_of_mem h h', Category.assoc, Category.assoc, ι_boundaryInclusion,
    totalMap_face_top]
  simp

open Stratum

variable {t₁' : Triple P} {j : ℕ}

/-- The identity `FlowModule.prod_face_left` for the maps into the boundary colimit: for a face
map `h₁ : t₁.IsFace j t₁'` of the first source of `h : t.IsProd t₁ t₂`, with `t₁'` and `t₂` in the
support of `W`, the face map of `t₁` followed by `FlowModule.boundaryProd` is the product map of
`h' : t'.IsProd t₁' t₂` followed by `FlowModule.boundaryFace` at `hf : t.IsFace j t'`. Both are
the colimit injection at the boundary stratum `Stratum.prod h ((top t₁').face h₁) (top t₂)`, of
codimension two. -/
@[reassoc]
theorem face_whiskerRight_boundaryProd (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂)
    (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') (ht₁' : t₁' ∈ W.support empty)
    (ht₂ : t₂ ∈ W.support empty) :
    (W.face h₁ ▷ W.obj t₂) ≫ W.boundaryProd empty h = W.prod h' ≫ W.boundaryFace empty hf := by
  have ht₁ := W.face_mem_support empty h₁ ht₁'
  have ht' := W.prod_mem_support empty h' ht₁' ht₂
  have hle := prod_le_prod h (Stratum.le_top ((top t₁').face h₁)) (le_refl (top t₂))
  have hs₀ := prod_mem_boundaryStrata h (W.face_mem_strata h₁ (top_mem_strata_iff.2 ht₁'))
    (top_mem_strata_iff.2 ht₂)
  have e := Stratum.prod_face_left h₁ h h' hf (top t₁') (top t₂)
  have hL := (stratumMap_comp_colimit_ι hs₀ (prod_top_mem_boundaryStrata h ht₁ ht₂) hle).symm
  have hR := (stratumMap_comp_colimit_ι hs₀ (face_top_mem_boundaryStrata hf ht')
    (e.trans_le (face_le_face hf (Stratum.le_top _)))).symm
  rw [stratumMap_prod_face_top_left] at hL
  rw [W.stratumMap_eq_eqToHom_comp e (face_le_face hf (Stratum.le_top _)),
    stratumMap_face_prod_top] at hR
  rw [boundaryProd_of_mem h ht₁ ht₂, boundaryFace_of_mem hf ht']
  trans (W.obj t₁' ◁ (ρ_ (W.obj t₂)).inv) ≫
    (eqToHom (by rw [totalObj_def, factors_prod, factors_face, factors_top, factors_top]; rfl) :
      _ ⟶ W.totalObj (Stratum.prod h ((top t₁').face h₁) (top t₂))) ≫
    colimit.ι (W.boundaryDiagram empty t) ⟨_, hs₀⟩
  · rw [hL, ← whisker_exchange_assoc]
    simp
  · rw [hR]
    simp [totalObjTopIso_def]

/-- The identity `FlowModule.prod_face_right` for the maps into the boundary colimit: for a face
map `h₂ : t₂.IsFace j t₂'` of the second source of `h : t.IsProd t₁ t₂`, with `t₁` and `t₂'` in the
support of `W`, the face map of `t₂` followed by `FlowModule.boundaryProd` is the product map of
`h' : t'.IsProd t₁ t₂'` followed by `FlowModule.boundaryFace` at `hf : t.IsFace (t₁.n + j) t'`. -/
@[reassoc]
theorem whiskerLeft_face_boundaryProd {t₂' : Triple P} (h₂ : t₂.IsFace j t₂')
    (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂') (hf : t.IsFace (t₁.n + j) t')
    (ht₁ : t₁ ∈ W.support empty) (ht₂' : t₂' ∈ W.support empty) :
    (W.obj t₁ ◁ W.face h₂) ≫ W.boundaryProd empty h = W.prod h' ≫ W.boundaryFace empty hf := by
  have ht₂ := W.face_mem_support empty h₂ ht₂'
  have ht' := W.prod_mem_support empty h' ht₁ ht₂'
  have hle := prod_le_prod h (le_refl (top t₁)) (Stratum.le_top ((top t₂').face h₂))
  have hs₀ := prod_mem_boundaryStrata h (top_mem_strata_iff.2 ht₁)
    (W.face_mem_strata h₂ (top_mem_strata_iff.2 ht₂'))
  have e := Stratum.prod_face_right h₂ h h' hf (top t₁) (top t₂')
  have hL := (stratumMap_comp_colimit_ι hs₀ (prod_top_mem_boundaryStrata h ht₁ ht₂) hle).symm
  have hR := (stratumMap_comp_colimit_ι hs₀ (face_top_mem_boundaryStrata hf ht')
    (e.trans_le (face_le_face hf (Stratum.le_top _)))).symm
  rw [stratumMap_prod_face_top_right] at hL
  rw [W.stratumMap_eq_eqToHom_comp e (face_le_face hf (Stratum.le_top _)),
    stratumMap_face_prod_top] at hR
  rw [boundaryProd_of_mem h ht₁ ht₂, boundaryFace_of_mem hf ht']
  trans (W.obj t₁ ◁ (ρ_ (W.obj t₂')).inv) ≫
    (eqToHom (by rw [totalObj_def, factors_prod, factors_face, factors_top, factors_top]; rfl) :
      _ ⟶ W.totalObj (Stratum.prod h (top t₁) ((top t₂').face h₂))) ≫
    colimit.ι (W.boundaryDiagram empty t) ⟨_, hs₀⟩
  · rw [hL]
    simp
  · rw [hR]
    simp [totalObjTopIso_def]

/-- Associativity of the maps into the boundary colimit: for the two ways of writing `t` as a
product of `t₁`, `t₂` and `t₃`, all in the support of `W`, the product map `W.prod h₁₂` followed
by `W.boundaryProd empty h` agrees, up to the associator, with the product map `W.prod h₂₃`
followed by `W.boundaryProd empty h'`. -/
@[reassoc]
theorem boundaryProd_assoc {t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂)
    (h : t.IsProd t₁₂ t₃) (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃)
    (hm₁ : t₁ ∈ W.support empty) (hm₂ : t₂ ∈ W.support empty) (hm₃ : t₃ ∈ W.support empty) :
    (W.prod h₁₂ ▷ W.obj t₃) ≫ W.boundaryProd empty h =
      (α_ _ _ _).hom ≫ (W.obj t₁ ◁ W.prod h₂₃) ≫ W.boundaryProd empty h' := by
  have hm₁₂ := W.prod_mem_support empty h₁₂ hm₁ hm₂
  have hm₂₃ := W.prod_mem_support empty h₂₃ hm₂ hm₃
  -- the boundary stratum with the factors `t₁`, `t₂`, `t₃`, written in both ways
  let s₀ := Stratum.prod h (Stratum.prod h₁₂ (Stratum.top t₁) (Stratum.top t₂)) (Stratum.top t₃)
  let s₀' := Stratum.prod h' (Stratum.top t₁) (Stratum.prod h₂₃ (Stratum.top t₂) (Stratum.top t₃))
  have hs : s₀ = s₀' := Stratum.prod_assoc h₁₂ h h₂₃ h' _ _ _
  have hs₀ : s₀ ∈ W.boundaryStrata empty t := prod_mem_boundaryStrata h
    (W.prod_mem_strata h₁₂ (top_mem_strata_iff.2 hm₁) (top_mem_strata_iff.2 hm₂))
    (top_mem_strata_iff.2 hm₃)
  have hs₀' : s₀' ∈ W.boundaryStrata empty t := hs ▸ hs₀
  have e₁ : s₀.merge 1 one_pos (by simp [s₀]) =
      Stratum.prod h (Stratum.top t₁₂) (Stratum.top t₃) := by
    rw [Stratum.merge_prod_left h _ _ 1 one_pos (by simp), Stratum.merge_prod_top]
  have e₂ : s₀'.merge ((Stratum.top t₁).m + 1) (by omega) (by simp [s₀']) =
      Stratum.prod h' (Stratum.top t₁) (Stratum.top t₂₃) := by
    rw [Stratum.merge_prod_right h' _ _ 1 one_pos (by simp), Stratum.merge_prod_top]
  have p₀ : W.obj t₁ ⊗ W.obj t₂ ⊗ W.obj t₃ ⊗ 𝟙_ C = W.totalObj s₀ := by
    rw [totalObj_def, Stratum.factors_prod, Stratum.factors_prod, Stratum.factors_top,
      Stratum.factors_top, Stratum.factors_top]
    rfl
  have p₀' : W.obj t₁ ⊗ W.obj t₂ ⊗ W.obj t₃ ⊗ 𝟙_ C = W.totalObj s₀' := p₀.trans (by rw [hs])
  calc _ = (α_ _ _ _).hom ≫ (W.obj t₁ ◁ W.obj t₂ ◁ (ρ_ _).inv) ≫ eqToHom p₀ ≫
        colimit.ι (W.boundaryDiagram empty t) ⟨s₀, hs₀⟩ := by
        rw [boundaryProd_of_mem h hm₁₂ hm₃,
          ← stratumMap_comp_colimit_ι hs₀ (prod_top_mem_boundaryStrata h hm₁₂ hm₃)
            (e₁ ▸ s₀.le_merge 1 one_pos _),
          W.stratumMap_eq_comp_eqToHom (s₀.le_merge 1 one_pos _) e₁, stratumMap_merge,
          W.mergeMap_eq_listProdMap _ 1 one_pos _ h₁₂ (pre := []) (post := [t₃]) rfl
            (by simp [s₀, Stratum.factors_prod, Stratum.factors_top])
            (by rw [e₁]; simp [Stratum.factors_prod, Stratum.factors_top])]
        simp only [listProdMap_nil, Category.assoc, eqToHom_trans_assoc]
        -- the objects `listTensor W.obj l` of explicit lists are iterated tensor products
        dsimp only [TauCeti.listTensor_cons, TauCeti.listTensor_nil, List.nil_append]
        simp only [eqToHom_refl, Category.id_comp]
        have hnat : W.prod h₁₂ ▷ W.obj t₃ ≫ W.obj t₁₂ ◁ (ρ_ (W.obj t₃)).inv =
            (α_ _ _ _).hom ≫ W.obj t₁ ◁ W.obj t₂ ◁ (ρ_ (W.obj t₃)).inv ≫ (α_ _ _ _).inv ≫
              W.prod h₁₂ ▷ (W.obj t₃ ⊗ 𝟙_ C) := by
          monoidal
        rw [reassoc_of% hnat]
    _ = (α_ _ _ _).hom ≫ (W.obj t₁ ◁ W.obj t₂ ◁ (ρ_ _).inv) ≫ eqToHom p₀' ≫
        colimit.ι (W.boundaryDiagram empty t) ⟨s₀', hs₀'⟩ := by
      rw [← colimit.eqToHom_comp_ι _
          (Subtype.ext hs : (⟨s₀, hs₀⟩ : W.boundaryStrata empty t) = ⟨s₀', hs₀'⟩),
        eqToHom_trans_assoc]
    _ = _ := by
        rw [boundaryProd_of_mem h' hm₁ hm₂₃,
          ← stratumMap_comp_colimit_ι hs₀' (prod_top_mem_boundaryStrata h' hm₁ hm₂₃)
            (e₂ ▸ s₀'.le_merge _ _ _),
          W.stratumMap_eq_comp_eqToHom (s₀'.le_merge _ _ _) e₂, stratumMap_merge,
          W.mergeMap_eq_listProdMap _ _ _ _ h₂₃ (pre := [t₁]) (post := []) (by simp)
            (by simp [s₀', Stratum.factors_prod, Stratum.factors_top])
            (by rw [e₂]; simp [Stratum.factors_prod, Stratum.factors_top])]
        simp only [listProdMap_nil, listProdMap_cons, Category.assoc, eqToHom_trans_assoc]
        -- the objects `listTensor W.obj l` of explicit lists are iterated tensor products
        dsimp only [TauCeti.listTensor_cons, TauCeti.listTensor_nil, List.nil_append,
          List.cons_append]
        simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.whiskerLeft_comp_assoc]
        have hnat : W.obj t₁ ◁ W.obj t₂ ◁ (ρ_ (W.obj t₃)).inv ≫ W.obj t₁ ◁ (α_ _ _ _).inv ≫
            W.obj t₁ ◁ W.prod h₂₃ ▷ 𝟙_ C = W.obj t₁ ◁ W.prod h₂₃ ≫ W.obj t₁ ◁ (ρ_ _).inv := by
          monoidal
        rw [reassoc_of% hnat]

/-- For face maps `h₁ : t.IsFace k t₁` and `h₂ : t₁.IsFace j t₂` with `t₂` in the support of `W`,
the face map of `h₂` followed by `FlowModule.boundaryFace W empty h₁` is the colimit injection at
the boundary stratum `((top t₂).face h₂).face h₁`, after the identification of `W.obj t₂` with
the object along that stratum. -/
theorem face_comp_boundaryFace {j : ℕ} (h₁ : t.IsFace k t₁) (h₂ : t₁.IsFace j t₂)
    (h' : t₂ ∈ W.support empty) :
    W.face h₂ ≫ W.boundaryFace empty h₁ = (W.totalObjTopIso t₂).inv ≫
      eqToHom ((W.totalObj_face h₁ _).trans (W.totalObj_face h₂ _)).symm ≫
        colimit.ι (W.boundaryDiagram empty t)
          ⟨_, face_mem_boundaryStrata h₁ (W.face_mem_strata h₂ (top_mem_strata_iff.2 h'))⟩ := by
  rw [boundaryFace_of_mem h₁ (W.face_mem_support empty h₂ h'),
    ← stratumMap_comp_colimit_ι
      (face_mem_boundaryStrata h₁ (W.face_mem_strata h₂ (top_mem_strata_iff.2 h')))
      (face_top_mem_boundaryStrata h₁ (W.face_mem_support empty h₂ h'))
      (Stratum.face_le_face h₁ ((Stratum.top t₂).face h₂).le_top)]
  simp [stratumMap_face_face_top]

/-- The face–face identity of `FlowModule.boundaryFace`: for interior vertices `j < k` of `t.σ`
and face maps omitting first `k` and then `j`, or first `j` and then `k - 1`, with `t₂` in the
support of `W`, the face map into `t₁` followed by `boundaryFace` along `h₁` is the face map into
`t₃` followed by `boundaryFace` along `h₃`, as `FlowModule.face_face` says of the face maps
of `W`. -/
theorem face_comp_boundaryFace_eq {t₃ : Triple P} {j : ℕ} (hjk : j < k) (h₁ : t.IsFace k t₁)
    (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂)
    (h' : t₂ ∈ W.support empty) :
    W.face h₂ ≫ W.boundaryFace empty h₁ = W.face h₄ ≫ W.boundaryFace empty h₃ := by
  rw [face_comp_boundaryFace h₁ h₂ h', face_comp_boundaryFace h₃ h₄ h',
    ← colimit.eqToHom_comp_ι (W.boundaryDiagram empty t)
      (j := ⟨_, face_mem_boundaryStrata h₃ (W.face_mem_strata h₄ (top_mem_strata_iff.2 h'))⟩)
      (Subtype.ext (Stratum.face_face hjk h₁ h₂ h₃ h₄ _).symm)]
  simp

end ProdFace

/-! ### Naturality of the boundary colimit -/

section Map

variable {W W' W'' : FlowModule P C} {empty t}

variable (f : W ⟶ W') (g : W' ⟶ W'') (hf : W.support empty ⊆ W'.support empty)
  (hg : W'.support empty ⊆ W''.support empty)

/-- The map between boundary colimits induced by a map of flow modules `f : W ⟶ W'` whose
source has its support in that of its target. It is induced by the natural transformation
`FlowModule.totalObjFunctorMap f t`, restricted to the boundary strata of `W`, and by the inclusion
of these among the boundary strata of `W'`: on the boundary stratum `s` of `W` at `t`, it is the
map `FlowModule.totalObjMap f s` followed by the colimit injection of `W'` at `s`. -/
noncomputable def boundaryColimitMap (f : W ⟶ W') (hf : W.support empty ⊆ W'.support empty)
    (t : Triple P) [HasColimit (W.boundaryDiagram empty t)]
    [HasColimit (W'.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ⟶ W'.boundaryColimit empty t :=
  let E : W.boundaryStrata empty t ⥤ W'.boundaryStrata empty t :=
    Monotone.functor fun _ _ h ↦
      (Set.inclusion_le_inclusion (boundaryStrata_subset_of_support_subset hf)).2 h
  -- `W.boundaryDiagram empty t` is `(Subtype.val_monotone _).functor ⋙ W.totalObjFunctor t` by
  -- definition, so the whiskered transformation has the type of `α`.
  let α : W.boundaryDiagram empty t ⟶ E ⋙ W'.boundaryDiagram empty t :=
    Functor.whiskerLeft (Subtype.val_monotone _).functor (totalObjFunctorMap f t)
  colimit.desc _
    ((Cocone.precompose α).obj ((colimit.cocone (W'.boundaryDiagram empty t)).whisker E))

/-- The map between boundary colimits restricts, on a boundary stratum `s` of `W`, to
`FlowModule.totalObjMap f s` followed by the colimit injection of `W'` at `s`. -/
@[reassoc (attr := simp)]
theorem ι_boundaryColimitMap [HasColimit (W.boundaryDiagram empty t)]
    [HasColimit (W'.boundaryDiagram empty t)] (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ boundaryColimitMap f hf t =
      totalObjMap f s.val ≫ colimit.ι (W'.boundaryDiagram empty t)
        (Set.inclusion (boundaryStrata_subset_of_support_subset hf) s) :=
  colimit.ι_desc _ _

/-- The map between boundary colimits commutes with the boundary inclusions:
`boundaryColimitMap f hf t ≫ W'.boundaryInclusion empty t =
W.boundaryInclusion empty t ≫ f.app t`. -/
@[reassoc (attr := simp)]
theorem boundaryColimitMap_boundaryInclusion [HasColimit (W.boundaryDiagram empty t)]
    [HasColimit (W'.boundaryDiagram empty t)] :
    boundaryColimitMap f hf t ≫ W'.boundaryInclusion empty t =
      W.boundaryInclusion empty t ≫ f.app t := by
  ext s
  simp

/-- The identity of a flow module induces the identity of its boundary colimit. -/
@[simp]
theorem boundaryColimitMap_id [HasColimit (W.boundaryDiagram empty t)]
    (h : W.support empty ⊆ W.support empty) :
    boundaryColimitMap (𝟙 W) h t = 𝟙 _ := by
  ext s
  simp

/-- A composite of maps of flow modules induces the composite of their maps between boundary
colimits. -/
theorem boundaryColimitMap_comp [HasColimit (W.boundaryDiagram empty t)]
    [HasColimit (W'.boundaryDiagram empty t)] [HasColimit (W''.boundaryDiagram empty t)] :
    boundaryColimitMap (f ≫ g) (hf.trans hg) t =
      boundaryColimitMap f hf t ≫ boundaryColimitMap g hg t := by
  ext s
  simp

end Map

/-! ### Homology of the boundary colimit in the top degree -/

section TopDegree

variable {R : Type w} [CommRing R] (W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ))
  (t : Triple P) (n : ℤ)

/-- In a degree `n` above which the objects along the boundary strata of `W` at `t` vanish, the
homology in degree `n` of the boundary colimit is spanned by the images of the homology in
degree `n` of these objects under the colimit injections. This is a variant of
[Pardon2016, Lemma 7.4.7] in the library's cochain degrees, where Pardon's `H₀` is degree `n`.
It differs from that lemma: it assumes that the complexes vanish above `n` in place of Pardon's
cofibrancy and his vanishing of `Hᵢ` for `i < 0`, and it covers only the full set of boundary
strata and only degree `n`, where Pardon takes any finite downward closed set of strata, every
`Hᵢ` with `i ≤ 0`, and also shows that both sides vanish for `i < 0`. -/
theorem iSup_range_homologyMap_ι_boundaryColimit
    [∀ i, HasColimit (W.boundaryDiagram IsZero t ⋙ HomologicalComplex.eval _ _ i)]
    [∀ s : W.boundaryStrata IsZero t, (W.totalObj s.val).IsStrictlyLE n] :
    ⨆ s, LinearMap.range
      (HomologicalComplex.homologyMap (colimit.ι (W.boundaryDiagram IsZero t) s) n).hom = ⊤ :=
  have := CochainComplex.preservesColimit_homologyFunctor_of_isStrictlyLE
    (W.boundaryDiagram IsZero t) n
  ModuleCat.iSup_range_ι_eq_top
    (isColimitOfPreserves
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) n)
      (colimit.isColimit (W.boundaryDiagram IsZero t)))

end TopDegree

/-! ### Cofibrant flow modules -/

section Cofibrant

open ZeroObject

variable {R : Type w} [CommRing R] (W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ))

/-- A flow module of cochain complexes of modules is cofibrant [Pardon2016, §7.4] when, in each
degree, every object `W.obj t` is projective, and the boundary inclusion at every triple `t` is a
monomorphism (an injective linear map) with projective cokernel. The boundary colimits are taken
over the strata of `W` for the support with respect to `IsZero`. -/
structure IsCofibrant [∀ t : Triple P, HasColimit (W.boundaryDiagram IsZero t)] : Prop where
  /-- Every object is projective in each degree. -/
  projective_obj (t : Triple P) (n : ℤ) : Projective ((W.obj t).X n)
  /-- Every boundary inclusion is a monomorphism in each degree. -/
  mono_boundaryInclusion (t : Triple P) (n : ℤ) : Mono ((W.boundaryInclusion IsZero t).f n)
  /-- Every boundary inclusion has projective cokernel in each degree. -/
  projective_cokernel (t : Triple P) (n : ℤ) :
    Projective (cokernel ((W.boundaryInclusion IsZero t).f n))

variable {W}

/-- A flow module of cochain complexes of modules whose objects are all zero is cofibrant. -/
theorem isCofibrant_of_isZero [∀ t : Triple P, HasColimit (W.boundaryDiagram IsZero t)]
    (h : ∀ t, IsZero (W.obj t)) : W.IsCofibrant := by
  have hX (t : Triple P) (n : ℤ) : IsZero ((W.obj t).X n) :=
    (HomologicalComplex.eval _ _ n).map_isZero (h t)
  have hB (t : Triple P) (n : ℤ) : IsZero ((W.boundaryColimit IsZero t).X n) := by
    refine (HomologicalComplex.eval _ _ n).map_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
    have ht : t ∉ W.support IsZero := by simp [(W.support_eq_empty_iff IsZero).2 h]
    refine boundaryColimit.hom_ext fun s ↦ ?_
    exact absurd s.property (by simp [boundaryStrata_eq_empty_of_notMem ht])
  exact
    { projective_obj t n := (hX t n).projective
      mono_boundaryInclusion t n := (hB t n).mono _
      projective_cokernel t n := ((hX t n).of_epi (cokernel.π _)).projective }

/-- The flow module of complexes of modules whose objects are all zero is cofibrant. -/
example {R : Type v} [CommRing R] :
    IsCofibrant (P := P) (R := R)
      { obj _ := 0
        prod _ := 0
        face _ := 0
        prod_assoc _ _ _ _ := by simp
        face_face _ _ _ _ _ := by simp
        prod_face_left _ _ _ _ := by simp
        prod_face_right _ _ _ _ := by simp } :=
  isCofibrant_of_isZero (P := P) fun _ ↦ isZero_zero _

namespace IsCofibrant

variable [∀ t : Triple P, HasColimit (W.boundaryDiagram IsZero t)] (hW : W.IsCofibrant)
  (t : Triple P)

include hW

/-- The boundary colimit of a cofibrant flow module is projective in each degree: in degree `n`,
the boundary inclusion is the first map of a short exact sequence whose third term, its cokernel,
is projective, so the sequence splits and the boundary colimit is a retract of the projective
`(W.obj t).X n`. -/
theorem projective_boundaryColimit (n : ℤ) : Projective ((W.boundaryColimit IsZero t).X n) := by
  have := hW.mono_boundaryInclusion t n
  let S := ShortComplex.mk _ _ (cokernel.condition ((W.boundaryInclusion IsZero t).f n))
  have hS : S.ShortExact := .mk' (S.exact_of_g_is_cokernel (cokernelIsCokernel _)) inferInstance
    inferInstance
  exact ObjectProperty.IsARResolving.prop_X₁_of_shortExact (P := isProjective _) hS
    (hW.projective_obj t n) (hW.projective_cokernel t n)

/-- The boundary inclusion of a cofibrant flow module at a triple `t` whose object `W.obj t` is
bounded above has the left lifting property with respect to every morphism of complexes that
is an epimorphism and a quasi-isomorphism. This is
`CochainComplex.hasLiftingProperty_of_isStrictlyLE_of_projective_cokernel_f`, since the boundary
inclusion is a monomorphism with projective cokernel in each degree. -/
theorem hasLiftingProperty_boundaryInclusion {X Y : CochainComplex (ModuleCat.{w} R) ℤ}
    (p : X ⟶ Y) [Epi p] [QuasiIso p] (d : ℤ) [(W.obj t).IsStrictlyLE d] :
    HasLiftingProperty (W.boundaryInclusion IsZero t) p :=
  have := hW.mono_boundaryInclusion t
  have := hW.projective_cokernel t
  CochainComplex.hasLiftingProperty_of_isStrictlyLE_of_projective_cokernel_f _ p d

end IsCofibrant

end Cofibrant

end FlowModule

/-! ### The sets of triples of one step of the cofibrant replacement -/

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

namespace FlowModule

section Step

variable {C : Type*} [Category C] [MonoidalCategory C] {W : FlowModule P C} {empty : C → Prop}
  {S T : Set (Triple P)} {t : Triple P}

/-- A set of triples in the support of `W` that contains, with each of its triples, the triples
that precede it in the order of factors `FlowModule.factorLT W empty` is factor-convex: the triple
in the middle of an identity of a flow module is in the support, by its closure under the
product and face maps, and so precedes the target triple. -/
theorem isFactorConvex_of_subset_support (hT : T ⊆ W.support empty)
    (hT' : ∀ t ∈ T, ∀ t', W.factorLT empty t' t → t' ∈ T) : Triple.IsFactorConvex T :=
  Triple.isFactorConvex_of_subset hT (W.prod_mem_support empty) (W.face_mem_support empty)
    (fun h ht h₁ h₂ ↦ ⟨hT' _ ht _ (factorLT_of_isProd_left h h₁ h₂),
      hT' _ ht _ (factorLT_of_isProd_right h h₁ h₂)⟩)
    fun h ht h' ↦ hT' _ ht _ (factorLT_of_isFace h h')

variable (W S t) in
/-- The conditions under which one step of the cofibrant replacement of `W` [Pardon2016, §7.4]
adds the triple `t` to the set `S` of the triples where it is already built: `t` is not in `S`;
`S` and `t` lie in the support of `W` (for `IsZero`); `S` contains, with each of its triples,
the triples that precede it in the order of factors `FlowModule.factorLT W IsZero`; and it
contains those that precede `t`. The recursion over `factorLT` supplies them, with `S` the set of
the predecessors of `t`. -/
structure IsNextTriple : Prop where
  /-- The new triple is not in `S`. -/
  notMem : t ∉ S
  /-- The new triple is in the support of `W`. -/
  mem_support : t ∈ W.support IsZero
  /-- The triples of `S` are in the support of `W`. -/
  subset_support : S ⊆ W.support IsZero
  /-- `S` contains the predecessors of its triples. -/
  mem_of_factorLT_of_mem : ∀ t' ∈ S, ∀ t'', W.factorLT IsZero t'' t' → t'' ∈ S
  /-- `S` contains the predecessors of the new triple. -/
  mem_of_factorLT : ∀ t', W.factorLT IsZero t' t → t' ∈ S

namespace IsNextTriple

/-- The set of the triples where one step of the cofibrant replacement starts is factor-convex. -/
theorem isFactorConvex (hT : W.IsNextTriple S t) : Triple.IsFactorConvex S :=
  isFactorConvex_of_subset_support hT.subset_support hT.mem_of_factorLT_of_mem

/-- In one step of the cofibrant replacement, the triples that precede a triple of `insert t S`
in the order of factors lie in `S`. -/
theorem mem_of_factorLT_of_mem_insert (hT : W.IsNextTriple S t) {u u' : Triple P}
    (hu : u ∈ insert t S) (h : W.factorLT IsZero u' u) : u' ∈ S := by
  rcases hu with rfl | hu
  · exact hT.mem_of_factorLT u' h
  · exact hT.mem_of_factorLT_of_mem u hu u' h

/-- The set of triples after one step of the cofibrant replacement, `insert t S`, is
factor-convex. -/
theorem isFactorConvex_insert (hT : W.IsNextTriple S t) : Triple.IsFactorConvex (insert t S) :=
  isFactorConvex_of_subset_support (Set.insert_subset hT.mem_support hT.subset_support)
    fun _ ht' _ h ↦ Or.inr (hT.mem_of_factorLT_of_mem_insert ht' h)

/-- In one step of the cofibrant replacement, the new triple `t` is a source of no product map
whose triples lie in `insert t S`: it would precede the target, so lie in `S`. -/
theorem ne_of_isProd (hT : W.IsNextTriple S t) {u u₁ u₂ : Triple P} (h : u.IsProd u₁ u₂)
    (hu : u ∈ insert t S) (h₁ : u₁ ∈ insert t S) (h₂ : u₂ ∈ insert t S) : u₁ ≠ t ∧ u₂ ≠ t := by
  have hsub := Set.insert_subset hT.mem_support hT.subset_support
  refine ⟨fun e ↦ hT.notMem ?_, fun e ↦ hT.notMem ?_⟩ <;> subst e
  · exact hT.mem_of_factorLT_of_mem_insert hu (factorLT_of_isProd_left h (hsub h₁) (hsub h₂))
  · exact hT.mem_of_factorLT_of_mem_insert hu (factorLT_of_isProd_right h (hsub h₁) (hsub h₂))

/-- In one step of the cofibrant replacement, the new triple `t` is the source of no face map
whose triples lie in `insert t S`: it would precede the target, so lie in `S`. -/
theorem ne_of_isFace (hT : W.IsNextTriple S t) {u u' : Triple P} {k : ℕ} (h : u.IsFace k u')
    (hu : u ∈ insert t S) (h' : u' ∈ insert t S) : u' ≠ t := by
  rintro rfl
  exact hT.notMem (hT.mem_of_factorLT_of_mem_insert hu
    (factorLT_of_isFace h (Set.insert_subset hT.mem_support hT.subset_support h')))

end IsNextTriple

end Step

end FlowModule

/-! ### The data at the new triple in one step of the cofibrant replacement -/

namespace PartialFlowModule

open ZeroObject

variable {C : Type*} [Category C] [MonoidalCategory C] [HasZeroObject C] [HasZeroMorphisms C]
  {S : Set (Triple P)} {M : PartialFlowModule P C S} {W : FlowModule P C}

namespace Hom

variable (f : M.Hom (W.toPartial S))

open Classical in
/-- The maps from the objects of the extension by zero of `M` to those of `W` that a map
`f : M ⟶ W` on `S` gives: those of `f` on `S`, and `0` off `S`. -/
noncomputable def extendApp (t : Triple P) : M.objOr 0 t ⟶ W.obj t :=
  if ht : t ∈ S then (M.objOrIso 0 ht).hom ≫ f.app t ht else 0

variable {f} in
theorem extendApp_of_mem {t : Triple P} (ht : t ∈ S) :
    f.extendApp t = (M.objOrIso 0 ht).hom ≫ f.app t ht :=
  dite_eq_left ht

variable {f} in
theorem extendApp_of_notMem {t : Triple P} (ht : t ∉ S) : f.extendApp t = 0 :=
  dite_eq_right ht

variable [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
  [∀ X : C, (tensorRight X).PreservesZeroMorphisms] (hS : Triple.IsFactorConvex S)

/-- On `S`, the map `Hom.extendApp f` is `f`, through the identification
`PartialFlowModule.extendObjIso` of the object of the extension by zero of `M`. -/
@[reassoc]
theorem extendObjIso_inv_comp_extendApp {t : Triple P} (ht : t ∈ S) :
    (M.extendObjIso hS ht).inv ≫ f.extendApp t = f.app t ht := by
  rw [extendApp_of_mem ht, extendObjIso_def]
  -- The objects of `M.extend hS` are `M.objOr 0` by definition.
  exact Iso.inv_hom_id_assoc (M.objOrIso 0 ht) _

/-- The maps `Hom.extendApp f` commute with the product and face maps of the extension by zero
of `M` and of `W` whose triples lie in `S`. -/
theorem isHomOn_extendApp : FlowModule.IsHomOn (W := M.extend hS) f.extendApp S where
  -- The `change`s state the goals with `M.objOr 0`, the objects of `M.extend hS` by definition,
  -- so that the rewrites by `extendApp_of_mem` give type-correct terms.
  prod _ _ _ h ht h₁ h₂ := by
    change (f.extendApp _ ⊗ₘ f.extendApp _) ≫ W.prod h = M.extendProd h ≫ f.extendApp _
    rw [extendProd_of_mem h ht h₁ h₂, extendApp_of_mem h₁, extendApp_of_mem h₂,
      extendApp_of_mem ht, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← tensorHom_comp_tensorHom_assoc]
    exact congrArg (_ ≫ ·) (f.prod h ht h₁ h₂)
  face _ _ _ h ht h' := by
    change f.extendApp _ ≫ W.face h = M.extendFace h ≫ f.extendApp _
    rw [extendFace_of_mem h ht h', extendApp_of_mem h', extendApp_of_mem ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) (f.face h ht h')

section BoundaryMap

variable (empty : C → Prop) (t : Triple P)
  (hT : ∀ s ∈ (M.extend hS).boundaryStrata empty t, ∀ x ∈ s.factors, x ∈ S)

/-- The map from the boundary colimit of the extension by zero of `M` at `t` to `W.obj t` that
a map `f : M ⟶ W` on `S` gives, when the boundary strata at `t` have their factors in `S`: on a
boundary stratum `s`, the map `FlowModule.totalObjFamilyMap` of the maps `Hom.extendApp f`,
followed by the total map of `W` along `s`. -/
noncomputable def boundaryMap [HasColimit ((M.extend hS).boundaryDiagram empty t)] :
    (M.extend hS).boundaryColimit empty t ⟶ W.obj t :=
  colimit.desc _
    { pt := W.obj t
      ι :=
        { app s := FlowModule.totalObjFamilyMap f.extendApp s.val ≫ W.totalMap s.val
          naturality s s' g := by
            have hS' (r : Stratum t) (hr : s.val ≤ r) (hr' : r ≤ s'.val) :
                ∀ x ∈ r.factors, x ∈ S :=
              hT r (FlowModule.mem_boundaryStrata_of_le
                (FlowModule.isUpperSet_strata hr (FlowModule.mem_boundaryStrata_iff.1 s.property).1)
                hr' s'.property)
            simp only [Functor.const_obj_map]
            rw [← FlowModule.totalObjFamilyMap_stratumMap_assoc (f.isHomOn_extendApp hS)
              (leOfHom g) hS', FlowModule.stratumMap_comp_totalMap]
            exact (Category.comp_id _).symm } }

/-- The map from the boundary colimit restricts, on a boundary stratum `s`, to the maps
`Hom.extendApp f` along `s` followed by the total map of `W` along `s`. -/
@[reassoc (attr := simp)]
theorem ι_boundaryMap [HasColimit ((M.extend hS).boundaryDiagram empty t)]
    (s : (M.extend hS).boundaryStrata empty t) :
    colimit.ι ((M.extend hS).boundaryDiagram empty t) s ≫ f.boundaryMap hS empty t hT =
      FlowModule.totalObjFamilyMap f.extendApp s.val ≫ W.totalMap s.val :=
  colimit.ι_desc _ _

end BoundaryMap

end Hom

end PartialFlowModule

/-- In one step of the cofibrant replacement, the boundary strata at the new triple `t` of the
extension by zero of the partial flow module on `S` have their factors in `S`. -/
theorem FlowModule.IsNextTriple.mem_of_mem_boundaryStrata {C : Type*} [Category C]
    [MonoidalCategory C] [HasZeroObject C] [HasZeroMorphisms C]
    [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
    [∀ X : C, (tensorRight X).PreservesZeroMorphisms] {S : Set (Triple P)}
    {M : PartialFlowModule P C S} {W : FlowModule P C} {t : Triple P}
    (hT : W.IsNextTriple S t) (hS : Triple.IsFactorConvex S) :
    ∀ s ∈ (M.extend hS).boundaryStrata IsZero t, ∀ x ∈ s.factors, x ∈ S := fun _ hs x hx ↦
  hT.mem_of_factorLT x (FlowModule.factorLT_of_mem_factors
    (FlowModule.mem_boundaryStrata_iff.2 ⟨FlowModule.strata_subset_of_support_subset
      (PartialFlowModule.support_extend_subset hS hT.subset_support)
      (FlowModule.mem_boundaryStrata_iff.1 hs).1, (FlowModule.mem_boundaryStrata_iff.1 hs).2⟩) hx)

/-! ### The cylinder at the new triple, and the product and face maps into it -/

namespace PartialFlowModule.Hom

open CochainComplex

variable {R : Type w} [CommRing R] {W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ)}
  {S : Set (Triple P)} {M : PartialFlowModule P (CochainComplex (ModuleCat.{w} R) ℤ) S}
  (f : M.Hom (W.toPartial S)) (hS : Triple.IsFactorConvex S) (t : Triple P)
  (hT : ∀ s ∈ (M.extend hS).boundaryStrata IsZero t, ∀ x ∈ s.factors, x ∈ S)
  [HasColimit ((M.extend hS).boundaryDiagram IsZero t)]

/-- The product map into the new triple `t` in one step of the cofibrant replacement, whose
object at `t` is the mapping cylinder of `Hom.boundaryMap`: the map `FlowModule.boundaryProd` of
the extension by zero of `M` into its boundary colimit at `t`, followed by the inclusion
`CochainComplex.mappingCylinder.ι₀`. -/
noncomputable def cylinderProd {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    (M.extend hS).obj t₁ ⊗ (M.extend hS).obj t₂ ⟶
      mappingCylinder (f.boundaryMap hS IsZero t hT) :=
  (M.extend hS).boundaryProd IsZero h ≫ mappingCylinder.ι₀ _

/-- The face map into the new triple `t` in one step of the cofibrant replacement, whose object
at `t` is the mapping cylinder of `Hom.boundaryMap`: the map `FlowModule.boundaryFace` of the
extension by zero of `M` into its boundary colimit at `t`, followed by the inclusion
`CochainComplex.mappingCylinder.ι₀`. -/
noncomputable def cylinderFace {t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    (M.extend hS).obj t' ⟶ mappingCylinder (f.boundaryMap hS IsZero t hT) :=
  (M.extend hS).boundaryFace IsZero h ≫ mappingCylinder.ι₀ _

theorem cylinderProd_def {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    f.cylinderProd hS t hT h = (M.extend hS).boundaryProd IsZero h ≫ mappingCylinder.ι₀ _ :=
  (rfl)

theorem cylinderFace_def {t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    f.cylinderFace hS t hT h = (M.extend hS).boundaryFace IsZero h ≫ mappingCylinder.ι₀ _ :=
  (rfl)

variable {f hS t hT}

theorem cylinderProd_of_notMem {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂)
    (hm : ¬(t₁ ∈ (M.extend hS).support IsZero ∧ t₂ ∈ (M.extend hS).support IsZero)) :
    f.cylinderProd hS t hT h = 0 := by
  rw [cylinderProd_def, FlowModule.boundaryProd_of_notMem h hm, zero_comp]

theorem cylinderFace_of_notMem {t' : Triple P} {k : ℕ} (h : t.IsFace k t')
    (h' : t' ∉ (M.extend hS).support IsZero) : f.cylinderFace hS t hT h = 0 := by
  rw [cylinderFace_def, FlowModule.boundaryFace_of_notMem h h', zero_comp]

/-- The identity `FlowModule.prod_face_left` for the product and face maps into the new triple
`t`: for a face map `h₁ : t₁.IsFace j t₁'` of the first source of `h : t.IsProd t₁ t₂`, the face
map of the extension by zero of `M` followed by `Hom.cylinderProd` at `h` is its product map at
`h' : t'.IsProd t₁' t₂` followed by `Hom.cylinderFace` at `hf : t.IsFace j t'`. Where `t₁'` and
`t₂` lie in the support, this is `FlowModule.face_whiskerRight_boundaryProd`; elsewhere both sides
start at a zero object. -/
@[reassoc]
theorem face_whiskerRight_cylinderProd {t₁ t₂ t' t₁' : Triple P} {j : ℕ}
    (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') :
    ((M.extend hS).face h₁ ▷ (M.extend hS).obj t₂) ≫ f.cylinderProd hS t hT h =
      (M.extend hS).prod h' ≫ f.cylinderFace hS t hT hf := by
  by_cases hm : t₁' ∈ (M.extend hS).support IsZero ∧ t₂ ∈ (M.extend hS).support IsZero
  · rw [cylinderProd_def, cylinderFace_def,
      FlowModule.face_whiskerRight_boundaryProd_assoc h₁ h h' hf hm.1 hm.2]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hm with hm | hm
    · exact (tensorRight _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero hm)
    · exact (tensorLeft _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero hm)

/-- The identity `FlowModule.prod_face_right` for the product and face maps into the new triple
`t`: for a face map `h₂ : t₂.IsFace j t₂'` of the second source of `h : t.IsProd t₁ t₂`, the face
map of the extension by zero of `M` followed by `Hom.cylinderProd` at `h` is its product map at
`h' : t'.IsProd t₁ t₂'` followed by `Hom.cylinderFace` at `hf : t.IsFace (t₁.n + j) t'`. Where `t₁`
and `t₂'` lie in the support, this is `FlowModule.whiskerLeft_face_boundaryProd`; elsewhere both
sides start at a zero object. -/
@[reassoc]
theorem whiskerLeft_face_cylinderProd {t₁ t₂ t' t₂' : Triple P} {j : ℕ}
    (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂')
    (hf : t.IsFace (t₁.n + j) t') :
    ((M.extend hS).obj t₁ ◁ (M.extend hS).face h₂) ≫ f.cylinderProd hS t hT h =
      (M.extend hS).prod h' ≫ f.cylinderFace hS t hT hf := by
  by_cases hm : t₁ ∈ (M.extend hS).support IsZero ∧ t₂' ∈ (M.extend hS).support IsZero
  · rw [cylinderProd_def, cylinderFace_def,
      FlowModule.whiskerLeft_face_boundaryProd_assoc h₂ h h' hf hm.1 hm.2]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hm with hm | hm
    · exact (tensorRight _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero hm)
    · exact (tensorLeft _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero hm)

/-- Associativity of the product maps into the new triple `t` in one step of the cofibrant
replacement: for the two ways of writing `t` as a product of `t₁`, `t₂` and `t₃`, the product
map of the extension by zero of `M` on `t₁, t₂` followed by `Hom.cylinderProd` agrees, up to the
associator, with its product map on `t₂, t₃` followed by `Hom.cylinderProd`. Where one of
`t₁`, `t₂`, `t₃` lies off the support of the extension, its object is zero, and so are both
sides. -/
theorem cylinderProd_assoc {t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂)
    (h : t.IsProd t₁₂ t₃) (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) :
    ((M.extend hS).prod h₁₂ ▷ (M.extend hS).obj t₃) ≫ f.cylinderProd hS t hT h =
      (α_ _ _ _).hom ≫ ((M.extend hS).obj t₁ ◁ (M.extend hS).prod h₂₃) ≫
        f.cylinderProd hS t hT h' := by
  by_cases hm : t₁ ∈ (M.extend hS).support IsZero ∧ t₂ ∈ (M.extend hS).support IsZero ∧
      t₃ ∈ (M.extend hS).support IsZero
  · rw [cylinderProd_def, cylinderProd_def,
      FlowModule.boundaryProd_assoc_assoc h₁₂ h h₂₃ h' hm.1 hm.2.1 hm.2.2]
  · have : IsZero (((M.extend hS).obj t₁ ⊗ (M.extend hS).obj t₂) ⊗ (M.extend hS).obj t₃) := by
      rcases not_and_or.1 hm with h₁ | hm
      · exact (tensorRight _).map_isZero
          ((tensorRight _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero h₁))
      rcases not_and_or.1 hm with h₂ | h₃
      · exact (tensorRight _).map_isZero
          ((tensorLeft _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero h₂))
      · exact (tensorLeft _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero h₃)
    exact this.eq_of_src _ _

/-- The face–face identity of `PartialFlowModule.Hom.cylinderFace`: for interior vertices `j < k`
of `t.σ` and face maps omitting first `k` and then `j`, or first `j` and then `k - 1`, the face
map of `M.extend hS` into `t₁` followed by `cylinderFace` along `h₁` is the face map into `t₃`
followed by `cylinderFace` along `h₃`. Where `t₂` lies off the support of `M.extend hS`, its
object is zero and both sides vanish. -/
theorem face_comp_cylinderFace_eq {t₁ t₂ t₃ : Triple P} {j k : ℕ} (hjk : j < k)
    (h₁ : t.IsFace k t₁) (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃)
    (h₄ : t₃.IsFace (k - 1) t₂) :
    (M.extend hS).face h₂ ≫ f.cylinderFace hS t hT h₁ =
      (M.extend hS).face h₄ ≫ f.cylinderFace hS t hT h₃ := by
  by_cases h' : t₂ ∈ (M.extend hS).support IsZero
  · rw [cylinderFace_def, cylinderFace_def, ← Category.assoc, ← Category.assoc,
      FlowModule.face_comp_boundaryFace_eq hjk h₁ h₂ h₃ h₄ h']
  · exact ((M.extend hS).empty_obj_of_notMem_support IsZero h').eq_of_src _ _

end PartialFlowModule.Hom

/-! ### The partial flow module extended across the new triple -/

namespace PartialFlowModule.Hom

open CochainComplex

variable {R : Type w} [CommRing R] {W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ)}
  {S : Set (Triple P)} {M : PartialFlowModule P (CochainComplex (ModuleCat.{w} R) ℤ) S}
  (f : M.Hom (W.toPartial S)) {t : Triple P} (hT : W.IsNextTriple S t)
  [HasColimit ((M.extend hT.isFactorConvex).boundaryDiagram IsZero t)]

/-- The data at the new triple `t` in one step of the cofibrant replacement: the mapping cylinder
of `Hom.boundaryMap`, with the maps `Hom.cylinderProd` and `Hom.cylinderFace` into it, read on
the objects of `M` through the identifications `PartialFlowModule.extendObjIso`. -/
noncomputable def cylinderInsertData : M.InsertData t where
  X := mappingCylinder (f.boundaryMap hT.isFactorConvex IsZero t
    (hT.mem_of_mem_boundaryStrata hT.isFactorConvex))
  prod h h₁ h₂ :=
    ((M.extendObjIso hT.isFactorConvex h₁).inv ⊗ₘ (M.extendObjIso hT.isFactorConvex h₂).inv) ≫
      f.cylinderProd hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h
  face h h' := (M.extendObjIso hT.isFactorConvex h').inv ≫
    f.cylinderFace hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h
  prod_assoc h₁₂ h h₂₃ h' ht₁ ht₂ ht₃ ht₁₂ ht₂₃ := by
    have := f.cylinderProd_assoc h₁₂ h h₂₃ h' (hS := hT.isFactorConvex)
      (hT := hT.mem_of_mem_boundaryStrata hT.isFactorConvex)
    rw [extend_prod_of_mem _ h₁₂ ht₁₂ ht₁ ht₂, extend_prod_of_mem _ h₂₃ ht₂₃ ht₂ ht₃] at this
    have := (((M.extendObjIso hT.isFactorConvex ht₁).inv ⊗ₘ
      (M.extendObjIso hT.isFactorConvex ht₂).inv) ⊗ₘ (M.extendObjIso hT.isFactorConvex ht₃).inv) ≫=
      this
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp, id_tensorHom_id, associator_naturality_assoc] at this ⊢
    exact this
  face_face hjk h₁ h₂ h₃ h₄ ht₁ ht₂ ht₃ := by
    have := f.face_comp_cylinderFace_eq hjk h₁ h₂ h₃ h₄ (hS := hT.isFactorConvex)
      (hT := hT.mem_of_mem_boundaryStrata hT.isFactorConvex)
    rw [extend_face_of_mem _ h₂ ht₁ ht₂, extend_face_of_mem _ h₄ ht₃ ht₂] at this
    have := (M.extendObjIso hT.isFactorConvex ht₂).inv ≫= this
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at this ⊢
    exact this
  prod_face_left h₁ h h' hf ht₁ ht₂ ht' ht₁' := by
    have := f.face_whiskerRight_cylinderProd h₁ h h' hf (hS := hT.isFactorConvex)
      (hT := hT.mem_of_mem_boundaryStrata hT.isFactorConvex)
    rw [extend_face_of_mem _ h₁ ht₁ ht₁', extend_prod_of_mem _ h' ht' ht₁' ht₂] at this
    have := ((M.extendObjIso hT.isFactorConvex ht₁').inv ⊗ₘ
      (M.extendObjIso hT.isFactorConvex ht₂).inv) ≫= this
    simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
      id_tensorHom_id] at this ⊢
    exact this
  prod_face_right h₂ h h' hf ht₁ ht₂ ht' ht₂' := by
    have := f.whiskerLeft_face_cylinderProd h₂ h h' hf (hS := hT.isFactorConvex)
      (hT := hT.mem_of_mem_boundaryStrata hT.isFactorConvex)
    rw [extend_face_of_mem _ h₂ ht₂ ht₂', extend_prod_of_mem _ h' ht' ht₁ ht₂'] at this
    have := ((M.extendObjIso hT.isFactorConvex ht₁).inv ⊗ₘ
      (M.extendObjIso hT.isFactorConvex ht₂').inv) ≫= this
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
      id_tensorHom_id] at this ⊢
    exact this

theorem cylinderInsertData_X :
    (f.cylinderInsertData hT).X =
      mappingCylinder (f.boundaryMap hT.isFactorConvex IsZero t
        (hT.mem_of_mem_boundaryStrata hT.isFactorConvex)) :=
  (rfl)

theorem cylinderInsertData_prod {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ S)
    (h₂ : t₂ ∈ S) :
    (f.cylinderInsertData hT).prod h h₁ h₂ =
      ((M.extendObjIso hT.isFactorConvex h₁).inv ⊗ₘ (M.extendObjIso hT.isFactorConvex h₂).inv) ≫
        f.cylinderProd hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h ≫
        eqToHom (f.cylinderInsertData_X hT).symm := by
  unfold cylinderInsertData
  simp only [eqToHom_refl, Category.comp_id]

theorem cylinderInsertData_face {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : t' ∈ S) :
    (f.cylinderInsertData hT).face h h' =
      (M.extendObjIso hT.isFactorConvex h').inv ≫
        f.cylinderFace hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h ≫
        eqToHom (f.cylinderInsertData_X hT).symm := by
  unfold cylinderInsertData
  simp only [eqToHom_refl, Category.comp_id]

/-- One step of the cofibrant replacement [Pardon2016, §7.4]: the partial flow module on
`insert t S` that extends `M` across the new triple `t`, with the mapping cylinder of
`Hom.boundaryMap` at `t` and the maps `Hom.cylinderProd` and `Hom.cylinderFace` into it. Its
product and face maps into `t` are well defined because `t` is a source of none of them
(`FlowModule.IsNextTriple.ne_of_isProd`, `FlowModule.IsNextTriple.ne_of_isFace`). -/
noncomputable def extendCylinder :
    PartialFlowModule P (CochainComplex (ModuleCat.{w} R) ℤ) (insert t S) :=
  (f.cylinderInsertData hT).toPartialFlowModule hT.ne_of_isProd hT.ne_of_isFace

theorem extendCylinder_def :
    f.extendCylinder hT =
      (f.cylinderInsertData hT).toPartialFlowModule hT.ne_of_isProd hT.ne_of_isFace :=
  (rfl)

/-- The partial flow module extended across the new triple restricts to `M` on `S`. -/
@[simp]
theorem restrict_extendCylinder : (f.extendCylinder hT).restrict (Set.subset_insert t S) = M := by
  rw [extendCylinder_def, InsertData.restrict_toPartialFlowModule]

/-- The object of the partial flow module extended across the new triple `t` at `t` is the
mapping cylinder of `Hom.boundaryMap`. -/
theorem extendCylinder_obj_self :
    (f.extendCylinder hT).obj t (Set.mem_insert t S) =
      mappingCylinder (f.boundaryMap hT.isFactorConvex IsZero t
        (hT.mem_of_mem_boundaryStrata hT.isFactorConvex)) := by
  rw [extendCylinder_def, InsertData.toPartialFlowModule_obj_self _ _ _ hT.notMem,
    cylinderInsertData_X]

/-- On `S`, the object of the partial flow module extended across the new triple `t` is that
of `M`. -/
noncomputable def extendCylinderObjIso {u : Triple P} (hu : u ∈ S) :
    (f.extendCylinder hT).obj u (Set.mem_insert_of_mem t hu) ≅ M.obj u hu :=
  eqToIso (by rw [extendCylinder_def, InsertData.toPartialFlowModule_obj, objOr_of_mem])

theorem extendCylinderObjIso_def {u : Triple P} (hu : u ∈ S) :
    f.extendCylinderObjIso hT hu =
      eqToIso (by rw [extendCylinder_def, InsertData.toPartialFlowModule_obj, objOr_of_mem]) :=
  (rfl)

/-- At the new triple `t`, the object of the partial flow module extended across `t` is the
mapping cylinder of `Hom.boundaryMap`. -/
noncomputable def extendCylinderObjSelfIso :
    (f.extendCylinder hT).obj t (Set.mem_insert t S) ≅
      mappingCylinder (f.boundaryMap hT.isFactorConvex IsZero t
        (hT.mem_of_mem_boundaryStrata hT.isFactorConvex)) :=
  eqToIso (f.extendCylinder_obj_self hT)

theorem extendCylinderObjSelfIso_def :
    f.extendCylinderObjSelfIso hT = eqToIso (f.extendCylinder_obj_self hT) :=
  (rfl)

/-- The product maps into the new triple `t` of the partial flow module extended across `t` are
the maps `Hom.cylinderProd`, up to the identifications of the objects. -/
theorem extendCylinder_prod_self {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ S)
    (h₂ : t₂ ∈ S) :
    (f.extendCylinder hT).prod h (Set.mem_insert t S) (Set.mem_insert_of_mem t h₁)
        (Set.mem_insert_of_mem t h₂) =
      ((f.extendCylinderObjIso hT h₁).hom ⊗ₘ (f.extendCylinderObjIso hT h₂).hom) ≫
        ((M.extendObjIso hT.isFactorConvex h₁).inv ⊗ₘ
          (M.extendObjIso hT.isFactorConvex h₂).inv) ≫
        f.cylinderProd hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h ≫
        (f.extendCylinderObjSelfIso hT).inv := by
  -- The objects in the types of both sides mention `extendCylinder`, so `extendCylinder_def`
  -- cannot be rewritten in the left side alone: `change` reads it through that lemma.
  change (InsertData.toPartialFlowModule _ hT.ne_of_isProd hT.ne_of_isFace).prod h _ _ _ = _
  rw [InsertData.toPartialFlowModule_prod_self _ hT.ne_of_isProd hT.ne_of_isFace hT.notMem h h₁ h₂,
    cylinderInsertData_prod]
  simp only [extendCylinderObjIso_def, extendCylinderObjSelfIso_def, eqToIso.hom, eqToIso.inv,
    objOrIso_hom, objOrIsoOfNotMem_inv]
  -- The two sides differ only in the objects that `change` rewrote on the left, `M.objOr` of
  -- `cylinderInsertData` in place of the objects of `extendCylinder`.
  rfl

/-- The face maps into the new triple `t` of the partial flow module extended across `t` are the
maps `Hom.cylinderFace`, up to the identifications of the objects. -/
theorem extendCylinder_face_self {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : t' ∈ S) :
    (f.extendCylinder hT).face h (Set.mem_insert t S) (Set.mem_insert_of_mem t h') =
      (f.extendCylinderObjIso hT h').hom ≫ (M.extendObjIso hT.isFactorConvex h').inv ≫
        f.cylinderFace hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h ≫
        (f.extendCylinderObjSelfIso hT).inv := by
  -- As above, `change` reads `extendCylinder` through `extendCylinder_def`.
  change (InsertData.toPartialFlowModule _ hT.ne_of_isProd hT.ne_of_isFace).face h _ _ = _
  rw [InsertData.toPartialFlowModule_face_self _ hT.ne_of_isProd hT.ne_of_isFace hT.notMem h h',
    cylinderInsertData_face]
  simp only [extendCylinderObjIso_def, extendCylinderObjSelfIso_def, eqToIso.hom, eqToIso.inv,
    objOrIso_hom, objOrIsoOfNotMem_inv]
  -- The two sides differ only in the objects that `change` rewrote on the left, `M.objOr` of
  -- `cylinderInsertData` in place of the objects of `extendCylinder`.
  rfl

/-- The product maps into the new triple `t` of `Hom.cylinderInsertData`, followed by the
projection `CochainComplex.mappingCylinder.π` of the cylinder onto `W.obj t`, are the product
maps of `W` after `f` on their sources. Where the sources lie in the support of the extension by
zero of `M`, this is `CochainComplex.mappingCylinder.ι₀_π` followed by `Hom.ι_boundaryMap` at
the colimit injection of `FlowModule.boundaryProd`; elsewhere both sides start at a zero
object. -/
theorem cylinderInsertData_prod_π {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ S)
    (h₂ : t₂ ∈ S) :
    (f.cylinderInsertData hT).prod h h₁ h₂ ≫ eqToHom (f.cylinderInsertData_X hT) ≫
        mappingCylinder.π _ =
      (f.app t₁ h₁ ⊗ₘ f.app t₂ h₂) ≫ W.prod h := by
  rw [cylinderInsertData_prod, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, cylinderProd_def, Category.assoc, mappingCylinder.ι₀_π]
  by_cases hm : t₁ ∈ (M.extend hT.isFactorConvex).support IsZero ∧
      t₂ ∈ (M.extend hT.isFactorConvex).support IsZero
  · -- `f.extendApp` has the objects `M.objOr 0` in its type; `φ` is the same family with those
    -- of `M.extend`, so that the rewrites below give type-correct terms.
    obtain ⟨φ, hφ⟩ : ∃ φ : ∀ u, (M.extend hT.isFactorConvex).obj u ⟶ W.obj u,
        φ = f.extendApp := ⟨_, rfl⟩
    have e₁ : (M.extendObjIso hT.isFactorConvex h₁).inv ≫ φ t₁ = f.app t₁ h₁ := by
      subst hφ; exact f.extendObjIso_inv_comp_extendApp _ h₁
    have e₂ : (M.extendObjIso hT.isFactorConvex h₂).inv ≫ φ t₂ = f.app t₂ h₂ := by
      subst hφ; exact f.extendObjIso_inv_comp_extendApp _ h₂
    rw [FlowModule.boundaryProd_of_mem h hm.1 hm.2, Category.assoc, Category.assoc, ι_boundaryMap,
      W.totalMap_prod_top h, ← hφ, FlowModule.totalObjFamilyMap_prod_top_assoc, ← e₁, ← e₂]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [tensorHom_id, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hm with hm | hm
    · exact (tensorRight _).map_isZero
        (((M.extend _).empty_obj_of_notMem_support IsZero hm).of_iso (M.extendObjIso _ h₁).symm)
    · exact (tensorLeft _).map_isZero
        (((M.extend _).empty_obj_of_notMem_support IsZero hm).of_iso (M.extendObjIso _ h₂).symm)

/-- The face maps into the new triple `t` of `Hom.cylinderInsertData`, followed by the
projection `CochainComplex.mappingCylinder.π` of the cylinder onto `W.obj t`, are the face maps
of `W` after `f` on their sources. Where the source lies in the support of the extension by zero
of `M`, this is `CochainComplex.mappingCylinder.ι₀_π` followed by `Hom.ι_boundaryMap` at the
colimit injection of `FlowModule.boundaryFace`; elsewhere both sides start at a zero object. -/
theorem cylinderInsertData_face_π {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : t' ∈ S) :
    (f.cylinderInsertData hT).face h h' ≫ eqToHom (f.cylinderInsertData_X hT) ≫
        mappingCylinder.π _ = f.app t' h' ≫ W.face h := by
  rw [cylinderInsertData_face, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, cylinderFace_def, Category.assoc, mappingCylinder.ι₀_π]
  by_cases hm : t' ∈ (M.extend hT.isFactorConvex).support IsZero
  · -- As above, `φ` is `f.extendApp` with the objects of `M.extend` in its type.
    obtain ⟨φ, hφ⟩ : ∃ φ : ∀ u, (M.extend hT.isFactorConvex).obj u ⟶ W.obj u,
        φ = f.extendApp := ⟨_, rfl⟩
    have e : (M.extendObjIso hT.isFactorConvex h').inv ≫ φ t' = f.app t' h' := by
      subst hφ; exact f.extendObjIso_inv_comp_extendApp _ h'
    rw [FlowModule.boundaryFace_of_mem h hm, Category.assoc, Category.assoc, ι_boundaryMap,
      W.totalMap_face_top h, ← hφ, FlowModule.totalObjFamilyMap_face, ← e]
    simp [FlowModule.totalObjFamilyMap_totalObjTopIso_hom_assoc]
  · exact (((M.extend _).empty_obj_of_notMem_support IsZero hm).of_iso
      (M.extendObjIso _ h').symm).eq_of_src _ _

/-- One step of the cofibrant replacement extends the map `f : M ⟶ W` on `S` [Pardon2016, §7.4]:
the map from the partial flow module extended across the new triple `t` to `W` on `insert t S`
that is `f` on `S` (`Hom.extendCylinderHom_app_of_mem`) and the projection
`CochainComplex.mappingCylinder.π` of the cylinder onto `W.obj t` at `t`
(`Hom.extendCylinderHom_app_self`). -/
noncomputable def extendCylinderHom : (f.extendCylinder hT).Hom (W.toPartial (insert t S)) :=
  (f.cylinderInsertData hT).toPartialFlowModuleHom hT.ne_of_isProd hT.ne_of_isFace f
    (eqToHom (f.cylinderInsertData_X hT) ≫ mappingCylinder.π _)
    (fun h h₁ h₂ ↦ (f.cylinderInsertData_prod_π hT h h₁ h₂).symm)
    (fun h h' ↦ (f.cylinderInsertData_face_π hT h h').symm)

/-- On `S`, the map `Hom.extendCylinderHom` is `f`, up to the identifications of the objects. -/
theorem extendCylinderHom_app_of_mem {u : Triple P} (hu : u ∈ S) :
    (f.extendCylinderHom hT).app u (Set.mem_insert_of_mem t hu) =
      (f.extendCylinderObjIso hT hu).hom ≫ f.app u hu := by
  unfold extendCylinderHom
  rw [InsertData.toPartialFlowModuleHom_app _ hT.ne_of_isProd hT.ne_of_isFace,
    InsertData.homApp_of_mem, extendCylinderObjIso_def, eqToIso.hom, objOrIso_hom]
  -- The two identifications are `eqToHom`s between the same objects, the objects of
  -- `extendCylinder` on the right being those of `cylinderInsertData` on the left by definition.
  rfl

/-- At the new triple `t`, the map `Hom.extendCylinderHom` is the projection
`CochainComplex.mappingCylinder.π` of the cylinder onto `W.obj t`, up to the identification of
the object. -/
theorem extendCylinderHom_app_self :
    (f.extendCylinderHom hT).app t (Set.mem_insert t S) =
      (f.extendCylinderObjSelfIso hT).hom ≫ mappingCylinder.π _ := by
  unfold extendCylinderHom
  rw [InsertData.toPartialFlowModuleHom_app _ hT.ne_of_isProd hT.ne_of_isFace,
    InsertData.homApp_self _ hT.notMem,
    extendCylinderObjSelfIso_def, eqToIso.hom, objOrIsoOfNotMem_hom, eqToHom_trans_assoc]
  -- As above, the two `eqToHom`s are between the same objects by definition.
  rfl

end PartialFlowModule.Hom

end SymplecticGeometry

end
