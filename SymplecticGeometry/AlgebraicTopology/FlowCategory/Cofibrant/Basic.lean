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
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.PartialModule
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Boundary
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalObjMap
public import TauCeti.Algebra.Homology.Monoidal.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import SymplecticGeometry.Algebra.Homology.ModelCategory.Projective
import SymplecticGeometry.Algebra.Homology.TopDegreeColimits
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Refine
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Monoidal.EqToHom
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
  `FlowModule.boundaryColimit.hom_ext` for maps out of it, and
  `FlowModule.isZero_boundaryColimit_of_notMem`: it is zero at a triple outside the support.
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
* `FlowModule.boundaryColimit.hom_ext_of_prod_face`: maps out of the boundary colimit are equal
  when they agree after every `FlowModule.boundaryProd` and `FlowModule.boundaryFace` whose
  sources lie in the support, since every boundary stratum lies below the stratum of one of them.
* `FlowModule.boundaryColimitFamilyDesc hφ hS g hg`: the map from the boundary colimit to an object
  `X` given by a family of maps `φ` between the objects that commutes with the product and face
  maps on a set `S` containing the factors of the boundary strata, and by maps `g s` from the
  objects of the target along the boundary strata to `X` that are compatible with its stratum
  maps; `FlowModule.ι_boundaryColimitFamilyDesc` gives it on the colimit injections. The two maps
  below and `PartialFlowModule.Hom.boundaryMap` are built from it.
* `FlowModule.boundaryColimitFamilyMap hφ hS hW`: the map between boundary colimits given by a
  family of maps `φ` between the objects that commutes with the product and face maps on a set `S`
  containing the triples that precede `t`; `FlowModule.ι_boundaryColimitFamilyMap` gives it on the
  colimit injections, and `FlowModule.boundaryProd_comp_boundaryColimitFamilyMap` and
  `FlowModule.boundaryFace_comp_boundaryColimitFamilyMap` on `FlowModule.boundaryProd` and
  `FlowModule.boundaryFace`. Families inverse to each other on `S` give an isomorphism,
  `FlowModule.boundaryColimitFamilyIso`; only one of them need commute with the product and face
  maps (`FlowModule.IsHomOn.of_comp_eq_id`).
* `FlowModule.boundaryColimitMap f hf t`: the case of a map of flow modules `f : W ⟶ W'` with
  `W.support empty ⊆ W'.support empty`; `FlowModule.ι_boundaryColimitMap` gives it on the colimit
  injections by the maps `FlowModule.totalObjMap f s`,
  `FlowModule.boundaryColimitMap_boundaryInclusion` says that it commutes with the boundary
  inclusions, and `FlowModule.boundaryColimitMap_id` and `FlowModule.boundaryColimitMap_comp` that
  it is functorial.
* Flow modules `W` and `W'` that agree on a set `S` of triples (`W.toPartial S = W'.toPartial S`)
  containing the triples that precede `t` in the order of factors of each:
  `FlowModule.mem_support_of_toPartial_eq` and `FlowModule.boundaryStrata_eq_of_toPartial_eq`,
  they have the same boundary strata at `t`; `FlowModule.objMapOfToPartialEq`, the
  identifications of their objects on `S`, which commute with the product and face maps on `S`
  (`FlowModule.isHomOn_objMapOfToPartialEq`); and `FlowModule.boundaryColimitIsoOfToPartialEq`,
  the isomorphism of their boundary colimits at `t` that these give, with
  `FlowModule.ι_boundaryColimitIsoOfToPartialEq_hom`,
  `FlowModule.boundaryProd_comp_boundaryColimitIsoOfToPartialEq_hom` and
  `FlowModule.boundaryFace_comp_boundaryColimitIsoOfToPartialEq_hom`.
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
  contains the predecessors of its triples in the order `FlowModule.factorLT` is factor-convex;
  so is the support itself (`FlowModule.isFactorConvex_support`).
* `FlowModule.IsNextTriple W S t`: the conditions on `S` and `t` that the recursion over
  `FlowModule.factorLT W IsZero` supplies. Under them `S` and `insert t S` are factor-convex
  (`FlowModule.IsNextTriple.isFactorConvex`, `FlowModule.IsNextTriple.isFactorConvex_insert`),
  and the boundary strata at `t` of the extension by zero of `M` have their factors in `S`
  (`FlowModule.IsNextTriple.mem_of_mem_boundaryStrata`), as the support of that extension lies
  in the support of `W` (`PartialFlowModule.support_extend_subset`, in
  `FlowCategory/PartialModule.lean`).
* `FlowModule.IsNextTriple.ne_of_isProd` and `FlowModule.IsNextTriple.ne_of_isFace`: the new
  triple is a source of no product or face map whose triples lie in `insert t S`, since it would
  precede the target (`FlowModule.IsNextTriple.mem_of_factorLT_of_mem_insert`) and so lie in `S`.
* `PartialFlowModule.Hom.extendApp f hS`: the maps from the objects of `M.extend hS` to those of
  `W`, which commute with the product and face maps on `S`
  (`PartialFlowModule.Hom.isHomOn_extendApp`), and are those of `f` on `S`
  (`PartialFlowModule.Hom.extendObjIso_inv_comp_extendApp`). A family that commutes with the
  product and face maps on `S`, between flow modules whose objects off `S` are zero, commutes
  with all of them (`FlowModule.IsHomOn.univ_of_isZero`).
* `PartialFlowModule.Hom.boundaryMap f hS empty t hT`: the map from the boundary colimit of
  `M.extend hS` at `t` to `W.obj t` that is, on each boundary stratum, the map
  `FlowModule.totalObjFamilyMap` of these maps followed by the total map of `W`
  (`PartialFlowModule.Hom.ι_boundaryMap`). The object of the new triple is the mapping cylinder
  of this map: `FlowCategory/Cofibrant/Replacement.lean` builds the step from it.

## Implementation notes

The boundary colimit is taken under a `HasColimit` hypothesis on its diagram, which is indexed
by a type in the universe of the generators. Mathlib's monoidal structure on cochain complexes of
modules (`HomologicalComplex.monoidalCategory`) asks for modules in the universe of the ring, so
these colimits exist whenever that universe contains the one of the generators; the example after
`FlowModule.isCofibrant_of_isZero` takes both the same. `FlowModule.IsCofibrant` takes the
hypothesis for every triple.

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
/-- At a triple outside the support of `W`, the boundary colimit is zero, since there are no
boundary strata. -/
theorem isZero_boundaryColimit_of_notMem [HasZeroMorphisms C]
    [HasColimit (W.boundaryDiagram empty t)] (ht : t ∉ W.support empty) :
    IsZero (W.boundaryColimit empty t) := by
  refine (IsZero.iff_id_eq_zero _).2 (boundaryColimit.hom_ext fun s ↦ ?_)
  exact absurd s.property (by simp [boundaryStrata_eq_empty_of_notMem ht])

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

/-- Two maps out of the boundary colimit of `W` at `t` are equal when they agree after
`FlowModule.boundaryProd` for every product map into `t` whose sources lie in the support, and
after `FlowModule.boundaryFace` for every face map into `t` whose source lies in the support:
every boundary stratum lies below the stratum of one of these maps
(`Stratum.exists_le_prod_top_or_le_face_top`). -/
theorem boundaryColimit.hom_ext_of_prod_face {X : C} {f g : W.boundaryColimit empty t ⟶ X}
    (hprod : ∀ ⦃t₁ t₂ : Triple P⦄ (h : t.IsProd t₁ t₂), t₁ ∈ W.support empty →
      t₂ ∈ W.support empty → W.boundaryProd empty h ≫ f = W.boundaryProd empty h ≫ g)
    (hface : ∀ ⦃t' : Triple P⦄ ⦃k : ℕ⦄ (h : t.IsFace k t'), t' ∈ W.support empty →
      W.boundaryFace empty h ≫ f = W.boundaryFace empty h ≫ g) : f = g := by
  ext ⟨s, hs⟩
  rcases Stratum.exists_le_prod_top_or_le_face_top (mem_boundaryStrata_iff.1 hs).2 with
    ⟨t₁, t₂, h, hle⟩ | ⟨t', k, h, hle⟩
  · have hs' := isUpperSet_strata hle (mem_boundaryStrata_iff.1 hs).1
    have h₁ : t₁ ∈ W.support empty := mem_strata_iff.1 hs' t₁ (by simp [factors_prod, factors_top])
    have h₂ : t₂ ∈ W.support empty := mem_strata_iff.1 hs' t₂ (by simp [factors_prod, factors_top])
    have e := hprod h h₁ h₂
    rw [boundaryProd_of_mem h h₁ h₂, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, cancel_epi, cancel_epi] at e
    rw [← stratumMap_comp_colimit_ι hs (prod_top_mem_boundaryStrata h h₁ h₂) hle,
      Category.assoc, Category.assoc, e]
  · have h' : t' ∈ W.support empty :=
      mem_strata_iff.1 (isUpperSet_strata hle (mem_boundaryStrata_iff.1 hs).1) t'
        (by simp [factors_face, factors_top])
    have e := hface h h'
    rw [boundaryFace_of_mem h h', Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, cancel_epi, cancel_epi] at e
    rw [← stratumMap_comp_colimit_ι hs (face_top_mem_boundaryStrata h h') hle,
      Category.assoc, Category.assoc, e]

end ProdFace

/-! ### Maps between boundary colimits -/

section FamilyMap

variable {W W' : FlowModule P C} {empty t} {S : Set (Triple P)} {φ : ∀ u, W.obj u ⟶ W'.obj u}

/-- The map from the boundary colimit of `W` at `t` to an object `X` given by a family of maps
`φ u : W.obj u ⟶ W'.obj u` that commutes with the product and face maps on a set `S` containing
the factors of the boundary strata, and by maps `g s : W'.totalObj s ⟶ X`, one for each boundary
stratum `s` of `W` at `t`, that are compatible with the maps `W'.stratumMap`: on a boundary
stratum `s`, the map `FlowModule.totalObjFamilyMap φ s` followed by `g s`. The maps
`FlowModule.boundaryColimitFamilyMap` and `PartialFlowModule.Hom.boundaryMap` are the cases where
`g` is given by the colimit injections of `W'` and by its total maps. -/
noncomputable def boundaryColimitFamilyDesc (hφ : IsHomOn φ S)
    (hS : ∀ s ∈ W.boundaryStrata empty t, ∀ x ∈ s.factors, x ∈ S) {X : C}
    (g : ∀ s ∈ W.boundaryStrata empty t, W'.totalObj s ⟶ X)
    (hg : ∀ ⦃s s' : Stratum t⦄ (hs : s ∈ W.boundaryStrata empty t)
      (hs' : s' ∈ W.boundaryStrata empty t) (hle : s ≤ s'), W'.stratumMap hle ≫ g s' hs' = g s hs)
    [HasColimit (W.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ⟶ X :=
  colimit.desc _
    { pt := X
      ι :=
        { app s := totalObjFamilyMap φ s.val ≫ g s.val s.property
          naturality s s' f := by
            have hS' (r : Stratum t) (hr : s.val ≤ r) (hr' : r ≤ s'.val) :
                ∀ x ∈ r.factors, x ∈ S :=
              hS r (mem_boundaryStrata_of_le
                (isUpperSet_strata hr (mem_boundaryStrata_iff.1 s.property).1) hr' s'.property)
            simp only [Functor.const_obj_map]
            rw [← totalObjFamilyMap_stratumMap_assoc hφ (leOfHom f) hS',
              hg s.property s'.property (leOfHom f)]
            exact (Category.comp_id _).symm } }

/-- The map from the boundary colimit given by a family of maps and compatible maps `g` restricts,
on a boundary stratum `s` of `W`, to `FlowModule.totalObjFamilyMap φ s` followed by `g s`. -/
@[reassoc (attr := simp)]
theorem ι_boundaryColimitFamilyDesc (hφ : IsHomOn φ S)
    (hS : ∀ s ∈ W.boundaryStrata empty t, ∀ x ∈ s.factors, x ∈ S) {X : C}
    (g : ∀ s ∈ W.boundaryStrata empty t, W'.totalObj s ⟶ X)
    (hg : ∀ ⦃s s' : Stratum t⦄ (hs : s ∈ W.boundaryStrata empty t)
      (hs' : s' ∈ W.boundaryStrata empty t) (hle : s ≤ s'), W'.stratumMap hle ≫ g s' hs' = g s hs)
    [HasColimit (W.boundaryDiagram empty t)] (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ boundaryColimitFamilyDesc hφ hS g hg =
      totalObjFamilyMap φ s.val ≫ g s.val s.property :=
  colimit.ι_desc _ _

/-- The map between boundary colimits at `t` given by a family of maps `φ u : W.obj u ⟶ W'.obj u`
that commutes with the product and face maps on a set `S` containing the triples preceding `t`
in the order of factors of `W`, when the boundary strata of `W` at `t` are boundary strata of
`W'`: on a boundary stratum `s`, the map `FlowModule.totalObjFamilyMap φ s` followed by the
colimit injection of `W'` at `s`. It is `FlowModule.boundaryColimitFamilyDesc` with these colimit
injections. The map given by a map of flow modules is the special case
`FlowModule.boundaryColimitMap`. -/
noncomputable def boundaryColimitFamilyMap (hφ : IsHomOn φ S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S)
    (hW : W.boundaryStrata empty t ⊆ W'.boundaryStrata empty t)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ⟶ W'.boundaryColimit empty t :=
  boundaryColimitFamilyDesc hφ (fun _ hs x hx ↦ hS x (factorLT_of_mem_factors hs hx))
    (fun s hs ↦ colimit.ι (W'.boundaryDiagram empty t) ⟨s, hW hs⟩)
    (fun _ _ hs hs' hle ↦ stratumMap_comp_colimit_ι (hW hs) (hW hs') hle)

/-- The map between boundary colimits given by a family of maps restricts, on a boundary stratum
`s` of `W`, to `FlowModule.totalObjFamilyMap φ s` followed by the colimit injection of `W'` at
`s`. -/
@[reassoc (attr := simp)]
theorem ι_boundaryColimitFamilyMap (hφ : IsHomOn φ S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S)
    (hW : W.boundaryStrata empty t ⊆ W'.boundaryStrata empty t)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)]
    (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ boundaryColimitFamilyMap hφ hS hW =
      totalObjFamilyMap φ s.val ≫
        colimit.ι (W'.boundaryDiagram empty t) ⟨s.val, hW s.property⟩ :=
  ι_boundaryColimitFamilyDesc _ _ _ _ s

end FamilyMap

/-! ### Naturality of the boundary colimit -/

section Map

variable {W W' W'' : FlowModule P C} {empty t}

variable (f : W ⟶ W') (g : W' ⟶ W'') (hf : W.support empty ⊆ W'.support empty)
  (hg : W'.support empty ⊆ W''.support empty)

/-- The map between boundary colimits induced by a map of flow modules `f : W ⟶ W'` whose
source has its support in that of its target: the map `FlowModule.boundaryColimitFamilyMap` given
by the components of `f`. On the boundary stratum `s` of `W` at `t`, it is the map
`FlowModule.totalObjMap f s` followed by the colimit injection of `W'` at `s`. -/
noncomputable def boundaryColimitMap (f : W ⟶ W') (hf : W.support empty ⊆ W'.support empty)
    (t : Triple P) [HasColimit (W.boundaryDiagram empty t)]
    [HasColimit (W'.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ⟶ W'.boundaryColimit empty t :=
  boundaryColimitFamilyMap (f.isHomOn Set.univ) (fun x _ ↦ Set.mem_univ x)
    (boundaryStrata_subset_of_support_subset hf)

/-- The map between boundary colimits restricts, on a boundary stratum `s` of `W`, to
`FlowModule.totalObjMap f s` followed by the colimit injection of `W'` at `s`. -/
@[reassoc (attr := simp)]
theorem ι_boundaryColimitMap [HasColimit (W.boundaryDiagram empty t)]
    [HasColimit (W'.boundaryDiagram empty t)] (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ boundaryColimitMap f hf t =
      totalObjMap f s.val ≫ colimit.ι (W'.boundaryDiagram empty t)
        (Set.inclusion (boundaryStrata_subset_of_support_subset hf) s) := by
  obtain ⟨s, hs⟩ := s
  simp only [boundaryColimitMap, ι_boundaryColimitFamilyMap, totalObjMap_eq, Set.inclusion_mk]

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

/-! ### Comparison of boundary colimits -/

section Compare

variable {W W' : FlowModule P C} {empty t} {S : Set (Triple P)}

/-- Let `W` and `W'` agree on a set `S` of triples that contains the triples preceding `t` in
the order of factors of `W`. Then each triple that precedes `t` in that order lies in the support
of `W'`. -/
theorem mem_support_of_toPartial_eq (h : W.toPartial S = W'.toPartial S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S) {x : Triple P} (hx : W.factorLT empty x t) :
    x ∈ W'.support empty := by
  have hmem : W.MemSupport empty x := (W.mem_support_iff empty).1 (mem_support_of_factorLT hx)
  induction hmem with
  | of_not_empty hne =>
    refine (W'.mem_support_iff empty).2 (MemSupport.of_not_empty ?_)
    rwa [← show W.obj _ = W'.obj _ from congrArg (fun M ↦ M.obj _ (hS _ hx)) h]
  | prod hp h₁ h₂ ih₁ ih₂ =>
    have h₁ := (W.mem_support_iff empty).2 h₁
    have h₂ := (W.mem_support_iff empty).2 h₂
    exact (W'.mem_support_iff empty).2 (MemSupport.prod hp
      ((W'.mem_support_iff empty).1 (ih₁ (factorLT_trans (factorLT_of_isProd_left hp h₁ h₂) hx)))
      ((W'.mem_support_iff empty).1
        (ih₂ (factorLT_trans (factorLT_of_isProd_right hp h₁ h₂) hx))))
  | face hf h' ih =>
    have h' := (W.mem_support_iff empty).2 h'
    exact (W'.mem_support_iff empty).2 (MemSupport.face hf
      ((W'.mem_support_iff empty).1 (ih (factorLT_trans (factorLT_of_isFace hf h') hx))))

/-- Two flow modules that agree on a set `S` of triples have the same boundary strata at `t` when
`S` contains the triples preceding `t` in the order of factors of each of them. -/
theorem boundaryStrata_eq_of_toPartial_eq (h : W.toPartial S = W'.toPartial S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S) (hS' : ∀ x, W'.factorLT empty x t → x ∈ S) :
    W.boundaryStrata empty t = W'.boundaryStrata empty t := by
  ext s
  refine ⟨fun hs ↦ mem_boundaryStrata_iff.2 ⟨mem_strata_iff.2 fun x hx ↦ ?_,
      (mem_boundaryStrata_iff.1 hs).2⟩,
    fun hs ↦ mem_boundaryStrata_iff.2 ⟨mem_strata_iff.2 fun x hx ↦ ?_,
      (mem_boundaryStrata_iff.1 hs).2⟩⟩
  · exact mem_support_of_toPartial_eq h hS (factorLT_of_mem_factors hs hx)
  · exact mem_support_of_toPartial_eq h.symm hS' (factorLT_of_mem_factors hs hx)

variable {φ : ∀ u, W.obj u ⟶ W'.obj u} {ψ : ∀ u, W'.obj u ⟶ W.obj u}

/-- Families of maps `φ` and `ψ` between the objects of two flow modules with the same boundary
strata at `t`, inverse to each other on a set `S` that contains the triples preceding `t` in the
order of factors, with `φ` commuting with the product and face maps on `S`, give inverse
isomorphisms of the boundary colimits at `t` (`FlowModule.boundaryColimitFamilyMap`). Then `ψ`
commutes with them on `S` too (`FlowModule.IsHomOn.of_comp_eq_id`). -/
noncomputable def boundaryColimitFamilyIso (hφ : IsHomOn φ S)
    (hφψ : ∀ u ∈ S, φ u ≫ ψ u = 𝟙 _) (hψφ : ∀ u ∈ S, ψ u ≫ φ u = 𝟙 _)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S)
    (hW : W.boundaryStrata empty t = W'.boundaryStrata empty t)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ≅ W'.boundaryColimit empty t where
  hom := boundaryColimitFamilyMap hφ hS hW.subset
  inv := boundaryColimitFamilyMap (hφ.of_comp_eq_id hφψ hψφ) (fun x hx ↦ by
      obtain ⟨s, hs, hx⟩ := (factorLT_def _ _ _ _).1 hx
      exact hS x (factorLT_of_mem_factors (by rwa [hW]) hx)) hW.superset
  hom_inv_id := by
    ext s
    simp [totalObjFamilyMap_comp_totalObjFamilyMap_eq_id_assoc φ ψ s.val
      fun x hx ↦ hφψ x (hS x (factorLT_of_mem_factors s.property hx))]
  inv_hom_id := by
    ext s
    have hs : s.val ∈ W.boundaryStrata empty t := by rw [hW]; exact s.property
    simp [totalObjFamilyMap_comp_totalObjFamilyMap_eq_id_assoc ψ φ s.val
      fun x hx ↦ hψφ x (hS x (factorLT_of_mem_factors hs hx))]

/-- The isomorphism `FlowModule.boundaryColimitFamilyIso` restricts, on a boundary stratum `s` of
`W`, to `FlowModule.totalObjFamilyMap φ s` followed by the colimit injection of `W'` at `s`. -/
@[reassoc (attr := simp)]
theorem ι_boundaryColimitFamilyIso_hom (hφ : IsHomOn φ S)
    (hφψ : ∀ u ∈ S, φ u ≫ ψ u = 𝟙 _) (hψφ : ∀ u ∈ S, ψ u ≫ φ u = 𝟙 _)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S)
    (hW : W.boundaryStrata empty t = W'.boundaryStrata empty t)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)]
    (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ (boundaryColimitFamilyIso hφ hφψ hψφ hS hW).hom =
      totalObjFamilyMap φ s.val ≫
        colimit.ι (W'.boundaryDiagram empty t) ⟨s.val, hW ▸ s.property⟩ :=
  ι_boundaryColimitFamilyMap hφ hS hW.subset s

variable [HasZeroMorphisms C]

/-- On a product map `h : t.IsProd t₁ t₂` with `t₁` and `t₂` in the support of `W`, the map between
boundary colimits given by a family `φ` sends `FlowModule.boundaryProd` of `W` to that of `W'`
after `φ t₁ ⊗ φ t₂`. -/
@[reassoc]
theorem boundaryProd_comp_boundaryColimitFamilyMap (hφ : IsHomOn φ S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S)
    (hW : W.boundaryStrata empty t ⊆ W'.boundaryStrata empty t)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)]
    {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty)
    (h₂ : t₂ ∈ W.support empty) :
    W.boundaryProd empty h ≫ boundaryColimitFamilyMap hφ hS hW =
      (φ t₁ ⊗ₘ φ t₂) ≫ W'.boundaryProd empty h := by
  have hs' := mem_strata_iff.1
    (mem_boundaryStrata_iff.1 (hW (prod_top_mem_boundaryStrata h h₁ h₂))).1
  have h₁' : t₁ ∈ W'.support empty := hs' t₁ (by simp [Stratum.factors_prod, Stratum.factors_top])
  have h₂' : t₂ ∈ W'.support empty := hs' t₂ (by simp [Stratum.factors_prod, Stratum.factors_top])
  have key : eqToHom (W.totalObj_prod_top h).symm ≫
      totalObjFamilyMap φ (Stratum.prod h (Stratum.top t₁) (Stratum.top t₂)) =
      (φ t₁ ⊗ₘ (φ t₂ ⊗ₘ 𝟙 (𝟙_ C))) ≫ eqToHom (W'.totalObj_prod_top h).symm := by
    rw [← cancel_mono (eqToHom (W'.totalObj_prod_top h)), Category.assoc,
      totalObjFamilyMap_prod_top]
    simp
  rw [boundaryProd_of_mem h h₁ h₂, boundaryProd_of_mem h h₁' h₂', Category.assoc, Category.assoc,
    ι_boundaryColimitFamilyMap, reassoc_of% key]
  simp only [← Category.assoc]
  congr 2
  rw [← id_tensorHom, tensorHom_comp_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, tensorHom_id, rightUnitor_inv_naturality]

/-- On a face map `h : t.IsFace k t'` with `t'` in the support of `W`, the map between boundary
colimits given by a family `φ` sends `FlowModule.boundaryFace` of `W` to that of `W'` after
`φ t'`. -/
@[reassoc]
theorem boundaryFace_comp_boundaryColimitFamilyMap (hφ : IsHomOn φ S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S)
    (hW : W.boundaryStrata empty t ⊆ W'.boundaryStrata empty t)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)]
    {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : t' ∈ W.support empty) :
    W.boundaryFace empty h ≫ boundaryColimitFamilyMap hφ hS hW =
      φ t' ≫ W'.boundaryFace empty h := by
  have h'' : t' ∈ W'.support empty :=
    mem_strata_iff.1 (mem_boundaryStrata_iff.1 (hW (face_top_mem_boundaryStrata h h'))).1 t'
      (by simp [Stratum.factors_face, Stratum.factors_top])
  rw [boundaryFace_of_mem h h', boundaryFace_of_mem h h'', Category.assoc, Category.assoc,
    ι_boundaryColimitFamilyMap, totalObjFamilyMap_face]
  have key : (W.totalObjTopIso t').inv ≫ totalObjFamilyMap φ (Stratum.top t') =
      φ t' ≫ (W'.totalObjTopIso t').inv := by
    rw [Iso.inv_comp_eq, ← totalObjFamilyMap_totalObjTopIso_hom_assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp [reassoc_of% key]

end Compare

/-! ### Flow modules that agree on a set of triples -/

section Agree

variable {W W' : FlowModule P C} {empty t} {S : Set (Triple P)} [HasZeroMorphisms C]

open Classical in
/-- For flow modules `W` and `W'` that agree on a set `S` of triples, the identifications of their
objects at the triples of `S`, and `0` at the other triples. -/
noncomputable def objMapOfToPartialEq (h : W.toPartial S = W'.toPartial S) (u : Triple P) :
    W.obj u ⟶ W'.obj u :=
  if hu : u ∈ S then eqToHom (congrArg (fun M ↦ M.obj u hu) h) else 0

theorem objMapOfToPartialEq_of_mem (h : W.toPartial S = W'.toPartial S) {u : Triple P}
    (hu : u ∈ S) :
    objMapOfToPartialEq h u = eqToHom (congrArg (fun M ↦ M.obj u hu) h) :=
  dite_eq_left hu

theorem objMapOfToPartialEq_of_notMem (h : W.toPartial S = W'.toPartial S) {u : Triple P}
    (hu : u ∉ S) : objMapOfToPartialEq h u = 0 :=
  dite_eq_right hu

theorem objMapOfToPartialEq_comp (h : W.toPartial S = W'.toPartial S) {u : Triple P}
    (hu : u ∈ S) : objMapOfToPartialEq h u ≫ objMapOfToPartialEq h.symm u = 𝟙 _ := by
  rw [objMapOfToPartialEq_of_mem h hu, objMapOfToPartialEq_of_mem h.symm hu, eqToHom_trans,
    eqToHom_refl]

/-- The identifications of the objects of flow modules that agree on `S` commute with their
product and face maps on `S`. -/
theorem isHomOn_objMapOfToPartialEq (h : W.toPartial S = W'.toPartial S) :
    IsHomOn (objMapOfToPartialEq h) S where
  prod _ _ _ hp ht h₁ h₂ := by
    rw [objMapOfToPartialEq_of_mem h ht, objMapOfToPartialEq_of_mem h h₁,
      objMapOfToPartialEq_of_mem h h₂, TauCeti.eqToHom_tensorHom_eqToHom,
      (conj_eqToHom_iff_heq' (W.prod hp) (W'.prod hp)
        (congrArg₂ (· ⊗ ·) (congrArg (fun M ↦ M.obj _ h₁) h) (congrArg (fun M ↦ M.obj _ h₂) h))
        (congrArg (fun M ↦ M.obj _ ht) h).symm).2
        (congr_arg_heq (fun M ↦ M.prod hp ht h₁ h₂) h)]
    simp
  face _ _ _ hf ht h' := by
    rw [objMapOfToPartialEq_of_mem h ht, objMapOfToPartialEq_of_mem h h',
      (conj_eqToHom_iff_heq' (W.face hf) (W'.face hf)
        (congrArg (fun M ↦ M.obj _ h') h) (congrArg (fun M ↦ M.obj _ ht) h).symm).2
        (congr_arg_heq (fun M ↦ M.face hf ht h') h)]
    simp

/-- Flow modules `W` and `W'` that agree on a set `S` of triples containing the triples that
precede `t` in the order of factors of each of them have isomorphic boundary colimits at `t`, by
the identifications of their objects (`FlowModule.ι_boundaryColimitIsoOfToPartialEq_hom`). -/
noncomputable def boundaryColimitIsoOfToPartialEq (h : W.toPartial S = W'.toPartial S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S) (hS' : ∀ x, W'.factorLT empty x t → x ∈ S)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ≅ W'.boundaryColimit empty t :=
  boundaryColimitFamilyIso (isHomOn_objMapOfToPartialEq h)
    (fun _ hu ↦ objMapOfToPartialEq_comp h hu) (fun _ hu ↦ objMapOfToPartialEq_comp h.symm hu) hS
    (boundaryStrata_eq_of_toPartial_eq h hS hS')

theorem boundaryColimitIsoOfToPartialEq_hom (h : W.toPartial S = W'.toPartial S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S) (hS' : ∀ x, W'.factorLT empty x t → x ∈ S)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)] :
    (boundaryColimitIsoOfToPartialEq h hS hS').hom =
      boundaryColimitFamilyMap (isHomOn_objMapOfToPartialEq h) hS
        (boundaryStrata_eq_of_toPartial_eq h hS hS').subset :=
  (rfl)

/-- The isomorphism of boundary colimits of flow modules that agree on `S` restricts, on a
boundary stratum `s` of `W`, to the identification of the objects along `s` followed by the
colimit injection of `W'` at `s`. -/
@[reassoc (attr := simp)]
theorem ι_boundaryColimitIsoOfToPartialEq_hom (h : W.toPartial S = W'.toPartial S)
    (hS : ∀ x, W.factorLT empty x t → x ∈ S) (hS' : ∀ x, W'.factorLT empty x t → x ∈ S)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)]
    (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ (boundaryColimitIsoOfToPartialEq h hS hS').hom =
      totalObjFamilyMap (objMapOfToPartialEq h) s.val ≫
        colimit.ι (W'.boundaryDiagram empty t)
          ⟨s.val, boundaryStrata_eq_of_toPartial_eq h hS hS' ▸ s.property⟩ := by
  rw [boundaryColimitIsoOfToPartialEq_hom, ι_boundaryColimitFamilyMap]

/-- For flow modules that agree on `S`, and a product map `h : t.IsProd t₁ t₂` with `t₁` and `t₂` in
the support of `W`, the isomorphism of boundary colimits sends `FlowModule.boundaryProd` of `W`
to that of `W'`, after the identifications of the objects. -/
@[reassoc]
theorem boundaryProd_comp_boundaryColimitIsoOfToPartialEq_hom
    (h : W.toPartial S = W'.toPartial S) (hS : ∀ x, W.factorLT empty x t → x ∈ S)
    (hS' : ∀ x, W'.factorLT empty x t → x ∈ S)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)]
    {t₁ t₂ : Triple P} (hp : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty)
    (h₂ : t₂ ∈ W.support empty) :
    W.boundaryProd empty hp ≫ (boundaryColimitIsoOfToPartialEq h hS hS').hom =
      (eqToHom (congrArg (fun M ↦ M.obj t₁ (hS _ (factorLT_of_isProd_left hp h₁ h₂))) h) ⊗ₘ
        eqToHom (congrArg (fun M ↦ M.obj t₂ (hS _ (factorLT_of_isProd_right hp h₁ h₂))) h)) ≫
        W'.boundaryProd empty hp := by
  rw [boundaryColimitIsoOfToPartialEq_hom,
    boundaryProd_comp_boundaryColimitFamilyMap _ _ _ hp h₁ h₂,
    objMapOfToPartialEq_of_mem h (hS _ (factorLT_of_isProd_left hp h₁ h₂)),
    objMapOfToPartialEq_of_mem h (hS _ (factorLT_of_isProd_right hp h₁ h₂))]

/-- For flow modules that agree on `S`, and a face map `h : t.IsFace k t'` with `t'` in the support
of `W`, the isomorphism of boundary colimits sends `FlowModule.boundaryFace` of `W` to that of
`W'`, after the identification of the objects. -/
@[reassoc]
theorem boundaryFace_comp_boundaryColimitIsoOfToPartialEq_hom
    (h : W.toPartial S = W'.toPartial S) (hS : ∀ x, W.factorLT empty x t → x ∈ S)
    (hS' : ∀ x, W'.factorLT empty x t → x ∈ S)
    [HasColimit (W.boundaryDiagram empty t)] [HasColimit (W'.boundaryDiagram empty t)]
    {t' : Triple P} {k : ℕ} (hf : t.IsFace k t') (h' : t' ∈ W.support empty) :
    W.boundaryFace empty hf ≫ (boundaryColimitIsoOfToPartialEq h hS hS').hom =
      eqToHom (congrArg (fun M ↦ M.obj t' (hS _ (factorLT_of_isFace hf h'))) h) ≫
        W'.boundaryFace empty hf := by
  rw [boundaryColimitIsoOfToPartialEq_hom,
    boundaryFace_comp_boundaryColimitFamilyMap _ _ _ hf h',
    objMapOfToPartialEq_of_mem h (hS _ (factorLT_of_isFace hf h'))]

end Agree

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
  TauCeti.ModuleCat.iSup_range_eq_top_of_isColimit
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
  have hB (t : Triple P) (n : ℤ) : IsZero ((W.boundaryColimit IsZero t).X n) :=
    (HomologicalComplex.eval _ _ n).map_isZero (isZero_boundaryColimit_of_notMem
      (by simp [(W.support_eq_empty_iff IsZero).2 h]))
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
  exact ObjectProperty.IsARResolving.prop_X₁_of_shortExact (P := isProjective _)
    (TauCeti.cokernelSequence_shortExact _) (hW.projective_obj t n) (hW.projective_cokernel t n)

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

variable (W empty) in
/-- The support of `W` is factor-convex. -/
theorem isFactorConvex_support : Triple.IsFactorConvex (W.support empty) :=
  isFactorConvex_of_subset_support subset_rfl fun _ _ _ h ↦ mem_support_of_factorLT h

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

namespace FlowModule

variable {C : Type*} [Category C] [MonoidalCategory C] [HasZeroMorphisms C]
  [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
  [∀ X : C, (tensorRight X).PreservesZeroMorphisms]

/-- A family of maps between two flow modules whose objects off `S` are zero commutes with all the
product and face maps once it commutes with those whose triples lie in `S`: any other such map
starts or ends at a zero object. -/
theorem IsHomOn.univ_of_isZero {W W' : FlowModule P C} {φ : ∀ t, W.obj t ⟶ W'.obj t}
    {S : Set (Triple P)} (hφ : IsHomOn φ S) (hW : ∀ t ∉ S, IsZero (W.obj t))
    (hW' : ∀ t ∉ S, IsZero (W'.obj t)) : IsHomOn φ Set.univ where
  prod t t₁ t₂ h _ _ _ := by
    by_cases ht : t ∈ S
    · by_cases h₁ : t₁ ∈ S
      · by_cases h₂ : t₂ ∈ S
        · exact hφ.prod h ht h₁ h₂
        · exact ((tensorLeft _).map_isZero (hW t₂ h₂)).eq_of_src _ _
      · exact ((tensorRight _).map_isZero (hW t₁ h₁)).eq_of_src _ _
    · exact (hW' t ht).eq_of_tgt _ _
  face t t' _ h _ _ := by
    by_cases ht : t ∈ S
    · by_cases h' : t' ∈ S
      · exact hφ.face h ht h'
      · exact (hW t' h').eq_of_src _ _
    · exact (hW' t ht).eq_of_tgt _ _

end FlowModule

namespace PartialFlowModule

variable {C : Type*} [Category C] [MonoidalCategory C] [HasZeroObject C] [HasZeroMorphisms C]
  {S : Set (Triple P)} {M : PartialFlowModule P C S} {W : FlowModule P C}

namespace Hom

variable (f : M.Hom (W.toPartial S)) [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
  [∀ X : C, (tensorRight X).PreservesZeroMorphisms] (hS : Triple.IsFactorConvex S)

open Classical in
/-- The maps from the objects of the extension by zero of `M` to those of `W` that a map
`f : M ⟶ W` on `S` gives: those of `f` on `S`, through the identifications
`PartialFlowModule.extendObjIso`, and `0` off `S`. -/
noncomputable def extendApp (t : Triple P) : (M.extend hS).obj t ⟶ W.obj t :=
  if ht : t ∈ S then (M.extendObjIso hS ht).hom ≫ f.app t ht else 0

variable {f hS} in
theorem extendApp_of_mem {t : Triple P} (ht : t ∈ S) :
    f.extendApp hS t = (M.extendObjIso hS ht).hom ≫ f.app t ht :=
  dite_eq_left ht

variable {f hS} in
theorem extendApp_of_notMem {t : Triple P} (ht : t ∉ S) : f.extendApp hS t = 0 :=
  dite_eq_right ht

/-- On `S`, the map `Hom.extendApp f hS` is `f`, through the identification
`PartialFlowModule.extendObjIso` of the object of the extension by zero of `M`. -/
@[reassoc]
theorem extendObjIso_inv_comp_extendApp {t : Triple P} (ht : t ∈ S) :
    (M.extendObjIso hS ht).inv ≫ f.extendApp hS t = f.app t ht := by
  rw [extendApp_of_mem ht, Iso.inv_hom_id_assoc]

/-- The maps `Hom.extendApp f hS` commute with the product and face maps of the extension by
zero of `M` and of `W` whose triples lie in `S`. -/
theorem isHomOn_extendApp : FlowModule.IsHomOn (W := M.extend hS) (f.extendApp hS) S where
  prod _ _ _ h ht h₁ h₂ := by
    rw [extend_prod_of_mem hS h ht h₁ h₂, extendApp_of_mem h₁, extendApp_of_mem h₂,
      extendApp_of_mem ht, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← tensorHom_comp_tensorHom_assoc]
    exact congrArg (_ ≫ ·) (f.prod h ht h₁ h₂)
  face _ _ _ h ht h' := by
    rw [extend_face_of_mem hS h ht h', extendApp_of_mem h', extendApp_of_mem ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) (f.face h ht h')

section BoundaryMap

variable (empty : C → Prop) (t : Triple P)
  (hT : ∀ s ∈ (M.extend hS).boundaryStrata empty t, ∀ x ∈ s.factors, x ∈ S)

/-- The map from the boundary colimit of the extension by zero of `M` at `t` to `W.obj t` that
a map `f : M ⟶ W` on `S` gives, when the boundary strata at `t` have their factors in `S`: on a
boundary stratum `s`, the map `FlowModule.totalObjFamilyMap` of the maps `Hom.extendApp f hS`,
followed by the total map of `W` along `s`. It is `FlowModule.boundaryColimitFamilyDesc` with
the total maps of `W`. -/
noncomputable def boundaryMap [HasColimit ((M.extend hS).boundaryDiagram empty t)] :
    (M.extend hS).boundaryColimit empty t ⟶ W.obj t :=
  FlowModule.boundaryColimitFamilyDesc (f.isHomOn_extendApp hS) hT (fun s _ ↦ W.totalMap s)
    (fun _ _ _ _ hle ↦ W.stratumMap_comp_totalMap hle)

/-- The map from the boundary colimit restricts, on a boundary stratum `s`, to the maps
`Hom.extendApp f hS` along `s` followed by the total map of `W` along `s`. -/
@[reassoc (attr := simp)]
theorem ι_boundaryMap [HasColimit ((M.extend hS).boundaryDiagram empty t)]
    (s : (M.extend hS).boundaryStrata empty t) :
    colimit.ι ((M.extend hS).boundaryDiagram empty t) s ≫ f.boundaryMap hS empty t hT =
      FlowModule.totalObjFamilyMap (f.extendApp hS) s.val ≫ W.totalMap s.val :=
  FlowModule.ι_boundaryColimitFamilyDesc _ _ _ _ s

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
    (FlowModule.boundaryStrata_subset_of_support_subset
      (PartialFlowModule.support_extend_subset hS hT.subset_support) hs) hx)

end SymplecticGeometry

end
