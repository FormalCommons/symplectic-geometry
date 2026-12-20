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
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalObjMap
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import SymplecticGeometry.Algebra.Category.ModuleCat.Colimits
import SymplecticGeometry.Algebra.Homology.ModelCategory.Projective
import SymplecticGeometry.Algebra.Homology.TopDegreeColimits
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Refine
import TauCeti.CategoryTheory.ObjectProperty.Resolving.Basic

/-!
# The boundary colimit of a flow module, and cofibrant flow modules

For a flow module `W` in a monoidal category `C`, a predicate `empty` on the objects of `C` and a
triple `t`, the boundary colimit of `W` at `t` is the colimit of the objects `W.totalObj s` over
the strata `s` of `W` at `t` other than the top stratum, along the maps `FlowModule.stratumMap`
between them [Pardon2016, §7.4]. The total maps
`FlowModule.totalMap W s : W.totalObj s ⟶ W.obj t` are compatible with these maps, so they induce
the boundary inclusion from the boundary colimit to `W.obj t`.

For flow modules of cochain complexes of modules over a commutative ring, with `IsZero` as the
predicate `empty`, a flow module is cofibrant [Pardon2016, §7.4] when every object is projective
in each degree, and in each degree every boundary inclusion is a monomorphism, that is an
injective linear map, with projective cokernel.

## Main definitions and results

* `FlowModule.boundaryStrata W empty t`: the strata of `W` at `t` other than the top stratum;
  `FlowModule.boundaryStrata_eq_empty_of_notMem`: there are none at a triple outside the support.
* `FlowModule.boundaryDiagram W empty t`: the functor `s ↦ W.totalObj s` on the boundary strata,
  the restriction of `FlowModule.totalObjFunctor W t`.
* `FlowModule.boundaryColimit W empty t`: its colimit, with the extensionality lemma
  `FlowModule.boundaryColimit.hom_ext` for maps out of it.
* `FlowModule.boundaryInclusion W empty t : W.boundaryColimit empty t ⟶ W.obj t`, induced by the
  total maps; `FlowModule.ι_boundaryInclusion` says that it restricts to `FlowModule.totalMap`
  on every boundary stratum.
* `FlowModule.prod_eq_ι_comp_boundaryInclusion`, `FlowModule.face_eq_ι_comp_boundaryInclusion`:
  a product map or a face map of `W` whose sources lie in the support factors through the
  boundary inclusion, by the colimit injection at the boundary stratum
  `FlowModule.prod_top_mem_boundaryStrata` or `FlowModule.face_top_mem_boundaryStrata` gives.
* `FlowModule.boundaryStrata_subset_of_support_subset`: a flow module with a smaller support has
  fewer boundary strata.
* `FlowModule.boundaryColimitMap f hf t`: the map between boundary colimits induced by a map of
  flow modules `f : W ⟶ W'` with `W.support empty ⊆ W'.support empty`, from the maps
  `FlowModule.totalObjMap f s`; `FlowModule.ι_boundaryColimitMap` gives it on the colimit
  injections, `FlowModule.boundaryColimitMap_boundaryInclusion` says that it commutes with the
  boundary inclusions, and `FlowModule.boundaryColimitMap_id` and
  `FlowModule.boundaryColimitMap_comp` that it is functorial.
* `FlowModule.factorLT W empty t' t`: the relation on triples in which `t'` precedes `t` when it
  is a factor of a boundary stratum of `W` at `t`, the triples whose objects make up the boundary
  colimit at `t`. `FlowModule.factorLT_of_mem_factors` and `FlowModule.factorLT_factor` give it
  for the factors of a boundary stratum, and `FlowModule.factorLT_trans` says that it is
  transitive, by refining a boundary stratum at one of its factors
  (`FlowModule.exists_le_factors_eq_mem_strata`). The cofibrant replacement is built by
  well-founded recursion along this relation.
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

/-- The boundary strata of a flow module `W` at a triple `t`: the strata of `W` at `t`, those
whose factors lie in the support of `W`, other than the top stratum of `t`. -/
def boundaryStrata : Set (Stratum t) :=
  {s | s ∈ W.strata empty t ∧ s ≠ Stratum.top t}

variable {W empty t} in
/-- A stratum is a boundary stratum of `W` when it is a stratum of `W` other than the top one. -/
lemma mem_boundaryStrata_iff {s : Stratum t} :
    s ∈ W.boundaryStrata empty t ↔ s ∈ W.strata empty t ∧ s ≠ Stratum.top t := Iff.rfl

variable {W empty t} in
/-- A flow module has no boundary strata at a triple outside its support. -/
theorem boundaryStrata_eq_empty_of_notMem (ht : t ∉ W.support empty) :
    W.boundaryStrata empty t = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hs ↦ by
    simpa [strata_eq_empty_iff.2 ht] using (mem_boundaryStrata_iff.1 hs).1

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

variable {W empty t} {t₁ t₂ t' : Triple P} {k : ℕ}

/-- For a product map `h : t.IsProd t₁ t₂` with `t₁` and `t₂` in the support of `W`, the
product of the top strata of `t₁` and `t₂` is a boundary stratum of `W` at `t`. -/
theorem prod_top_mem_boundaryStrata (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty)
    (h₂ : t₂ ∈ W.support empty) :
    Stratum.prod h (Stratum.top t₁) (Stratum.top t₂) ∈ W.boundaryStrata empty t := by
  refine ⟨W.prod_mem_strata h (top_mem_strata_iff.2 h₁) (top_mem_strata_iff.2 h₂),
    fun e ↦ ?_⟩
  have := congrArg Stratum.codim e
  simp [Stratum.codim_prod] at this

/-- For a face map `h : t.IsFace k t'` with `t'` in the support of `W`, the face of the top
stratum of `t'` is a boundary stratum of `W` at `t`. -/
theorem face_top_mem_boundaryStrata (h : t.IsFace k t') (h' : t' ∈ W.support empty) :
    (Stratum.top t').face h ∈ W.boundaryStrata empty t := by
  refine ⟨W.face_mem_strata h (top_mem_strata_iff.2 h'), fun e ↦ ?_⟩
  have := congrArg Stratum.codim e
  simp at this

/-- The product map of `h : t.IsProd t₁ t₂`, for `t₁` and `t₂` in the support of `W`, factors
through the boundary inclusion at `t`: it is the colimit injection at the boundary stratum
`Stratum.prod h (top t₁) (top t₂)`, followed by the boundary inclusion, after the
identification of `W.obj t₁ ⊗ W.obj t₂` with the object along that stratum. -/
theorem prod_eq_ι_comp_boundaryInclusion [HasColimit (W.boundaryDiagram empty t)]
    (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty) (h₂ : t₂ ∈ W.support empty) :
    W.prod h = (W.obj t₁ ◁ (ρ_ (W.obj t₂)).inv) ≫ eqToHom (W.totalObj_prod_top h).symm ≫
      colimit.ι (W.boundaryDiagram empty t) ⟨_, prod_top_mem_boundaryStrata h h₁ h₂⟩ ≫
        W.boundaryInclusion empty t := by
  rw [ι_boundaryInclusion, totalMap_prod_top]
  simp

/-- The face map of `h : t.IsFace k t'`, for `t'` in the support of `W`, factors through the
boundary inclusion at `t`: it is the colimit injection at the boundary stratum
`(top t').face h`, followed by the boundary inclusion, after the identification of `W.obj t'`
with the object along that stratum. -/
theorem face_eq_ι_comp_boundaryInclusion [HasColimit (W.boundaryDiagram empty t)]
    (h : t.IsFace k t') (h' : t' ∈ W.support empty) :
    W.face h = (W.totalObjTopIso t').inv ≫ eqToHom (W.totalObj_face h (Stratum.top t')).symm ≫
      colimit.ι (W.boundaryDiagram empty t) ⟨_, face_top_mem_boundaryStrata h h'⟩ ≫
        W.boundaryInclusion empty t := by
  rw [ι_boundaryInclusion, totalMap_face_top]
  simp

end ProdFace

/-! ### Naturality of the boundary colimit -/

section Map

variable {W W' W'' : FlowModule P C} {empty t}

/-- A flow module whose support lies in the support of another has fewer boundary strata. -/
theorem boundaryStrata_subset_of_support_subset (h : W.support empty ⊆ W'.support empty) :
    W.boundaryStrata empty t ⊆ W'.boundaryStrata empty t :=
  fun _ hs ↦ ⟨strata_subset_of_support_subset h hs.1, hs.2⟩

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

/-! ### The order of factors -/

section FactorLT

variable {W empty t} {t' t'' : Triple P}

variable (W empty) in
/-- The order on triples by factors of boundary strata: `t'` precedes `t` when `t'` is a factor
of a boundary stratum of `W` at `t`, a stratum of `W` at `t` other than the top stratum. These
are the triples whose objects make up the boundary colimit of `W` at `t` [Pardon2016, §7.4]. -/
def factorLT (t' t : Triple P) : Prop :=
  ∃ s ∈ W.boundaryStrata empty t, t' ∈ s.factors

variable (W empty) in
lemma factorLT_def (t' t : Triple P) :
    W.factorLT empty t' t ↔ ∃ s ∈ W.boundaryStrata empty t, t' ∈ s.factors := Iff.rfl

/-- Every factor of a boundary stratum of `W` at `t` precedes `t`. -/
lemma factorLT_of_mem_factors {s : Stratum t} (hs : s ∈ W.boundaryStrata empty t)
    (ht' : t' ∈ s.factors) : W.factorLT empty t' t :=
  ⟨s, hs, ht'⟩

/-- The `i`-th factor of a boundary stratum of `W` at `t` precedes `t`. -/
lemma factorLT_factor {s : Stratum t} (hs : s ∈ W.boundaryStrata empty t) (i : Fin s.m) :
    W.factorLT empty (s.factor i) t :=
  factorLT_of_mem_factors hs (s.mem_factors.2 ⟨i, rfl⟩)

/-- The relation `FlowModule.factorLT W empty` is transitive. -/
lemma factorLT_trans (h₁ : W.factorLT empty t'' t') (h₂ : W.factorLT empty t' t) :
    W.factorLT empty t'' t := by
  obtain ⟨s', hs', ht''⟩ := h₁
  obtain ⟨s, hs, ht'⟩ := h₂
  obtain ⟨i, rfl⟩ := s.mem_factors.1 ht'
  obtain ⟨r, hr, hr', hrW⟩ := exists_le_factors_eq_mem_strata hs.1 i hs'.1
  exact ⟨r, ⟨hrW, ne_top_of_le_ne_top hs.2 hr⟩, by simp [hr', ht'']⟩

instance : IsTrans (Triple P) (W.factorLT empty) :=
  ⟨fun _ _ _ ↦ factorLT_trans⟩

end FactorLT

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

end SymplecticGeometry

end
