/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.CodRestrict
public import SymplecticGeometry.Topology.Homeomorph.Subtype.Inter
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import SymplecticGeometry.Topology.Category.TopPair
import SymplecticGeometry.Algebra.Homology.QuasiIso

/-!
# Maps of topological pairs: excision maps and maps into a subspace

General facts about Tau Ceti's maps of topological pairs and the relative singular chains and
homology they induce.

For subsets `A` and `B` of a space `X`, the subspace of the pair `TopPair.interPair A B`, the
preimage of `B` in `A`, is homeomorphic to `A ∩ B` (`TopPair.interPairSndIso`, built from
`Homeomorph.Set.preimageValInter`), and the ambient map of the excision map
`(A, A ∩ B) ⟶ (X, B)` is the inclusion of `A` (`TopPair.excisionMap_fst`).

A map into the ambient space of a pair that factors through the subspace vanishes on relative
chains (`TopPair.chainComplexMap_comp_singularChainComplexπ_of_fac`); so does a map into `X` with
range in `A`, on the chains relative to `A`, since its corestriction `TopCat.codRestrict` to `A`
factors it through the subspace
(`TopPair.chainComplexMap_comp_singularChainComplexπOfSubset_eq_zero_of_range_subset`). A map
of subspace pairs whose ambient map lands in the subspace of the target vanishes on relative
homology (`TopPair.singularHomologyMap_ofSubsetMap_eq_zero_of_range_subset`). The proof of
`TopPair.chainComplexMap_comp_singularChainComplexπ_of_fac` adapts that of Tau Ceti's
`TopPair.singularChainComplexMap_eq_zero_of_fac`, in
`TauCeti/AlgebraicTopology/Singular/Relative.lean`, to a map into the ambient space that need not
come from a map of pairs.

Tau Ceti writes the source of the quotient map `TopPair.singularChainComplexπ` as the ambient
chains of `TopPair.toSSetPair.obj P`, which are the chains of `P.fst` only up to unfolding; so
`rw [Category.assoc]` and `reassoc` lemmas fail on its composites with chain maps into the chains
of `P.fst`. The abbreviations `TopPair.singularChainComplexπFst`,
`TopPair.singularHomologyπFst` and `TopPair.singularChainComplexπOfSubset` are the same maps
with their sources written as the chains (or homology) of the ambient space, and the lemmas
stated with them reassociate by `rw`. In the same way, `TopPair.ιOfSubset` is the embedding
`(TopPair.ofSubset B).map` with its target written as `X`, and
`TopPair.singularHomologyπ_ofSubset_eq_homologyMap` writes the map from the homology of `X` to
the relative homology of `(X, A)` as the map induced by `TopPair.singularChainComplexπOfSubset`.

## Main definitions

* `TopPair.singularChainComplexπFst`, `TopPair.singularHomologyπFst`: the maps from the singular
  chains and homology of `P.fst` to the relative ones of `P`.
* `TopPair.singularChainComplexπOfSubset`: the map from the singular chains of `X` to the
  relative ones of `(X, A)`.
* `TopPair.ιOfSubset`: the embedding of a subset `B` into `X`.
* `TopPair.interPairSndIso A B`: the isomorphism of `TopCat` from the subspace of
  `TopPair.interPair A B` onto `A ∩ B` given by `Homeomorph.Set.preimageValInter A B`.
* `TopPair.singularHomologyExcisionIso`: for subsets `A` and `B` whose interiors cover `X`, the
  excision isomorphism `Hₙ(A, A ∩ B) ≅ Hₙ(X, B)` of Tau Ceti's
  `TopPair.isIso_singularHomologyMap_excisionMap`.

## Main results

* `TopPair.singularChainComplexπOfSubset_naturality`: the quotient map from the chains of `X` to
  the chains relative to `A` is natural in maps of subspace pairs; this is Tau Ceti's
  `TopPair.singularChainComplexπ_ofSubsetMap_naturality`, stated so that it rewrites goals written
  with `TopPair.singularChainComplexπOfSubset`.
* `TopPair.singularChainComplexπFst_pair_naturality`,
  `TopPair.singularChainComplexπFst_f_pair_naturality`: the quotient map from the chains of the
  ambient space is natural in maps of pairs, as a map of complexes and in each degree; this is
  Tau Ceti's `TopPair.singularChainComplexπ_pair_naturality`, stated so that it rewrites goals
  written with `TopPair.singularChainComplexπFst`.
* `TopPair.singularChainComplexπFst_coefficient_naturality`,
  `TopPair.singularChainComplexπOfSubset_coefficient_naturality`: the quotient maps from the
  chains of the ambient space are natural in the coefficient object.
* `TopPair.singularHomologyπFst_coefficient_naturality`: the map from the homology of the ambient
  space to the relative homology is natural in the coefficient object; this is Tau Ceti's
  `SSetPair.homologyπ_coefficient_naturality` for the simplicial pair of `P`.
* `TopPair.singularHomology₀Section_singularHomologyπ_coefficient_naturality`: the relative class
  of a point in zeroth homology is natural in the coefficient object. It generalises Tau Ceti's
  `TauCeti.localHomologyPointClass_coefficient_naturality` from the pairs `(M, M ∖ S)` to any
  pair, and is proved from Tau Ceti's `TauCeti.singularHomology₀Section_coefficient_naturality`
  and `TopPair.singularHomologyπFst_coefficient_naturality`.
* `TopPair.quasiIso_singularChainComplexMap_iff`: a map of pairs induces a quasi-isomorphism of
  relative singular chains exactly when it induces isomorphisms on relative homology in every
  degree.
* `TopPair.quasiIso_singularChainComplexMap_iff_of_comp_eq`: in a commutative square of maps of
  pairs whose two other sides are isomorphisms, one map induces a quasi-isomorphism of relative
  singular chains exactly when the other does.
* `TopPair.excisionMap_fst`: the ambient map of the excision map is the inclusion of `A`.
* `TopPair.codRestrict_comp_ofSubset_map`: the corestriction of a map to `A`, followed by the
  embedding of the subspace of `(X, A)`, is the map.
* `TopPair.chainComplexMap_comp_singularChainComplexπ_of_fac`: maps through the subspace vanish on
  relative chains.
* `TopPair.chainComplexMap_comp_singularChainComplexπOfSubset_eq_zero_of_range_subset`: maps
  with range in `A` vanish on the chains relative to `A`.
* `TopPair.chainComplexMap_tensorHom_comp_singularChainComplexπOfSubset_eq_zero`: a product of
  maps, one of which has range in its subset, vanishes on the chains relative to `A × Y ∪ X × B`.
* `TopPair.singularHomologyMap_ofSubsetMap_eq_zero_of_range_subset`: maps into the subspace vanish
  on relative homology.
* `TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding_of_subset`: excision along an
  open embedding `f : U ⟶ X` for the pair `(X, T)`, when `T` contains an open set whose complement
  lies in the image of `f`. Its proof is that of Tau Ceti's
  `TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding`, the case of an open `T`, with
  the open set in place of `T` in the cover.
* `TopPair.isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding`: excision for a map of pairs
  of subspaces `(t, s) ⟶ (t', s')` given by an embedding, when `t'` is covered by an open set in
  its range and an open set in `s'`; a case of Tau Ceti's
  `TopPair.isIso_singularHomologyMap_of_open_cover` in which `s'` need not be open.
* `TopPair.isIso_singularHomologyMap_ofInclusionMap_of_isOpenEmbedding`: excision of a pair
  `(G, A)` of subsets of `B` to its preimage under an open embedding `b : Z → B`, when `G ∖ K ⊆ A`
  for a closed subset `K` of the range of `b`.
* `TopPair.singularHomologyExcisionIso_inv_comp_ofSubsetMap_id`: the inverse of the excision
  isomorphism, followed by the inclusions `(A, A ∩ B) ⟶ (X, S) ⟶ (X, B)`, is the identity.
* `TopPair.singularHomologyExcisionIso_inv_comp_singularHomologyMap_interPairMap`: the excision
  isomorphisms are natural in maps of excision data.
* `TopPair.homologyMap_eq_singularHomologyπ_comp_excisionIso_inv`: a chain map into the relative
  chains of `(A, A ∩ B)`, compatible with excision, through the inverse of the excision
  isomorphism.
* `TopPair.singularHomologyπ_comp_eqToHom_ofInclusion`: the map `Hₙ(t) ⟶ Hₙ(t, s)` followed by
  the transport along an equality `s = s'` is the map `Hₙ(t) ⟶ Hₙ(t, s')`.
* `TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetPreimageValIso_inv`: the map
  `Hₙ(t) ⟶ Hₙ(t, s)` of the pair `TopPair.ofInclusion`, read in the pair of the space `t` and the
  preimage of `s`, is the map of that pair.
* `TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom`,
  `TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_inv`: the maps induced on
  relative homology by a map of pairs commute with the change of degree
  `TopPair.singularHomologyCongrDegreeIso` along an equality of degrees.
* `TopPair.singularHomologyCoefficientMap_comp_singularHomologyCongrDegreeIso_hom`,
  `TopPair.singularHomologyCoefficientMap_comp_singularHomologyCongrDegreeIso_inv`: so do the
  changes of coefficients.
* `TopPair.singularHomologyCongrDegreeIso_refl`: the change of degree along `n = n` is the
  identity.
* `TopPair.singularHomologyCongrDegreeIso_trans`: two changes of degree compose to the change
  of degree along the composite equality.
* `TopPair.map_inclusionToCompl_eq_zero`: when `B` misses `A`, the inclusion of pairs
  `TopPair.inclusionToCompl : (B, B ∖ K) ⟶ (M, M ∖ A)` vanishes on relative chains.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1: relative homology and
  excision.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopPair

section Subsets

variable {X : TopCat.{w}} (A B : Set X)

/-- The subspace of the pair `TopPair.interPair A B = (A, A ∩ B)`, which is the preimage of `B` in
the subspace `A`, is isomorphic in `TopCat` to the subspace `A ∩ B` of `X`, by
`Homeomorph.Set.preimageValInter A B`. -/
def interPairSndIso : (interPair A B).snd ≅ TopCat.of ↥(A ∩ B) :=
  TopCat.isoOfHomeo (X := (interPair A B).snd) (Y := TopCat.of ↥(A ∩ B))
    (Homeomorph.Set.preimageValInter A B)

@[simp]
lemma interPairSndIso_hom_hom :
    (interPairSndIso A B).hom.hom = (Homeomorph.Set.preimageValInter A B).toContinuousMap :=
  (rfl)

@[simp]
lemma interPairSndIso_inv_hom :
    (interPairSndIso A B).inv.hom =
      (Homeomorph.Set.preimageValInter A B).symm.toContinuousMap :=
  (rfl)

/-- The inverse of `TopPair.interPairSndIso A B` followed by the embedding of the subspace of
`(A, A ∩ B)` is the inclusion of `A ∩ B` into `A`. -/
@[reassoc]
lemma interPairSndIso_inv_comp_map :
    (interPairSndIso A B).inv ≫ (interPair A B).map =
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left) := by
  ext y
  exact Homeomorph.Set.preimageValInter_symm_apply_coe A B y

/-- The ambient map of the excision map `(A, A ∩ B) ⟶ (X, B)` is the inclusion of `A`. -/
lemma excisionMap_fst : Hom.fst (excisionMap A B) = TopCat.ofHom (ContinuousMap.subtypeVal A) := by
  ext x
  exact excisionMap_fst_apply A B x

/-- The corestriction of a map `f : Z ⟶ X` to `A`, followed by the embedding of the subspace of
the pair `(X, A)`, is `f`. -/
lemma codRestrict_comp_ofSubset_map {Z : TopCat.{w}} (f : Z ⟶ X) (h : ∀ z, f z ∈ A) :
    TopCat.codRestrict f A h ≫ (ofSubset A).map = f :=
  (congrArg (TopCat.codRestrict f A h ≫ ·) (ofSubset_map A)).trans
    (TopCat.codRestrict_comp_ofHom_subtypeVal f A h)

/-- The embedding of the subset `B` into `X`: the map `(TopPair.ofSubset B).map`, with its target
written as `X` rather than as the ambient space of the pair, so that the chain maps it induces
compose by `rw` with maps out of the chains of `X`. -/
abbrev ιOfSubset : (ofSubset B).snd ⟶ X :=
  (ofSubset B).map

lemma ιOfSubset_eq : ιOfSubset B = (ofSubset B).map :=
  (rfl)

end Subsets

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] (R : C)

section Preadditive

variable [Preadditive C]

section Fst

variable (P : TopPair.{w})

/-- The quotient map from the singular chains of the ambient space `P.fst` of a pair to the
relative singular chains of the pair.

This is `TopPair.singularChainComplexπ`, whose source is the ambient chains of
`TopPair.toSSetPair.obj P`; here the source is written as the chains of `P.fst`, the target of
`SSet.chainComplexMap (TopCat.toSSet.map k) R` for a map `k` into `P.fst`, so that composites
with such maps reassociate by `rw`. -/
noncomputable abbrev singularChainComplexπFst :
    (TopCat.toSSet.obj P.fst).chainComplex R ⟶ P.singularChainComplex R :=
  P.singularChainComplexπ R

lemma singularChainComplexπFst_eq : P.singularChainComplexπFst R = P.singularChainComplexπ R :=
  (rfl)

/-- The quotient map from the singular chains of `P.fst` to the relative singular chains of `P` is
an epimorphism. -/
instance epi_singularChainComplexπFst : Epi (P.singularChainComplexπFst R) :=
  inferInstanceAs (Epi (P.singularChainComplexπ R))

/-- The quotient map from the singular chains of the ambient space to the relative singular chains
is natural in the coefficient object. -/
@[reassoc]
lemma singularChainComplexπFst_coefficient_naturality {M N : C} (φ : M ⟶ N) :
    ((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj P.fst) ≫
        P.singularChainComplexπFst N =
      P.singularChainComplexπFst M ≫
        ((SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P) := by
  rw [← TauCeti.singularChainComplexFunctor_map_app]
  exact singularChainComplexπ_coefficient_naturality P φ

/-- The quotient map from the singular chains of the ambient space to the relative singular chains
is natural in maps of pairs `u : P ⟶ Q`.

This is Tau Ceti's `TopPair.singularChainComplexπ_pair_naturality`, with the quotient maps written
as `TopPair.singularChainComplexπFst`, so that it and its `reassoc` form rewrite composites with
chain maps into the chains of `P.fst`. -/
@[reassoc]
lemma singularChainComplexπFst_pair_naturality {P Q : TopPair.{w}} (u : P ⟶ Q) :
    SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst u)) R ≫ Q.singularChainComplexπFst R =
      P.singularChainComplexπFst R ≫ P.singularChainComplexMap u R :=
  -- The two statements differ only in how the sources of the quotient maps are written.
  singularChainComplexπ_pair_naturality u R

/-- The quotient map from the singular chains of the ambient space to the relative singular chains
is natural in maps of pairs `u : P ⟶ Q`, in each degree `p`. -/
@[reassoc]
lemma singularChainComplexπFst_f_pair_naturality {P Q : TopPair.{w}} (u : P ⟶ Q) (p : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst u)) R).f p ≫
        (Q.singularChainComplexπFst R).f p =
      (P.singularChainComplexπFst R).f p ≫ (P.singularChainComplexMap u R).f p := by
  rw [← HomologicalComplex.comp_f, singularChainComplexπFst_pair_naturality,
    HomologicalComplex.comp_f]

end Fst

section OfSubset

variable {X Y : TopCat.{w}}

/-- The quotient map from the singular chains of `X` to the relative singular chains of the pair
`(X, A)`: `TopPair.singularChainComplexπ` of `TopPair.ofSubset A`, with its source written as the
chains of `X` rather than as the ambient chains of the pair, as in
`TopPair.singularChainComplexπFst`. -/
noncomputable abbrev singularChainComplexπOfSubset (A : Set X) :
    (TopCat.toSSet.obj X).chainComplex R ⟶ (ofSubset A).singularChainComplex R :=
  (ofSubset A).singularChainComplexπ R

lemma singularChainComplexπOfSubset_eq (A : Set X) :
    singularChainComplexπOfSubset R A = (ofSubset A).singularChainComplexπ R :=
  (rfl)

/-- The quotient map from the singular chains of `X` to the relative singular chains of `(X, A)` is
an epimorphism. -/
instance epi_singularChainComplexπOfSubset (A : Set X) :
    Epi (singularChainComplexπOfSubset R A) :=
  inferInstanceAs (Epi ((ofSubset A).singularChainComplexπ R))

/-- The quotient map from the singular chains of `X` to the relative singular chains of `(X, A)`
is natural in the maps of pairs `TopPair.ofSubsetMap g hA : (X, A) ⟶ (Y, B)`.

This is Tau Ceti's `TopPair.singularChainComplexπ_ofSubsetMap_naturality`, with the quotient maps
written as `TopPair.singularChainComplexπOfSubset`. Tau Ceti's lemma does not serve in its place:
the implicit objects of its composites are written differently, so rewriting from right to left
by it finds no instance in a goal stated with `TopPair.singularChainComplexπOfSubset`, as in the
Künneth files under `Singular/Kunneth/`, while this lemma and its `reassoc` form do. -/
@[reassoc]
lemma singularChainComplexπOfSubset_naturality (g : X ⟶ Y) {A : Set X} {B : Set Y}
    (hA : Set.MapsTo g A B) :
    SSet.chainComplexMap (TopCat.toSSet.map g) R ≫ singularChainComplexπOfSubset R B =
      singularChainComplexπOfSubset R A ≫ singularChainComplexMap (ofSubsetMap g hA) R :=
  -- The two statements differ only in how the sources of the quotient maps are written.
  singularChainComplexπ_ofSubsetMap_naturality g hA R

/-- The quotient map from the singular chains of `X` to the relative singular chains of `(X, A)`
is natural in the coefficient object. -/
@[reassoc]
lemma singularChainComplexπOfSubset_coefficient_naturality (A : Set X) {M N : C} (φ : M ⟶ N) :
    ((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj X) ≫
        singularChainComplexπOfSubset N A =
      singularChainComplexπOfSubset M A ≫
        ((SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj (ofSubset A)) :=
  (ofSubset A).singularChainComplexπFst_coefficient_naturality φ

end OfSubset

/-- A map into the ambient space of a pair that factors through its subspace sends singular chains
to zero in the relative chains of the pair. -/
lemma chainComplexMap_comp_singularChainComplexπ_of_fac (P : TopPair.{w}) {Y : TopCat.{w}}
    (k : Y ⟶ P.fst) (g : Y ⟶ P.snd) (hg : g ≫ P.map = k) :
    SSet.chainComplexMap (TopCat.toSSet.map k) R ≫ P.singularChainComplexπFst R = 0 := by
  subst hg
  simp

/-- A map into `X` with range in `A` sends singular chains to zero in the chains of `X` relative
to `A`. -/
lemma chainComplexMap_comp_singularChainComplexπOfSubset_eq_zero_of_range_subset
    {X Z : TopCat.{w}} {A : Set X} {f : Z ⟶ X} (hf : Set.range f ⊆ A) :
    SSet.chainComplexMap (TopCat.toSSet.map f) R ≫ singularChainComplexπOfSubset R A = 0 :=
  chainComplexMap_comp_singularChainComplexπ_of_fac R (ofSubset A) f
    (TopCat.codRestrict f A fun z ↦ hf ⟨z, rfl⟩) (codRestrict_comp_ofSubset_map A _ _)

open MonoidalCategory in
/-- The product `f × g : Z × W ⟶ X × Y` of maps such that `f` lands in `A` or `g` lands in `B`
sends singular chains to zero in the chains of `X × Y` relative to `A × Y ∪ X × B`. -/
@[reassoc]
lemma chainComplexMap_tensorHom_comp_singularChainComplexπOfSubset_eq_zero
    {X Y Z W : TopCat.{w}} {A : Set X} {B : Set Y} {f : Z ⟶ X} {g : W ⟶ Y}
    (h : Set.range f ⊆ A ∨ Set.range g ⊆ B) :
    SSet.chainComplexMap (TopCat.toSSet.map (f ⊗ₘ g)) R ≫
      singularChainComplexπOfSubset R
        (CartesianMonoidalCategory.fst X Y ⁻¹' A ∪ CartesianMonoidalCategory.snd X Y ⁻¹' B) = 0 :=
  chainComplexMap_comp_singularChainComplexπOfSubset_eq_zero_of_range_subset R (by
    rintro _ ⟨z, rfl⟩
    rcases h with h | h
    · exact Or.inl (h ⟨z.1, rfl⟩)
    · exact Or.inr (h ⟨z.2, rfl⟩))

variable [CategoryWithHomology C]

/-- A map of pairs `f` induces a quasi-isomorphism of relative singular chains with coefficients
in `R` if and only if it induces isomorphisms on relative singular homology in every degree. -/
theorem quasiIso_singularChainComplexMap_iff {P Q : TopPair.{w}} (f : P ⟶ Q) :
    QuasiIso (singularChainComplexMap f R) ↔ ∀ n, IsIso (TopPair.singularHomologyMap f R n) :=
  HomologicalComplex.quasiIso_iff_forall_isIso_homologyMap _

/-- In a commutative square of maps of pairs whose sides `e` and `e'` are isomorphisms of pairs,
the map `f` induces a quasi-isomorphism of relative singular chains with coefficients in `R` if
and only if the opposite map `f'` does. -/
theorem quasiIso_singularChainComplexMap_iff_of_comp_eq {P P' Q Q' : TopPair.{w}} (f : P ⟶ Q)
    (f' : P' ⟶ Q') (e : P ≅ P') (e' : Q ≅ Q') (h : f ≫ e'.hom = e.hom ≫ f') :
    QuasiIso (singularChainComplexMap f R) ↔ QuasiIso (singularChainComplexMap f' R) :=
  quasiIso_iff_of_arrow_mk_iso _ _
    ((toSSetPair ⋙ (SSetPair.chainComplexFunctor C).obj R).mapArrow.mapIso
      (Arrow.isoMk (f := Arrow.mk f) (g := Arrow.mk f') e e' h.symm))

section Fst

variable (P : TopPair.{w})

/-- The map from the singular homology of the ambient space `P.fst` of a pair to the relative
singular homology of the pair: `TopPair.singularHomologyπ`, with its source written as the
homology of `P.fst`, as in `TopPair.singularChainComplexπFst`. -/
noncomputable abbrev singularHomologyπFst (n : ℕ) :
    (TopCat.toSSet.obj P.fst).homology R n ⟶ P.singularHomology R n :=
  P.singularHomologyπ R n

lemma singularHomologyπFst_eq (n : ℕ) :
    P.singularHomologyπFst R n = P.singularHomologyπ R n :=
  (rfl)

/-- The map from the zeroth singular homology of `P.fst` to the zeroth relative singular homology
of `P` is an epimorphism. -/
instance epi_singularHomologyπFst_zero : Epi (P.singularHomologyπFst R 0) :=
  inferInstanceAs (Epi (P.singularHomologyπ R 0))

/-- The map induced on homology by `TopPair.singularChainComplexπFst` is
`TopPair.singularHomologyπFst`. -/
lemma homologyMap_singularChainComplexπFst (n : ℕ) :
    HomologicalComplex.homologyMap (P.singularChainComplexπFst R) n =
      P.singularHomologyπFst R n :=
  (rfl)

/-- The map from the singular homology of the ambient space `P.fst` to the relative singular
homology of `P` is natural in the coefficient object. -/
@[reassoc, elementwise]
lemma singularHomologyπFst_coefficient_naturality {M N : C} (φ : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj P.fst)) n ≫
        P.singularHomologyπFst N n =
      P.singularHomologyπFst M n ≫ P.singularHomologyCoefficientMap φ n :=
  SSetPair.homologyπ_coefficient_naturality (toSSetPair.obj P) φ n

end Fst

section OfSubset

variable {X : TopCat.{w}} (A : Set X)

/-- The map from the singular homology of `X` to the relative singular homology of `(X, A)` is
the map induced on homology by `TopPair.singularChainComplexπOfSubset`. The right side has its
source written as the homology of the chains of `X`, so rewriting with this lemma lets composites
with maps on the homology of `X` reassociate by `rw`. -/
lemma singularHomologyπ_ofSubset_eq_homologyMap (n : ℕ) :
    (ofSubset A).singularHomologyπ R n =
      HomologicalComplex.homologyMap (singularChainComplexπOfSubset R A) n :=
  (rfl)

/-- For `s ⊆ t ⊆ X`, the map `Hₘ(t) ⟶ Hₘ(t, s)` of the inclusion pair `TopPair.ofInclusion hst`,
followed by the identification of that pair with the pair of the space `t` and the preimage of
`s` (`TopPair.ofSubsetPreimageValIso`), is the map `Hₘ(t) ⟶ Hₘ(t, s)` of the latter pair. -/
@[reassoc]
lemma singularHomologyπ_comp_singularHomologyMap_ofSubsetPreimageValIso_inv {s t : Set X}
    (hst : s ⊆ t) (m : ℕ) :
    (ofInclusion hst).singularHomologyπ R m ≫
        TopPair.singularHomologyMap (ofSubsetPreimageValIso hst).inv R m =
      (ofSubset (X := TopCat.of t) (Subtype.val ⁻¹' s)).singularHomologyπ R m :=
  (HomologicalComplex.homologyMap_comp _ _ m).symm.trans
    (congrArg (HomologicalComplex.homologyMap · m)
      (singularChainComplexπ_comp_singularChainComplexMap_of_fst_eq_id _
        (ofSubsetPreimageValIso hst).inv ofSubsetPreimageValIso_inv_fst))

end OfSubset

/-- A map of pairs `(Y, B) ⟶ (X, S)` induced by a map `f : Y ⟶ X` whose range lies in `S` induces
zero on relative singular homology. -/
lemma singularHomologyMap_ofSubsetMap_eq_zero_of_range_subset {X Y : TopCat.{w}} {B : Set Y}
    {S : Set X} (f : Y ⟶ X) (h : Set.MapsTo f B S) (hf : Set.range f ⊆ S) (n : ℕ) :
    TopPair.singularHomologyMap (ofSubsetMap f h) R n = 0 :=
  singularHomologyMap_eq_zero_of_fac _ R (TopCat.codRestrict f S fun y ↦ hf ⟨y, rfl⟩)
    (by rw [ofSubsetMap_fst]; exact codRestrict_comp_ofSubset_map S f _) n

/-- Following the quotient map `Hₙ(t) ⟶ Hₙ(t, s)` by the transport along an equality `s = s'`
gives the quotient map `Hₙ(t) ⟶ Hₙ(t, s')`. -/
@[reassoc (attr := simp)]
lemma singularHomologyπ_comp_eqToHom_ofInclusion {X : TopCat.{w}} {s s' t : Set X} (h : s ⊆ t)
    (h' : s' ⊆ t) (hs : s = s') (n : ℕ) :
    (ofInclusion h).singularHomologyπ R n ≫
        eqToHom (congrArg (TopPair.singularHomology · R n) (ofInclusion_congr h h' hs rfl)) =
      (ofInclusion h').singularHomologyπ R n := by
  subst hs
  exact Category.comp_id _

section CongrDegree

variable {P Q : TopPair.{w}} (g : P ⟶ Q) {m n : ℕ} (h : m = n)

variable (P) in
/-- The change of degree of relative singular homology along an equality `n = n` is the
identity. -/
@[simp]
lemma singularHomologyCongrDegreeIso_refl (h : n = n) :
    P.singularHomologyCongrDegreeIso R h = Iso.refl _ := by
  ext
  simp

variable (P) in
/-- The changes of degree of relative singular homology along `h : m = n` and `h' : n = k`
compose to the change of degree along `h.trans h'`. -/
@[simp]
lemma singularHomologyCongrDegreeIso_trans {k : ℕ} (h' : n = k) :
    P.singularHomologyCongrDegreeIso R h ≪≫ P.singularHomologyCongrDegreeIso R h' =
      P.singularHomologyCongrDegreeIso R (h.trans h') := by
  subst h h'
  ext
  simp

/-- The map induced on relative singular homology by a map of pairs `g` commutes with the
identifications `TopPair.singularHomologyCongrDegreeIso` of the homologies in equal degrees. -/
@[reassoc, elementwise nosimp]
lemma singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom :
    P.singularHomologyMap g R m ≫ (Q.singularHomologyCongrDegreeIso R h).hom =
      (P.singularHomologyCongrDegreeIso R h).hom ≫ P.singularHomologyMap g R n := by
  subst h
  simp

/-- The map induced on relative singular homology by a map of pairs `g` commutes with the
inverses of the identifications `TopPair.singularHomologyCongrDegreeIso` of the homologies in
equal degrees. -/
@[reassoc, elementwise nosimp]
lemma singularHomologyMap_comp_singularHomologyCongrDegreeIso_inv :
    P.singularHomologyMap g R n ≫ (Q.singularHomologyCongrDegreeIso R h).inv =
      (P.singularHomologyCongrDegreeIso R h).inv ≫ P.singularHomologyMap g R m := by
  subst h
  simp

variable (P) in
/-- The change of coefficients of relative singular homology along `φ : R ⟶ R'` commutes with the
identifications `TopPair.singularHomologyCongrDegreeIso` of the homologies in equal degrees. -/
@[reassoc, elementwise nosimp]
lemma singularHomologyCoefficientMap_comp_singularHomologyCongrDegreeIso_hom {R' : C}
    (φ : R ⟶ R') :
    P.singularHomologyCoefficientMap φ m ≫ (P.singularHomologyCongrDegreeIso R' h).hom =
      (P.singularHomologyCongrDegreeIso R h).hom ≫ P.singularHomologyCoefficientMap φ n := by
  subst h
  simp

variable (P) in
/-- The change of coefficients of relative singular homology along `φ : R ⟶ R'` commutes with the
inverses of the identifications `TopPair.singularHomologyCongrDegreeIso` of the homologies in
equal degrees. -/
@[reassoc, elementwise nosimp]
lemma singularHomologyCoefficientMap_comp_singularHomologyCongrDegreeIso_inv {R' : C}
    (φ : R ⟶ R') :
    P.singularHomologyCoefficientMap φ n ≫ (P.singularHomologyCongrDegreeIso R' h).inv =
      (P.singularHomologyCongrDegreeIso R h).inv ≫ P.singularHomologyCoefficientMap φ m := by
  subst h
  simp

end CongrDegree

end Preadditive

section Abelian

variable [Abelian C]

/-- **Excision.** If the interiors of `A` and `B` cover `X`, the isomorphism
`Hₙ(A, A ∩ B) ≅ Hₙ(X, B)` induced by the inclusion of pairs. -/
def singularHomologyExcisionIso {X : TopCat.{w}} {A B : Set X}
    (h : interior A ∪ interior B = Set.univ) (n : ℕ) :
    (interPair A B).singularHomology R n ≅ (ofSubset B).singularHomology R n :=
  haveI := isIso_singularHomologyMap_excisionMap R A B h n
  asIso (TopPair.singularHomologyMap (excisionMap A B) R n)

@[simp]
lemma singularHomologyExcisionIso_hom {X : TopCat.{w}} {A B : Set X}
    (h : interior A ∪ interior B = Set.univ) (n : ℕ) :
    (singularHomologyExcisionIso R h n).hom = TopPair.singularHomologyMap (excisionMap A B) R n :=
  (rfl)

/-- **Excision along an open embedding, with an open part of the subspace.** Let `f : U ⟶ X` be an
open embedding, `T ⊆ X` a set that contains an open set `V` whose complement lies in the image of
`f`, and `S ⊆ U` the preimage of `T`. Then the map of pairs `(U, S) ⟶ (X, T)` induced by `f` is
an isomorphism on relative singular homology. Tau Ceti's
`TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding` is the case `V = T`. -/
theorem isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding_of_subset {U X : TopCat.{w}}
    {f : U ⟶ X} (hf : Topology.IsOpenEmbedding f) {S : Set U} {T V : Set X}
    (hST : Set.MapsTo f S T) (hTS : f ⁻¹' T ⊆ S) (hV : IsOpen V) (hVT : V ⊆ T)
    (hVf : Vᶜ ⊆ Set.range f) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofSubsetMap f hST) R n) := by
  refine isIso_singularHomologyMap_of_open_cover R _
    (by rw [ofSubsetMap_fst]; exact hf.isEmbedding) ?_ ![V, Set.range f] ?_ ?_ ?_ n
  · intro x hx
    simp only [ofSubsetMap_fst_apply, range_ofSubset_map] at hx ⊢
    exact hTS hx
  · intro i
    fin_cases i
    exacts [hV, hf.isOpen_range]
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ V
    · exact Set.mem_iUnion.2 ⟨0, hx⟩
    · exact Set.mem_iUnion.2 ⟨1, hVf hx⟩
  -- as in Tau Ceti's proof, the ambient space of `(X, T)` is `X` only after unfolding, so the two
  -- members of the cover are compared with the subspace and the image by `exact`
  · intro i
    fin_cases i
    · exact Or.inl fun x hx ↦ ⟨⟨x, hVT hx⟩, rfl⟩
    · refine Or.inr fun x hx ↦ ?_
      rw [ofSubsetMap_fst]
      exact hx

/-- **Excision along an embedding of pairs of subspaces.** Let `g : t → t'` be an embedding that
carries `s` into `s'` and whose preimage of `s'` is `s`. If `t'` is covered by an open set inside
the range of `g` and an open set inside `s'`, then the map of pairs `(t, s) ⟶ (t', s')` induced by
`g` is an isomorphism on relative singular homology. -/
theorem isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding {X Y : TopCat.{w}}
    {s t : Set X} {s' t' : Set Y} (hst : s ⊆ t) (hst' : s' ⊆ t') (g : C(t, t'))
    (hg : ∀ x : t, (x : X) ∈ s → (g x : Y) ∈ s') (hge : Topology.IsEmbedding g)
    (hgs : ∀ x : t, (g x : Y) ∈ s' → (x : X) ∈ s) {O W : Set t'} (hO : IsOpen O)
    (hOg : O ⊆ Set.range g) (hW : IsOpen W) (hWs : ∀ x ∈ W, (x : Y) ∈ s')
    (hOW : O ∪ W = Set.univ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap hst hst' g hg) R n) := by
  refine isIso_singularHomologyMap_of_open_cover R _ (by rw [ofInclusionMap_fst]; exact hge)
    (fun x hx ↦ ?_) (fun b : Bool ↦ cond b O W) (by rintro (_ | _) <;> assumption)
    (Set.union_eq_iUnion.symm.trans hOW) ?_ n
  · rw [range_ofInclusion_map, ofInclusionMap_fst_apply] at hx
    rw [range_ofInclusion_map]
    exact hgs x hx
  rintro (_ | _)
  · left
    rw [range_ofInclusion_map]
    exact hWs
  · right
    rw [ofInclusionMap_fst]
    exact hOg

/-- **Excision of a pair of subsets to its preimage under an open embedding.** Let `b : Z → B` be
an open embedding into a subspace `B` of `X`, let `(G, A)` be a pair of subsets of `B` and
`(t, u)` a pair of subsets of `Z` whose points `b` sends into `G`, respectively `A`, exactly
when they lie in `t`, respectively `u`, and let `g : t → G` be the restriction of `b`. If `K`
is a closed subset of the range of `b` with `G ∖ K ⊆ A`, then the map of pairs `(t, u) ⟶ (G, A)`
induced by `g` is an isomorphism on relative singular homology. -/
theorem isIso_singularHomologyMap_ofInclusionMap_of_isOpenEmbedding {X Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Z] {B G A K : Set X} {b : Z → B} {t u : Set Z}
    (hut : u ⊆ t) (hAG : A ⊆ G) (hGB : G ⊆ B) (g : C(t, G)) (hgb : ∀ p, (g p : X) = b p)
    (hg : ∀ p : t, (p : Z) ∈ u → (g p : X) ∈ A) (hb : Topology.IsOpenEmbedding b)
    (hKb : K ⊆ Set.range fun p ↦ (b p : X)) (hKc : IsClosed K)
    (ht : ∀ p, (b p : X) ∈ G → p ∈ t) (hgu : ∀ p ∈ t, (b p : X) ∈ A → p ∈ u)
    (hGA : G \ K ⊆ A) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of Z)
      (Y := TopCat.of X) hut hAG g hg) R n) := by
  refine isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding (X := TopCat.of Z)
    (Y := TopCat.of X) R hut hAG g hg ?_ (fun p hp ↦ hgu p p.property (hgb p ▸ hp))
    (O := Set.inclusion hGB ⁻¹' Set.range b) (W := Subtype.val ⁻¹' Kᶜ)
    (hb.isOpen_range.preimage (continuous_inclusion hGB)) ?_
    (hKc.isOpen_compl.preimage continuous_subtypeVal) (fun x hx ↦ hGA ⟨x.property, hx⟩) ?_ n
  · have hg' : Subtype.val ∘ g = (fun p ↦ (b p : X)) ∘ Subtype.val := funext hgb
    refine (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).1 ?_
    rw [hg']
    exact (Topology.IsEmbedding.subtypeVal.comp hb.isEmbedding).comp
      Topology.IsEmbedding.subtypeVal
  · rintro x ⟨p, hp⟩
    have hpx : (b p : X) = x := congrArg Subtype.val hp
    exact ⟨⟨p, ht p (hpx ▸ x.property)⟩, Subtype.ext ((hgb _).trans hpx)⟩
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hxK : (x : X) ∈ K
    · obtain ⟨p, hp⟩ := hKb hxK
      exact Or.inl ⟨p, Subtype.ext hp⟩
    · exact Or.inr hxK

/-- For a subset `S` of `X` with `A ∩ B ⊆ S ⊆ B`, the inverse of the excision isomorphism
`Hₙ(A, A ∩ B) ≅ Hₙ(X, B)`, followed by the maps induced by the inclusions of pairs
`(A, A ∩ B) ⟶ (X, S) ⟶ (X, B)`, is the identity of `Hₙ(X, B)`. -/
lemma singularHomologyExcisionIso_inv_comp_ofSubsetMap_id {X : TopCat.{w}} {A B S : Set X}
    (h : interior A ∪ interior B = Set.univ) (h₁ : A ∩ B ⊆ S) (h₂ : Set.MapsTo (𝟙 X) S B)
    (n : ℕ) :
    (singularHomologyExcisionIso R h n).inv ≫
      TopPair.singularHomologyMap (interPairMapOfSubset h₁) R n ≫
        TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) h₂) R n = 𝟙 _ := by
  rw [← TopPair.singularHomologyMap_comp, interPairMapOfSubset_comp_ofSubsetMap_id,
    interPairMapOfSubset_eq_excisionMap, ← singularHomologyExcisionIso_hom R h, Iso.inv_hom_id]

/-- Let `A` and `B` be subsets of `X` whose interiors cover `X`, and `g` a chain map from the chains
of `K` to the relative chains of `(A, A ∩ B)` that the excision map sends to the image of the
chains of `K` under `f : K ⟶ X` in the chains of `X` relative to `B`. Then the map induced by `g`
is the map induced by `f`, followed by `Hₙ(X) ⟶ Hₙ(X, B)` and by the inverse of the excision
isomorphism. -/
lemma homologyMap_eq_singularHomologyπ_comp_excisionIso_inv {X : TopCat.{w}} {A B : Set X}
    (h : interior A ∪ interior B = Set.univ) {K : SSet.{w}}
    (f : K ⟶ TopCat.toSSet.obj X) (g : K.chainComplex R ⟶ (interPair A B).singularChainComplex R)
    (hg : g ≫ singularChainComplexMap (excisionMap A B) R =
      SSet.chainComplexMap f R ≫ (ofSubset B).singularChainComplexπFst R) (n : ℕ) :
    HomologicalComplex.homologyMap g n =
      SSet.homologyMap f R n ≫ (ofSubset B).singularHomologyπFst R n ≫
        (singularHomologyExcisionIso R h n).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, singularHomologyExcisionIso_hom,
    ← HomologicalComplex.homologyMap_comp, hg,
    HomologicalComplex.homologyMap_comp, homologyMap_singularChainComplexπFst]

/-- The excision isomorphisms are natural in the excision data: for a map `g : X ⟶ Y` carrying `A`
into `A'` and `B` into `B'`, the inverse of the excision of `(A, B)` followed by the map
`(A, A ∩ B) ⟶ (A', A' ∩ B')` of `g` is the map `(X, B) ⟶ (Y, B')` of `g` followed by the inverse
of the excision of `(A', B')`. -/
@[reassoc]
lemma singularHomologyExcisionIso_inv_comp_singularHomologyMap_interPairMap {X Y : TopCat.{w}}
    {A B : Set X} {A' B' : Set Y} (h : interior A ∪ interior B = Set.univ)
    (h' : interior A' ∪ interior B' = Set.univ) (g : X ⟶ Y) (hA : Set.MapsTo g A A')
    (hB : Set.MapsTo g B B') (n : ℕ) :
    (singularHomologyExcisionIso R h n).inv ≫
        TopPair.singularHomologyMap (interPairMap g hA hB) R n =
      TopPair.singularHomologyMap (ofSubsetMap g hB) R n ≫
        (singularHomologyExcisionIso R h' n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, singularHomologyExcisionIso_hom,
    singularHomologyExcisionIso_hom, ← TopPair.singularHomologyMap_comp,
    ← TopPair.singularHomologyMap_comp, interPairMap_comp_excisionMap]

section CoefficientNaturality

variable {R} {R' : C}

/-- The relative class of a point in zeroth singular homology is natural in the coefficient
object: the change of coefficients along `φ : R ⟶ R'` sends the class of `x` with coefficient `r`
to the class of `x` with coefficient `φ r`. -/
lemma singularHomology₀Section_singularHomologyπ_coefficient_naturality (φ : R ⟶ R')
    (P : TopPair.{w}) (x : P.fst) :
    TauCeti.singularHomology₀Section R x ≫ P.singularHomologyπ R 0 ≫
        P.singularHomologyCoefficientMap φ 0 =
      φ ≫ TauCeti.singularHomology₀Section R' x ≫ P.singularHomologyπ R' 0 :=
  (congrArg (_ ≫ ·) (P.singularHomologyπFst_coefficient_naturality φ 0).symm).trans <|
    TauCeti.singularHomology₀Section_coefficient_naturality_assoc φ x _

/-- `TopPair.singularHomology₀Section_singularHomologyπ_coefficient_naturality` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the inner composites are
-- spelled differently as the target of one morphism and the source of the next, so the generated
-- form keeps them as `(_ ≫ _) ≫ h` on both sides.
lemma singularHomology₀Section_singularHomologyπ_coefficient_naturality_assoc (φ : R ⟶ R')
    (P : TopPair.{w}) (x : P.fst) {Z : C} (h : _ ⟶ Z) :
    TauCeti.singularHomology₀Section R x ≫ P.singularHomologyπ R 0 ≫
        P.singularHomologyCoefficientMap φ 0 ≫ h =
      φ ≫ TauCeti.singularHomology₀Section R' x ≫ P.singularHomologyπ R' 0 ≫ h :=
  (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (singularHomology₀Section_singularHomologyπ_coefficient_naturality φ P x)
      h).trans <|
      (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) (Category.assoc _ _ _))

end CoefficientNaturality

end Abelian

section InclusionToCompl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {M : Type w} [TopologicalSpace M] {B K A : Set M}

/-- When `B` misses `A`, the map of relative chains along the inclusion of pairs
`(B, B ∖ K) ⟶ (M, M ∖ A)` vanishes: its map of ambient spaces lands in `M ∖ A`. -/
theorem map_inclusionToCompl_eq_zero (hA : B ∩ A ⊆ K) (hBA : B ∩ A = ∅) (R : C) :
    ((singularChainComplexFunctor C).obj R).map (inclusionToCompl hA) = 0 := by
  rw [singularChainComplexFunctor_obj_map,
    singularChainComplexMap_eq_zero_of_fac (inclusionToCompl hA) R
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, fun hx ↦ hBA.subset ⟨x.property, hx⟩⟩, by fun_prop⟩)
      (by rw [inclusionToCompl_fst]; exact TopCat.ext fun _ ↦ rfl),
    zero_comp, comp_zero]

end InclusionToCompl

end TopPair

end
