/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.TotalComplex
public import SymplecticGeometry.Topology.Stratification.CellLike
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
import SymplecticGeometry.Algebra.Homology.QuasiIso
import SymplecticGeometry.Algebra.Homology.TotalComplex.AcyclicColumns
import SymplecticGeometry.Algebra.Homology.TotalComplex.Biproduct
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.Topology.Stratification.Dimension

/-!
# Stratified relative chains along a family of sets

Let `σ : M → S` be a cell-like stratification by a finite poset with dimension function `dim`
(`TauCeti.IsCellLike`), and let `K : S → Set M` be a family of sets. This file builds the double
complex whose summands are the relative singular chains of the pairs `(M^{≤s}, M^{≤s} \ K s)`,
and its total complex. The stratified chains at a point `p` of Pardon's Example 6.2.1,
`SymplecticGeometry.stratifiedChains`, are the case of the constant family `{p}`. Other families
are used in a step of the proof of Pardon's Proposition 6.2.3, where the summand of one stratum
is taken relative to the complement of a collar segment in place of the complement of `p`.

* `SymplecticGeometry.StratumLines σ dim C`: a coefficient object `line s` of a preadditive
  category for each stratum, with isomorphisms `line s ≅ line t` (the coboundaries) for `s < t`
  and `dim t = dim s + 1`. The hypothesis on them (`coboundary_comp_coboundary`) is that for
  `s < u` with `dim u = dim s + 2`, the stratum of `s` nonempty, and two distinct strata
  `t ≠ t'` in between, the composites through `t` and through `t'` differ by the sign `-1`.
  Nothing is asked when the stratum of `s` is empty: a cell-like stratification constrains
  nothing there, and may then have any number of strata in between. For the orientation lines
  of an implicit atlas, this is derived later from the orientation data; here it is a datum.
* `SymplecticGeometry.stratumPairAlong σ K s`: the pair `(M^{≤s}, M^{≤s} \ K s)`, and
  `SymplecticGeometry.stratumPairAlongMap`: for `s ≤ t` and families `K`, `K'` with
  `M^{≤s} ∩ K' t ⊆ K s`, the inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤t}, M^{≤t} \ K' t)`,
  an isomorphism when `s = t` and the two sets agree on `M^{≤s}`
  (`SymplecticGeometry.isIso_stratumPairAlongMap`).
* `SymplecticGeometry.stratumChainsAlong`: the relative singular chains of that pair with
  coefficients in an object of `C`, Tau Ceti's `TopPair.singularChainComplexFunctor`;
  `SymplecticGeometry.stratumChainsAlongToPair`: their map to the relative chains of a pair `P`
  given by a map of pairs and a morphism of coefficients, natural in that morphism
  (`SymplecticGeometry.stratumChainsAlongToPair_comp`); and
  `SymplecticGeometry.stratumChainsAlongMap`: for `s < t` with `dim t = dim s + 1` and
  `M^{≤s} ∩ K t ⊆ K s`, the map of the inclusion of pairs with the coboundary on the
  coefficients. The composite of two of them depends only on the two ends and the composite of
  the coboundaries (`SymplecticGeometry.stratumChainsAlongMap_comp_stratumChainsAlongMap`).
* `SymplecticGeometry.stratifiedChainsAlongDoubleComplex L d hK h`: for a family `K` with
  `M^{≤s} ∩ K t ⊆ K s` whenever `s < t` (the hypothesis `hK`), the double complex whose column
  of index `i : ℕ` is the sum of the chains of the strata of codimension `i` (that is,
  `dim s = d - i`), with the stratum maps as first differential. Its square vanishes
  (`SymplecticGeometry.stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnD`): through
  the diamond property of cell-like stratifications (`TauCeti.IsCellLike.ncard_Ioo_eq_two`)
  exactly two strata lie between two strata of codimension two when the lower stratum is
  nonempty, and their contributions cancel by the sign hypothesis; when the lower stratum is
  empty, so is its closed stratum (`TauCeti.IsCellLike.preimage_Iic_eq_empty_iff`), and its
  relative chains vanish.
* `SymplecticGeometry.stratifiedChainsAlong`: the total complex, with Mathlib's signs
  (`HomologicalComplex₂.total`). Its degree `n` is the sum of the pieces of the strata `s` of
  codimension `i` in degree `j` with `i + j = n` (`SymplecticGeometry.stratifiedChainsAlongι`
  and `SymplecticGeometry.stratifiedChainsAlong_hom_ext`), and its differential is given on each
  piece by `SymplecticGeometry.stratifiedChainsAlongι_D₁` and
  `SymplecticGeometry.stratifiedChainsAlongι_D₂`. On the piece of a stratum of codimension `i`
  it is the sum of the stratum maps, with no sign, and of `(-1) ^ i` times the boundary of
  relative chains; the section *Signs* of the module docstring of `StratifiedChains/Basic.lean`
  compares these signs with Pardon's.
* `SymplecticGeometry.stratifiedChainsAlongHom`: for two such families `K`, `K'` with
  `M^{≤s} ∩ K' s ⊆ K s` for every `s`, the chain map of total complexes given on each summand by
  the inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ K' s)`
  (`SymplecticGeometry.stratumChainsAlongHom`, an isomorphism on the summands where the two
  sets agree on `M^{≤s}`, `SymplecticGeometry.isIso_stratumChainsAlongHom`). It is the map of
  total complexes (`HomologicalComplex₂.total.map`) of a morphism of double complexes
  (`SymplecticGeometry.stratifiedChainsAlongDoubleComplexHom`), and is described on each piece
  by `SymplecticGeometry.stratifiedChainsAlongι_stratifiedChainsAlongHom_f`. It is a
  quasi-isomorphism when it is one on the chains of each stratum
  (`SymplecticGeometry.quasiIso_stratifiedChainsAlongHom`), by the column-wise criterion
  `HomologicalComplex₂.quasiIso_total_map_of_columns`. Its map of columns
  (`SymplecticGeometry.stratifiedChainsAlongColumnHom`) is an isomorphism when it is one on
  each summand (`SymplecticGeometry.isIso_stratifiedChainsAlongColumnHom`).
* For a greatest stratum `t` of a cell-like stratification, the column of index `0` along `K`,
  of dimension `dim t`, is the chains of `t` along `K`
  (`SymplecticGeometry.stratifiedChainsAlongColumnZeroIsoOfIsTop`), and when every point lies in
  `M^{≤t}` these are the relative chains of `(M, M \ K t)`
  (`SymplecticGeometry.stratumChainsAlongIsoOfForallLE`). The preimage of a family satisfying
  the hypothesis of the stratum maps in `σ ⁻¹' T`, for the restricted stratification, satisfies
  it too (`SymplecticGeometry.preimage_Iic_inter_preimage_val_subset_of_lt`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and the proof of
  Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

/-- Coefficient lines on the strata of a stratification `σ : M → S` with a dimension function:
an object `line s` for each stratum, an isomorphism `line s ≅ line t` (a coboundary) for `s < t`
with `dim t = dim s + 1`, and the condition that the two composites of coboundaries around a
diamond `s < t, t' < u` with `t ≠ t'`, `dim u = dim s + 2` and the stratum of `s` nonempty
differ by the sign `-1`. -/
structure StratumLines {S : Type} [PartialOrder S] {M : Type w} (σ : M → S) (dim : S → ℤ)
    (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- The line of a stratum. -/
  line : S → C
  /-- The coboundary from the line of `s` to the line of a stratum `t > s` of one dimension
  more. -/
  coboundary ⦃s t : S⦄ (hst : s < t) (hdim : dim t = dim s + 1) : line s ≅ line t
  /-- The composites of coboundaries through two distinct strata of a diamond whose bottom
  stratum is nonempty differ by the sign `-1`. -/
  coboundary_comp_coboundary ⦃s t t' u : S⦄ (hs₀ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (htu : t < u)
    (hst' : s < t') (ht'u : t' < u) (hne : t ≠ t') (hs : dim t = dim s + 1) (hu : dim u = dim t + 1)
    (hs' : dim t' = dim s + 1) (hu' : dim u = dim t' + 1) :
    (coboundary hst hs).hom ≫ (coboundary htu hu).hom =
      -((coboundary hst' hs').hom ≫ (coboundary ht'u hu').hom)

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} [TopologicalSpace M] (σ : M → S)

/-- The pair `(M^{≤s}, M^{≤s} \ K s)` of the closed stratum of `s` and its complement of `K s`. -/
abbrev stratumPairAlong (K : S → Set M) (s : S) : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of M)
    (inter_subset_left : σ ⁻¹' Iic s ∩ (K s)ᶜ ⊆ σ ⁻¹' Iic s)

variable {σ}

/-- The inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤t}, M^{≤t} \ K' t)` for `s ≤ t`, when
`M^{≤s} ∩ K' t ⊆ K s`. -/
def stratumPairAlongMap (K K' : S → Set M) {s t : S} (hst : s ≤ t)
    (hK : σ ⁻¹' Iic s ∩ K' t ⊆ K s) : stratumPairAlong σ K s ⟶ stratumPairAlong σ K' t :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (preimage_mono (Iic_subset_Iic.2 hst)))
    fun _ hx ↦ by exact ⟨preimage_mono (Iic_subset_Iic.2 hst) hx.1, fun hxK ↦ hx.2 (hK ⟨hx.1, hxK⟩)⟩

theorem stratumPairAlongMap_def (K K' : S → Set M) {s t : S} (hst : s ≤ t)
    (hK : σ ⁻¹' Iic s ∩ K' t ⊆ K s) :
    stratumPairAlongMap K K' hst hK =
      TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (preimage_mono (Iic_subset_Iic.2 hst)))
        fun _ hx ↦ by
          exact ⟨preimage_mono (Iic_subset_Iic.2 hst) hx.1, fun hxK ↦ hx.2 (hK ⟨hx.1, hxK⟩)⟩ :=
  (rfl)

/-- The map of ambient spaces of `stratumPairAlongMap` is the inclusion `M^{≤s} ⊆ M^{≤t}`. -/
theorem stratumPairAlongMap_fst (K K' : S → Set M) {s t : S} (hst : s ≤ t)
    (hK : σ ⁻¹' Iic s ∩ K' t ⊆ K s) :
    TopPair.Hom.fst (stratumPairAlongMap K K' hst hK) =
      TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (Iic_subset_Iic.2 hst))) :=
  TopPair.ofInclusionMap_fst _ _

/-- The inclusions of pairs along families of sets compose. -/
@[reassoc]
theorem stratumPairAlongMap_comp_stratumPairAlongMap (K K' K'' : S → Set M) {s t u : S}
    (hst : s ≤ t) (htu : t ≤ u) (hK : σ ⁻¹' Iic s ∩ K' t ⊆ K s)
    (hK' : σ ⁻¹' Iic t ∩ K'' u ⊆ K' t) (hK'' : σ ⁻¹' Iic s ∩ K'' u ⊆ K s) :
    stratumPairAlongMap K K' hst hK ≫ stratumPairAlongMap K' K'' htu hK' =
      stratumPairAlongMap K K'' (hst.trans htu) hK'' :=
  TopPair.hom_ext_of_fst _ (by
    simp only [TopPair.Hom.fst_comp, stratumPairAlongMap_fst]
    rfl)

/-- When the sets `K s` and `K' s` agree on `M^{≤s}`, the inclusion of pairs
`(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ K' s)` is an isomorphism. -/
theorem isIso_stratumPairAlongMap (K K' : S → Set M) {s : S} (hK : σ ⁻¹' Iic s ∩ K' s ⊆ K s)
    (hK' : σ ⁻¹' Iic s ∩ K s ⊆ K' s) : IsIso (stratumPairAlongMap K K' le_rfl hK) := by
  have : IsIso (TopPair.Hom.fst (stratumPairAlongMap K K' le_rfl hK)) := by
    -- The inclusion of `M^{≤s}` into itself is the identity, pointwise.
    have hid : ContinuousMap.inclusion (preimage_mono (Iic_subset_Iic.2 (le_refl s))) =
        ContinuousMap.id (σ ⁻¹' Iic s) := ContinuousMap.ext fun _ ↦ rfl
    rw [stratumPairAlongMap_fst, hid, TopCat.ofHom_id]
    exact IsIso.id _
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun y ↦
    ⟨⟨y.val, y.property.1, fun hy ↦ y.property.2 (hK' ⟨y.property.1, hy⟩)⟩, Subtype.ext ?_⟩
  simp [stratumPairAlongMap_def]

/-- The inclusion of the pair `(M^{≤s}, M^{≤s} \ K s)` into itself is the identity. -/
@[simp]
theorem stratumPairAlongMap_self (K : S → Set M) {s : S} (hK : σ ⁻¹' Iic s ∩ K s ⊆ K s) :
    stratumPairAlongMap K K le_rfl hK = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (by
    rw [stratumPairAlongMap_fst, TopPair.Hom.fst_id]
    -- The inclusion of `M^{≤s}` into itself is the identity, pointwise.
    exact TopCat.ext fun _ ↦ rfl)

omit [TopologicalSpace M] in
/-- If a family `K` shrinks along the strata (`M^{≤s} ∩ K s' ⊆ K s` for `s < s'`), then so does
its preimage in `σ ⁻¹' T`, for the restricted stratification by `T`. -/
theorem preimage_Iic_inter_preimage_val_subset_of_lt {T : Set S} {K : S → Set M}
    (hK : ∀ ⦃s s' : S⦄, s < s' → σ ⁻¹' Iic s ∩ K s' ⊆ K s) ⦃s s' : T⦄ (hss' : s < s') :
    T.restrictPreimage σ ⁻¹' Iic s ∩ Subtype.val ⁻¹' K s' ⊆ Subtype.val ⁻¹' K s :=
  fun _ hx ↦ hK hss' ⟨hx.1, hx.2⟩

section Preadditive

variable [HasCoproducts.{w} C] [Preadditive C]

variable (C σ) in
/-- The relative singular chains of `(M^{≤s}, M^{≤s} \ K s)` with coefficients in `R`. -/
abbrev stratumChainsAlong (K : S → Set M) (R : C) (s : S) : ChainComplex C ℕ :=
  ((TopPair.singularChainComplexFunctor C).obj R).obj (stratumPairAlong σ K s)

variable (K : S → Set M) (L : StratumLines σ dim C)

/-- The map from the chains of a stratum `s` along `K` with coefficients in `X` to the relative
chains of a pair `P` with coefficients in `R`, given by a map of pairs `g` and a morphism
`f : X ⟶ R` of coefficients. For the constant family `{p}` this is `stratumChainsToPair`. -/
def stratumChainsAlongToPair {s : S} {P : TopPair.{w}} (g : stratumPairAlong σ K s ⟶ P)
    {X R : C} (f : X ⟶ R) :
    stratumChainsAlong C σ K X s ⟶ ((TopPair.singularChainComplexFunctor C).obj R).obj P :=
  ((TopPair.singularChainComplexFunctor C).map f).app _ ≫
    ((TopPair.singularChainComplexFunctor C).obj R).map g

theorem stratumChainsAlongToPair_def {s : S} {P : TopPair.{w}} (g : stratumPairAlong σ K s ⟶ P)
    {X R : C} (f : X ⟶ R) :
    stratumChainsAlongToPair K g f =
      ((TopPair.singularChainComplexFunctor C).map f).app _ ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map g :=
  (rfl)

/-- The map from the chains of a stratum along `K` given by the zero morphism of coefficients is
zero. -/
@[simp]
theorem stratumChainsAlongToPair_zero {s : S} {P : TopPair.{w}}
    (g : stratumPairAlong σ K s ⟶ P) (X R : C) : stratumChainsAlongToPair K g (0 : X ⟶ R) = 0 := by
  simp [stratumChainsAlongToPair]

/-- The map from the chains of a stratum along `K` is additive in the morphism of coefficients. -/
theorem stratumChainsAlongToPair_add {s : S} {P : TopPair.{w}} (g : stratumPairAlong σ K s ⟶ P)
    {X R : C} (f f' : X ⟶ R) :
    stratumChainsAlongToPair K g (f + f') =
      stratumChainsAlongToPair K g f + stratumChainsAlongToPair K g f' := by
  simp [stratumChainsAlongToPair, Preadditive.add_comp]

/-- The map from the chains of a stratum along `K` for the morphism of coefficients `f ≫ φ` is the
map for `f` followed by the change of coefficients along `φ`. -/
@[reassoc]
theorem stratumChainsAlongToPair_comp {s : S} {P : TopPair.{w}} (g : stratumPairAlong σ K s ⟶ P)
    {X R R' : C} (f : X ⟶ R) (φ : R ⟶ R') :
    stratumChainsAlongToPair K g (f ≫ φ) =
      stratumChainsAlongToPair K g f ≫ ((TopPair.singularChainComplexFunctor C).map φ).app P := by
  rw [stratumChainsAlongToPair_def, stratumChainsAlongToPair_def, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, Category.assoc, NatTrans.naturality]

/-- The map from the chains of a stratum along `K` and `g`, followed by the map of relative chains
of a map of pairs `g'`, is the map along `g ≫ g'`. -/
@[reassoc]
theorem stratumChainsAlongToPair_comp_map {s : S} {P P' : TopPair.{w}}
    (g : stratumPairAlong σ K s ⟶ P) (g' : P ⟶ P') {X R : C} (f : X ⟶ R) :
    stratumChainsAlongToPair K g f ≫ ((TopPair.singularChainComplexFunctor C).obj R).map g' =
      stratumChainsAlongToPair K (g ≫ g') f := by
  rw [stratumChainsAlongToPair, stratumChainsAlongToPair, Category.assoc, Functor.map_comp]

/-- The map of relative chains of a map of pairs `g` from the pair of `s` along `K` to the pair of
`s'` along `K'`, followed by the map from the chains of `s'` along `K'` and `g'`, is the map from
the chains of `s` along `K` and `g ≫ g'`. -/
@[reassoc]
theorem map_comp_stratumChainsAlongToPair (K' : S → Set M) {s s' : S}
    (g : stratumPairAlong σ K s ⟶ stratumPairAlong σ K' s') {P : TopPair.{w}}
    (g' : stratumPairAlong σ K' s' ⟶ P) {X R : C} (f : X ⟶ R) :
    ((TopPair.singularChainComplexFunctor C).obj X).map g ≫ stratumChainsAlongToPair K' g' f =
      stratumChainsAlongToPair K (g ≫ g') f := by
  rw [stratumChainsAlongToPair_def, stratumChainsAlongToPair, NatTrans.naturality_assoc,
    Functor.map_comp]

variable {K}

/-- The map from the chains of `s` to those of `t` along `K`, for `s < t` with
`dim t = dim s + 1` and `M^{≤s} ∩ K t ⊆ K s`: the coboundary on the coefficients, followed by the
map induced by the inclusion of pairs. -/
def stratumChainsAlongMap {s t : S} (hst : s < t) (hdim : dim t = dim s + 1)
    (hK : σ ⁻¹' Iic s ∩ K t ⊆ K s) :
    stratumChainsAlong C σ K (L.line s) s ⟶ stratumChainsAlong C σ K (L.line t) t :=
  stratumChainsAlongToPair K (stratumPairAlongMap K K hst.le hK) (L.coboundary hst hdim).hom

theorem stratumChainsAlongMap_def {s t : S} (hst : s < t) (hdim : dim t = dim s + 1)
    (hK : σ ⁻¹' Iic s ∩ K t ⊆ K s) :
    stratumChainsAlongMap L hst hdim hK =
      stratumChainsAlongToPair K (stratumPairAlongMap K K hst.le hK) (L.coboundary hst hdim).hom :=
  (rfl)

/-- A stratum map along `K` followed by the map from the chains of the upper stratum along `g` is
the map from the chains of the lower stratum along the inclusion of pairs followed by `g`, with
the coboundary composed into the coefficients. -/
@[reassoc]
theorem stratumChainsAlongMap_comp_stratumChainsAlongToPair {s t : S} (hst : s < t)
    (hdim : dim t = dim s + 1) (hK : σ ⁻¹' Iic s ∩ K t ⊆ K s) {P : TopPair.{w}}
    (g : stratumPairAlong σ K t ⟶ P) {R : C} (f : L.line t ⟶ R) :
    stratumChainsAlongMap L hst hdim hK ≫ stratumChainsAlongToPair K g f =
      stratumChainsAlongToPair K (stratumPairAlongMap K K hst.le hK ≫ g)
        ((L.coboundary hst hdim).hom ≫ f) := by
  simp only [stratumChainsAlongMap, stratumChainsAlongToPair, Category.assoc, Functor.map_comp,
    NatTrans.comp_app]
  rw [((TopPair.singularChainComplexFunctor C).map f).naturality_assoc]

/-- The composite of two stratum maps along `K` is the map induced by the inclusion of pairs and
the composite of the coboundaries. -/
@[reassoc]
theorem stratumChainsAlongMap_comp_stratumChainsAlongMap {s t u : S} (hst : s < t) (htu : t < u)
    (hs : dim t = dim s + 1) (hu : dim u = dim t + 1) (hK : σ ⁻¹' Iic s ∩ K t ⊆ K s)
    (hK' : σ ⁻¹' Iic t ∩ K u ⊆ K t) (hK'' : σ ⁻¹' Iic s ∩ K u ⊆ K s) :
    stratumChainsAlongMap L hst hs hK ≫ stratumChainsAlongMap L htu hu hK' =
      stratumChainsAlongToPair K (stratumPairAlongMap K K (hst.trans htu).le hK'')
        ((L.coboundary hst hs).hom ≫ (L.coboundary htu hu).hom) := by
  rw [stratumChainsAlongMap_def L htu hu hK', stratumChainsAlongMap_comp_stratumChainsAlongToPair,
    stratumPairAlongMap_comp_stratumPairAlongMap]

/-- The relative chains of `(M^{≤s}, M^{≤s} \ K s)` vanish when `K s` contains no point of
`M^{≤s}`, such as when `M^{≤s}` is empty. -/
theorem isZero_stratumChainsAlong {s : S} (hs : σ ⁻¹' Iic s ∩ K s = ∅) (X : C) :
    IsZero (stratumChainsAlong C σ K X s) := by
  dsimp only [stratumChainsAlong]
  rw [TopPair.singularChainComplexFunctor_obj_obj]
  refine TopPair.isZero_singularChainComplex_of_surjective_map _ _ fun x ↦ ⟨⟨x.val, ?_⟩, rfl⟩
  exact ⟨x.property, fun hx ↦ (hs.subset ⟨x.property, hx⟩ : x.val ∈ (∅ : Set M))⟩

/-- When every point lies in the closed stratum of `t`, the relative chains of
`(M^{≤t}, M^{≤t} \ K t)` with coefficients in `R` are those of `(M, M \ K t)`: the inclusion of
pairs is an isomorphism. -/
def stratumChainsAlongIsoOfForallLE (K : S → Set M) {t : S} (ht : ∀ x, σ x ≤ t) (R : C) :
    stratumChainsAlong C σ K R t ≅
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset ((K t)ᶜ : Set (TopCat.of M))) :=
  have := TopCat.isIso_restrictPreimagePairMap (X := TopCat.of M) σ (K t)ᶜ (S := Iic t) ht
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso
    (asIso (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ (K t)ᶜ (Iic t)))

theorem stratumChainsAlongIsoOfForallLE_hom (K : S → Set M) {t : S} (ht : ∀ x, σ x ≤ t)
    (R : C) :
    (stratumChainsAlongIsoOfForallLE K ht R).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ (K t)ᶜ (Iic t)) :=
  (rfl)

/-! ### Maps between families of stratum chains -/

section Hom

variable (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s)
  (K' : S → Set M) (hK' : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K' t ⊆ K' s)
  (hKK' : ∀ s, σ ⁻¹' Iic s ∩ K' s ⊆ K s)

variable (σ K) in
/-- The map of the chains along `K` of a stratum `s` to its chains along `K'`, induced by the
inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ K' s)`, for `M^{≤s} ∩ K' s ⊆ K s`. -/
def stratumChainsAlongHom (R : C) (s : S) :
    stratumChainsAlong C σ K R s ⟶ stratumChainsAlong C σ K' R s :=
  ((TopPair.singularChainComplexFunctor C).obj R).map (stratumPairAlongMap K K' le_rfl (hKK' s))

variable (σ K) in
theorem stratumChainsAlongHom_def (R : C) (s : S) :
    stratumChainsAlongHom σ K K' hKK' R s =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairAlongMap K K' le_rfl (hKK' s)) :=
  (rfl)

/-- Where the sets `K s` and `K' s` agree on `M^{≤s}`, the map of the chains along `K` of `s` to
its chains along `K'` is an isomorphism. -/
theorem isIso_stratumChainsAlongHom (R : C) {s : S} (h : σ ⁻¹' Iic s ∩ K s ⊆ K' s) :
    IsIso (stratumChainsAlongHom σ K K' hKK' R s) := by
  have := isIso_stratumPairAlongMap K K' (hKK' s) h
  rw [stratumChainsAlongHom_def]
  infer_instance

variable (σ K) in
/-- The map of the chains along `K` of a stratum to its chains along `K` itself is the
identity. -/
@[simp]
theorem stratumChainsAlongHom_self (h : ∀ s, σ ⁻¹' Iic s ∩ K s ⊆ K s) (R : C) (s : S) :
    stratumChainsAlongHom σ K K h R s = 𝟙 _ := by
  rw [stratumChainsAlongHom_def, stratumPairAlongMap_self]
  exact CategoryTheory.Functor.map_id _ _

/-- The maps of the chains along `K` to the chains along `K'` commute with the stratum maps. -/
@[reassoc]
theorem stratumChainsAlongHom_comp_stratumChainsAlongMap {s t : S} (hst : s < t)
    (hdim : dim t = dim s + 1) :
    stratumChainsAlongHom σ K K' hKK' (L.line s) s ≫ stratumChainsAlongMap L hst hdim (hK' hst) =
      stratumChainsAlongMap L hst hdim (hK hst) ≫
        stratumChainsAlongHom σ K K' hKK' (L.line t) t := by
  have hK'' : σ ⁻¹' Iic s ∩ K' t ⊆ K s := fun x hx ↦ hKK' s ⟨hx.1, hK' hst hx⟩
  rw [stratumChainsAlongHom_def, stratumChainsAlongMap_def, map_comp_stratumChainsAlongToPair,
    stratumChainsAlongMap_def, stratumChainsAlongHom_def, stratumChainsAlongToPair_comp_map,
    stratumPairAlongMap_comp_stratumPairAlongMap _ _ _ _ _ _ _ hK'',
    stratumPairAlongMap_comp_stratumPairAlongMap _ _ _ _ _ _ _ hK'']

end Hom

end Preadditive

section Abelian

variable [HasCoproducts.{w} C] [Abelian C] (K : S → Set M) (L : StratumLines σ dim C) (d : ℤ)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The column of index `i` of the double complex along `K`: the sum over the strata of
codimension `i`, those with `dim s = d - i`, of their chains along `K` with coefficients in their
lines. -/
abbrev stratifiedChainsAlongColumn [Finite S] (i : ℕ) : ChainComplex C ℕ :=
  ⨁ fun s : {s : S // dim s = d - i} ↦ stratumChainsAlong C σ K (L.line s.val) s.val

variable {K}

/-- The first differential of the double complex along `K`, from the column of codimension
`i + 1` to that of codimension `i`: the matrix of the stratum maps along `K`. -/
def stratifiedChainsAlongColumnD [Finite S] (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s)
    (i : ℕ) : stratifiedChainsAlongColumn K L d (i + 1) ⟶ stratifiedChainsAlongColumn K L d i :=
  open scoped Classical in
  biproduct.matrix fun (s : {s : S // dim s = d - ↑(i + 1)}) (t : {t : S // dim t = d - ↑i}) ↦
    if hst : s.val < t.val then
      stratumChainsAlongMap L hst
        (by have := s.property; have := t.property; push_cast at *; omega) (hK hst)
    else 0

theorem stratifiedChainsAlongColumnD_def [Finite S]
    (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s) (i : ℕ) :
    stratifiedChainsAlongColumnD L d hK i =
      open scoped Classical in
      biproduct.matrix fun (s : {s : S // dim s = d - ↑(i + 1)}) (t : {t : S // dim t = d - ↑i}) ↦
        if hst : s.val < t.val then
          stratumChainsAlongMap L hst
            (by have := s.property; have := t.property; push_cast at *; omega) (hK hst)
        else 0 :=
  (rfl)

variable (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s)

/-- The component of the first differential along `K` from the chains of `s` to those of `t > s`
is the stratum map along `K`. -/
@[reassoc]
theorem ι_stratifiedChainsAlongColumnD_π_of_lt [Finite S] (i : ℕ)
    (s : {s : S // dim s = d - ↑(i + 1)}) (t : {s : S // dim s = d - i}) (hst : s.val < t.val) :
    biproduct.ι _ s ≫ stratifiedChainsAlongColumnD L d hK i ≫ biproduct.π _ t =
      stratumChainsAlongMap L hst
        (by have := s.property; have := t.property; push_cast at *; omega) (hK hst) := by
  rw [stratifiedChainsAlongColumnD, biproduct.matrix_π, biproduct.ι_desc]
  simp only [hst, ↓reduceDIte]

/-- The component of the first differential along `K` from the chains of `s` to those of `t`
vanishes unless `s < t`. -/
@[reassoc]
theorem ι_stratifiedChainsAlongColumnD_π_of_not_lt [Finite S] (i : ℕ)
    (s : {s : S // dim s = d - ↑(i + 1)}) (t : {s : S // dim s = d - i})
    (hst : ¬s.val < t.val) :
    biproduct.ι _ s ≫ stratifiedChainsAlongColumnD L d hK i ≫ biproduct.π _ t = 0 := by
  rw [stratifiedChainsAlongColumnD, biproduct.matrix_π, biproduct.ι_desc]
  simp only [hst, ↓reduceDIte]

/-- The first differential of the double complex along `K` squares to zero. -/
theorem stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnD [Finite S]
    (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    stratifiedChainsAlongColumnD L d hK (i + 1) ≫ stratifiedChainsAlongColumnD L d hK i = 0 := by
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun s ↦ biproduct.hom_ext _ _ fun u ↦ ?_
  rw [comp_zero, zero_comp, ← Category.id_comp (stratifiedChainsAlongColumnD L d hK i),
    ← biproduct.total]
  have hι (k : ℕ) (s : {s : S // dim s = d - ↑(k + 1)}) (t : {t : S // dim t = d - ↑k})
      {Z : ChainComplex C ℕ} (g : stratumChainsAlong C σ K (L.line t.val) t.val ⟶ Z) :
      biproduct.ι _ s ≫ stratifiedChainsAlongColumnD L d hK k ≫ biproduct.π _ t ≫ g =
        (if hst : s.val < t.val then stratumChainsAlongMap L hst
          (by have := s.property; have := t.property; push_cast at *; omega) (hK hst)
          else 0) ≫ g := by
    split_ifs with hst
    · exact ι_stratifiedChainsAlongColumnD_π_of_lt_assoc L d hK k s t hst g
    · rw [ι_stratifiedChainsAlongColumnD_π_of_not_lt_assoc L d hK k s t hst g, zero_comp]
  have hι₀ (k : ℕ) (s : {s : S // dim s = d - ↑(k + 1)}) (t : {t : S // dim t = d - ↑k}) :
      biproduct.ι _ s ≫ stratifiedChainsAlongColumnD L d hK k ≫ biproduct.π _ t =
        if hst : s.val < t.val then stratumChainsAlongMap L hst
          (by have := s.property; have := t.property; push_cast at *; omega) (hK hst)
          else 0 := by
    simpa only [Category.comp_id] using hι k s t (𝟙 _)
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, hι, hι₀]
  -- If the stratum of `s` is empty, so is its closed stratum, and its chains vanish.
  by_cases hs0 : σ ⁻¹' {s.val} = ∅
  · refine (isZero_stratumChainsAlong ?_ _).eq_of_src _ _
    rw [h.preimage_Iic_eq_empty_iff.2 hs0, empty_inter]
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hs0
  rw [mem_preimage, mem_singleton_iff] at hx
  by_cases hsu : s.val < u.val
  swap
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with h₁ h₂
    · exact absurd (h₁.trans h₂) hsu
    all_goals simp
  have hdim : dim u.val = dim (σ x) + 2 := by
    have := s.property; have := u.property; rw [hx]; push_cast at *; omega
  obtain ⟨a, b, hab, hIoo⟩ := ncard_eq_two.1 (h.ncard_Ioo_eq_two (hx ▸ hsu) hdim)
  rw [hx] at hIoo
  have ha : a ∈ Ioo s.val u.val := hIoo ▸ mem_insert a {b}
  have hb : b ∈ Ioo s.val u.val := hIoo ▸ mem_insert_of_mem a rfl
  have hda := h.dim_eq_add_one_of_mem_Ioo (hx ▸ ha) hdim
  have hdb := h.dim_eq_add_one_of_mem_Ioo (hx ▸ hb) hdim
  rw [hx] at hda hdb
  have hs := s.property
  have hu := u.property
  let a' : {s : S // dim s = d - ↑(i + 1)} := ⟨a, by push_cast at *; omega⟩
  let b' : {s : S // dim s = d - ↑(i + 1)} := ⟨b, by push_cast at *; omega⟩
  have hK'' : σ ⁻¹' Iic s.val ∩ K u.val ⊆ K s.val := fun y hy ↦
    hK ha.1 ⟨hy.1, hK ha.2 ⟨(Iic_subset_Iic.2 ha.1.le) hy.1, hy.2⟩⟩
  rw [Fintype.sum_eq_add a' b' (fun e ↦ hab (congrArg Subtype.val e)) fun t ht ↦ ?_]
  · rw [hx] at hdim
    simp only [a', b', ha.1, ha.2, hb.1, hb.2, ↓reduceDIte]
    rw [stratumChainsAlongMap_comp_stratumChainsAlongMap L _ _ _ _ _ _ hK'',
      stratumChainsAlongMap_comp_stratumChainsAlongMap L _ _ _ _ _ _ hK'',
      ← stratumChainsAlongToPair_add,
      L.coboundary_comp_coboundary ⟨x, hx⟩ ha.1 ha.2 hb.1 hb.2 hab, neg_add_cancel,
      stratumChainsAlongToPair_zero]
    all_goals omega
  · have htIoo : t.val ∉ Ioo s.val u.val := by
      rw [hIoo]
      rintro (e | e)
      · exact ht.1 (Subtype.ext e)
      · exact ht.2 (Subtype.ext e)
    split_ifs with h₁ h₂
    · exact absurd ⟨h₁, h₂⟩ htIoo
    all_goals simp

variable (K) in
/-- For a cell-like stratification with a greatest stratum `t`, the column of index `0` of the
double complex along `K`, of dimension `dim t`, is isomorphic to the relative chains of
`(M^{≤t}, M^{≤t} \ K t)`, with coefficients in the line of `t`: the other strata of dimension
`dim t` are below `t`, so they are empty, and contribute zero. The isomorphism is the projection
to the summand of `t` (`SymplecticGeometry.stratifiedChainsAlongColumnZeroIsoOfIsTop_hom`). -/
def stratifiedChainsAlongColumnZeroIsoOfIsTop [Finite S] (h : TauCeti.IsCellLike σ dim) {t : S}
    (ht : IsTop t) :
    stratifiedChainsAlongColumn K L (dim t) 0 ≅ stratumChainsAlong C σ K (L.line t) t :=
  let s : {s : S // dim s = dim t - ↑(0 : ℕ)} := ⟨t, by simp⟩
  (TauCeti.biproductSubtypeIsoOfIsZero _ (· = s) fun r hr ↦ by
      refine isZero_stratumChainsAlong ?_ _
      rw [h.preimage_Iic_eq_empty_of_lt_of_dim_le
        (lt_of_le_of_ne (ht r.val) fun e ↦ hr (Subtype.ext e))
        (by have := r.property; push_cast at this; omega), empty_inter]).symm ≪≫
    biproductUniqueIso (Subtype.restrict (· = s)
      fun r : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦ stratumChainsAlong C σ K (L.line r.val) r.val)

variable (K) in
/-- The isomorphism `stratifiedChainsAlongColumnZeroIsoOfIsTop` is the projection to the summand
of the greatest stratum. -/
@[simp]
theorem stratifiedChainsAlongColumnZeroIsoOfIsTop_hom [Finite S] (h : TauCeti.IsCellLike σ dim)
    {t : S} (ht : IsTop t) :
    (stratifiedChainsAlongColumnZeroIsoOfIsTop K L h ht).hom =
      biproduct.π (fun s : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦
        stratumChainsAlong C σ K (L.line s.val) s.val) ⟨t, by simp⟩ := by
  simp [stratifiedChainsAlongColumnZeroIsoOfIsTop]

variable (K) in
/-- The inverse of `stratifiedChainsAlongColumnZeroIsoOfIsTop` is the inclusion of the summand of
the greatest stratum. -/
@[simp]
theorem stratifiedChainsAlongColumnZeroIsoOfIsTop_inv [Finite S] (h : TauCeti.IsCellLike σ dim)
    {t : S} (ht : IsTop t) :
    (stratifiedChainsAlongColumnZeroIsoOfIsTop K L h ht).inv =
      biproduct.ι (fun s : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦
        stratumChainsAlong C σ K (L.line s.val) s.val) ⟨t, by simp⟩ := by
  simp [stratifiedChainsAlongColumnZeroIsoOfIsTop]

section FiniteStrata

variable [Finite S]

/-- The double complex of stratified relative chains along a family `K` with
`M^{≤s} ∩ K t ⊆ K s` for `s < t`: its column of index `i` is the sum of the relative chains of
`(M^{≤s}, M^{≤s} \ K s)` over the strata of codimension `i`, those with `dim s = d - i`, with
coefficients in their lines, and its first differential is given by the stratum maps. -/
def stratifiedChainsAlongDoubleComplex (h : TauCeti.IsCellLike σ dim) :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (stratifiedChainsAlongColumn K L d) (stratifiedChainsAlongColumnD L d hK)
    (stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnD L d hK h)

/-- The column of index `i` of `stratifiedChainsAlongDoubleComplex` is
`stratifiedChainsAlongColumn`. -/
def stratifiedChainsAlongDoubleComplexXIso (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    (stratifiedChainsAlongDoubleComplex L d hK h).X i ≅ stratifiedChainsAlongColumn K L d i :=
  Iso.refl _

/-- The first differential of `stratifiedChainsAlongDoubleComplex` is the matrix of stratum maps
`stratifiedChainsAlongColumnD`. -/
theorem stratifiedChainsAlongDoubleComplex_d (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    (stratifiedChainsAlongDoubleComplex L d hK h).d (i + 1) i =
      (stratifiedChainsAlongDoubleComplexXIso L d hK h (i + 1)).hom ≫
        stratifiedChainsAlongColumnD L d hK i ≫
          (stratifiedChainsAlongDoubleComplexXIso L d hK h i).inv := by
  -- `stratifiedChainsAlongDoubleComplexXIso` is the identity, so this is `ChainComplex.of_d`.
  exact (ChainComplex.of_d _ _ i).trans (Category.id_comp _).symm |>.trans
    (congrArg _ (Category.comp_id _).symm)

/-- The stratified relative chains along `K`: the total complex of
`stratifiedChainsAlongDoubleComplex`, with Mathlib's signs. -/
abbrev stratifiedChainsAlong (h : TauCeti.IsCellLike σ dim) : ChainComplex C ℕ :=
  (stratifiedChainsAlongDoubleComplex L d hK h).total (ComplexShape.down ℕ)

/-- The inclusion of the degree-`j` chains along `K` of a stratum `s` of codimension `i` into the
degree `n = i + j` of the stratified chains along `K`. -/
def stratifiedChainsAlongι (h : TauCeti.IsCellLike σ dim) (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n) :
    (stratumChainsAlong C σ K (L.line s) s).X j ⟶ (stratifiedChainsAlong L d hK h).X n :=
  (biproduct.ι (fun t : {t : S // dim t = d - i} ↦ stratumChainsAlong C σ K (L.line t.val) t.val)
      ⟨s, hs⟩).f j ≫ (stratifiedChainsAlongDoubleComplexXIso L d hK h i).inv.f j ≫
    (stratifiedChainsAlongDoubleComplex L d hK h).ιTotal (ComplexShape.down ℕ) i j n hn

theorem stratifiedChainsAlongι_def (h : TauCeti.IsCellLike σ dim) (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n) :
    stratifiedChainsAlongι L d hK h s i j n hs hn =
      (biproduct.ι
          (fun t : {t : S // dim t = d - i} ↦ stratumChainsAlong C σ K (L.line t.val) t.val)
          ⟨s, hs⟩).f j ≫ (stratifiedChainsAlongDoubleComplexXIso L d hK h i).inv.f j ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).ιTotal (ComplexShape.down ℕ) i j n hn :=
  (rfl)

/-- The degree `n` of the stratified chains along `K` is the sum of the degree-`j` chains of the
strata of codimension `i`, over `i + j = n`: morphisms out of it agree when they agree on each of
these pieces. -/
theorem stratifiedChainsAlong_hom_ext (h : TauCeti.IsCellLike σ dim) {n : ℕ} {A : C}
    {f g : (stratifiedChainsAlong L d hK h).X n ⟶ A}
    (H : ∀ (s : S) (i j : ℕ) (hs : dim s = d - i) (hn : i + j = n),
      stratifiedChainsAlongι L d hK h s i j n hs hn ≫ f =
        stratifiedChainsAlongι L d hK h s i j n hs hn ≫ g) :
    f = g :=
  HomologicalComplex₂.total.hom_ext_of_iso_biproduct _ _
    (stratifiedChainsAlongDoubleComplexXIso L d hK h)
    fun i j hn s ↦ by
      simpa only [stratifiedChainsAlongι, Category.assoc] using H s.val i j s.property hn

/-- On the degree-`(j + 1)` chains along `K` of a stratum `s` of codimension `i`, the part of the
differential of the stratified chains along `K` that comes from the relative chains of `s` is
`(-1) ^ i` times their boundary. -/
@[reassoc]
theorem stratifiedChainsAlongι_D₂ (h : TauCeti.IsCellLike σ dim) (s : S) (i j n n' : ℕ)
    (hs : dim s = d - i) (hn : i + (j + 1) = n) (hn' : i + j = n') :
    stratifiedChainsAlongι L d hK h s i (j + 1) n hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₂ (ComplexShape.down ℕ) n n' =
      ((-1 : ℤ) ^ i) • ((stratumChainsAlong C σ K (L.line s) s).d (j + 1) j ≫
        stratifiedChainsAlongι L d hK h s i j n' hs hn') := by
  simp only [stratifiedChainsAlongι, Category.assoc, HomologicalComplex₂.ι_D₂]
  rw [
    HomologicalComplex₂.d₂_eq _ _ _ (by simp : (ComplexShape.down ℕ).Rel (j + 1) j) _ hn']
  rw [Units.smul_def, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    HomologicalComplex.Hom.comm_assoc, HomologicalComplex.Hom.comm_assoc]
  congr 1

/-- On the degree-`0` chains along `K`, the part of the differential of the stratified chains
along `K` that comes from the relative chains vanishes. -/
theorem stratifiedChainsAlongι_D₂_zero (h : TauCeti.IsCellLike σ dim) (s : S) (i n n' : ℕ)
    (hs : dim s = d - i) (hn : i + 0 = n) :
    stratifiedChainsAlongι L d hK h s i 0 n hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₂ (ComplexShape.down ℕ) n n' = 0 := by
  simp only [stratifiedChainsAlongι, Category.assoc, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), comp_zero, comp_zero]

/-- On the chains along `K` of a stratum of codimension `0`, the part of the differential of the
stratified chains along `K` that comes from the first differential vanishes. -/
theorem stratifiedChainsAlongι_D₁_zero (h : TauCeti.IsCellLike σ dim) (s : S) (j n n' : ℕ)
    (hs : dim s = d - ↑(0 : ℕ)) (hn : 0 + j = n) :
    stratifiedChainsAlongι L d hK h s 0 j n hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₁ (ComplexShape.down ℕ) n n' = 0 := by
  simp only [stratifiedChainsAlongι, Category.assoc, HomologicalComplex₂.ι_D₁]
  rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), comp_zero, comp_zero]

end FiniteStrata

/-- On the degree-`j` chains along `K` of a stratum `s` of codimension `i + 1`, the part of the
differential of the stratified chains along `K` that comes from the first differential is the
sum, with no sign, of the stratum maps along `K` to the strata `t > s` of codimension `i`. -/
@[reassoc]
theorem stratifiedChainsAlongι_D₁ [Fintype S] [DecidableRel (α := S) (· < ·)]
    (h : TauCeti.IsCellLike σ dim) (s : S) (i j n n' : ℕ)
    (hs : dim s = d - ↑(i + 1)) (hn : i + 1 + j = n) (hn' : i + j = n') :
    stratifiedChainsAlongι L d hK h s (i + 1) j n hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₁ (ComplexShape.down ℕ) n n' =
      ∑ t : {t : S // dim t = d - i},
        (if hst : s < t.val then
          (stratumChainsAlongMap L hst (by have := t.property; push_cast at *; omega)
            (hK hst)).f j
        else 0) ≫ stratifiedChainsAlongι L d hK h t.val i j n' t.property hn' := by
  simp only [stratifiedChainsAlongι, Category.assoc, HomologicalComplex₂.ι_D₁]
  rw [
    HomologicalComplex₂.d₁_eq _ _ (by simp : (ComplexShape.down ℕ).Rel (i + 1) i) _ _ hn']
  have hε : (ComplexShape.down ℕ).ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (i + 1, j) = 1 :=
    by simp
  have hinv : (stratifiedChainsAlongDoubleComplexXIso L d hK h (i + 1)).inv.f j ≫
      (stratifiedChainsAlongDoubleComplexXIso L d hK h (i + 1)).hom.f j = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [hε, one_smul, stratifiedChainsAlongDoubleComplex_d, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, Category.assoc, reassoc_of% hinv, Category.assoc,
    ← HomologicalComplex.comp_f_assoc, stratifiedChainsAlongColumnD, biproduct.ι_matrix,
    biproduct.lift_eq,
    ← HomologicalComplex.eval_map, Functor.map_sum, Preadditive.sum_comp]
  refine Finset.sum_congr (by congr) fun t _ ↦ ?_
  split_ifs <;> simp



/-! ### Maps between families -/

section Hom

variable (K' : S → Set M) (hK' : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K' t ⊆ K' s)
  (hKK' : ∀ s, σ ⁻¹' Iic s ∩ K' s ⊆ K s)

/-- The map of columns from the double complex along `K` to the double complex along `K'`: on the
chains along `K` of each stratum, `stratumChainsAlongHom`. -/
def stratifiedChainsAlongColumnHom [Finite S] (i : ℕ) :
    stratifiedChainsAlongColumn K L d i ⟶ stratifiedChainsAlongColumn K' L d i :=
  biproduct.map fun s ↦ stratumChainsAlongHom σ K K' hKK' (L.line s.val) s.val

theorem stratifiedChainsAlongColumnHom_def [Finite S] (i : ℕ) :
    stratifiedChainsAlongColumnHom L d K' hKK' i =
      biproduct.map fun s : {s : S // dim s = d - i} ↦
        stratumChainsAlongHom σ K K' hKK' (L.line s.val) s.val :=
  (rfl)

/-- On the chains along `K` of a stratum `s`, `stratifiedChainsAlongColumnHom` is
`stratumChainsAlongHom` into the summand of `s`. -/
@[reassoc (attr := simp)]
theorem ι_stratifiedChainsAlongColumnHom [Finite S] (i : ℕ) (s : {s : S // dim s = d - i}) :
    biproduct.ι _ s ≫ stratifiedChainsAlongColumnHom L d K' hKK' i =
      stratumChainsAlongHom σ K K' hKK' (L.line s.val) s.val ≫
        biproduct.ι
          (fun s : {s : S // dim s = d - i} ↦ stratumChainsAlong C σ K' (L.line s.val) s.val)
          s := by
  rw [stratifiedChainsAlongColumnHom_def, biproduct.ι_map]

/-- The map of columns from the double complex along `K` to itself is the identity. -/
@[simp]
theorem stratifiedChainsAlongColumnHom_self [Finite S] (h : ∀ s, σ ⁻¹' Iic s ∩ K s ⊆ K s)
    (i : ℕ) : stratifiedChainsAlongColumnHom L d K h i = 𝟙 _ :=
  biproduct.hom_ext' _ _ fun s ↦ by
    rw [ι_stratifiedChainsAlongColumnHom, stratumChainsAlongHom_self, Category.id_comp,
      Category.comp_id]

/-- The map of columns from the double complex along `K` to the double complex along `K'` is an
isomorphism when its map on the chains of each stratum of the column is one. -/
theorem isIso_stratifiedChainsAlongColumnHom [Finite S] (i : ℕ)
    (hi : ∀ s : {s : S // dim s = d - i},
      IsIso (stratumChainsAlongHom σ K K' hKK' (L.line s.val) s.val)) :
    IsIso (stratifiedChainsAlongColumnHom L d K' hKK' i) := by
  rw [stratifiedChainsAlongColumnHom_def]
  exact (biproduct.mapIso fun s : {s : S // dim s = d - i} ↦
    have := hi s
    asIso (stratumChainsAlongHom σ K K' hKK' (L.line s.val) s.val)).isIso_hom

/-- The maps of columns commute with the first differentials. -/
@[reassoc]
theorem stratifiedChainsAlongColumnHom_comp_stratifiedChainsAlongColumnD [Finite S] (i : ℕ) :
    stratifiedChainsAlongColumnHom L d K' hKK' (i + 1) ≫ stratifiedChainsAlongColumnD L d hK' i =
      stratifiedChainsAlongColumnD L d hK i ≫ stratifiedChainsAlongColumnHom L d K' hKK' i := by
  refine biproduct.hom_ext' _ _ fun s ↦ biproduct.hom_ext _ _ fun t ↦ ?_
  simp only [Category.assoc]
  rw [ι_stratifiedChainsAlongColumnHom_assoc, stratifiedChainsAlongColumnHom_def,
    biproduct.map_π]
  by_cases hst : s.val < t.val
  · rw [ι_stratifiedChainsAlongColumnD_π_of_lt L d hK' i s t hst,
      ι_stratifiedChainsAlongColumnD_π_of_lt_assoc L d hK i s t hst,
      stratumChainsAlongHom_comp_stratumChainsAlongMap L hK K' hK' hKK']
  · rw [ι_stratifiedChainsAlongColumnD_π_of_not_lt L d hK' i s t hst,
      ι_stratifiedChainsAlongColumnD_π_of_not_lt_assoc L d hK i s t hst, comp_zero, zero_comp]

variable [Finite S] (h : TauCeti.IsCellLike σ dim)

/-- The morphism of double complexes from the double complex along `K` to the double complex
along `K'`, for `M^{≤s} ∩ K' s ⊆ K s`: on each summand, the map of relative chains of the
inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ K' s)`. -/
def stratifiedChainsAlongDoubleComplexHom :
    stratifiedChainsAlongDoubleComplex L d hK h ⟶ stratifiedChainsAlongDoubleComplex L d hK' h :=
  ChainComplex.ofHom
    (fun i ↦ (stratifiedChainsAlongDoubleComplexXIso L d hK h i).hom ≫
      stratifiedChainsAlongColumnHom L d K' hKK' i ≫
        (stratifiedChainsAlongDoubleComplexXIso L d hK' h i).inv)
    fun i ↦ by
      rw [stratifiedChainsAlongDoubleComplex_d, stratifiedChainsAlongDoubleComplex_d,
        Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc,
        stratifiedChainsAlongColumnHom_comp_stratifiedChainsAlongColumnD_assoc L d hK K' hK' hKK']

/-- The column of index `i` of `stratifiedChainsAlongDoubleComplexHom` is
`stratifiedChainsAlongColumnHom`. -/
theorem stratifiedChainsAlongDoubleComplexHom_f (i : ℕ) :
    (stratifiedChainsAlongDoubleComplexHom L d hK K' hK' hKK' h).f i =
      (stratifiedChainsAlongDoubleComplexXIso L d hK h i).hom ≫
        stratifiedChainsAlongColumnHom L d K' hKK' i ≫
          (stratifiedChainsAlongDoubleComplexXIso L d hK' h i).inv :=
  (rfl)

/-- The chain map from the stratified chains along `K` to the stratified chains along `K'`, for
`M^{≤s} ∩ K' s ⊆ K s`: the map of total complexes of `stratifiedChainsAlongDoubleComplexHom`. -/
def stratifiedChainsAlongHom : stratifiedChainsAlong L d hK h ⟶ stratifiedChainsAlong L d hK' h :=
  HomologicalComplex₂.total.map (stratifiedChainsAlongDoubleComplexHom L d hK K' hK' hKK' h)
    (ComplexShape.down ℕ)

theorem stratifiedChainsAlongHom_def :
    stratifiedChainsAlongHom L d hK K' hK' hKK' h =
      HomologicalComplex₂.total.map (stratifiedChainsAlongDoubleComplexHom L d hK K' hK' hKK' h)
        (ComplexShape.down ℕ) :=
  (rfl)

/-- On the degree-`j` chains along `K` of a stratum `s` of codimension `i`, the chain map to the
stratified chains along `K'` is `stratumChainsAlongHom` followed by the inclusion of the chains
along `K'` of `s`. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongHom_f (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n) :
    stratifiedChainsAlongι L d hK h s i j n hs hn ≫
        (stratifiedChainsAlongHom L d hK K' hK' hKK' h).f n =
      (stratumChainsAlongHom σ K K' hKK' (L.line s) s).f j ≫
        stratifiedChainsAlongι L d hK' h s i j n hs hn := by
  rw [stratifiedChainsAlongι, stratifiedChainsAlongHom, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_map, stratifiedChainsAlongDoubleComplexHom_f,
    stratifiedChainsAlongι_def]
  simp only [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id_assoc,
    ι_stratifiedChainsAlongColumnHom_assoc]

/-- The chain map from the stratified chains along `K` to the stratified chains along `K'` is a
quasi-isomorphism when its map on the chains of each stratum is one. -/
theorem quasiIso_stratifiedChainsAlongHom
    (hq : ∀ s, QuasiIso (stratumChainsAlongHom σ K K' hKK' (L.line s) s)) :
    QuasiIso (stratifiedChainsAlongHom L d hK K' hK' hKK' h) := by
  rw [stratifiedChainsAlongHom_def]
  refine HomologicalComplex₂.quasiIso_total_map_of_columns _ fun i ↦ ?_
  rw [stratifiedChainsAlongDoubleComplexHom_f, stratifiedChainsAlongColumnHom_def]
  have (s : {s : S // dim s = d - i}) :
      QuasiIso (stratumChainsAlongHom σ K K' hKK' (L.line s.val) s.val) := hq s.val
  infer_instance

end Hom

end Abelian

end SymplecticGeometry

end
