/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.CollarChart
public import Mathlib.Algebra.Homology.QuasiIso
import SymplecticGeometry.Algebra.Homology.TotalComplex.Biproduct
import SymplecticGeometry.Algebra.Homology.QuasiIso
import SymplecticGeometry.Algebra.Homology.TotalComplex.AcyclicColumns
import SymplecticGeometry.AlgebraicTopology.Singular.ChainComplexFunctor
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
import SymplecticGeometry.AlgebraicTopology.Singular.StratumCollarSuspension
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Stratified relative chains along a family of sets

Let `σ : M → S` be a cell-like stratification by a finite poset with dimension function `dim`.
The stratified chains of `SymplecticGeometry.stratifiedChains` are built from the pairs
`(M^{≤s}, M^{≤s} \ {p})`. This file builds the same double complex from the pairs
`(M^{≤s}, M^{≤s} \ K s)` for a family of sets `K : S → Set M`, and its map to the stratified
chains at `p` when every `K s` contains `p`. It is meant for a step of the proof of Pardon's
Proposition 6.2.3 here: for a stratum `t` above `σ p`, the summand of `t` is taken relative to
the complement of the segment of a collar of `M^{<t}` in `M^{≤t}`, in place of the complement
of `p`, and on the other summands the map to the stratified chains at `p` is an isomorphism.

* `SymplecticGeometry.stratumPairAlong σ K s`: the pair `(M^{≤s}, M^{≤s} \ K s)`;
  `SymplecticGeometry.stratumPairAlongMap`: for `s ≤ t` and families `K`, `K'` with
  `M^{≤s} ∩ K' t ⊆ K s`, the inclusion of pairs
  `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤t}, M^{≤t} \ K' t)`; and
  `SymplecticGeometry.stratumPairAlongToStratumPair`: for `p ∈ K s`, the inclusion of pairs
  `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ {p})`, an isomorphism where `K s = {p}`
  (`SymplecticGeometry.isIso_stratumPairAlongToStratumPair`).
* `SymplecticGeometry.stratumChainsAlong`: the relative singular chains of that pair, and
  `SymplecticGeometry.stratumChainsAlongMap`: for `s < t` with `dim t = dim s + 1` and
  `M^{≤s} ∩ K t ⊆ K s`, the map of the inclusion of pairs with the coboundary on the
  coefficients.
* `SymplecticGeometry.stratifiedChainsAlongDoubleComplex K L d h hK`: for a family `K` with
  `M^{≤s} ∩ K t ⊆ K s` whenever `s < t` (the hypothesis `hK`), the double complex whose column
  `i` is the sum of the chains of the strata of codimension `i`, with the stratum maps as first
  differential. Its square vanishes by the argument of
  `SymplecticGeometry.stratifiedChainsColumnD_comp_stratifiedChainsColumnD`, which adapts here
  with the same steps
  (`SymplecticGeometry.stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnD`).
* `SymplecticGeometry.stratifiedChainsAlong`: its total complex, with the pieces
  `SymplecticGeometry.stratifiedChainsAlongι`, `SymplecticGeometry.stratifiedChainsAlong_hom_ext`
  and the formulas `SymplecticGeometry.stratifiedChainsAlongι_D₁` and
  `SymplecticGeometry.stratifiedChainsAlongι_D₂` for its differential, as for
  `SymplecticGeometry.stratifiedChains`.
* `SymplecticGeometry.stratifiedChainsAlongDoubleComplexHom`: when `p ∈ K s` for every `s`, the
  morphism of double complexes to `SymplecticGeometry.stratifiedChainsDoubleComplex` given on
  each summand by the inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ {p})`, and
  `SymplecticGeometry.stratifiedChainsAlongToStratifiedChains`, its map of total complexes
  (`HomologicalComplex₂.total.map`), described on each piece by
  `SymplecticGeometry.stratifiedChainsAlongι_stratifiedChainsAlongToStratifiedChains_f`. On the
  summand of `s` it is `SymplecticGeometry.stratumChainsAlongToStratumChains`, an isomorphism
  where `K s = {p}` (`SymplecticGeometry.isIso_stratumChainsAlongToStratumChains`).
* `SymplecticGeometry.CollarChartData.segmentFamily`: for collar data `c` of `M^{<t}` in
  `Y = M^{≤t}` at `p`, the family that is the collar segment `c.segment` at `t` and `{p}` at
  every other stratum. It satisfies `hK` (`CollarChartData.inter_segmentFamily_subset`) by
  `CollarChartData.preimage_Iic_inter_segment_subset`, and contains `p` everywhere. So the
  double complex along it agrees with `stratifiedChainsDoubleComplex` except in the summand of
  `t`, which is the relative chains of `(Y, Y \ c.segment)` (`CollarChartData.segmentFamily_self`);
  on the summands of the other strata the morphism to `stratifiedChainsDoubleComplex` is an
  isomorphism (`CollarChartData.isIso_stratumChainsAlongToStratumChains_segmentFamily`).
* `SymplecticGeometry.quasiIso_stratifiedChainsAlongToStratifiedChains`: the chain map to the
  stratified chains at `p` is a quasi-isomorphism when it is one on the chains of each stratum, by
  the column-wise criterion `HomologicalComplex₂.quasiIso_total_map_of_columns`.
* `CollarChartData.quasiIso_stratifiedChainsAlongToStratifiedChains_segmentFamily`:
  for `σ p < t` and `M` Hausdorff, the chain map along the family of the collar segment is a
  quasi-isomorphism. Away from `t` the map on a stratum is an isomorphism; at `t` both ends are
  acyclic, the chains of `(Y, Y \ c.segment)` because the local homology of `Y` along the collar
  segment vanishes (`CollarChartData.acyclic_stratumChainsAlong_segmentFamily_self`, from
  `TauCeti.IsCollar.isZero_localHomology_collarSegment`), and those of `(Y, Y \ {p})` by
  `SymplecticGeometry.acyclic_stratumChains_of_lt`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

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

/-- The inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ {p})` when `p ∈ K s`. -/
def stratumPairAlongToStratumPair (K : S → Set M) (p : M) {s : S} (hp : p ∈ K s) :
    stratumPairAlong σ K s ⟶ stratumPair σ p s :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.id _)
    fun _ hx ↦ by exact ⟨hx.1, fun hxp ↦ hx.2 (mem_singleton_iff.1 hxp ▸ hp)⟩

theorem stratumPairAlongToStratumPair_def (K : S → Set M) (p : M) {s : S} (hp : p ∈ K s) :
    stratumPairAlongToStratumPair (σ := σ) K p hp =
      TopPair.ofInclusionMap _ _ (ContinuousMap.id _)
        fun _ hx ↦ by exact ⟨hx.1, fun hxp ↦ hx.2 (mem_singleton_iff.1 hxp ▸ hp)⟩ :=
  (rfl)

/-- The map of ambient spaces of `stratumPairAlongToStratumPair` is the identity of `M^{≤s}`. -/
theorem stratumPairAlongToStratumPair_fst (K : S → Set M) (p : M) {s : S} (hp : p ∈ K s) :
    TopPair.Hom.fst (stratumPairAlongToStratumPair (σ := σ) K p hp) =
      TopCat.ofHom (ContinuousMap.id (σ ⁻¹' Iic s)) :=
  TopPair.ofInclusionMap_fst _ _

/-- The inclusions of pairs from the pairs along `K` into the pairs at `p` commute with the
inclusions of pairs of closed strata. -/
@[reassoc]
theorem stratumPairAlongToStratumPair_comp_stratumPairMap (K : S → Set M) (p : M) {s t : S}
    (hst : s ≤ t) (hK : σ ⁻¹' Iic s ∩ K t ⊆ K s) (hps : p ∈ K s) (hpt : p ∈ K t) :
    stratumPairAlongToStratumPair K p hps ≫ stratumPairMap σ p hst =
      stratumPairAlongMap K K hst hK ≫ stratumPairAlongToStratumPair K p hpt :=
  TopPair.hom_ext_of_fst _ (by
    simp only [TopPair.Hom.fst_comp, stratumPairAlongToStratumPair_fst, stratumPairMap_def,
      TopPair.ofInclusionMap_fst, stratumPairAlongMap_fst]
    rfl)

/-- Where `K s = {p}`, the inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ {p})`
is an isomorphism. -/
theorem isIso_stratumPairAlongToStratumPair (K : S → Set M) (p : M) {s : S} (hp : p ∈ K s)
    (hKs : K s = {p}) : IsIso (stratumPairAlongToStratumPair (σ := σ) K p hp) := by
  have : IsIso (TopPair.Hom.fst (stratumPairAlongToStratumPair (σ := σ) K p hp)) := by
    rw [stratumPairAlongToStratumPair_fst, TopCat.ofHom_id]
    exact IsIso.id _
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun y ↦
    ⟨⟨y.val, y.property.1, by rw [hKs]; exact y.property.2⟩, Subtype.ext ?_⟩
  simp [stratumPairAlongToStratumPair_def]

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

/-- The map from the chains of a stratum along `K` and `g`, followed by the map of relative chains
of a map of pairs `g'`, is the map along `g ≫ g'`. -/
@[reassoc]
theorem stratumChainsAlongToPair_comp_map {s : S} {P P' : TopPair.{w}}
    (g : stratumPairAlong σ K s ⟶ P) (g' : P ⟶ P') {X R : C} (f : X ⟶ R) :
    stratumChainsAlongToPair K g f ≫ ((TopPair.singularChainComplexFunctor C).obj R).map g' =
      stratumChainsAlongToPair K (g ≫ g') f := by
  rw [stratumChainsAlongToPair, stratumChainsAlongToPair, Category.assoc, Functor.map_comp]

/-- The map of relative chains of a map of pairs out of the pair of `s` along `K`, followed by the
map `stratumChainsToPair` from the chains of a stratum at `p`, is `stratumChainsAlongToPair`
along the composite map of pairs. -/
@[reassoc]
theorem map_comp_stratumChainsToPair (p : M) {s s' : S} (g : stratumPairAlong σ K s ⟶
    stratumPair σ p s') {P : TopPair.{w}} (g' : stratumPair σ p s' ⟶ P) {X R : C} (f : X ⟶ R) :
    ((TopPair.singularChainComplexFunctor C).obj X).map g ≫ stratumChainsToPair p g' f =
      stratumChainsAlongToPair K (g ≫ g') f := by
  rw [stratumChainsToPair_def, stratumChainsAlongToPair, NatTrans.naturality_assoc,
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

/-- The composite of two stratum maps along `K` is the map induced by the inclusion of pairs and
the composite of the coboundaries. -/
@[reassoc]
theorem stratumChainsAlongMap_comp_stratumChainsAlongMap {s t u : S} (hst : s < t) (htu : t < u)
    (hs : dim t = dim s + 1) (hu : dim u = dim t + 1) (hK : σ ⁻¹' Iic s ∩ K t ⊆ K s)
    (hK' : σ ⁻¹' Iic t ∩ K u ⊆ K t) (hK'' : σ ⁻¹' Iic s ∩ K u ⊆ K s) :
    stratumChainsAlongMap L hst hs hK ≫ stratumChainsAlongMap L htu hu hK' =
      stratumChainsAlongToPair K (stratumPairAlongMap K K (hst.trans htu).le hK'')
        ((L.coboundary hst hs).hom ≫ (L.coboundary htu hu).hom) := by
  simp only [stratumChainsAlongMap, stratumChainsAlongToPair, Category.assoc, Functor.map_comp,
    NatTrans.comp_app]
  rw [((TopPair.singularChainComplexFunctor C).map (L.coboundary htu hu).hom).naturality_assoc,
    ← Functor.map_comp, stratumPairAlongMap_comp_stratumPairAlongMap]

/-- The relative chains of `(M^{≤s}, M^{≤s} \ K s)` vanish when `K s` contains no point of
`M^{≤s}`, such as when `M^{≤s}` is empty. -/
theorem isZero_stratumChainsAlong {s : S} (hs : σ ⁻¹' Iic s ∩ K s = ∅) (X : C) :
    IsZero (stratumChainsAlong C σ K X s) := by
  dsimp only [stratumChainsAlong]
  rw [TopPair.singularChainComplexFunctor_obj_obj]
  refine TopPair.isZero_singularChainComplex_of_surjective_map _ _ fun x ↦ ⟨⟨x.val, ?_⟩, rfl⟩
  exact ⟨x.property, fun hx ↦ (hs.subset ⟨x.property, hx⟩ : x.val ∈ (∅ : Set M))⟩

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

/-! ### The map to the stratified chains at a point -/

section ToStratifiedChains

variable (p : M) (hp : ∀ s, p ∈ K s)

variable (σ) in
/-- The map of the chains along `K` of a stratum `s` to its chains at `p`, induced by the
inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ {p})`, for `p ∈ K s`. -/
def stratumChainsAlongToStratumChains (R : C) (s : S) :
    stratumChainsAlong C σ K R s ⟶ stratumChains C σ p R s :=
  ((TopPair.singularChainComplexFunctor C).obj R).map (stratumPairAlongToStratumPair K p (hp s))

variable (σ) in
theorem stratumChainsAlongToStratumChains_def (R : C) (s : S) :
    stratumChainsAlongToStratumChains σ p hp R s =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairAlongToStratumPair K p (hp s)) :=
  (rfl)

/-- Where `K s = {p}`, the map of the chains along `K` of `s` to its chains at `p` is an
isomorphism. -/
theorem isIso_stratumChainsAlongToStratumChains (R : C) {s : S} (hKs : K s = {p}) :
    IsIso (stratumChainsAlongToStratumChains σ p hp R s) := by
  have := isIso_stratumPairAlongToStratumPair (σ := σ) K p (hp s) hKs
  rw [stratumChainsAlongToStratumChains_def]
  infer_instance

/-- The maps of the chains along `K` to the chains at `p` commute with the stratum maps. -/
@[reassoc]
theorem stratumChainsAlongToStratumChains_comp_stratumChainsMap {s t : S} (hst : s < t)
    (hdim : dim t = dim s + 1) :
    stratumChainsAlongToStratumChains σ p hp (L.line s) s ≫ stratumChainsMap p L hst hdim =
      stratumChainsAlongMap L hst hdim (hK hst) ≫
        stratumChainsAlongToStratumChains σ p hp (L.line t) t := by
  rw [stratumChainsAlongToStratumChains_def, stratumChainsMap_def, map_comp_stratumChainsToPair,
    stratumChainsAlongMap_def, stratumChainsAlongToStratumChains_def,
    stratumChainsAlongToPair_comp_map, stratumPairAlongToStratumPair_comp_stratumPairMap]

/-- The map of columns from the double complex along `K` to the double complex at `p`: on the
chains along `K` of each stratum, `stratumChainsAlongToStratumChains`. -/
def stratifiedChainsAlongColumnToColumn [Finite S] (i : ℕ) :
    stratifiedChainsAlongColumn K L d i ⟶ stratifiedChainsColumn p L d i :=
  biproduct.map fun s ↦ stratumChainsAlongToStratumChains σ p hp (L.line s.val) s.val

/-- On the chains along `K` of a stratum `s`, `stratifiedChainsAlongColumnToColumn` is
`stratumChainsAlongToStratumChains` into the summand of `s`. -/
@[reassoc (attr := simp)]
theorem ι_stratifiedChainsAlongColumnToColumn [Finite S] (i : ℕ) (s : {s : S // dim s = d - i}) :
    biproduct.ι _ s ≫ stratifiedChainsAlongColumnToColumn L d p hp i =
      stratumChainsAlongToStratumChains σ p hp (L.line s.val) s.val ≫
        biproduct.ι (fun s : {s : S // dim s = d - i} ↦ stratumChains C σ p (L.line s.val) s.val)
          s := by
  rw [stratifiedChainsAlongColumnToColumn, biproduct.ι_map]

/-- The maps of columns commute with the first differentials. -/
@[reassoc]
theorem stratifiedChainsAlongColumnToColumn_comp_stratifiedChainsColumnD [Finite S] (i : ℕ) :
    stratifiedChainsAlongColumnToColumn L d p hp (i + 1) ≫ stratifiedChainsColumnD p L d i =
      stratifiedChainsAlongColumnD L d hK i ≫ stratifiedChainsAlongColumnToColumn L d p hp i := by
  refine biproduct.hom_ext' _ _ fun s ↦ biproduct.hom_ext _ _ fun t ↦ ?_
  simp only [Category.assoc]
  rw [ι_stratifiedChainsAlongColumnToColumn_assoc, stratifiedChainsAlongColumnToColumn,
    biproduct.map_π]
  by_cases hst : s.val < t.val
  · rw [ι_stratifiedChainsColumnD_π_of_lt p L d i s t hst,
      ι_stratifiedChainsAlongColumnD_π_of_lt_assoc L d hK i s t hst,
      stratumChainsAlongToStratumChains_comp_stratumChainsMap L hK p hp]
  · rw [ι_stratifiedChainsColumnD_π_of_not_lt p L d i s t hst,
      ι_stratifiedChainsAlongColumnD_π_of_not_lt_assoc L d hK i s t hst, comp_zero, zero_comp]

variable [Finite S] (h : TauCeti.IsCellLike σ dim)

/-- The morphism of double complexes from the double complex along `K` to the double complex at
`p` (`stratifiedChainsDoubleComplex`), for a family `K` whose sets all contain `p`: on each
summand, the map of relative chains of the inclusion of pairs
`(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ {p})`. -/
def stratifiedChainsAlongDoubleComplexHom :
    stratifiedChainsAlongDoubleComplex L d hK h ⟶ stratifiedChainsDoubleComplex p L d h :=
  ChainComplex.ofHom
    (fun i ↦ (stratifiedChainsAlongDoubleComplexXIso L d hK h i).hom ≫
      stratifiedChainsAlongColumnToColumn L d p hp i ≫
        (stratifiedChainsDoubleComplexXIso p L d h i).inv)
    fun i ↦ by
      rw [stratifiedChainsDoubleComplex_d, stratifiedChainsAlongDoubleComplex_d, Category.assoc,
        Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc, stratifiedChainsAlongColumnToColumn_comp_stratifiedChainsColumnD_assoc
          L d hK p hp]

/-- The column of index `i` of `stratifiedChainsAlongDoubleComplexHom` is
`stratifiedChainsAlongColumnToColumn`. -/
theorem stratifiedChainsAlongDoubleComplexHom_f (i : ℕ) :
    (stratifiedChainsAlongDoubleComplexHom L d hK p hp h).f i =
      (stratifiedChainsAlongDoubleComplexXIso L d hK h i).hom ≫
        stratifiedChainsAlongColumnToColumn L d p hp i ≫
          (stratifiedChainsDoubleComplexXIso p L d h i).inv :=
  (rfl)

/-- The chain map from the stratified chains along `K` to the stratified chains at `p`, for a
family `K` whose sets all contain `p`: the map of total complexes of
`stratifiedChainsAlongDoubleComplexHom`. -/
def stratifiedChainsAlongToStratifiedChains :
    stratifiedChainsAlong L d hK h ⟶ stratifiedChains p L d h :=
  HomologicalComplex₂.total.map (stratifiedChainsAlongDoubleComplexHom L d hK p hp h)
    (ComplexShape.down ℕ)

theorem stratifiedChainsAlongToStratifiedChains_def :
    stratifiedChainsAlongToStratifiedChains L d hK p hp h =
      HomologicalComplex₂.total.map (stratifiedChainsAlongDoubleComplexHom L d hK p hp h)
        (ComplexShape.down ℕ) :=
  (rfl)

/-- On the degree-`j` chains along `K` of a stratum `s` of codimension `i`, the chain map to the
stratified chains at `p` is `stratumChainsAlongToStratumChains` followed by the inclusion of the
chains of `s` at `p`. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongToStratifiedChains_f (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n) :
    stratifiedChainsAlongι L d hK h s i j n hs hn ≫
        (stratifiedChainsAlongToStratifiedChains L d hK p hp h).f n =
      (stratumChainsAlongToStratumChains σ p hp (L.line s) s).f j ≫
        stratifiedChainsι p L d h s i j n hs hn := by
  rw [stratifiedChainsAlongι, stratifiedChainsAlongToStratifiedChains, Category.assoc,
    Category.assoc, HomologicalComplex₂.ιTotal_map, stratifiedChainsAlongDoubleComplexHom_f,
    stratifiedChainsι_def]
  simp only [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id_assoc,
    ι_stratifiedChainsAlongColumnToColumn_assoc]

/-- The chain map from the stratified chains along `K` to the stratified chains at `p` is a
quasi-isomorphism when its map on the chains of each stratum is one. -/
theorem quasiIso_stratifiedChainsAlongToStratifiedChains
    (hq : ∀ s, QuasiIso (stratumChainsAlongToStratumChains σ p hp (L.line s) s)) :
    QuasiIso (stratifiedChainsAlongToStratifiedChains L d hK p hp h) := by
  rw [stratifiedChainsAlongToStratifiedChains_def]
  refine HomologicalComplex₂.quasiIso_total_map_of_columns _ fun i ↦ ?_
  rw [stratifiedChainsAlongDoubleComplexHom_f, stratifiedChainsAlongColumnToColumn]
  have (s : {s : S // dim s = d - i}) :
      QuasiIso (stratumChainsAlongToStratumChains σ p hp (L.line s.val) s.val) := hq s.val
  infer_instance

end ToStratifiedChains

end Abelian

/-! ### The family of the collar segment -/

namespace CollarChartData

variable {p : M} {t : S} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) p E)

open scoped Classical in
/-- For collar data `c` of `M^{<t}` in `M^{≤t}` at `p`, the family of sets that is the collar
segment `c.segment` at `t` and `{p}` at every other stratum. -/
def segmentFamily : S → Set M :=
  Function.update (fun _ ↦ {p}) t c.segment

/-- The family of the collar segment is the collar segment at `t`. -/
@[simp]
theorem segmentFamily_self : c.segmentFamily t = c.segment := by
  classical
  rw [segmentFamily, Function.update_self]

/-- The family of the collar segment is `{p}` away from `t`. -/
theorem segmentFamily_of_ne {s : S} (hs : s ≠ t) : c.segmentFamily s = {p} := by
  classical
  rw [segmentFamily, Function.update_of_ne hs]

/-- Every set of the family of the collar segment contains `p`. -/
theorem mem_segmentFamily (s : S) : p ∈ c.segmentFamily s := by
  by_cases hs : s = t
  · rw [hs, segmentFamily_self]
    exact c.mem_segment
  · rw [c.segmentFamily_of_ne hs]
    exact mem_singleton p

/-- The family of the collar segment shrinks along the strata: for `s < s'`, the closed stratum
`M^{≤s}` meets the set of `s'` only in the set of `s`. So the stratum maps along it are defined. -/
theorem inter_segmentFamily_subset ⦃s s' : S⦄ (hss' : s < s') :
    σ ⁻¹' Iic s ∩ c.segmentFamily s' ⊆ c.segmentFamily s := by
  by_cases hs' : s' = t
  · subst hs'
    rw [segmentFamily_self, c.segmentFamily_of_ne hss'.ne]
    exact c.preimage_Iic_inter_segment_subset hss'.not_ge
  · rw [c.segmentFamily_of_ne hs']
    rintro x ⟨-, rfl⟩
    exact c.mem_segmentFamily s

/-- Away from `t`, the map of the chains along the family of the collar segment to the chains at
`p` is an isomorphism: there both are the chains of `(M^{≤s}, M^{≤s} \ {p})`. -/
theorem isIso_stratumChainsAlongToStratumChains_segmentFamily [HasCoproducts.{w} C] [Abelian C]
    (R : C) {s : S} (hs : s ≠ t) :
    IsIso (stratumChainsAlongToStratumChains σ p c.mem_segmentFamily R s) :=
  isIso_stratumChainsAlongToStratumChains p c.mem_segmentFamily R (c.segmentFamily_of_ne hs)


section QuasiIso

variable [HasCoproducts.{w} C] [Abelian C] [T2Space M]

/-- In a Hausdorff space, the chains along the family of the collar segment of the stratum `t`
are acyclic: they are the relative chains of `(Y, Y \ c.segment)` for `Y = M^{≤t}`, whose
homology is the local homology of `Y` along the collar segment, which vanishes
(`TauCeti.IsCollar.isZero_localHomology_collarSegment`). -/
theorem acyclic_stratumChainsAlong_segmentFamily_self (R : C) :
    (stratumChainsAlong C σ c.segmentFamily R t).Acyclic := fun j ↦ by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  let A : Set (TopCat.of M) := σ ⁻¹' Iic t
  let e₂ : TopPair.ofSubset (X := TopCat.of A) (Subtype.val ⁻¹' (A ∩ (c.segmentFamily t)ᶜ)) ≅
      stratumPairAlong σ c.segmentFamily t :=
    TopPair.ofSubsetPreimageValIso _
  let e₁ : TopPair.ofSubset ((TauCeti.IsCollar.collarSegment c.collar c.base)ᶜ :
      Set (TopCat.of A)) ≅ TopPair.ofSubset (X := TopCat.of A)
        (Subtype.val ⁻¹' (A ∩ (c.segmentFamily t)ᶜ)) :=
    TopPair.ofSubsetIso (Homeomorph.refl _) fun x ↦ by
      rw [mem_compl_iff, ← c.preimage_val_segment]
      simp [A, segmentFamily_self]
  exact (TauCeti.IsCollar.isZero_localHomology_collarSegment c.isCollar c.base R j).of_iso
    ((HomologicalComplex.homologyMapIso
        (((TopPair.singularChainComplexFunctor C).obj R).mapIso (e₁ ≪≫ e₂)) j).symm ≪≫
      TopPair.singularChainComplexFunctorHomologyIso _ R j)

/-- For `σ p < t` in a Hausdorff space, the map of the chains along the family of the collar
segment to the chains at `p` is a quasi-isomorphism on every stratum: an isomorphism away from
`t` (`CollarChartData.isIso_stratumChainsAlongToStratumChains_segmentFamily`), and a map between
acyclic complexes at `t`. -/
theorem quasiIso_stratumChainsAlongToStratumChains_segmentFamily
    (h : TauCeti.IsCellLike σ dim) (hpt : σ p < t) (R : C) (s : S) :
    QuasiIso (stratumChainsAlongToStratumChains σ p c.mem_segmentFamily R s) := by
  by_cases hs : s = t
  · subst hs
    exact HomologicalComplex.quasiIso_of_acyclic _
      (c.acyclic_stratumChainsAlong_segmentFamily_self R) (acyclic_stratumChains_of_lt h hpt R)
  · have := c.isIso_stratumChainsAlongToStratumChains_segmentFamily R hs
    infer_instance

/-- For `σ p < t` in a Hausdorff space, the chain map from the stratified chains along the family
of the collar segment to the stratified chains at `p` is a quasi-isomorphism. -/
theorem quasiIso_stratifiedChainsAlongToStratifiedChains_segmentFamily [Finite S]
    (L : StratumLines σ dim C) (d : ℤ) (h : TauCeti.IsCellLike σ dim) (hpt : σ p < t) :
    QuasiIso (stratifiedChainsAlongToStratifiedChains L d c.inter_segmentFamily_subset p
      c.mem_segmentFamily h) :=
  quasiIso_stratifiedChainsAlongToStratifiedChains L d _ p _ h fun s ↦
    c.quasiIso_stratumChainsAlongToStratumChains_segmentFamily h hpt _ s

end QuasiIso

end CollarChartData

end SymplecticGeometry

end
