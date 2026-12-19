/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.TotalComplex
public import SymplecticGeometry.Algebra.Homology.TotalComplex.HomotopyCofiber
public import SymplecticGeometry.Topology.Stratification.CellLike
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
import SymplecticGeometry.Algebra.Homology.TotalComplex.Biproduct
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.Topology.Stratification.Dimension

/-!
# Stratified relative chains at a point

Let `M` be a space with a cell-like stratification `σ : M → S` by a finite poset, with dimension
function `dim : S → ℤ` (`TauCeti.IsCellLike`), and let `p : M`. This file builds the stratified
relative singular chains of `(M, M \ {p})` of Pardon's Example 6.2.1 as the total complex of a
double complex, and, at a point off the boundary of a manifold, their map to the relative singular
chains of `(M, M \ {p})`, and at a point of the boundary, their map to the homotopy cofiber of
the map of relative chains `C(B, B \ {p}) ⟶ C(M, M \ {p})`.

* `SymplecticGeometry.StratumLines σ dim C`: a coefficient object `line s` of a preadditive
  category for each stratum, with isomorphisms `line s ≅ line t` (the coboundaries) for `s < t`
  and `dim t = dim s + 1`. The hypothesis on them (`coboundary_comp_coboundary`) is that for
  `s < u` with `dim u = dim s + 2`, the stratum of `s` nonempty, and two distinct strata
  `t ≠ t'` in between, the composites through `t` and through `t'` differ by the sign `-1`.
  Nothing is asked when the stratum of `s` is empty: a cell-like stratification constrains
  nothing there, and may then have any number of strata in between. For the orientation lines
  of an implicit atlas, this is derived later from the orientation data; here it is a datum.
* `SymplecticGeometry.stratumPair σ p s`: the pair `(M^{≤s}, M^{≤s} \ {p})`, and
  `SymplecticGeometry.stratumChains`: its relative singular chains with coefficients in
  `line s`, Tau Ceti's `TopPair.singularChainComplexFunctor`. For `ℤ`-modules these are the
  chains with integer coefficients tensored with the line.
* `SymplecticGeometry.stratumChainsMap`: for `s < t` with `dim t = dim s + 1`, the map induced by
  the inclusion `M^{≤s} ⊆ M^{≤t}` and the coboundary. The composite of two of them through a
  stratum of dimension `dim s + 1` depends only on the two ends and the composite of the
  coboundaries (`SymplecticGeometry.stratumChainsMap_comp_stratumChainsMap`).
* `SymplecticGeometry.stratumChainsToPair`: the map from the chains of a stratum to the relative
  chains of a pair `P`, given by a map of pairs `(M^{≤s}, M^{≤s} \ {p}) ⟶ P` and a morphism of
  coefficients.
* `SymplecticGeometry.stratumChainsIsoOfForallLE`: when every point lies in the closed stratum of
  `t`, the chains of that closed stratum relative to the complement of `p` are the relative
  chains of `(M, M \ {p})`, through Tau Ceti's `TopCat.isIso_restrictPreimagePairMap`.
* `SymplecticGeometry.stratifiedChainsDoubleComplex p L d h`: the double complex whose column
  of index `i : ℕ` is the sum over the strata of codimension `i` (that is, `dim s = d - i`) of
  their chains, with the stratum maps as first differential. Its square vanishes
  (`SymplecticGeometry.stratifiedChainsColumnD_comp_stratifiedChainsColumnD`): through the
  diamond property of cell-like stratifications (`TauCeti.IsCellLike.ncard_Ioo_eq_two`) exactly
  two strata lie between two strata of codimension two when the lower stratum is nonempty, and
  their contributions cancel by the sign hypothesis; when the lower stratum is empty, so is its
  closed stratum (`TauCeti.IsCellLike.preimage_Iic_eq_empty_iff`), and its relative chains vanish.
* `SymplecticGeometry.stratifiedChains`: the total complex, with Mathlib's signs
  (`HomologicalComplex₂.total`). Its degree `n` is the sum of the pieces of the strata `s` of
  codimension `i` in degree `j` with `i + j = n` (`SymplecticGeometry.stratifiedChainsι` and
  `SymplecticGeometry.stratifiedChains_hom_ext`), and its differential is given on each piece by
  `SymplecticGeometry.stratifiedChainsι_D₁` and `SymplecticGeometry.stratifiedChainsι_D₂`.
* `SymplecticGeometry.stratifiedChainsToPointCompl`: when `M` is a manifold with boundary
  `(univ, B)` of dimension `d` (`TauCeti.IsManifoldBoundaryPair`) and `p ∉ B`, the chain map
  to the relative chains of the pair `TopPair.ofSubset {p}ᶜ`, that is `(M, M \ {p})`, with
  coefficients in `R` that Pardon's proof of Proposition 6.2.3 uses at a point. This is the
  pair of Tau Ceti's local homology `TauCeti.localHomology`. The map is given by
  morphisms `e t : L.line t ⟶ R` for the strata `t` of codimension `0`: on their chains it is
  `e t` on the coefficients followed by the map of the inclusion of pairs into `(M, M \ {p})`,
  Tau Ceti's `TopCat.restrictPreimagePairMap` (`SymplecticGeometry.stratumChainsToPair`;
  `SymplecticGeometry.stratifiedChainsι_stratifiedChainsToPointCompl_f_zero`), and on the
  chains of the other strata it is zero
  (`SymplecticGeometry.stratifiedChainsι_stratifiedChainsToPointCompl_f_succ`). It is Tau
  Ceti's `HomologicalComplex₂.totalAugmentation` of the map from the column `0`. The morphisms
  `e t` are asked to satisfy a sign condition like `StratumLines.coboundary_comp_coboundary`
  (`SymplecticGeometry.StratumLines.IsTopSignCompatible`): for a nonempty stratum `s` of
  dimension `d - 1` whose closed stratum contains `p`, and distinct strata `t ≠ t'` above it, the
  coboundary of `s` followed by `e t` is minus the one followed by `e t'`. The map commutes
  with the differentials because the strata of dimension `d - 1` contribute nothing
  (`SymplecticGeometry.stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl`).
  If `p` is not in the closed stratum of such a stratum `s`, its chains vanish. Otherwise
  exactly two strata lie above `s` (`TauCeti.IsCellLike.ncard_Ioi_eq_two_of_le`), both of
  dimension `d` (`TauCeti.IsCellLike.dim_eq_of_le_of_lt`), and their terms cancel by the sign
  condition. For an implicit atlas, the lines of the top strata are identified with the
  coefficients only locally, through locally constant signs. At the single point `p` the
  identification is one morphism per stratum, given as data, and the sign condition concerns
  only the strata whose closed stratum contains `p`, so it can be met by identifications that
  exist only near `p`, as on a non-orientable manifold.
* `SymplecticGeometry.stratifiedChainsToHomotopyCofiber`: for a manifold with boundary
  `(univ, B)` of dimension `d` and any `p`, meant for `p ∈ B`, the chain map to Mathlib's
  `HomologicalComplex.homotopyCofiber` of the map of relative chains
  `SymplecticGeometry.boundaryPointChainsMap : C(B, B \ {p}) ⟶ C(M, M \ {p})` with coefficients
  in `R`. Mathlib's `CochainComplex.mappingCone` is for complexes indexed by `ℤ`; the homotopy
  cofiber is its analogue for `ChainComplex C ℕ`. The boundary faces, the strata of Pardon's `∂S`
  of dimension `d - 1`, are the strata of dimension `d - 1` with a point in `B`; their closed
  strata lie in `B` (`TauCeti.IsCellLike.preimage_Iic_subset_of_exists_mem`). The map is given
  by morphisms `e t : L.line t ⟶ R` for the strata of codimension `0`, into the summand
  `C(M, M \ {p})` as at an interior point, and `f s : L.line s ⟶ R` for the strata of dimension
  `d - 1`, used on the boundary faces only: on their chains it is `f s` followed by the map of
  pairs `(M^{≤s}, M^{≤s} \ {p}) ⟶ (B, B \ {p})` (`SymplecticGeometry.stratumChainsToPair` along
  `SymplecticGeometry.stratumPairToBoundary`), into the summand `C(B, B \ {p})` one degree up.
  On the other pieces it is zero. It is built from the first two columns by
  `HomologicalComplex₂.totalToHomotopyCofiber`. Three conditions at `p` make it a chain map:
  `StratumLines.IsTopSignCompatible`, for the strata of dimension `d - 1` off `B`, where the
  argument of the interior case applies
  (`SymplecticGeometry.ι_stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl`);
  `StratumLines.IsBoundaryFaceCompatible`, that on a boundary face `s` below a top stratum `t` the
  coboundary followed by `e t` is `f s`, since exactly one stratum lies above `s`
  (`TauCeti.IsCellLikeOn.ncard_Ioi_eq_one`); and `StratumLines.IsBoundarySignCompatible`, that the
  two boundary faces above a stratum of codimension two with a point in `B`
  (`TauCeti.IsCellLike.ncard_setOfPred_lt_dim_add_one_eq_mem_eq_two`) contribute opposite terms.
  Like the sign condition of the interior case, these concern only strata whose closed stratum
  contains `p`.

Strata of dimension larger than `d` appear in no column. For a manifold of dimension `d` those
strata are empty (Pardon, Lemma 6.1.5, `TauCeti.IsCellLikeOn.dim_le_of_isManifoldBoundaryPair`).

## Signs

On the piece of a stratum `s` of codimension `i = d - dim s`, the differential of the total
complex is the sum of the stratum maps, with no sign, and of `(-1) ^ i` times the boundary of
relative chains (`SymplecticGeometry.stratifiedChainsι_D₂`). Pardon gives the line of `s` the
parity `d - dim s` and makes the coboundaries odd. With the line written to the left of the
chains, `o_s ⊗ C_*`, the Koszul rule gives exactly these signs: the odd coboundary meets nothing
before it, and the boundary of chains passes the line, of parity `i`. With the line written to
the right, `C_* ⊗ o_s`, as the plan writes its lines, the Koszul isomorphism
`c ⊗ o ↦ (-1) ^ (i * j) o ⊗ c`, for `c` of degree `j`, identifies that complex with this one.

The homotopy cofiber of `φ : F ⟶ G` has `F_{n-1} ⊕ G_n` in degree `n`, and its differential is
`-d_F + φ` on the summand of `F` and `d_G` on that of `G` (Mathlib's
`HomologicalComplex.homotopyCofiber.inlX_d` and `HomologicalComplex.homotopyCofiber.inrX_d`).
On the piece of a boundary face, of codimension `1`, the differential of the total complex is
the stratum map to the top stratum minus the boundary of chains. So the components of the
boundary faces, which commute with the boundary of chains, match the `-d_F` of the cone with no
sign, and the condition `StratumLines.IsBoundaryFaceCompatible` asks for an equality without a
sign. With a convention whose map term is `-φ`, the condition would carry the sign `-1` instead.

In his cohomological grading, Pardon writes the cone of `φ` as `[F → G^{•-1}]`, the total
complex of the two-column complex (Appendix A, the conventions on complexes and signs). He
gives no formula for its differential, only the Koszul rule, with differentials odd and chain
maps even. His map of Definition 6.2.2 from the stratified complex to the cone
`[C(∂X) → C(X rel ∂)]` has no sign on either summand: it is the sum of the pieces of the
boundary faces and the sum of those of the top strata, as here. Any sign is carried by the
identification of the line of a boundary face with the coefficients, which he uses without
writing it out. He ties it to the orientation line of the normal direction to the boundary (his
remark on orientations after the exact sequence of the pair `(X, ∂X)` in Section 4), and he
states that the map is a chain map without displaying the signs. Here that identification is
the datum `f s`, and `StratumLines.IsBoundaryFaceCompatible` determines it from `e t` for
Mathlib's convention. With a cone whose map term is `-φ`, each `f s` would be replaced by
`-f s` and nothing else would change. So the two conventions differ only in the data `f s`,
which the hypotheses fix, and not in the form of the map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1, Definition 6.2.2,
  Proposition 6.2.3 and Appendix A][Pardon2016]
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

variable {S : Type} [PartialOrder S] (dim : S → ℤ) (C : Type u) [Category.{v} C]
  {M : Type w} [TopologicalSpace M] (σ : M → S) (p : M)

/-- The pair `(M^{≤s}, M^{≤s} \ {p})` of the closed stratum of `s` and its complement of `p`. -/
abbrev stratumPair (s : S) : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of M)
    (inter_subset_left : σ ⁻¹' Iic s ∩ {p}ᶜ ⊆ σ ⁻¹' Iic s)

/-- The inclusion of pairs `(M^{≤s}, M^{≤s} \ {p}) ⟶ (M^{≤t}, M^{≤t} \ {p})` for `s ≤ t`. -/
def stratumPairMap {s t : S} (hst : s ≤ t) : stratumPair σ p s ⟶ stratumPair σ p t :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (preimage_mono (Iic_subset_Iic.2 hst)))
    fun _ hx ↦ inter_subset_inter_left _ (preimage_mono (Iic_subset_Iic.2 hst)) hx

theorem stratumPairMap_def {s t : S} (hst : s ≤ t) :
    stratumPairMap σ p hst =
      TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (preimage_mono (Iic_subset_Iic.2 hst)))
        fun _ hx ↦ inter_subset_inter_left _ (preimage_mono (Iic_subset_Iic.2 hst)) hx :=
  (rfl)

/-- The inclusions of pairs of closed strata compose. -/
@[reassoc (attr := simp)]
theorem stratumPairMap_comp_stratumPairMap {s t u : S} (hst : s ≤ t) (htu : t ≤ u) :
    stratumPairMap σ p hst ≫ stratumPairMap σ p htu = stratumPairMap σ p (hst.trans htu) := by
  rw [stratumPairMap, stratumPairMap, stratumPairMap, ← TopPair.ofInclusionMap_comp]
  simp only [ContinuousMap.inclusion_comp_inclusion]

/-- The inclusion of pairs of closed strata for `s ≤ t`, followed by the inclusion of the pair of
`t` into `(M, M \ {p})`, is the inclusion of the pair of `s` into `(M, M \ {p})`. -/
@[reassoc (attr := simp)]
theorem stratumPairMap_comp_restrictPreimagePairMap {s t : S} (hst : s ≤ t) :
    stratumPairMap σ p hst ≫
        TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic t) =
      TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic s) := by
  rw [stratumPairMap_def,
    TopCat.ofInclusionMap_inclusion_comp_restrictPreimagePairMap _ _ (Iic_subset_Iic.2 hst)]

section Preadditive

variable [HasCoproducts.{w} C] [Preadditive C]

/-- The relative singular chains of `(M^{≤s}, M^{≤s} \ {p})` with coefficients in `R`. -/
abbrev stratumChains (R : C) (s : S) : ChainComplex C ℕ :=
  ((TopPair.singularChainComplexFunctor C).obj R).obj (stratumPair σ p s)

variable {σ dim C} (L : StratumLines σ dim C)

/-- The map from the chains of a stratum `s` with coefficients in `X` to the relative chains of a
pair `P` with coefficients in `R` given by a map of pairs `g : (M^{≤s}, M^{≤s} \ {p}) ⟶ P` and a
morphism `f : X ⟶ R` of coefficients. -/
def stratumChainsToPair {s : S} {P : TopPair.{w}} (g : stratumPair σ p s ⟶ P) {X R : C}
    (f : X ⟶ R) :
    stratumChains C σ p X s ⟶ ((TopPair.singularChainComplexFunctor C).obj R).obj P :=
  ((TopPair.singularChainComplexFunctor C).map f).app _ ≫
    ((TopPair.singularChainComplexFunctor C).obj R).map g

theorem stratumChainsToPair_def {s : S} {P : TopPair.{w}} (g : stratumPair σ p s ⟶ P) {X R : C}
    (f : X ⟶ R) :
    stratumChainsToPair p g f =
      ((TopPair.singularChainComplexFunctor C).map f).app _ ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map g :=
  (rfl)

/-- The map from the chains of a stratum given by the zero morphism of coefficients is zero. -/
@[simp]
theorem stratumChainsToPair_zero {s : S} {P : TopPair.{w}} (g : stratumPair σ p s ⟶ P)
    (X R : C) : stratumChainsToPair p g (0 : X ⟶ R) = 0 := by
  simp [stratumChainsToPair]

/-- The map from the chains of a stratum is additive in the morphism of coefficients. -/
theorem stratumChainsToPair_add {s : S} {P : TopPair.{w}} (g : stratumPair σ p s ⟶ P) {X R : C}
    (f f' : X ⟶ R) :
    stratumChainsToPair p g (f + f') = stratumChainsToPair p g f + stratumChainsToPair p g f' := by
  simp [stratumChainsToPair, Preadditive.add_comp]

/-- The map from the chains of a stratum along `g`, followed by the map of relative chains of a
map of pairs `g'`, is the map along `g ≫ g'`. -/
@[reassoc]
theorem stratumChainsToPair_comp_map {s : S} {P P' : TopPair.{w}} (g : stratumPair σ p s ⟶ P)
    (g' : P ⟶ P') {X R : C} (f : X ⟶ R) :
    stratumChainsToPair p g f ≫ ((TopPair.singularChainComplexFunctor C).obj R).map g' =
      stratumChainsToPair p (g ≫ g') f := by
  rw [stratumChainsToPair, stratumChainsToPair, Category.assoc, Functor.map_comp]

/-- The map from the chains of `s` to those of `t`, for `s < t` with `dim t = dim s + 1`: the
coboundary on the coefficients, followed by the map induced by the inclusion `M^{≤s} ⊆ M^{≤t}`. -/
def stratumChainsMap {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumChains C σ p (L.line s) s ⟶ stratumChains C σ p (L.line t) t :=
  stratumChainsToPair p (stratumPairMap σ p hst.le) (L.coboundary hst hdim).hom

theorem stratumChainsMap_def {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumChainsMap p L hst hdim =
      stratumChainsToPair p (stratumPairMap σ p hst.le) (L.coboundary hst hdim).hom :=
  (rfl)

/-- A stratum map followed by the map from the chains of the upper stratum along `g` is the map
from the chains of the lower stratum along the inclusion of pairs followed by `g`, with the
coboundary composed into the coefficients. -/
@[reassoc]
theorem stratumChainsMap_comp_stratumChainsToPair {s t : S} (hst : s < t)
    (hdim : dim t = dim s + 1) {P : TopPair.{w}} (g : stratumPair σ p t ⟶ P) {R : C}
    (f : L.line t ⟶ R) :
    stratumChainsMap p L hst hdim ≫ stratumChainsToPair p g f =
      stratumChainsToPair p (stratumPairMap σ p hst.le ≫ g) ((L.coboundary hst hdim).hom ≫ f) := by
  simp only [stratumChainsMap, stratumChainsToPair, Category.assoc, Functor.map_comp,
    NatTrans.comp_app]
  rw [((TopPair.singularChainComplexFunctor C).map f).naturality_assoc]

/-- When every point lies in the closed stratum of `t`, the relative chains of
`(M^{≤t}, M^{≤t} \ {p})` with coefficients in `R` are those of `(M, M \ {p})`: the inclusion of
pairs is an isomorphism. -/
def stratumChainsIsoOfForallLE {t : S} (ht : ∀ x, σ x ≤ t) (R : C) :
    stratumChains C σ p R t ≅
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of M))) :=
  have := TopCat.isIso_restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (S := Iic t) ht
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso
    (asIso (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic t)))

theorem stratumChainsIsoOfForallLE_hom {t : S} (ht : ∀ x, σ x ≤ t) (R : C) :
    (stratumChainsIsoOfForallLE p ht R).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic t)) :=
  (rfl)

/-- A stratum map into the chains of `t`, followed by `stratumChainsIsoOfForallLE`, is the map
from the chains of the lower stratum along the inclusion of pairs into `(M, M \ {p})`, with the
coboundary on the coefficients. -/
@[reassoc]
theorem stratumChainsMap_comp_stratumChainsIsoOfForallLE_hom {s t : S} (ht : ∀ x, σ x ≤ t)
    (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumChainsMap p L hst hdim ≫ (stratumChainsIsoOfForallLE p ht (L.line t)).hom =
      stratumChainsToPair p
        (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic s))
        (L.coboundary hst hdim).hom := by
  rw [stratumChainsMap_def, stratumChainsIsoOfForallLE_hom, stratumChainsToPair_comp_map,
    stratumPairMap_comp_restrictPreimagePairMap]

/-- The composite of two stratum maps is the map induced by the inclusion `M^{≤s} ⊆ M^{≤u}` and
the composite of the coboundaries. -/
@[reassoc]
theorem stratumChainsMap_comp_stratumChainsMap {s t u : S} (hst : s < t) (htu : t < u)
    (hs : dim t = dim s + 1) (hu : dim u = dim t + 1) :
    stratumChainsMap p L hst hs ≫ stratumChainsMap p L htu hu =
      stratumChainsToPair p (stratumPairMap σ p (hst.trans htu).le)
        ((L.coboundary hst hs).hom ≫ (L.coboundary htu hu).hom) := by
  rw [stratumChainsMap_def p L htu hu, stratumChainsMap_comp_stratumChainsToPair,
    stratumPairMap_comp_stratumPairMap]

variable {p} in
/-- The relative chains of `(M^{≤t}, M^{≤t} \ {p})` vanish when `p` does not lie in the closed
stratum of `t`. -/
theorem isZero_stratumChains_of_not_le {t : S} (ht : ¬σ p ≤ t) (X : C) :
    IsZero (stratumChains C σ p X t) := by
  dsimp only [stratumChains]
  rw [TopPair.singularChainComplexFunctor_obj_obj]
  refine TopPair.isZero_singularChainComplex_of_surjective_map _ _ fun x ↦ ⟨⟨x.val, ?_⟩, rfl⟩
  exact ⟨x.property, fun hx ↦ ht (mem_singleton_iff.1 hx ▸ x.property)⟩

variable {p} in
/-- The chains of an empty stratum of a cell-like stratification vanish, since its closed
stratum is empty. -/
theorem isZero_stratumChains (h : TauCeti.IsCellLike σ dim) {s : S} (hs : σ ⁻¹' {s} = ∅)
    (R : C) : IsZero (stratumChains C σ p R s) :=
  isZero_stratumChains_of_not_le
    (fun hps ↦ (h.preimage_Iic_eq_empty_iff.2 hs).subset (mem_preimage.2 hps)) R

end Preadditive

section Abelian

variable {σ dim C} [HasCoproducts.{w} C] [Abelian C] (L : StratumLines σ dim C) (d : ℤ)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The column of index `i` of the double complex: the sum over the strata of codimension `i`,
those with `dim s = d - i`, of their chains with coefficients in their lines. -/
abbrev stratifiedChainsColumn [Finite S] (i : ℕ) : ChainComplex C ℕ :=
  ⨁ fun s : {s : S // dim s = d - i} ↦ stratumChains C σ p (L.line s.val) s.val

/-- The first differential of the double complex, from the column of codimension `i + 1` to that
of codimension `i`: the matrix of the stratum maps. -/
def stratifiedChainsColumnD [Finite S] (i : ℕ) :
    stratifiedChainsColumn p L d (i + 1) ⟶ stratifiedChainsColumn p L d i :=
  open scoped Classical in
  biproduct.matrix fun (s : {s : S // dim s = d - ↑(i + 1)}) (t : {t : S // dim t = d - ↑i}) ↦
    if hst : s.val < t.val then
      stratumChainsMap p L hst (by have := s.property; have := t.property; push_cast at *; omega)
    else 0

/-- The component of the first differential from the chains of `s` to those of `t > s` is the
stratum map. -/
@[reassoc]
theorem ι_stratifiedChainsColumnD_π_of_lt [Finite S] (i : ℕ)
    (s : {s : S // dim s = d - ↑(i + 1)}) (t : {s : S // dim s = d - i}) (hst : s.val < t.val) :
    biproduct.ι _ s ≫ stratifiedChainsColumnD p L d i ≫ biproduct.π _ t =
      stratumChainsMap p L hst
        (by have := s.property; have := t.property; push_cast at *; omega) := by
  rw [stratifiedChainsColumnD, biproduct.matrix_π, biproduct.ι_desc]
  simp only [hst, ↓reduceDIte]

/-- The component of the first differential from the chains of `s` to those of `t` vanishes
unless `s < t`. -/
@[reassoc]
theorem ι_stratifiedChainsColumnD_π_of_not_lt [Finite S] (i : ℕ)
    (s : {s : S // dim s = d - ↑(i + 1)}) (t : {s : S // dim s = d - i})
    (hst : ¬s.val < t.val) :
    biproduct.ι _ s ≫ stratifiedChainsColumnD p L d i ≫ biproduct.π _ t = 0 := by
  rw [stratifiedChainsColumnD, biproduct.matrix_π, biproduct.ι_desc]
  simp only [hst, ↓reduceDIte]

/-- The first differential of the double complex squares to zero. -/
theorem stratifiedChainsColumnD_comp_stratifiedChainsColumnD [Finite S]
    (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    stratifiedChainsColumnD p L d (i + 1) ≫ stratifiedChainsColumnD p L d i = 0 := by
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun s ↦ biproduct.hom_ext _ _ fun u ↦ ?_
  rw [comp_zero, zero_comp, ← Category.id_comp (stratifiedChainsColumnD p L d i),
    ← biproduct.total]
  have hι (k : ℕ) (s : {s : S // dim s = d - ↑(k + 1)}) (t : {t : S // dim t = d - ↑k})
      {Z : ChainComplex C ℕ} (g : stratumChains C σ p (L.line t.val) t.val ⟶ Z) :
      biproduct.ι _ s ≫ stratifiedChainsColumnD p L d k ≫ biproduct.π _ t ≫ g =
        (if hst : s.val < t.val then stratumChainsMap p L hst
          (by have := s.property; have := t.property; push_cast at *; omega) else 0) ≫ g := by
    split_ifs with hst
    · exact ι_stratifiedChainsColumnD_π_of_lt_assoc p L d k s t hst g
    · rw [ι_stratifiedChainsColumnD_π_of_not_lt_assoc p L d k s t hst g, zero_comp]
  have hι₀ (k : ℕ) (s : {s : S // dim s = d - ↑(k + 1)}) (t : {t : S // dim t = d - ↑k}) :
      biproduct.ι _ s ≫ stratifiedChainsColumnD p L d k ≫ biproduct.π _ t =
        if hst : s.val < t.val then stratumChainsMap p L hst
          (by have := s.property; have := t.property; push_cast at *; omega) else 0 := by
    simpa only [Category.comp_id] using hι k s t (𝟙 _)
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, hι, hι₀]
  -- If the stratum of `s` is empty, its chains vanish.
  by_cases hs0 : σ ⁻¹' {s.val} = ∅
  · exact (isZero_stratumChains h hs0 _).eq_of_src _ _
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
  rw [Fintype.sum_eq_add a' b' (fun e ↦ hab (congrArg Subtype.val e)) fun t ht ↦ ?_]
  · rw [hx] at hdim
    simp only [a', b', ha.1, ha.2, hb.1, hb.2, ↓reduceDIte]
    rw [stratumChainsMap_comp_stratumChainsMap, stratumChainsMap_comp_stratumChainsMap,
      ← stratumChainsToPair_add,
      L.coboundary_comp_coboundary ⟨x, hx⟩ ha.1 ha.2 hb.1 hb.2 hab, neg_add_cancel,
      stratumChainsToPair_zero]
    all_goals omega
  · have htIoo : t.val ∉ Ioo s.val u.val := by
      rw [hIoo]
      rintro (e | e)
      · exact ht.1 (Subtype.ext e)
      · exact ht.2 (Subtype.ext e)
    split_ifs with h₁ h₂
    · exact absurd ⟨h₁, h₂⟩ htIoo
    all_goals simp

/-- For a cell-like stratification with a greatest stratum `t`, the column of index `0` of the
double complex of stratified chains at `p`, of dimension `dim t`, is isomorphic to the relative
chains of the closed stratum of `t`, with coefficients in its line: the other strata of dimension
`dim t` are below `t`, so they are empty or of smaller dimension, and contribute zero. The
isomorphism is the projection to the summand of `t`
(`SymplecticGeometry.stratifiedChainsColumnZeroIsoOfIsTop_hom`). -/
def stratifiedChainsColumnZeroIsoOfIsTop [Finite S] (h : TauCeti.IsCellLike σ dim) {t : S}
    (ht : IsTop t) :
    stratifiedChainsColumn p L (dim t) 0 ≅ stratumChains C σ p (L.line t) t :=
  let s : {s : S // dim s = dim t - ↑(0 : ℕ)} := ⟨t, by simp⟩
  (TauCeti.biproductSubtypeIsoOfIsZero _ (· = s) fun r hr ↦ by
      by_cases h0 : σ ⁻¹' {r.val} = ∅
      · exact isZero_stratumChains h h0 _
      obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 h0
      rw [mem_preimage, mem_singleton_iff] at hx
      have hlt := h.dim_lt_of_lt (hx ▸ lt_of_le_of_ne (ht r.val) fun e ↦ hr (Subtype.ext e))
      have := r.property
      rw [hx] at hlt
      push_cast at this
      omega).symm ≪≫
    biproductUniqueIso (Subtype.restrict (· = s)
      fun r : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦ stratumChains C σ p (L.line r.val) r.val)

/-- The isomorphism `stratifiedChainsColumnZeroIsoOfIsTop` is the projection to the summand of
the greatest stratum. -/
@[simp]
theorem stratifiedChainsColumnZeroIsoOfIsTop_hom [Finite S] (h : TauCeti.IsCellLike σ dim)
    {t : S} (ht : IsTop t) :
    (stratifiedChainsColumnZeroIsoOfIsTop p L h ht).hom =
      biproduct.π (fun s : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦
        stratumChains C σ p (L.line s.val) s.val) ⟨t, by simp⟩ := by
  simp [stratifiedChainsColumnZeroIsoOfIsTop]

/-- The inverse of `stratifiedChainsColumnZeroIsoOfIsTop` is the inclusion of the summand of the
greatest stratum. -/
@[simp]
theorem stratifiedChainsColumnZeroIsoOfIsTop_inv [Finite S] (h : TauCeti.IsCellLike σ dim)
    {t : S} (ht : IsTop t) :
    (stratifiedChainsColumnZeroIsoOfIsTop p L h ht).inv =
      biproduct.ι (fun s : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦
        stratumChains C σ p (L.line s.val) s.val) ⟨t, by simp⟩ := by
  simp [stratifiedChainsColumnZeroIsoOfIsTop]

section FiniteStrata

variable [Finite S]

/-- The double complex of stratified relative chains at `p`: its column of index `i` is the sum
of the relative chains of the strata of codimension `i`, those with `dim s = d - i`, with
coefficients in their lines, and its first differential is given by the stratum maps. -/
def stratifiedChainsDoubleComplex (h : TauCeti.IsCellLike σ dim) :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (stratifiedChainsColumn p L d) (stratifiedChainsColumnD p L d)
    (stratifiedChainsColumnD_comp_stratifiedChainsColumnD p L d h)

/-- The column of index `i` of `stratifiedChainsDoubleComplex` is `stratifiedChainsColumn`. -/
def stratifiedChainsDoubleComplexXIso (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    (stratifiedChainsDoubleComplex p L d h).X i ≅ stratifiedChainsColumn p L d i :=
  Iso.refl _

/-- The first differential of `stratifiedChainsDoubleComplex` is the matrix of stratum maps
`stratifiedChainsColumnD`. -/
theorem stratifiedChainsDoubleComplex_d (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    (stratifiedChainsDoubleComplex p L d h).d (i + 1) i =
      (stratifiedChainsDoubleComplexXIso p L d h (i + 1)).hom ≫
        stratifiedChainsColumnD p L d i ≫ (stratifiedChainsDoubleComplexXIso p L d h i).inv := by
  -- `stratifiedChainsDoubleComplexXIso` is the identity, so this is `ChainComplex.of_d`.
  exact (ChainComplex.of_d _ _ i).trans (Category.id_comp _).symm |>.trans
    (congrArg _ (Category.comp_id _).symm)

/-- The stratified relative singular chains of `(M, M \ {p})` (Pardon, Example 6.2.1): the total
complex of `stratifiedChainsDoubleComplex`, with Mathlib's signs. -/
abbrev stratifiedChains (h : TauCeti.IsCellLike σ dim) : ChainComplex C ℕ :=
  (stratifiedChainsDoubleComplex p L d h).total (ComplexShape.down ℕ)

/-- The inclusion of the degree-`j` chains of a stratum `s` of codimension `i` into the degree
`n = i + j` of the stratified chains. -/
def stratifiedChainsι (h : TauCeti.IsCellLike σ dim) (s : S) (i j n : ℕ) (hs : dim s = d - i)
    (hn : i + j = n) :
    (stratumChains C σ p (L.line s) s).X j ⟶ (stratifiedChains p L d h).X n :=
  (biproduct.ι (fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)
      ⟨s, hs⟩).f j ≫ (stratifiedChainsDoubleComplexXIso p L d h i).inv.f j ≫
    (stratifiedChainsDoubleComplex p L d h).ιTotal (ComplexShape.down ℕ) i j n hn

theorem stratifiedChainsι_def (h : TauCeti.IsCellLike σ dim) (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n) :
    stratifiedChainsι p L d h s i j n hs hn =
      (biproduct.ι (fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)
          ⟨s, hs⟩).f j ≫ (stratifiedChainsDoubleComplexXIso p L d h i).inv.f j ≫
        (stratifiedChainsDoubleComplex p L d h).ιTotal (ComplexShape.down ℕ) i j n hn :=
  (rfl)

/-- The degree `n` of the stratified chains is the sum of the degree-`j` chains of the strata of
codimension `i`, over `i + j = n`: morphisms out of it agree when they agree on each of these
pieces. -/
theorem stratifiedChains_hom_ext (h : TauCeti.IsCellLike σ dim) {n : ℕ} {A : C}
    {f g : (stratifiedChains p L d h).X n ⟶ A}
    (H : ∀ (s : S) (i j : ℕ) (hs : dim s = d - i) (hn : i + j = n),
      stratifiedChainsι p L d h s i j n hs hn ≫ f = stratifiedChainsι p L d h s i j n hs hn ≫ g) :
    f = g :=
  HomologicalComplex₂.total.hom_ext_of_iso_biproduct _ _ (stratifiedChainsDoubleComplexXIso p L d h)
    fun i j hn s ↦ by simpa only [stratifiedChainsι, Category.assoc] using H s.val i j s.property hn

/-- **The vertical sign.** On the degree-`(j + 1)` chains of a stratum `s` of codimension `i`,
the part of the differential of the stratified chains that comes from the relative chains of `s`
is `(-1) ^ i` times their boundary. -/
@[reassoc]
theorem stratifiedChainsι_D₂ (h : TauCeti.IsCellLike σ dim) (s : S) (i j n n' : ℕ)
    (hs : dim s = d - i) (hn : i + (j + 1) = n) (hn' : i + j = n') :
    stratifiedChainsι p L d h s i (j + 1) n hs hn ≫
        (stratifiedChainsDoubleComplex p L d h).D₂ (ComplexShape.down ℕ) n n' =
      ((-1 : ℤ) ^ i) • ((stratumChains C σ p (L.line s) s).d (j + 1) j ≫
        stratifiedChainsι p L d h s i j n' hs hn') := by
  simp only [stratifiedChainsι, Category.assoc, HomologicalComplex₂.ι_D₂]
  rw [
    HomologicalComplex₂.d₂_eq _ _ _ (by simp : (ComplexShape.down ℕ).Rel (j + 1) j) _ hn']
  rw [Units.smul_def, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    HomologicalComplex.Hom.comm_assoc, HomologicalComplex.Hom.comm_assoc]
  congr 1

/-- On the degree-`0` chains, the part of the differential of the stratified chains that comes
from the relative chains vanishes. -/
theorem stratifiedChainsι_D₂_zero (h : TauCeti.IsCellLike σ dim) (s : S) (i n n' : ℕ)
    (hs : dim s = d - i) (hn : i + 0 = n) :
    stratifiedChainsι p L d h s i 0 n hs hn ≫
        (stratifiedChainsDoubleComplex p L d h).D₂ (ComplexShape.down ℕ) n n' = 0 := by
  simp only [stratifiedChainsι, Category.assoc, HomologicalComplex₂.ι_D₂]
  rw [
    HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), comp_zero, comp_zero]

/-- On the chains of a stratum of codimension `0`, the part of the differential of the
stratified chains that comes from the first differential vanishes. -/
theorem stratifiedChainsι_D₁_zero (h : TauCeti.IsCellLike σ dim) (s : S) (j n n' : ℕ)
    (hs : dim s = d - ↑(0 : ℕ)) (hn : 0 + j = n) :
    stratifiedChainsι p L d h s 0 j n hs hn ≫
        (stratifiedChainsDoubleComplex p L d h).D₁ (ComplexShape.down ℕ) n n' = 0 := by
  simp only [stratifiedChainsι, Category.assoc, HomologicalComplex₂.ι_D₁]
  rw [
    HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), comp_zero, comp_zero]

end FiniteStrata

/-- **The horizontal sign.** On the degree-`j` chains of a stratum `s` of codimension `i + 1`,
the part of the differential of the stratified chains that comes from the first differential is
the sum, with no sign, of the stratum maps to the strata `t > s` of codimension `i`. -/
@[reassoc]
theorem stratifiedChainsι_D₁ [Fintype S] [DecidableRel (α := S) (· < ·)]
    (h : TauCeti.IsCellLike σ dim) (s : S) (i j n n' : ℕ)
    (hs : dim s = d - ↑(i + 1)) (hn : i + 1 + j = n) (hn' : i + j = n') :
    stratifiedChainsι p L d h s (i + 1) j n hs hn ≫
        (stratifiedChainsDoubleComplex p L d h).D₁ (ComplexShape.down ℕ) n n' =
      ∑ t : {t : S // dim t = d - i},
        (if hst : s < t.val then
          (stratumChainsMap p L hst (by have := t.property; push_cast at *; omega)).f j
        else 0) ≫ stratifiedChainsι p L d h t.val i j n' t.property hn' := by
  simp only [stratifiedChainsι, Category.assoc, HomologicalComplex₂.ι_D₁]
  rw [
    HomologicalComplex₂.d₁_eq _ _ (by simp : (ComplexShape.down ℕ).Rel (i + 1) i) _ _ hn']
  have hε : (ComplexShape.down ℕ).ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (i + 1, j) = 1 :=
    by simp
  have hinv : (stratifiedChainsDoubleComplexXIso p L d h (i + 1)).inv.f j ≫
      (stratifiedChainsDoubleComplexXIso p L d h (i + 1)).hom.f j = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [hε, one_smul, stratifiedChainsDoubleComplex_d, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, Category.assoc, reassoc_of% hinv, Category.assoc,
    ← HomologicalComplex.comp_f_assoc, stratifiedChainsColumnD, biproduct.ι_matrix,
    biproduct.lift_eq,
    ← HomologicalComplex.eval_map, Functor.map_sum, Preadditive.sum_comp]
  refine Finset.sum_congr (by congr) fun t _ ↦ ?_
  split_ifs <;> simp

end Abelian

/-! ### The map to the relative chains at an interior point -/

section Interior

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} [TopologicalSpace M] (σ : M → S) (p : M)

section SignCondition

variable {σ} [Preadditive C] (L : StratumLines σ dim C)

omit [TopologicalSpace M] in
/-- The sign condition at `p` on morphisms `e t : L.line t ⟶ R` from the lines of the strata of
dimension `d`, the analogue of `StratumLines.coboundary_comp_coboundary`: for a nonempty stratum
`s` whose closed stratum contains `p` and two distinct strata `t ≠ t'` of dimension `d` one
dimension above `s`, the coboundary of `s` followed by `e t` is minus the one followed by
`e t'`. Nothing is asked of the strata whose closed stratum misses `p`. -/
def StratumLines.IsTopSignCompatible (d : ℤ) {R : C} (e : ∀ t, dim t = d → (L.line t ⟶ R)) :
    Prop :=
  ∀ ⦃s t t' : S⦄ (_ : σ p ≤ s) (_ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (hst' : s < t')
    (_ : t ≠ t') (ht : dim t = dim s + 1) (ht' : dim t' = dim s + 1) (htd : dim t = d)
    (ht'd : dim t' = d),
    (L.coboundary hst ht).hom ≫ e t htd = -((L.coboundary hst' ht').hom ≫ e t' ht'd)

omit [TopologicalSpace M] in
theorem StratumLines.isTopSignCompatible_iff (d : ℤ) {R : C}
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) :
    L.IsTopSignCompatible p d e ↔
      ∀ ⦃s t t' : S⦄ (_ : σ p ≤ s) (_ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (hst' : s < t')
        (_ : t ≠ t') (ht : dim t = dim s + 1) (ht' : dim t' = dim s + 1) (htd : dim t = d)
        (ht'd : dim t' = d),
        (L.coboundary hst ht).hom ≫ e t htd = -((L.coboundary hst' ht').hom ≫ e t' ht'd) :=
  Iff.rfl

end SignCondition

section Abelian

variable {σ} [HasCoproducts.{w} C] [Abelian C] (L : StratumLines σ dim C) (d : ℤ) [Finite S]
  {R : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The map from the column of codimension `0` of the double complex to the relative chains of
`(M, M \ {p})` with coefficients in `R`: on the chains of a stratum `t` with `dim t = d`, the map
`stratumChainsToPair` along the inclusion of pairs `(M^{≤t}, M^{≤t} \ {p}) ⟶ (M, M \ {p})`
(`TopCat.restrictPreimagePairMap`) for the given morphism `e t : L.line t ⟶ R`. -/
def stratifiedChainsColumnZeroToPointCompl (e : ∀ t, dim t = d → (L.line t ⟶ R)) :
    stratifiedChainsColumn p L d 0 ⟶
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of M))) :=
  biproduct.desc fun t ↦ stratumChainsToPair p
    (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic t.val))
    (e t.val (by simpa using t.property))

/-- On the chains of a stratum `t` of codimension `0`, `stratifiedChainsColumnZeroToPointCompl` is
`stratumChainsToPair` along the inclusion of pairs into `(M, M \ {p})`, for `e t`. -/
@[reassoc]
theorem ι_stratifiedChainsColumnZeroToPointCompl (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (t : {t : S // dim t = d - ↑(0 : ℕ)}) :
    biproduct.ι _ t ≫ stratifiedChainsColumnZeroToPointCompl p L d e =
      stratumChainsToPair p
        (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic t.val))
        (e t.val (by simpa using t.property)) :=
  biproduct.ι_desc _ _

variable {p}

/-- **A codimension-one stratum with a point off the boundary in its closure contributes
nothing.** Let `M` be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like
stratification by a finite poset, and let the morphisms `e t : L.line t ⟶ R`, for `dim t = d`,
satisfy the sign condition at `p` (`StratumLines.IsTopSignCompatible`). If the closed stratum of
a stratum `s` of codimension `1` contains a point `x ∉ B`, then the first differential of the
double complex on the chains of `s`, followed by `stratifiedChainsColumnZeroToPointCompl`,
vanishes. -/
theorem ι_stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl
    (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e)
    (s : {s : S // dim s = d - ↑(0 + 1 : ℕ)}) {x : M} (hxB : x ∉ B) (hxs : σ x ≤ s.val) :
    biproduct.ι _ s ≫ stratifiedChainsColumnD p L d 0 ≫
      stratifiedChainsColumnZeroToPointCompl p L d e = 0 := by
  classical
  have := Fintype.ofFinite S
  have hsd : dim s.val + 1 = d := by have := s.property; push_cast at this; omega
  rw [stratifiedChainsColumnD, stratifiedChainsColumnZeroToPointCompl,
    biproduct.matrix_desc, biproduct.ι_desc]
  have hterm (t : {t : S // dim t = d - ↑(0 : ℕ)}) :
      (if hst : s.val < t.val then
          stratumChainsMap p L hst
            (by have := s.property; have := t.property; push_cast at *; omega)
        else 0) ≫
          stratumChainsToPair p
            (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic t.val))
            (e t.val (by simpa using t.property)) =
        if hst : s.val < t.val then
          stratumChainsToPair p
            (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic s.val))
            ((L.coboundary hst (by have := t.property; push_cast at *; omega)).hom ≫
              e t.val (by simpa using t.property))
        else 0 := by
    split_ifs with hst
    · rw [stratumChainsMap_comp_stratumChainsToPair, stratumPairMap_comp_restrictPreimagePairMap]
    · exact zero_comp
  simp only [hterm]
  -- If `p` is not in the closed stratum of `s`, the chains of `s` vanish.
  by_cases hps : σ p ≤ s.val
  swap
  · exact (isZero_stratumChains_of_not_le hps _).eq_of_src _ _
  -- Otherwise exactly two strata lie above `s`, both of dimension `d`.
  obtain ⟨z, hσz, -⟩ := h.exists_preimage_singleton_notMem hM hxB hxs
  obtain ⟨a, b, hab, hIoi⟩ := ncard_eq_two.1 (h.ncard_Ioi_eq_two_of_le hM hxB hxs hsd)
  have ha : s.val < a := mem_Ioi.1 (hIoi ▸ mem_insert a {b})
  have hb : s.val < b := mem_Ioi.1 (hIoi ▸ mem_insert_of_mem a rfl)
  have hda : dim a = d := h.dim_eq_of_le_of_lt hM hps hsd ha
  have hdb : dim b = d := h.dim_eq_of_le_of_lt hM hps hsd hb
  let a' : {t : S // dim t = d - ↑(0 : ℕ)} := ⟨a, by simpa using hda⟩
  let b' : {t : S // dim t = d - ↑(0 : ℕ)} := ⟨b, by simpa using hdb⟩
  rw [Fintype.sum_eq_add a' b' (fun h' ↦ hab (congrArg Subtype.val h')) fun t ht ↦ ?_]
  · simp only [a', b', ha, hb, ↓reduceDIte]
    rw [← stratumChainsToPair_add,
      he hps ⟨z, hσz⟩ ha hb hab (by omega) (by omega) hda hdb, neg_add_cancel,
      stratumChainsToPair_zero]
  · have htIoi : t.val ∉ Ioi s.val := by
      rw [hIoi]
      rintro (h' | h')
      · exact ht.1 (Subtype.ext h')
      · exact ht.2 (Subtype.ext h')
    simp only [show ¬s.val < t.val from htIoi, ↓reduceDIte]

/-- **The codimension-one strata cancel at an interior point.** Let `M` be a manifold with
boundary `(univ, B)` of dimension `d` with a cell-like stratification by a finite poset, and let
`p ∉ B`. Let the morphisms `e t : L.line t ⟶ R`, for `dim t = d`, satisfy the sign condition at
`p` (`StratumLines.IsTopSignCompatible`). Then the first differential of the double complex,
followed by `stratifiedChainsColumnZeroToPointCompl`, vanishes. -/
theorem stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl
    (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (hpB : p ∉ B) (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) :
    stratifiedChainsColumnD p L d 0 ≫ stratifiedChainsColumnZeroToPointCompl p L d e = 0 := by
  classical
  refine biproduct.hom_ext' _ _ fun s ↦ ?_
  rw [comp_zero]
  -- The chains of `s` vanish unless its closed stratum contains `p`.
  by_cases hps : σ p ≤ s.val
  · exact ι_stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl L d h hM e he s
      hpB hps
  · exact (isZero_stratumChains_of_not_le hps _).eq_of_src _ _

variable (p) in
/-- **The map from the stratified chains to the relative chains at an interior point**: the
local form, at a point of a manifold, of the map in Pardon's proof of Proposition 6.2.3. Let `M`
be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification by a
finite poset, let `p ∉ B`, and let `e t : L.line t ⟶ R`, for the strata `t` of dimension `d`,
satisfy the sign condition at `p` (`StratumLines.IsTopSignCompatible`). The chain map from the
stratified chains at `p` to the relative chains of `(M, M \ {p})` with coefficients in `R` is
`stratumChainsToPair` for `e t`, along the inclusion of pairs, on the chains of a stratum `t` of
codimension `0`, and zero
on the chains of the strata of codimension at least one. Pardon's proof also shows that it is
a quasi-isomorphism; this library proves that only when the stratum of `p` is a top stratum
(`SymplecticGeometry.quasiIso_stratifiedChainsToPointCompl_of_dim_eq`). -/
def stratifiedChainsToPointCompl (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) :
    stratifiedChains p L d h ⟶
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of M))) :=
  (stratifiedChainsDoubleComplex p L d h).totalAugmentation
    ((stratifiedChainsDoubleComplexXIso p L d h 0).hom ≫
      stratifiedChainsColumnZeroToPointCompl p L d e) (by
    rw [stratifiedChainsDoubleComplex_d, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl L d h hM hpB e he,
      comp_zero])

variable (p) in
theorem stratifiedChainsToPointCompl_def (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) :
    stratifiedChainsToPointCompl p L d h hM hpB e he =
      (stratifiedChainsDoubleComplex p L d h).totalAugmentation
        ((stratifiedChainsDoubleComplexXIso p L d h 0).hom ≫
          stratifiedChainsColumnZeroToPointCompl p L d e) (by
        rw [stratifiedChainsDoubleComplex_d, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
          stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl L d h hM hpB e he,
          comp_zero]) :=
  (rfl)

variable (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
  (hpB : p ∉ B) (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e)

/-- On the degree-`n` chains of a stratum `t` of codimension `0`, the map from the stratified
chains to the relative chains of `(M, M \ {p})` is `stratumChainsToPair` for `e t`, along the
inclusion of pairs. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsToPointCompl_f_zero (t : S) (n : ℕ)
    (ht : dim t = d - ↑(0 : ℕ)) (hn : 0 + n = n) :
    stratifiedChainsι p L d h t 0 n n ht hn ≫
        (stratifiedChainsToPointCompl p L d h hM hpB e he).f n =
      (stratumChainsToPair p
        (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic t))
        (e t (by simpa using ht))).f n := by
  rw [stratifiedChainsι, stratifiedChainsToPointCompl, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_zero]
  simp only [← HomologicalComplex.comp_f, Iso.inv_hom_id_assoc,
    ι_stratifiedChainsColumnZeroToPointCompl]

/-- On the chains of a stratum of codimension at least one, the map from the stratified chains to
the relative chains of `(M, M \ {p})` vanishes. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsToPointCompl_f_succ (s : S) (i j n : ℕ)
    (hs : dim s = d - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsι p L d h s (i + 1) j n hs hn ≫
        (stratifiedChainsToPointCompl p L d h hM hpB e he).f n = 0 := by
  rw [stratifiedChainsι, stratifiedChainsToPointCompl, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_succ, comp_zero, comp_zero]

end Abelian

end Interior

/-! ### The map to the mapping cone at a boundary point -/

section Boundary

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} [TopologicalSpace M] (σ : M → S) (p : M) (B : Set M)

/-- The pair `(B, B \ {p})` of a subset `B` of `M` and its complement of `p`. -/
abbrev boundaryPointPair : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of M) (inter_subset_left : B ∩ {p}ᶜ ⊆ B)

/-- The inclusion of pairs `(B, B \ {p}) ⟶ (M, M \ {p})`, Tau Ceti's
`TopCat.restrictPreimagePairMap` for the identity of `M`. -/
def boundaryPointPairMap :
    boundaryPointPair p B ⟶ TopPair.ofSubset ({p}ᶜ : Set (TopCat.of M)) :=
  TopCat.restrictPreimagePairMap (X := TopCat.of M) (id : M → M) ({p}ᶜ : Set M) B

variable {σ B} in
/-- The inclusion of pairs `(M^{≤s}, M^{≤s} \ {p}) ⟶ (B, B \ {p})` when the closed stratum of `s`
lies in `B`. -/
def stratumPairToBoundary {s : S} (hs : σ ⁻¹' Iic s ⊆ B) :
    stratumPair σ p s ⟶ boundaryPointPair p B :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion hs) fun x hx ↦ ⟨hs x.property, hx.2⟩

variable {σ B} in
theorem stratumPairToBoundary_def {s : S} (hs : σ ⁻¹' Iic s ⊆ B) :
    stratumPairToBoundary p hs =
      TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M) (s := σ ⁻¹' Iic s ∩ {p}ᶜ)
        (s' := B ∩ {p}ᶜ) _ _ (ContinuousMap.inclusion hs)
        fun x hx ↦ ⟨hs x.property, hx.2⟩ :=
  (rfl)

variable {σ B} in
/-- The map of ambient spaces of `stratumPairToBoundary` is the inclusion `M^{≤s} ⊆ B`. -/
theorem stratumPairToBoundary_fst {s : S} (hs : σ ⁻¹' Iic s ⊆ B) :
    TopPair.Hom.fst (stratumPairToBoundary p hs) =
      TopCat.ofHom (ContinuousMap.inclusion hs) :=
  TopPair.ofInclusionMap_fst _ _

variable {σ B} in
/-- The inclusion of the pair of a closed stratum into `(B, B \ {p})`, followed by the inclusion
of `(B, B \ {p})` into `(M, M \ {p})`, is the inclusion of the pair of the closed stratum into
`(M, M \ {p})`. -/
@[reassoc (attr := simp)]
theorem stratumPairToBoundary_comp_boundaryPointPairMap {s : S} (hs : σ ⁻¹' Iic s ⊆ B) :
    stratumPairToBoundary p hs ≫ boundaryPointPairMap p B =
      TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic s) :=
  TopPair.hom_ext_of_fst _ (by
    simp only [TopPair.Hom.fst_comp, boundaryPointPairMap, stratumPairToBoundary_fst,
      TopCat.restrictPreimagePairMap_fst]
    rfl)

variable {σ B} in
/-- The inclusions of pairs of closed strata into `(B, B \ {p})` are compatible with the
inclusions of pairs of closed strata. -/
@[reassoc (attr := simp)]
theorem stratumPairMap_comp_stratumPairToBoundary {s t : S} (hst : s ≤ t)
    (ht : σ ⁻¹' Iic t ⊆ B) :
    stratumPairMap σ p hst ≫ stratumPairToBoundary p ht =
      stratumPairToBoundary p ((preimage_mono (Iic_subset_Iic.2 hst)).trans ht) :=
  TopPair.hom_ext_of_fst _ (by
    simp only [TopPair.Hom.fst_comp, stratumPairMap_def, stratumPairToBoundary_fst,
      TopPair.ofInclusionMap_fst]
    rfl)

section Preadditive

variable [HasCoproducts.{w} C] [Preadditive C]

/-- The map of relative chains `C(B, B \ {p}) ⟶ C(M, M \ {p})` with coefficients in `R` induced
by the inclusion of pairs. -/
def boundaryPointChainsMap (R : C) :
    ((TopPair.singularChainComplexFunctor C).obj R).obj (boundaryPointPair p B) ⟶
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of M))) :=
  ((TopPair.singularChainComplexFunctor C).obj R).map (boundaryPointPairMap p B)

theorem boundaryPointChainsMap_def (R : C) :
    boundaryPointChainsMap p B R =
      ((TopPair.singularChainComplexFunctor C).obj R).map (boundaryPointPairMap p B) :=
  (rfl)

/-- The map from the chains of a stratum along a map of pairs into `(B, B \ {p})`, followed by
the map of relative chains into `(M, M \ {p})`, is the map along the composite map of pairs. -/
@[reassoc (attr := simp)]
theorem stratumChainsToPair_comp_boundaryPointChainsMap {s : S}
    (g : stratumPair σ p s ⟶ boundaryPointPair p B) {X R : C} (f : X ⟶ R) :
    stratumChainsToPair p g f ≫ boundaryPointChainsMap p B R =
      stratumChainsToPair p (g ≫ boundaryPointPairMap p B) f :=
  stratumChainsToPair_comp_map p g _ f

end Preadditive

section SignCondition

variable {σ} [Preadditive C] (L : StratumLines σ dim C)

omit [TopologicalSpace M] in
/-- The compatibility at `p` of morphisms `e t : L.line t ⟶ R`, from the lines of the strata of
dimension `d`, with morphisms `f s : L.line s ⟶ R`, from the lines of the strata of dimension
`d - 1`: for a boundary face `s` (a stratum of dimension `d - 1` with a point in `B`) whose closed
stratum contains `p`, and a stratum `t` of dimension `d` above it, the coboundary of `s` followed
by `e t` is `f s`. With the signs of Mathlib's `HomologicalComplex.homotopyCofiber` this makes
the map to the cone commute with the differentials on the chains of `s`. -/
def StratumLines.IsBoundaryFaceCompatible (d : ℤ) {R : C} (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)) : Prop :=
  ∀ ⦃s t : S⦄ (_ : σ p ≤ s) (_ : ∃ z ∈ B, σ z = s) (hst : s < t) (htd : dim t = d)
    (hsd : dim s + 1 = d), (L.coboundary hst (htd.trans hsd.symm)).hom ≫ e t htd = f s hsd

omit [TopologicalSpace M] in
theorem StratumLines.isBoundaryFaceCompatible_iff (d : ℤ) {R : C}
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)) :
    L.IsBoundaryFaceCompatible p B d e f ↔
      ∀ ⦃s t : S⦄ (_ : σ p ≤ s) (_ : ∃ z ∈ B, σ z = s) (hst : s < t) (htd : dim t = d)
        (hsd : dim s + 1 = d), (L.coboundary hst (htd.trans hsd.symm)).hom ≫ e t htd = f s hsd :=
  Iff.rfl

omit [TopologicalSpace M] in
/-- The sign condition at `p` on morphisms `f s : L.line s ⟶ R` from the lines of the strata of
dimension `d - 1`, the analogue of `StratumLines.IsTopSignCompatible` one dimension lower: for a
stratum `u` with a point in `B` whose closed stratum contains `p`, and two distinct boundary faces
`s ≠ s'` (strata of dimension `d - 1` with a point in `B`) one dimension above `u`, the
coboundary of `u` followed by `f s` is minus the one followed by `f s'`. -/
def StratumLines.IsBoundarySignCompatible (d : ℤ) {R : C}
    (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)) : Prop :=
  ∀ ⦃u s s' : S⦄ (_ : σ p ≤ u) (_ : ∃ z ∈ B, σ z = u) (_ : ∃ z ∈ B, σ z = s)
    (_ : ∃ z ∈ B, σ z = s') (hus : u < s) (hus' : u < s') (_ : s ≠ s') (hs : dim s = dim u + 1)
    (hs' : dim s' = dim u + 1) (hsd : dim s + 1 = d) (hs'd : dim s' + 1 = d),
    (L.coboundary hus hs).hom ≫ f s hsd = -((L.coboundary hus' hs').hom ≫ f s' hs'd)

omit [TopologicalSpace M] in
theorem StratumLines.isBoundarySignCompatible_iff (d : ℤ) {R : C}
    (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)) :
    L.IsBoundarySignCompatible p B d f ↔
      ∀ ⦃u s s' : S⦄ (_ : σ p ≤ u) (_ : ∃ z ∈ B, σ z = u) (_ : ∃ z ∈ B, σ z = s)
        (_ : ∃ z ∈ B, σ z = s') (hus : u < s) (hus' : u < s') (_ : s ≠ s')
        (hs : dim s = dim u + 1) (hs' : dim s' = dim u + 1) (hsd : dim s + 1 = d)
        (hs'd : dim s' + 1 = d),
        (L.coboundary hus hs).hom ≫ f s hsd = -((L.coboundary hus' hs').hom ≫ f s' hs'd) :=
  Iff.rfl

end SignCondition

section Abelian

variable {σ} [HasCoproducts.{w} C] [Abelian C] (L : StratumLines σ dim C) (d : ℤ) [Finite S]
  {R : C}

attribute [local instance] Abelian.hasFiniteBiproducts

variable {p B}

variable (p B) in
/-- The map from the column of codimension `1` of the double complex to the relative chains of
`(B, B \ {p})` with coefficients in `R`: on the chains of a boundary face `s` (a stratum of
dimension `d - 1` with a point in `B`), the map `stratumChainsToPair` along the inclusion of pairs
`(M^{≤s}, M^{≤s} \ {p}) ⟶ (B, B \ {p})` for the given morphism `f s : L.line s ⟶ R`, and zero on
the chains of the other strata of codimension `1`. -/
def stratifiedChainsColumnOneToBoundary (h : TauCeti.IsCellLike σ dim)
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)) :
    stratifiedChainsColumn p L d 1 ⟶
      ((TopPair.singularChainComplexFunctor C).obj R).obj (boundaryPointPair p B) :=
  open scoped Classical in
  biproduct.desc fun s ↦
    if hs : ∃ z ∈ B, σ z = s.val then
      stratumChainsToPair p (stratumPairToBoundary p (h.preimage_Iic_subset_of_exists_mem hM hs
          (by have := s.property; push_cast at this; omega)))
        (f s.val (by have := s.property; push_cast at this; omega))
    else 0

/-- On the chains of a boundary face `s`, `stratifiedChainsColumnOneToBoundary` is
`stratumChainsToPair` along the inclusion of pairs into `(B, B \ {p})`, for `f s`. -/
@[reassoc]
theorem ι_stratifiedChainsColumnOneToBoundary_of_exists (h : TauCeti.IsCellLike σ dim)
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R))
    (s : {s : S // dim s = d - ↑(1 : ℕ)}) (hs : ∃ z ∈ B, σ z = s.val) :
    biproduct.ι _ s ≫ stratifiedChainsColumnOneToBoundary p B L d h hM f =
      stratumChainsToPair p (stratumPairToBoundary p (h.preimage_Iic_subset_of_exists_mem hM hs
          (by have := s.property; push_cast at this; omega)))
        (f s.val (by have := s.property; push_cast at this; omega)) := by
  rw [stratifiedChainsColumnOneToBoundary, biproduct.ι_desc]
  simp only [hs, ↓reduceDIte]

/-- On the chains of a stratum of codimension `1` with no point in `B`,
`stratifiedChainsColumnOneToBoundary` vanishes. -/
@[reassoc]
theorem ι_stratifiedChainsColumnOneToBoundary_of_not_exists (h : TauCeti.IsCellLike σ dim)
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R))
    (s : {s : S // dim s = d - ↑(1 : ℕ)}) (hs : ¬∃ z ∈ B, σ z = s.val) :
    biproduct.ι _ s ≫ stratifiedChainsColumnOneToBoundary p B L d h hM f = 0 := by
  rw [stratifiedChainsColumnOneToBoundary, biproduct.ι_desc]
  simp only [hs, ↓reduceDIte]

/-- **The codimension-one strata at a boundary point.** Let `M` be a manifold with boundary
`(univ, B)` of dimension `d` with a cell-like stratification by a finite poset. Let the morphisms
`e t : L.line t ⟶ R`, for `dim t = d`, satisfy the sign condition at `p`
(`StratumLines.IsTopSignCompatible`), and let them be compatible at `p` with the morphisms
`f s : L.line s ⟶ R`, for `dim s = d - 1` (`StratumLines.IsBoundaryFaceCompatible`). Then the
map `stratifiedChainsColumnOneToBoundary` followed by the map `C(B, B \ {p}) ⟶ C(M, M \ {p})` is
the first differential of the double complex followed by `stratifiedChainsColumnZeroToPointCompl`.

On a boundary face `s` this is the compatibility, since exactly one stratum lies above `s`
(`TauCeti.IsCellLikeOn.ncard_Ioi_eq_one`). On a stratum of codimension `1` with no point in `B`,
both sides vanish by
`SymplecticGeometry.ι_stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl`. -/
theorem stratifiedChainsColumnOneToBoundary_comp_boundaryPointChainsMap
    (h : TauCeti.IsCellLike σ dim) (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R))
    (he : L.IsTopSignCompatible p d e) (hef : L.IsBoundaryFaceCompatible p B d e f) :
    stratifiedChainsColumnOneToBoundary p B L d h hM f ≫ boundaryPointChainsMap p B R =
      stratifiedChainsColumnD p L d 0 ≫ stratifiedChainsColumnZeroToPointCompl p L d e := by
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun s ↦ Eq.symm ?_
  have hsd : dim s.val + 1 = d := by have := s.property; push_cast at this; omega
  -- The chains of `s` vanish unless its closed stratum contains `p`.
  by_cases hps : σ p ≤ s.val
  swap
  · exact (isZero_stratumChains_of_not_le hps _).eq_of_src _ _
  by_cases hsB : ∃ z ∈ B, σ z = s.val
  · -- A boundary face lies below exactly one stratum, of dimension `d`.
    rw [ι_stratifiedChainsColumnOneToBoundary_of_exists_assoc L d h hM f s hsB,
      stratumChainsToPair_comp_boundaryPointChainsMap,
      stratumPairToBoundary_comp_boundaryPointPairMap, stratifiedChainsColumnD,
      stratifiedChainsColumnZeroToPointCompl, biproduct.matrix_desc, biproduct.ι_desc]
    obtain ⟨z, hzB, hz⟩ := hsB
    obtain ⟨t, hIoi⟩ := ncard_eq_one.1
      (h.isCellLikeOn_univ.ncard_Ioi_eq_one h.isStratification hM hzB (hz ▸ hsd))
    rw [hz] at hIoi
    have hst : s.val < t := mem_Ioi.1 (hIoi ▸ mem_singleton t)
    have hdt : dim t = d := h.dim_eq_of_le_of_lt hM hps hsd hst
    let t' : {t : S // dim t = d - ↑(0 : ℕ)} := ⟨t, by simpa using hdt⟩
    rw [Fintype.sum_eq_single t' fun u hu ↦ ?_]
    · simp only [t', hst, ↓reduceDIte]
      rw [stratumChainsMap_comp_stratumChainsToPair, stratumPairMap_comp_restrictPreimagePairMap,
        hef hps ⟨z, hzB, hz⟩ hst hdt hsd]
    · have hsu : ¬s.val < u.val := fun hsu ↦
        hu (Subtype.ext (mem_singleton_iff.1 (hIoi ▸ mem_Ioi.2 hsu)))
      simp only [hsu, ↓reduceDIte, zero_comp]
  · rw [ι_stratifiedChainsColumnOneToBoundary_of_not_exists_assoc L d h hM f s hsB, zero_comp]
    -- A nonempty stratum of codimension `1` with no point in `B` contributes nothing.
    by_cases hs0 : σ ⁻¹' {s.val} = ∅
    · exact (isZero_stratumChains h hs0 _).eq_of_src _ _
    obtain ⟨z, hz⟩ := ne_empty_iff_nonempty.1 hs0
    rw [mem_preimage, mem_singleton_iff] at hz
    exact ι_stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl L d h hM e he s
      (fun hzB ↦ hsB ⟨z, hzB, hz⟩) hz.le

/-- The component of the first differential from the chains of a stratum `u` of codimension `2`
to those of a boundary face `s` above it, followed by `stratifiedChainsColumnOneToBoundary`, is
`stratumChainsToPair` from the chains of `u` along the inclusion of pairs into `(B, B \ {p})`, for
the coboundary of `u` followed by `f s`. -/
@[reassoc]
theorem ι_stratifiedChainsColumnD_π_comp_ι_stratifiedChainsColumnOneToBoundary
    (h : TauCeti.IsCellLike σ dim) (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)) (u : {u : S // dim u = d - ↑(1 + 1 : ℕ)})
    (s : {s : S // dim s = d - ↑(1 : ℕ)}) (hus : u.val < s.val) (hs : ∃ z ∈ B, σ z = s.val) :
    biproduct.ι _ u ≫ stratifiedChainsColumnD p L d 1 ≫ biproduct.π _ s ≫
        (biproduct.ι _ s : _ ⟶ stratifiedChainsColumn p L d 1) ≫
        stratifiedChainsColumnOneToBoundary p B L d h hM f =
      stratumChainsToPair p (stratumPairToBoundary p
          ((preimage_mono (Iic_subset_Iic.2 hus.le)).trans (h.preimage_Iic_subset_of_exists_mem
            hM hs (by have := s.property; push_cast at this; omega))))
        ((L.coboundary hus
            (by have := u.property; have := s.property; push_cast at *; omega)).hom ≫
          f s.val (by have := s.property; push_cast at this; omega)) := by
  rw [ι_stratifiedChainsColumnD_π_of_lt_assoc p L d 1 u s hus,
    ι_stratifiedChainsColumnOneToBoundary_of_exists L d h hM f s hs,
    stratumChainsMap_comp_stratumChainsToPair, stratumPairMap_comp_stratumPairToBoundary]

/-- **The boundary faces cancel in codimension two.** Let `M` be a manifold with boundary
`(univ, B)` of dimension `d` with a cell-like stratification by a finite poset, and let the
morphisms `f s : L.line s ⟶ R`, for `dim s = d - 1`, satisfy the sign condition at `p`
(`StratumLines.IsBoundarySignCompatible`). Then the first differential of the double complex
followed by `stratifiedChainsColumnOneToBoundary` vanishes: above a stratum of codimension `2`
with a point in `B` lie exactly two boundary faces
(`TauCeti.IsCellLike.ncard_setOfPred_lt_dim_add_one_eq_mem_eq_two`), whose terms cancel, and above a
stratum with a point off `B` lies none (`TauCeti.IsCellLike.not_le_of_notMem`). -/
theorem stratifiedChainsColumnD_comp_stratifiedChainsColumnOneToBoundary
    (h : TauCeti.IsCellLike σ dim) (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)) (hf : L.IsBoundarySignCompatible p B d f) :
    stratifiedChainsColumnD p L d 1 ≫ stratifiedChainsColumnOneToBoundary p B L d h hM f = 0 := by
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun u ↦ ?_
  have hud : dim u.val + 2 = d := by have := u.property; push_cast at this; omega
  rw [comp_zero, ← Category.id_comp (stratifiedChainsColumnOneToBoundary p B L d h hM f),
    ← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [Category.assoc]
  -- The chains of `u` vanish unless its closed stratum contains `p` and its stratum is nonempty.
  by_cases hpu : σ p ≤ u.val
  swap
  · exact (isZero_stratumChains_of_not_le hpu _).eq_of_src _ _
  by_cases hu0 : σ ⁻¹' {u.val} = ∅
  · exact (isZero_stratumChains h hu0 _).eq_of_src _ _
  obtain ⟨z, hz⟩ := ne_empty_iff_nonempty.1 hu0
  rw [mem_preimage, mem_singleton_iff] at hz
  -- Only the boundary faces above `u` contribute.
  have hzero (s : {s : S // dim s = d - ↑(1 : ℕ)})
      (hs : ¬(u.val < s.val ∧ ∃ w ∈ B, σ w = s.val)) :
      biproduct.ι _ u ≫ stratifiedChainsColumnD p L d 1 ≫ biproduct.π _ s ≫
        (biproduct.ι _ s : _ ⟶ stratifiedChainsColumn p L d 1) ≫
        stratifiedChainsColumnOneToBoundary p B L d h hM f = 0 := by
    by_cases hus : u.val < s.val
    · rw [ι_stratifiedChainsColumnOneToBoundary_of_not_exists L d h hM f s fun hsB ↦ hs ⟨hus, hsB⟩,
        comp_zero, comp_zero, comp_zero]
    · rw [ι_stratifiedChainsColumnD_π_of_not_lt_assoc p L d 1 u s hus, zero_comp]
  by_cases hzB : z ∈ B
  · -- Exactly two boundary faces lie above `u`, and their terms cancel.
    obtain ⟨a, b, hab, hT⟩ := ncard_eq_two.1
      (h.ncard_setOfPred_lt_dim_add_one_eq_mem_eq_two hM hzB (hz ▸ hud))
    rw [hz] at hT
    have ha : a ∈ {t | u.val < t ∧ dim t + 1 = d ∧ ∃ w ∈ B, σ w = t} :=
      hT ▸ mem_insert a {b}
    have hb : b ∈ {t | u.val < t ∧ dim t + 1 = d ∧ ∃ w ∈ B, σ w = t} :=
      hT ▸ mem_insert_of_mem a rfl
    obtain ⟨hua, hda, haB⟩ := ha
    obtain ⟨hub, hdb, hbB⟩ := hb
    let a' : {s : S // dim s = d - ↑(1 : ℕ)} := ⟨a, by push_cast; omega⟩
    let b' : {s : S // dim s = d - ↑(1 : ℕ)} := ⟨b, by push_cast; omega⟩
    rw [Fintype.sum_eq_add a' b' (fun e ↦ hab (congrArg Subtype.val e)) fun s hs ↦ ?_]
    · rw [ι_stratifiedChainsColumnD_π_comp_ι_stratifiedChainsColumnOneToBoundary L d h hM f u a'
          hua haB,
        ι_stratifiedChainsColumnD_π_comp_ι_stratifiedChainsColumnOneToBoundary L d h hM f u b'
          hub hbB,
        ← stratumChainsToPair_add,
        hf hpu ⟨z, hzB, hz⟩ haB hbB hua hub hab (by omega) (by omega) hda hdb, neg_add_cancel,
        stratumChainsToPair_zero]
    · refine hzero s fun ⟨hus, hsB⟩ ↦ ?_
      have hsT : s.val ∈ {t | u.val < t ∧ dim t + 1 = d ∧ ∃ w ∈ B, σ w = t} :=
        ⟨hus, by have := s.property; push_cast at this; omega, hsB⟩
      rw [hT] at hsT
      rcases hsT with e | e
      · exact hs.1 (Subtype.ext e)
      · exact hs.2 (Subtype.ext e)
  · -- No boundary face lies above a stratum with a point off `B`.
    refine Finset.sum_eq_zero fun s _ ↦ hzero s fun ⟨hus, w, hwB, hw⟩ ↦ ?_
    have hsd : dim s.val + 1 = d := by have := s.property; push_cast at this; omega
    exact h.not_le_of_notMem hM hwB (hw ▸ hsd) hzB (hz.trans_le (hus.le.trans hw.ge))

variable (p B) in
/-- **The map from the stratified chains to a mapping cone at a boundary point**: the local
form, at a point of a manifold with boundary, of the map in Pardon's proof of Proposition 6.2.3.
Let `M` be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification
by a finite poset, and let `e t : L.line t ⟶ R`, for the strata `t` of dimension `d`, and
`f s : L.line s ⟶ R`, for the strata `s` of dimension `d - 1`, satisfy the conditions at `p`
`StratumLines.IsTopSignCompatible`, `StratumLines.IsBoundaryFaceCompatible` and
`StratumLines.IsBoundarySignCompatible`. The chain map from the stratified chains at `p` to the
homotopy cofiber (Mathlib's `HomologicalComplex.homotopyCofiber`) of the map of relative chains
`C(B, B \ {p}) ⟶ C(M, M \ {p})` with coefficients in `R` is

* on the chains of a stratum `t` of codimension `0`, `stratumChainsToPair` for `e t` along the
  inclusion of pairs into `(M, M \ {p})`, into the summand `C(M, M \ {p})`;
* on the chains of a boundary face `s` (a stratum of codimension `1` with a point in `B`),
  `stratumChainsToPair` for `f s` along the inclusion of pairs into `(B, B \ {p})`, into the
  summand `C(B, B \ {p})`, one degree up;
* zero on the chains of the other strata.

It is meant for `p ∈ B`; for `p ∉ B` the map at an interior point is
`SymplecticGeometry.stratifiedChainsToPointCompl`. Pardon's proof also shows that the map is a
quasi-isomorphism; that is not proved here. -/
def stratifiedChainsToHomotopyCofiber (h : TauCeti.IsCellLike σ dim)
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)) (he : L.IsTopSignCompatible p d e)
    (hef : L.IsBoundaryFaceCompatible p B d e f) (hf : L.IsBoundarySignCompatible p B d f) :
    stratifiedChains p L d h ⟶ HomologicalComplex.homotopyCofiber (boundaryPointChainsMap p B R) :=
  (stratifiedChainsDoubleComplex p L d h).totalToHomotopyCofiber _
    ((stratifiedChainsDoubleComplexXIso p L d h 1).hom ≫
      stratifiedChainsColumnOneToBoundary p B L d h hM f)
    ((stratifiedChainsDoubleComplexXIso p L d h 0).hom ≫
      stratifiedChainsColumnZeroToPointCompl p L d e)
    (by
      rw [stratifiedChainsDoubleComplex_d, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← stratifiedChainsColumnOneToBoundary_comp_boundaryPointChainsMap L d h hM e f he hef,
        Category.assoc])
    (by
      rw [stratifiedChainsDoubleComplex_d, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        stratifiedChainsColumnD_comp_stratifiedChainsColumnOneToBoundary L d h hM f hf, comp_zero])


variable (h : TauCeti.IsCellLike σ dim) (hM : TauCeti.IsManifoldBoundaryPair univ B d)
  (e : ∀ t, dim t = d → (L.line t ⟶ R)) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R))
  (he : L.IsTopSignCompatible p d e) (hef : L.IsBoundaryFaceCompatible p B d e f)
  (hf : L.IsBoundarySignCompatible p B d f)

/-- On the degree-`n` chains of a stratum `t` of codimension `0`, the map to the homotopy cofiber
is `stratumChainsToPair` for `e t` along the inclusion of pairs, into the summand
`C(M, M \ {p})`. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsToHomotopyCofiber_f_zero (t : S) (n : ℕ)
    (ht : dim t = d - ↑(0 : ℕ)) (hn : 0 + n = n) :
    stratifiedChainsι p L d h t 0 n n ht hn ≫
        (stratifiedChainsToHomotopyCofiber p B L d h hM e f he hef hf).f n =
      (stratumChainsToPair p
        (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic t))
        (e t (by simpa using ht))).f n ≫
        HomologicalComplex.homotopyCofiber.inrX (boundaryPointChainsMap p B R) n := by
  rw [stratifiedChainsι, stratifiedChainsToHomotopyCofiber, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalToHomotopyCofiber_f_zero]
  simp only [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id_assoc,
    ι_stratifiedChainsColumnZeroToPointCompl]

/-- On the degree-`j` chains of a boundary face `s`, the map to the homotopy cofiber is
`stratumChainsToPair` for `f s` along the inclusion of pairs into `(B, B \ {p})`, into the summand
`C(B, B \ {p})` in degree `j + 1`. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsToHomotopyCofiber_f_one_of_exists (s : S) (j : ℕ)
    (hs : dim s = d - ↑(1 : ℕ)) (hn : 1 + j = j + 1) (hsB : ∃ z ∈ B, σ z = s) :
    stratifiedChainsι p L d h s 1 j (j + 1) hs hn ≫
        (stratifiedChainsToHomotopyCofiber p B L d h hM e f he hef hf).f (j + 1) =
      (stratumChainsToPair p (stratumPairToBoundary p
          (h.preimage_Iic_subset_of_exists_mem hM hsB (by push_cast at hs; omega)))
        (f s (by push_cast at hs; omega))).f j ≫
        HomologicalComplex.homotopyCofiber.inlX (boundaryPointChainsMap p B R) j (j + 1) rfl := by
  rw [stratifiedChainsι, stratifiedChainsToHomotopyCofiber, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalToHomotopyCofiber_f_one]
  simp only [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id_assoc,
    ι_stratifiedChainsColumnOneToBoundary_of_exists L d h hM f ⟨s, hs⟩ hsB]

/-- On the chains of a stratum of codimension `1` with no point in `B`, the map to the homotopy
cofiber vanishes. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsToHomotopyCofiber_f_one_of_not_exists (s : S) (j : ℕ)
    (hs : dim s = d - ↑(1 : ℕ)) (hn : 1 + j = j + 1) (hsB : ¬∃ z ∈ B, σ z = s) :
    stratifiedChainsι p L d h s 1 j (j + 1) hs hn ≫
        (stratifiedChainsToHomotopyCofiber p B L d h hM e f he hef hf).f (j + 1) = 0 := by
  rw [stratifiedChainsι, stratifiedChainsToHomotopyCofiber, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalToHomotopyCofiber_f_one]
  simp only [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id_assoc,
    ι_stratifiedChainsColumnOneToBoundary_of_not_exists L d h hM f ⟨s, hs⟩ hsB,
    HomologicalComplex.zero_f, zero_comp]

/-- On the chains of a stratum of codimension at least two, the map to the homotopy cofiber
vanishes. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsToHomotopyCofiber_f_add_two (s : S) (i j n : ℕ)
    (hs : dim s = d - ↑(i + 2)) (hn : i + 2 + j = n) :
    stratifiedChainsι p L d h s (i + 2) j n hs hn ≫
        (stratifiedChainsToHomotopyCofiber p B L d h hM e f he hef hf).f n = 0 := by
  rw [stratifiedChainsι, stratifiedChainsToHomotopyCofiber, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalToHomotopyCofiber_f_add_two, comp_zero, comp_zero]
end Abelian

end Boundary

end SymplecticGeometry

end
