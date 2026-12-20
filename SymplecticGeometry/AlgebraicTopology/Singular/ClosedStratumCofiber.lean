/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.ClosedStratumColumns
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.ClosedStratumAlongColumns

/-!
# The stratified chains of a closed stratum as a homotopy cofiber

Let `σ : M → S` be a cell-like stratification by a finite poset with a dimension function `dim`,
let `L : StratumLines σ dim C`, `t : S` and `p` a point of the boundary `M^{<t} = σ ⁻¹' Iio t` of
the closed stratum `M^{≤t} = σ ⁻¹' Iic t`. Since `σ` is cell-like, `M^{<t}` is a manifold without
boundary of dimension `dim t - 1` (`TauCeti.IsCellLike.isManifoldBoundaryPair_univ_preimage_Iio`).
Let `K` be a family of sets on the strata of `M^{≤t}` that is `{p}` at every stratum other than `t`
and whose set `A = K t` contains `p` and meets `M^{<t}` at most in `p`. This file identifies the
stratified chains of `M^{≤t}` along `K`, of dimension `dim t`, with the homotopy cofiber of a chain
map from the stratified chains of `M^{<t}` at `p`, of dimension `dim t - 1`, to the relative chains
of `(M^{≤t}, M^{≤t} \ A)` with coefficients in the line of `t`, as in Pardon's Example 6.2.1 and
proof of Proposition 6.2.3. The stratified chains of `M^{≤t}` at `p` are the instance
`K = fun _ ↦ {p}`, with `A = {p}`.

* `SymplecticGeometry.closedStratumBoundaryToBoundaryPointChains`: the chain map from the stratified
  chains of `M^{<t}` at `p`, of dimension `dim t - 1`, to the relative chains of
  `(M^{<t}, M^{<t} \ {p})` with coefficients in the line of `t`. It is
  `SymplecticGeometry.stratifiedChainsToPointCompl` for `M^{<t}`, with the coboundaries into the
  line of `t` (`SymplecticGeometry.StratumLines.coboundaryToTop`). Read in Tau Ceti's relative
  singular chains `TopPair.singularChainComplex`, it is
  `SymplecticGeometry.closedStratumBoundaryToBoundaryPointSingularChains`, the map
  `SymplecticGeometry.stratifiedChainsToPointComplSingularChains` for `M^{<t}`.
* `SymplecticGeometry.closedStratumBoundaryToCompl`: for a set `A` of `M^{≤t}` that meets
  `M^{<t}` at most in `p`, the chain map from the stratified chains of `M^{<t}` at `p`, of
  dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ A)` with coefficients in the
  line of `t`. It is `SymplecticGeometry.closedStratumBoundaryToBoundaryPointChains`, followed
  by the identification `SymplecticGeometry.boundaryPointChainsRestrictPreimageIso` of the
  relative chains of `M^{<t}` with those of `M^{<t}` inside `M^{≤t}`, and by the map along the
  inclusion of pairs `TopPair.inclusionToCompl` into `(M^{≤t}, M^{≤t} \ A)`. On the chains of a
  stratum `s < t` of dimension `dim t - 1` it is, through
  `SymplecticGeometry.closedStratumPieceIso`, the map along the inclusion of the closed stratum
  of `s` with the coboundary from `s` to `t`
  (`SymplecticGeometry.stratifiedChainsι_closedStratumBoundaryToCompl_f_zero`), and it vanishes
  on the strata of smaller dimension
  (`SymplecticGeometry.stratifiedChainsι_closedStratumBoundaryToCompl_f_succ`). The case of the
  collar segment is `SymplecticGeometry.closedStratumBoundaryToSegmentCompl`, in
  `StratifiedChains/ClosedStratumSegment.lean`.
* `SymplecticGeometry.closedStratumBoundaryToPointCompl`: the case `A = {p}`, the chain map of
  the homotopy cofiber below, whose map of pairs is `TopPair.inclusionToCompl`
  (`SymplecticGeometry.closedStratumBoundaryToPointCompl_def`), with its values on the pieces
  (`SymplecticGeometry.stratifiedChainsι_closedStratumBoundaryToPointCompl_f_zero` and
  `SymplecticGeometry.stratifiedChainsι_closedStratumBoundaryToPointCompl_f_succ`).
* `SymplecticGeometry.closedStratumAlongChainsIsoHomotopyCofiber`: for a family `K` of sets on
  the strata of `M^{≤t}` with `K s = {p}` for `s ≠ t`, `p ∈ K t`, and `A = K t` meeting
  `M^{<t}` at most in `p`, the stratified chains of `M^{≤t}` along `K`, of dimension `dim t`,
  are the homotopy cofiber of `SymplecticGeometry.closedStratumBoundaryToCompl` for `A`. It is
  the instance of `HomologicalComplex₂.totalIsoHomotopyCofiber` for the comparisons of columns
  `SymplecticGeometry.closedStratumAlongColumnSuccIso` and
  `SymplecticGeometry.closedStratumAlongColumnZeroIso`. The chains along `K` of a stratum
  `s < t` of codimension `i + 1` in `M^{≤t}` go, with the sign `(-1) ^ i` and one degree down,
  to the chains of `s` in `M^{<t}`, of codimension `i`, in the summand of the source
  (`stratifiedChainsAlongι_closedStratumAlongChainsIsoHomotopyCofiber_hom_f_succ`);
  the chains of `t` go to the relative chains of `(M^{≤t}, M^{≤t} \ A)`, in the summand of the
  target
  (`stratifiedChainsAlongι_closedStratumAlongChainsIsoHomotopyCofiber_hom_f_zero`).
  The chain map is taken as an argument `φ` with a proof that it is
  `closedStratumBoundaryToCompl`, so that its cases can be stated with their own chain maps.
* `SymplecticGeometry.closedStratumChainsIsoHomotopyCofiber`: the case `K = fun _ ↦ {p}`, the
  stratified chains of `M^{≤t}` at `p` as the homotopy cofiber of
  `SymplecticGeometry.closedStratumBoundaryToPointCompl`, with its values on the pieces
  (`SymplecticGeometry.stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_succ` and
  `SymplecticGeometry.stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_zero`). The
  case of the collar segment is
  `SymplecticGeometry.CollarChartData.segmentChainsIsoHomotopyCofiber`, in
  `StratifiedChains/CollarSegment/Cofiber.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and the proof of
  Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] [Finite S] {M : Type w} [TopologicalSpace M] {σ : M → S}
  {t : S} (p : σ ⁻¹' Iio t) (L : StratumLines σ dim C) (h : TauCeti.IsCellLike σ dim)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The chain map from the stratified chains of the boundary `M^{<t}` of the closed stratum
`M^{≤t}` at `p`, of dimension `dim t - 1`, to the relative chains of `(M^{<t}, M^{<t} \ {p})` with
coefficients in the line of `t`: the map `stratifiedChainsToPointCompl` of `M^{<t}`, a manifold
without boundary of dimension `dim t - 1`, for the coboundaries into the line of `t`
(`StratumLines.coboundaryToTop`). -/
def closedStratumBoundaryToBoundaryPointChains :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (σ ⁻¹' Iio t)))) :=
  stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
    (h.restrictPreimage (IsLowerSet.Iio t)) (h.isManifoldBoundaryPair_univ_preimage_Iio t)
    (notMem_empty p) (L.coboundaryToTop t) (L.isTopSignCompatible_coboundaryToTop t p)

theorem closedStratumBoundaryToBoundaryPointChains_def :
    closedStratumBoundaryToBoundaryPointChains p L h =
      stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) (h.isManifoldBoundaryPair_univ_preimage_Iio t)
        (notMem_empty p) (L.coboundaryToTop t) (L.isTopSignCompatible_coboundaryToTop t p) :=
  (rfl)

/-- The chain map `closedStratumBoundaryToBoundaryPointChains`, read in Tau Ceti's relative
singular chains `TopPair.singularChainComplex` of `(M^{<t}, M^{<t} \ {p})` with coefficients in the
line of `t`, which agree with the values of `TopPair.singularChainComplexFunctor` only up to
`TopPair.singularChainComplexFunctor_obj_obj`: the map `stratifiedChainsToPointComplSingularChains`
of `M^{<t}` for the coboundaries into the line of `t`. -/
def closedStratumBoundaryToBoundaryPointSingularChains :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (σ ⁻¹' Iio t)))).singularChainComplex
        (L.line t) :=
  stratifiedChainsToPointComplSingularChains p (L.restrictPreimage (Iio t)) (dim t - 1)
    (h.restrictPreimage (IsLowerSet.Iio t)) (h.isManifoldBoundaryPair_univ_preimage_Iio t)
    (notMem_empty p) (L.coboundaryToTop t) (L.isTopSignCompatible_coboundaryToTop t p)

theorem closedStratumBoundaryToBoundaryPointSingularChains_def :
    closedStratumBoundaryToBoundaryPointSingularChains p L h =
      stratifiedChainsToPointComplSingularChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) (h.isManifoldBoundaryPair_univ_preimage_Iio t)
        (notMem_empty p) (L.coboundaryToTop t) (L.isTopSignCompatible_coboundaryToTop t p) :=
  (rfl)

/-- The chain map from the stratified chains of the boundary `M^{<t}` of the closed stratum
`M^{≤t}` at `p`, of dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ A)` with
coefficients in the line of `t`, for a set `A` of `M^{≤t}` that meets `M^{<t}` at most in `p`: the
map `closedStratumBoundaryToBoundaryPointChains` to the relative chains of `(M^{<t}, M^{<t} \ {p})`,
followed by the identification of the relative chains of `M^{<t}` with those of `M^{<t}` as a
subset of `M^{≤t}`, and by the map induced by the inclusion of pairs `TopPair.inclusionToCompl`
into `(M^{≤t}, M^{≤t} \ A)`. -/
def closedStratumBoundaryToCompl {A : Set (σ ⁻¹' Iic t)}
    (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p}) :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset (Aᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  closedStratumBoundaryToBoundaryPointChains p L h ≫
    (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
    ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map (TopPair.inclusionToCompl hA)

theorem closedStratumBoundaryToCompl_def {A : Set (σ ⁻¹' Iic t)}
    (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p}) :
    closedStratumBoundaryToCompl p L h hA =
      closedStratumBoundaryToBoundaryPointChains p L h ≫
        (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl hA) :=
  (rfl)

/-- For `A' ⊆ A`, the map `closedStratumBoundaryToCompl` for `A`, followed by the map from the
relative chains of `(M^{≤t}, M^{≤t} \ A)` to those of `(M^{≤t}, M^{≤t} \ A')`, is
`closedStratumBoundaryToCompl` for `A'`. -/
@[reassoc]
theorem closedStratumBoundaryToCompl_comp_map_ofSubsetMap {A A' : Set (σ ⁻¹' Iic t)}
    (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p})
    (hAA : (Aᶜ : Set (TopCat.of (σ ⁻¹' Iic t))) ⊆ A'ᶜ) :
    closedStratumBoundaryToCompl p L h hA ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 _) hAA) =
      closedStratumBoundaryToCompl p L h
        ((inter_subset_inter_right _ (compl_subset_compl.1 hAA)).trans hA) := by
  rw [closedStratumBoundaryToCompl_def, closedStratumBoundaryToCompl_def, Category.assoc,
    Category.assoc, ← Functor.map_comp, TopPair.inclusionToCompl_comp_ofSubsetMap]

/-- On the chains of a stratum `s < t` of dimension `dim t - 1` of `M^{<t}`, the map
`closedStratumBoundaryToCompl` is the inverse of `closedStratumPieceIso` followed by the map
from the chains of the closed stratum of `s` in `M^{≤t}` along the inclusion of pairs into
`(M^{≤t}, M^{≤t} \ A)`, with the coboundary from `s` to `t` on the coefficients. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumBoundaryToCompl_f_zero {A : Set (σ ⁻¹' Iic t)}
    (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p})
    {s : S} (hst : s < t) (n : ℕ) (hs : dim s = dim t - 1 - ↑(0 : ℕ)) :
    stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟨s, hst⟩ 0 n n hs (zero_add n) ≫
        (closedStratumBoundaryToCompl p L h hA).f n =
      ((closedStratumPieceIso p L hst).inv ≫
        stratumChainsToPair (closedStratumPoint p)
          (TopPair.inclusionToCompl (B := (Iic t).restrictPreimage σ ⁻¹' Iic ⟨s, hst.le⟩)
            (fun x hx ↦ hA ⟨lt_of_le_of_lt (show σ x.val ≤ s from hx.1) hst, hx.2⟩))
          (L.coboundary hst (by push_cast at hs; omega)).hom).f n := by
  rw [closedStratumBoundaryToCompl_def, closedStratumBoundaryToBoundaryPointChains_def, comp_f,
    comp_f, stratifiedChainsι_stratifiedChainsToPointCompl_f_zero_assoc, ← comp_f, ← comp_f,
    stratumChainsToPair_comp_boundaryPointChainsRestrictPreimageIso_hom_assoc (IsLowerSet.Iio t)
      p Iio_subset_Iic_self (IsLowerSet.Iic t), stratumChainsToPair_comp_map,
    stratumPairToBoundary_comp_inclusionToCompl, closedStratumPieceIso_inv, Category.assoc,
    StratumLines.coboundaryToTop_def]

/-- On the chains of a stratum of codimension at least one of `M^{<t}`, the map
`closedStratumBoundaryToCompl` vanishes. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumBoundaryToCompl_f_succ {A : Set (σ ⁻¹' Iic t)}
    (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p})
    (s : Iio t) (i j n : ℕ) (hs : dim s = dim t - 1 - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) s (i + 1) j n hs hn ≫
        (closedStratumBoundaryToCompl p L h hA).f n = 0 := by
  rw [closedStratumBoundaryToCompl_def, closedStratumBoundaryToBoundaryPointChains_def, comp_f,
    stratifiedChainsι_stratifiedChainsToPointCompl_f_succ_assoc, zero_comp]

/-- The chain map from the stratified chains of the boundary `M^{<t}` of the closed stratum
`M^{≤t}` at `p`, of dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ {p})` with
coefficients in the line of `t`: the case `A = {p}` of `closedStratumBoundaryToCompl`. It is the map
`closedStratumBoundaryToBoundaryPointChains`, followed by the identification of the relative chains
of `M^{<t}` with those of `M^{<t}` as a subset of `M^{≤t}`, and by the map induced by the inclusion
of pairs into `(M^{≤t}, M^{≤t} \ {p})` (`closedStratumBoundaryToPointCompl_def`). -/
def closedStratumBoundaryToPointCompl :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ({closedStratumPoint p}ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  closedStratumBoundaryToCompl p L h inter_subset_right

theorem closedStratumBoundaryToPointCompl_eq_closedStratumBoundaryToCompl :
    closedStratumBoundaryToPointCompl p L h =
      closedStratumBoundaryToCompl p L h inter_subset_right :=
  (rfl)

theorem closedStratumBoundaryToPointCompl_def :
    closedStratumBoundaryToPointCompl p L h =
      closedStratumBoundaryToBoundaryPointChains p L h ≫
        (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
        boundaryPointChainsMap (closedStratumPoint p) _ (L.line t) := by
  rw [closedStratumBoundaryToPointCompl_eq_closedStratumBoundaryToCompl,
    closedStratumBoundaryToCompl_def, boundaryPointChainsMap_def]

/-- On the chains of a stratum `s < t` of dimension `dim t - 1` of `M^{<t}`, the map
`closedStratumBoundaryToPointCompl` is the inverse of `closedStratumPieceIso` followed by the map
from the chains of the closed stratum of `s` in `M^{≤t}` along the inclusion of pairs into
`(M^{≤t}, M^{≤t} \ {p})`, with the coboundary from `s` to `t` on the coefficients. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumBoundaryToPointCompl_f_zero {s : S} (hst : s < t)
    (n : ℕ) (hs : dim s = dim t - 1 - ↑(0 : ℕ)) :
    stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟨s, hst⟩ 0 n n hs (zero_add n) ≫
        (closedStratumBoundaryToPointCompl p L h).f n =
      ((closedStratumPieceIso p L hst).inv ≫
        stratumChainsToPair (closedStratumPoint p)
          (TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' Iic t))
            ((Iic t).restrictPreimage σ) ({closedStratumPoint p}ᶜ : Set (σ ⁻¹' Iic t))
            (Iic ⟨s, hst.le⟩))
          (L.coboundary hst (by push_cast at hs; omega)).hom).f n := by
  rw [closedStratumBoundaryToPointCompl_eq_closedStratumBoundaryToCompl,
    stratifiedChainsι_closedStratumBoundaryToCompl_f_zero,
    TopPair.inclusionToCompl_eq_restrictPreimagePairMap]

/-- On the chains of a stratum of codimension at least one of `M^{<t}`, the map
`closedStratumBoundaryToPointCompl` vanishes. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumBoundaryToPointCompl_f_succ (s : Iio t) (i j n : ℕ)
    (hs : dim s = dim t - 1 - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) s (i + 1) j n hs hn ≫
        (closedStratumBoundaryToPointCompl p L h).f n = 0 :=
  stratifiedChainsι_closedStratumBoundaryToCompl_f_succ p L h _ s i j n hs hn

section Along

/-! ### Along a family that is `{p}` away from `t`

Let `K` be a family of sets on the strata `Iic t` of `M^{≤t}` with `K s = {p}` for every `s ≠ t`
and `p ∈ K t`, and let `A = K t` meet `M^{<t}` at most in `p`. The stratified chains of `M^{≤t}`
along `K` are the homotopy cofiber of `closedStratumBoundaryToCompl` for `A`. The family
`fun _ ↦ {p}` gives `closedStratumChainsIsoHomotopyCofiber`, and the preimage of the family of
the collar segment gives `CollarChartData.segmentChainsIsoHomotopyCofiber`. -/

variable {K : Iic t → Set (σ ⁻¹' Iic t)} {A : Set (σ ⁻¹' Iic t)}
  (hK : ∀ s : Iic t, s.val ≠ t → K s = {closedStratumPoint p})
  (hp : closedStratumPoint p ∈ K ⟨t, le_rfl⟩) (hKA : K ⟨t, le_rfl⟩ = A)
  (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p})
  {φ : stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
      (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
    ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
      (TopPair.ofSubset (Aᶜ : Set (TopCat.of (σ ⁻¹' Iic t))))}
  (hφ : φ = closedStratumBoundaryToCompl p L h hA)

/-- The double complex of stratified chains of the closed stratum `M^{≤t}` along `K`, of
dimension `dim t`. -/
local notation "KAlong" => stratifiedChainsAlongDoubleComplex (K := K)
  (L.restrictPreimage (Iic t)) (dim t)
  (preimage_Iic_inter_subset_of_eq_singleton hK hKA hA)
  (h.restrictPreimage (IsLowerSet.Iic t))

/-- The double complex of stratified chains of the boundary `M^{<t}` at `p`, of dimension
`dim t - 1`. -/
local notation "Klt" => stratifiedChainsDoubleComplex p (L.restrictPreimage (Iio t)) (dim t - 1)
  (h.restrictPreimage (IsLowerSet.Iio t))

/-- The isomorphisms of the columns of index `i + 1` of the double complex of `M^{≤t}` along `K`
with the columns of index `i` of that of `M^{<t}`. -/
private def closedStratumAlongDoubleComplexXSuccIso (i : ℕ) : (KAlong).X (i + 1) ≅ (Klt).X i :=
  stratifiedChainsAlongDoubleComplexXIso _ _ _ _ (i + 1) ≪≫
    closedStratumAlongColumnSuccIso p L hK hp i ≪≫
    (stratifiedChainsDoubleComplexXIso _ _ _ _ i).symm

/-- The isomorphism of the column of index `0` of the double complex of `M^{≤t}` along `K` with
the relative chains of `(M^{≤t}, M^{≤t} \ A)`. -/
private def closedStratumAlongDoubleComplexXZeroIso :
    (KAlong).X 0 ≅ ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset (Aᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  stratifiedChainsAlongDoubleComplexXIso _ _ _ _ 0 ≪≫ closedStratumAlongColumnZeroIso L h hKA

private lemma closedStratumAlongDoubleComplexXZeroIso_hom :
    (closedStratumAlongDoubleComplexXZeroIso p L h hK hKA hA).hom =
      (stratifiedChainsAlongDoubleComplexXIso _ _
          (preimage_Iic_inter_subset_of_eq_singleton hK hKA hA)
          (h.restrictPreimage (IsLowerSet.Iic t)) 0).hom ≫
        biproduct.π (fun s : {s : Iic t // dim s = dim t - ↑(0 : ℕ)} ↦
          stratumChainsAlong C ((Iic t).restrictPreimage σ) K (L.line s.val.val) s.val)
          ⟨⟨t, le_rfl⟩, by simp⟩ ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl (inter_subset_right.trans hKA.symm.subset :
            (Iic t).restrictPreimage σ ⁻¹' Iic ⟨t, le_rfl⟩ ∩ A ⊆ K ⟨t, le_rfl⟩)) := by
  rw [closedStratumAlongDoubleComplexXZeroIso, Iso.trans_hom,
    closedStratumAlongColumnZeroIso_hom]

private lemma closedStratumAlongDoubleComplex_d_comm (i : ℕ) :
    (KAlong).d (i + 2) (i + 1) ≫
        (closedStratumAlongDoubleComplexXSuccIso p L h hK hp hKA hA i).hom =
      (closedStratumAlongDoubleComplexXSuccIso p L h hK hp hKA hA (i + 1)).hom ≫
        (Klt).d (i + 1) i := by
  rw [stratifiedChainsAlongDoubleComplex_d, stratifiedChainsDoubleComplex_d]
  simp only [closedStratumAlongDoubleComplexXSuccIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc,
    stratifiedChainsAlongColumnD_comp_closedStratumAlongColumnSuccIso_hom_assoc]

include hφ in
private lemma ιTotal_closedStratumAlong_f_succ (i j n : ℕ)
    (hn : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i + 1, j) = n) :
    (Klt).ιTotal (ComplexShape.down ℕ) (i + 1) j n hn ≫
      φ.f n = 0 := by
  rw [hφ, closedStratumBoundaryToCompl_def, closedStratumBoundaryToBoundaryPointChains_def, comp_f,
    stratifiedChainsToPointCompl_def,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_succ_assoc, zero_comp]

/-- On the column of index `1` of the double complex along `K`, the comparison of columns followed
by the map of `M^{<t}` on its column `0` is the first differential followed by the projection to
the summand of `t` and the inclusion of pairs into `(M^{≤t}, M^{≤t} \ A)`. -/
private lemma closedStratumAlongColumnSuccIso_hom_comp_boundaryToCompl :
    (closedStratumAlongColumnSuccIso p L hK hp 0).hom ≫
        stratifiedChainsColumnZeroToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (L.coboundaryToTop t) ≫
        (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl hA) =
      stratifiedChainsAlongColumnD (L.restrictPreimage (Iic t)) (dim t)
          (preimage_Iic_inter_subset_of_eq_singleton hK hKA hA) 0 ≫
        biproduct.π (fun s : {s : Iic t // dim s = dim t - ↑(0 : ℕ)} ↦
          stratumChainsAlong C ((Iic t).restrictPreimage σ) K (L.line s.val.val) s.val)
          ⟨⟨t, le_rfl⟩, by simp⟩ ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl (inter_subset_right.trans hKA.symm.subset :
            (Iic t).restrictPreimage σ ⁻¹' Iic ⟨t, le_rfl⟩ ∩ A ⊆ K ⟨t, le_rfl⟩)) := by
  refine biproduct.hom_ext' _ _ fun s ↦ ?_
  obtain ⟨⟨s, hsle⟩, hs⟩ := s
  have hst : s < t := lt_of_le_of_ne hsle fun e ↦ by
    subst e; push_cast at hs; omega
  -- The summand of `s` in `ι_closedStratumAlongColumnSuccIso_hom` is written with the lines of
  -- `L`, where `ι_stratifiedChainsColumnZeroToPointCompl` has those of
  -- `L.restrictPreimage (Iio t)`; they agree by unfolding `StratumLines.restrictPreimage`, which
  -- `rw` does not do, so the latter is restated here.
  have hι : biproduct.ι (fun s : {s : Iio t // dim s = dim t - 1 - ↑(0 : ℕ)} ↦
        stratumChains C ((Iio t).restrictPreimage σ) p (L.line s.val.val) s.val)
        ⟨⟨s, hst⟩, by push_cast at hs ⊢; omega⟩ ≫
        stratifiedChainsColumnZeroToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (L.coboundaryToTop t) =
      stratumChainsToPair p
        (TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' Iio t)) ((Iio t).restrictPreimage σ)
          ({p}ᶜ : Set (σ ⁻¹' Iio t)) (Iic ⟨s, hst⟩))
        (L.coboundaryToTop t ⟨s, hst⟩ (by push_cast at hs ⊢; omega)) :=
    ι_stratifiedChainsColumnZeroToPointCompl (L := L.restrictPreimage (Iio t)) (d := dim t - 1) ..
  rw [ι_closedStratumAlongColumnSuccIso_hom_assoc p L hK hp 0 hst hs, reassoc_of% hι,
    stratumChainsToPair_comp_boundaryPointChainsRestrictPreimageIso_hom_assoc (IsLowerSet.Iio t)
      p Iio_subset_Iic_self (IsLowerSet.Iic t), stratumChainsToPair_comp_map,
    closedStratumPieceIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [stratumChainsAlongHom_def, map_comp_stratumChainsAlongToPair,
    ι_stratifiedChainsAlongColumnD_π_of_lt_assoc (L.restrictPreimage (Iic t)) (dim t) _ 0
      ⟨⟨s, hsle⟩, hs⟩ ⟨⟨t, le_rfl⟩, by simp⟩ (Subtype.mk_lt_mk.2 hst),
    stratumChainsAlongMap_def, stratumChainsAlongToPair_comp_map,
    stratumPairAlongMap_comp_inclusionToCompl (hs := fun x hx ↦ by
      rw [hK ⟨s, hsle⟩ hst.ne]
      exact hA ⟨lt_of_le_of_lt (show σ x.val ≤ s from hx.1) hst, hx.2⟩),
    StratumLines.coboundaryToTop_def]
  congr 1
  rw [stratumPairToBoundary_comp_inclusionToCompl]
  exact stratumPairAlongMap_comp_inclusionToCompl (σ := (Iic t).restrictPreimage σ) ..

include hφ in
private lemma ιTotal_closedStratumAlong_f_zero (q : ℕ) :
    (Klt).ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫ φ.f q =
      (closedStratumAlongDoubleComplexXSuccIso p L h hK hp hKA hA 0).inv.f q ≫
        ((KAlong).d 1 0).f q ≫
          (closedStratumAlongDoubleComplexXZeroIso p L h hK hKA hA).hom.f q := by
  subst hφ
  have key : (closedStratumAlongDoubleComplexXSuccIso p L h hK hp hKA hA 0).hom.f q ≫
      (Klt).ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫
        (closedStratumBoundaryToCompl p L h hA).f q =
      ((KAlong).d 1 0).f q ≫
        (closedStratumAlongDoubleComplexXZeroIso p L h hK hKA hA).hom.f q := by
    rw [closedStratumBoundaryToCompl_def, closedStratumBoundaryToBoundaryPointChains_def, comp_f,
      comp_f, stratifiedChainsToPointCompl_def,
      HomologicalComplex₂.ιTotal_totalAugmentation_f_zero_assoc,
      closedStratumAlongDoubleComplexXZeroIso_hom, stratifiedChainsAlongDoubleComplex_d]
    simp only [closedStratumAlongDoubleComplexXSuccIso, Iso.trans_hom, Iso.symm_hom, ← comp_f,
      Category.assoc, Iso.inv_hom_id_assoc,
      closedStratumAlongColumnSuccIso_hom_comp_boundaryToCompl p L hK hp hKA hA]
  rw [← key, ← comp_f_assoc, Iso.inv_hom_id, id_f, Category.id_comp]

/-- **The stratified chains of a closed stratum along a family as a homotopy cofiber** (Pardon,
Example 6.2.1 and the proof of Proposition 6.2.3). Let `σ` be a cell-like stratification by a
finite poset, `t` a stratum and `p` a point of the boundary `M^{<t}` of the closed stratum
`M^{≤t}`. Let
`K` be a family of sets on the strata of `M^{≤t}` with `K s = {p}` for `s ≠ t` and `p ∈ K t`,
and suppose that `A = K t` meets `M^{<t}` at most in `p`. Then the stratified chains of `M^{≤t}`
along `K`, of dimension `dim t`, are isomorphic to the homotopy cofiber of
`closedStratumBoundaryToCompl` for `A`, from the stratified chains of `M^{<t}` at `p`, of
dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ A)` with coefficients in the
line of `t`. Pardon uses this splitting of the closed stratum inside his proof, for the
complexes of an implicit atlas; here it is stated for relative chains. -/
def closedStratumAlongChainsIsoHomotopyCofiber :
    stratifiedChainsAlong (K := K) (L.restrictPreimage (Iic t)) (dim t)
        (preimage_Iic_inter_subset_of_eq_singleton hK hKA hA)
        (h.restrictPreimage (IsLowerSet.Iic t)) ≅
      homotopyCofiber φ :=
  HomologicalComplex₂.totalIsoHomotopyCofiber
    (closedStratumAlongDoubleComplexXSuccIso p L h hK hp hKA hA)
    (closedStratumAlongDoubleComplexXZeroIso p L h hK hKA hA)
    φ (closedStratumAlongDoubleComplex_d_comm p L h hK hp hKA hA)
    (ιTotal_closedStratumAlong_f_zero p L h hK hp hKA hA hφ)
    (ιTotal_closedStratumAlong_f_succ p L h hA hφ)

/-- On the chains of `t` along `K`, the stratum of codimension `0` of `M^{≤t}`, the isomorphism
`closedStratumAlongChainsIsoHomotopyCofiber` is the map of relative chains of the inclusion of
pairs into `(M^{≤t}, M^{≤t} \ A)`, followed by the inclusion of these in the homotopy cofiber. -/
@[reassoc]
theorem stratifiedChainsAlongι_closedStratumAlongChainsIsoHomotopyCofiber_hom_f_zero (n : ℕ) :
    stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
        (preimage_Iic_inter_subset_of_eq_singleton hK hKA hA)
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨t, le_rfl⟩ 0 n n (by simp) (zero_add n) ≫
        (closedStratumAlongChainsIsoHomotopyCofiber p L h hK hp hKA hA hφ).hom.f n =
      (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl (inter_subset_right.trans hKA.symm.subset :
            (Iic t).restrictPreimage σ ⁻¹' Iic ⟨t, le_rfl⟩ ∩ A ⊆ K ⟨t, le_rfl⟩))).f n ≫
        homotopyCofiber.inrX φ n := by
  rw [stratifiedChainsAlongι_def, Category.assoc, Category.assoc,
    closedStratumAlongChainsIsoHomotopyCofiber,
    HomologicalComplex₂.ιTotal_totalIsoHomotopyCofiber_hom_f_zero,
    closedStratumAlongDoubleComplexXZeroIso_hom]
  simp only [← comp_f_assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc]

/-- On the chains along `K` of a stratum `s < t` of codimension `i + 1` of `M^{≤t}`, the
isomorphism `closedStratumAlongChainsIsoHomotopyCofiber` is `(-1) ^ i` times the map to the
chains of `s` at `p`, followed by `closedStratumPieceIso`, to the chains of `s` as a stratum of
codimension `i` of `M^{<t}`, by the inclusion of these in the stratified chains of `M^{<t}`, one
degree down, and by the inclusion of those in the homotopy cofiber. -/
@[reassoc]
theorem stratifiedChainsAlongι_closedStratumAlongChainsIsoHomotopyCofiber_hom_f_succ {s : S}
    (hst : s < t) (i j n : ℕ) (hs : dim s = dim t - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
        (preimage_Iic_inter_subset_of_eq_singleton hK hKA hA)
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst.le⟩ (i + 1) j n hs hn ≫
        (closedStratumAlongChainsIsoHomotopyCofiber p L h hK hp hKA hA hφ).hom.f n =
      ((-1 : ℤˣ) ^ i) • ((stratumChainsAlongHom ((Iic t).restrictPreimage σ) K
          (fun _ ↦ {closedStratumPoint p})
          (preimage_Iic_inter_singleton_closedStratumPoint_subset
            (closedStratumPoint_mem_of_eq_singleton hK hp)) (L.line s) ⟨s, hst.le⟩).f j ≫
        (closedStratumPieceIso p L hst).hom.f j ≫
        stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) ⟨s, hst⟩ i j (i + j)
          (by push_cast at hs ⊢; omega) rfl ≫
        homotopyCofiber.inlX φ (i + j) n
          (ComplexShape.down_mk _ _ (by omega))) := by
  rw [stratifiedChainsAlongι_def, Category.assoc, Category.assoc,
    closedStratumAlongChainsIsoHomotopyCofiber,
    HomologicalComplex₂.ιTotal_totalIsoHomotopyCofiber_hom_f_succ _ _ _ _ _ _ i j (i + j) n hn rfl
      (ComplexShape.down_mk _ _ (by omega))]
  simp only [closedStratumAlongDoubleComplexXSuccIso, Iso.trans_hom, Iso.symm_hom, comp_f,
    Units.smul_def, Preadditive.comp_zsmul, Category.assoc, stratifiedChainsι_def]
  congr 1
  simp only [← comp_f_assoc, Iso.inv_hom_id_assoc]
  rw [ι_closedStratumAlongColumnSuccIso_hom_assoc p L hK hp i hst hs]

end Along

/-- **The stratified chains of a closed stratum as a homotopy cofiber** (Pardon, Example 6.2.1
and the proof of Proposition 6.2.3). Let `σ` be a cell-like stratification by a finite poset, `t` a
stratum and `p` a point of the boundary `M^{<t}` of the closed stratum `M^{≤t}`. Then the stratified
chains of `M^{≤t}` at `p`, of dimension `dim t`, are isomorphic to the homotopy cofiber of
`closedStratumBoundaryToPointCompl`, from the stratified chains of `M^{<t}` at `p`, of dimension
`dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ {p})` with coefficients in the line of
`t`. It is `closedStratumAlongChainsIsoHomotopyCofiber` for the family `fun _ ↦ {p}`. Pardon uses
this splitting of the closed stratum inside his proof, for the complexes of an implicit atlas;
here it is stated for the relative chains at a single point. -/
def closedStratumChainsIsoHomotopyCofiber :
    stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t)) ≅
      homotopyCofiber (closedStratumBoundaryToPointCompl p L h) :=
  closedStratumAlongChainsIsoHomotopyCofiber p L h (K := fun _ ↦ {closedStratumPoint p})
    (fun _ _ ↦ rfl) (mem_singleton _) rfl inter_subset_right
    (closedStratumBoundaryToPointCompl_eq_closedStratumBoundaryToCompl p L h)

theorem closedStratumChainsIsoHomotopyCofiber_eq_closedStratumAlongChainsIsoHomotopyCofiber :
    closedStratumChainsIsoHomotopyCofiber p L h =
      closedStratumAlongChainsIsoHomotopyCofiber p L h (K := fun _ ↦ {closedStratumPoint p})
        (fun _ _ ↦ rfl) (mem_singleton _) rfl inter_subset_right
        (closedStratumBoundaryToPointCompl_eq_closedStratumBoundaryToCompl p L h) :=
  (rfl)

/-- On the chains of `t`, the stratum of codimension `0` of `M^{≤t}`, the isomorphism
`closedStratumChainsIsoHomotopyCofiber` is `stratumChainsIsoOfForallLE`, to the relative chains
of `(M^{≤t}, M^{≤t} \ {p})`, followed by the inclusion of these in the homotopy cofiber. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_zero (n : ℕ) :
    stratifiedChainsι (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨t, le_rfl⟩ 0 n n (by simp) (zero_add n) ≫
        (closedStratumChainsIsoHomotopyCofiber p L h).hom.f n =
      (stratumChainsIsoOfForallLE (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
          (closedStratumPoint p) (fun x ↦ x.property) (L.line t)).hom.f n ≫
        homotopyCofiber.inrX (closedStratumBoundaryToPointCompl p L h) n := by
  rw [closedStratumChainsIsoHomotopyCofiber_eq_closedStratumAlongChainsIsoHomotopyCofiber,
    stratifiedChainsAlongι_closedStratumAlongChainsIsoHomotopyCofiber_hom_f_zero,
    stratumChainsIsoOfForallLE_hom (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
      (closedStratumPoint p) (fun x ↦ x.property),
    ← TopPair.inclusionToCompl_eq_restrictPreimagePairMap]

/-- On the chains of a stratum `s < t` of codimension `i + 1` of `M^{≤t}`, the isomorphism
`closedStratumChainsIsoHomotopyCofiber` is `(-1) ^ i` times `closedStratumPieceIso`, to the
chains of `s` as a stratum of codimension `i` of `M^{<t}`, followed by the inclusion of these
in the stratified chains of `M^{<t}`, one degree down, and by the inclusion of those in the
homotopy cofiber. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_succ {s : S} (hst : s < t)
    (i j n : ℕ) (hs : dim s = dim t - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsι (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst.le⟩ (i + 1) j n hs hn ≫
        (closedStratumChainsIsoHomotopyCofiber p L h).hom.f n =
      ((-1 : ℤˣ) ^ i) • ((closedStratumPieceIso p L hst).hom.f j ≫
        stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) ⟨s, hst⟩ i j (i + j)
          (by push_cast at hs ⊢; omega) rfl ≫
        homotopyCofiber.inlX (closedStratumBoundaryToPointCompl p L h) (i + j) n
          (ComplexShape.down_mk _ _ (by omega))) := by
  rw [closedStratumChainsIsoHomotopyCofiber_eq_closedStratumAlongChainsIsoHomotopyCofiber,
    stratifiedChainsAlongι_closedStratumAlongChainsIsoHomotopyCofiber_hom_f_succ,
    stratumChainsAlongHom_self, id_f, Category.id_comp]

end SymplecticGeometry

end
