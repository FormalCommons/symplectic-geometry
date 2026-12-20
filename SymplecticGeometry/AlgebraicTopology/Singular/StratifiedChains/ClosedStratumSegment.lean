/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.ClosedStratumCofiber
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.CollarChart
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap

/-!
# The boundary of a closed stratum mapped to the chains away from a collar segment

Let `σ : M → S` be a cell-like stratification by a finite poset, `t : S`, and `p` a point of the
boundary `M^{<t} = σ ⁻¹' Iio t` of the closed stratum `Y = M^{≤t} = σ ⁻¹' Iic t`, which is a
manifold without boundary of dimension `dim t - 1` since `σ` is cell-like
(`TauCeti.IsCellLike.isManifoldBoundaryPair_univ_preimage_Iio`). The chain map
`SymplecticGeometry.closedStratumBoundaryToPointCompl` sends the stratified chains of `M^{<t}` at
`p` to the relative chains of `(Y, Y \ {p})`, and the stratified chains of `Y` at `p` are its
homotopy cofiber (`SymplecticGeometry.closedStratumChainsIsoHomotopyCofiber`). For collar data `c`
of `M^{<t}` in `Y` at `p`, this file lifts that map to the relative chains of
`(Y, Y \ c.segment)`, a step of Pardon's Example 6.2.1 and proof of Proposition 6.2.3: the
chains along the collar segment see the point `q` of the segment at depth `1 / 2`, which
`M^{<t}` misses.

* `SymplecticGeometry.closedStratumBoundaryToSegmentCompl`: the chain map from the stratified
  chains of `M^{<t}` at `p`, of dimension `dim t - 1`, to the relative chains of
  `(Y, Y \ c.segment)` with coefficients in the line of `t`. It is the case `A = c.segment` of
  `SymplecticGeometry.closedStratumBoundaryToCompl`, which applies because `M^{<t}` meets the
  segment only in `p`
  (`SymplecticGeometry.CollarChartData.preimage_val_inter_preimage_val_segment_subset`). Read in
  Tau Ceti's relative singular chains `TopPair.singularChainComplex`, it is
  `SymplecticGeometry.closedStratumBoundaryToSegmentComplSingularChains`.
* `SymplecticGeometry.closedStratumBoundaryToSegmentCompl_comp_map_singleton`: followed by the
  map to the relative chains of `(Y, Y \ {p})`, it is `closedStratumBoundaryToPointCompl`.
* `SymplecticGeometry.closedStratumBoundaryToSegmentCompl_comp_map_collar_half`: followed by the
  map to the relative chains of `(Y, Y \ {q})`, it vanishes, since `q ∉ M^{<t}`
  (`SymplecticGeometry.CollarChartData.collar_half_notMem`).
* `SymplecticGeometry.stratifiedChainsι_closedStratumBoundaryToSegmentCompl_f_zero` and
  `SymplecticGeometry.stratifiedChainsι_closedStratumBoundaryToSegmentCompl_f_succ`: its values
  on the pieces. On the chains of a stratum `s < t` of dimension `dim t - 1` it is, through
  `SymplecticGeometry.closedStratumPieceIso`, the map along the inclusion of the closed stratum
  of `s` into `(Y, Y \ c.segment)` with the coboundary from `s` to `t`, and it vanishes on the
  strata of `M^{<t}` of codimension at least one.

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

/-! ### The map from the boundary of a closed stratum -/

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] [Finite S] {M : Type w} [TopologicalSpace M] {σ : M → S}
  {t : S} (p : σ ⁻¹' Iio t) (L : StratumLines σ dim C) (h : TauCeti.IsCellLike σ dim)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) (p : M) E)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The chain map from the stratified chains of the boundary `M^{<t}` of the closed stratum
`Y = M^{≤t}` at `p`, of dimension `dim t - 1`, to the relative chains of `(Y, Y \ c.segment)` with
coefficients in the line of `t`, for collar data `c` of `M^{<t}` in `Y` at `p`: the case
`A = c.segment` of `closedStratumBoundaryToCompl`. It is the map
`closedStratumBoundaryToBoundaryPointChains`, followed by the identification of the relative
chains of `M^{<t}` with those of `M^{<t}` as a subset of `Y`, and by the map induced by the
inclusion of pairs into `(Y, Y \ c.segment)` (`closedStratumBoundaryToSegmentCompl_def`). -/
def closedStratumBoundaryToSegmentCompl :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ((Subtype.val ⁻¹' c.segment)ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  closedStratumBoundaryToCompl p L h c.preimage_val_inter_preimage_val_segment_subset

theorem closedStratumBoundaryToSegmentCompl_eq_closedStratumBoundaryToCompl :
    closedStratumBoundaryToSegmentCompl p L h c =
      closedStratumBoundaryToCompl p L h c.preimage_val_inter_preimage_val_segment_subset :=
  (rfl)

theorem closedStratumBoundaryToSegmentCompl_def :
    closedStratumBoundaryToSegmentCompl p L h c =
      closedStratumBoundaryToBoundaryPointChains p L h ≫
        (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl c.preimage_val_inter_preimage_val_segment_subset) := by
  rw [closedStratumBoundaryToSegmentCompl_eq_closedStratumBoundaryToCompl,
    closedStratumBoundaryToCompl_def]

/-- The chain map `closedStratumBoundaryToSegmentCompl`, read in Tau Ceti's relative singular
chains `TopPair.singularChainComplex` of `(Y, Y \ c.segment)` with coefficients in the line of
`t`, which agree with the values of `TopPair.singularChainComplexFunctor` only up to
`TopPair.singularChainComplexFunctor_obj_obj`. -/
def closedStratumBoundaryToSegmentComplSingularChains :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      (TopPair.ofSubset
        ((Subtype.val ⁻¹' c.segment)ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))).singularChainComplex
        (L.line t) :=
  closedStratumBoundaryToSegmentCompl p L h c ≫
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)

theorem closedStratumBoundaryToSegmentComplSingularChains_def :
    closedStratumBoundaryToSegmentComplSingularChains p L h c =
      closedStratumBoundaryToSegmentCompl p L h c ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) :=
  (rfl)

/-- On the chains of a stratum `s < t` of dimension `dim t - 1` of `M^{<t}`, the map
`closedStratumBoundaryToSegmentCompl` is the inverse of `closedStratumPieceIso` followed by the
map from the chains of the closed stratum of `s` in `Y` along the inclusion of pairs into
`(Y, Y \ c.segment)`, with the coboundary from `s` to `t` on the coefficients. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumBoundaryToSegmentCompl_f_zero {s : S} (hst : s < t)
    (n : ℕ) (hs : dim s = dim t - 1 - ↑(0 : ℕ)) :
    stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟨s, hst⟩ 0 n n hs (zero_add n) ≫
        (closedStratumBoundaryToSegmentCompl p L h c).f n =
      ((closedStratumPieceIso p L hst).inv ≫
        stratumChainsToPair (closedStratumPoint p)
          (TopPair.inclusionToCompl (B := (Iic t).restrictPreimage σ ⁻¹' Iic ⟨s, hst.le⟩)
            (A := Subtype.val ⁻¹' c.segment) fun x hx ↦
              c.preimage_val_inter_preimage_val_segment_subset
                ⟨lt_of_le_of_lt (show σ x.val ≤ s from hx.1) hst, hx.2⟩)
          (L.coboundary hst (by push_cast at hs; omega)).hom).f n :=
  stratifiedChainsι_closedStratumBoundaryToCompl_f_zero p L h _ hst n hs

/-- The map `closedStratumBoundaryToSegmentCompl`, to the relative chains of
`(Y, Y \ c.segment)`, followed by the map to the relative chains of `(Y, Y \ {p})`, is
`closedStratumBoundaryToPointCompl`. -/
@[reassoc]
theorem closedStratumBoundaryToSegmentCompl_comp_map_singleton :
    closedStratumBoundaryToSegmentCompl p L h c ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2 c.mem_segment))) =
      closedStratumBoundaryToPointCompl p L h := by
  rw [closedStratumBoundaryToSegmentCompl_eq_closedStratumBoundaryToCompl,
    closedStratumBoundaryToCompl_comp_map_ofSubsetMap,
    closedStratumBoundaryToPointCompl_eq_closedStratumBoundaryToCompl]

/-- The map `closedStratumBoundaryToSegmentCompl`, to the relative chains of
`(Y, Y \ c.segment)`, followed by the map to the relative chains of `(Y, Y \ {q})`, for the point
`q` of the collar segment at depth `1 / 2`, vanishes: `M^{<t}` does not contain `q`. -/
@[reassoc]
theorem closedStratumBoundaryToSegmentCompl_comp_map_collar_half :
    closedStratumBoundaryToSegmentCompl p L h c ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment))) =
      0 := by
  have hq : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩
      {c.collar (c.base, TauCeti.CollarModel.half)} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ c.collar_half_notMem ((mem_singleton_iff.1 hx.2) ▸ hx.1)
  rw [closedStratumBoundaryToSegmentCompl_eq_closedStratumBoundaryToCompl,
    closedStratumBoundaryToCompl_comp_map_ofSubsetMap, closedStratumBoundaryToCompl_def,
    TopPair.map_inclusionToCompl_eq_zero _ hq, comp_zero, comp_zero]

/-- On the chains of a stratum of codimension at least one of `M^{<t}`, the map
`closedStratumBoundaryToSegmentCompl` vanishes. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumBoundaryToSegmentCompl_f_succ (s : Iio t) (i j n : ℕ)
    (hs : dim s = dim t - 1 - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) s (i + 1) j n hs hn ≫
        (closedStratumBoundaryToSegmentCompl p L h c).f n = 0 :=
  stratifiedChainsι_closedStratumBoundaryToCompl_f_succ p L h _ s i j n hs hn

end SymplecticGeometry

end
