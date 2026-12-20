/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.ClosedStratumCofiber
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.CollarChart

/-!
# The boundary of a closed stratum mapped to the chains away from a collar segment

Let `σ : M → S` be a cell-like stratification by a finite poset, `t : S`, and `p` a point of the
boundary `M^{<t} = σ ⁻¹' Iio t` of the closed stratum `Y = M^{≤t} = σ ⁻¹' Iic t`, with `M^{<t}` a
manifold without boundary of dimension `dim t - 1`. The chain map
`SymplecticGeometry.closedStratumBoundaryToPointCompl` sends the stratified chains of `M^{<t}` at
`p` to the relative chains of `(Y, Y \ {p})`, and the stratified chains of `Y` at `p` are its
homotopy cofiber (`SymplecticGeometry.closedStratumChainsIsoHomotopyCofiber`). For collar data `c`
of `M^{<t}` in `Y` at `p`, this file lifts that map to the relative chains of
`(Y, Y \ c.segment)`, a step of Pardon's Example 6.2.1 and proof of Proposition 6.2.3: the
chains along the collar segment see the point `q` of the segment at depth `1 / 2`, which
`M^{<t}` misses.

* `SymplecticGeometry.boundaryPointPairToCompl`: for subsets `B` and `A` of `M` with
  `B ∩ A ⊆ {p}`, the inclusion of pairs `(B, B \ {p}) ⟶ (M, M \ A)`. For `A = {p}` it is
  `SymplecticGeometry.boundaryPointPairMap`
  (`SymplecticGeometry.boundaryPointPairToCompl_singleton`),
  it is natural in `A` (`SymplecticGeometry.boundaryPointPairToCompl_comp_ofSubsetMap`), and its
  map of relative chains vanishes when `B` misses `A`
  (`SymplecticGeometry.map_boundaryPointPairToCompl_eq_zero`).
* `SymplecticGeometry.closedStratumBoundaryToSegmentCompl`: the chain map from the stratified
  chains of `M^{<t}` at `p`, of dimension `dim t - 1`, to the relative chains of
  `(Y, Y \ c.segment)` with coefficients in the line of `t`. It is built as
  `SymplecticGeometry.closedStratumBoundaryToPointCompl`, with `boundaryPointPairToCompl` for the
  set `c.segment` in place of `boundaryPointPairMap`; this is a map of pairs because `M^{<t}`
  meets the segment only in `p`
  (`SymplecticGeometry.CollarChartData.preimage_val_inter_preimage_val_segment_subset`).
* `SymplecticGeometry.closedStratumBoundaryToSegmentCompl_comp_map_singleton`: followed by the
  map to the relative chains of `(Y, Y \ {p})`, it is `closedStratumBoundaryToPointCompl`.
* `SymplecticGeometry.closedStratumBoundaryToSegmentCompl_comp_map_collar_half`: followed by the
  map to the relative chains of `(Y, Y \ {q})`, it vanishes, since `q ∉ M^{<t}`
  (`SymplecticGeometry.CollarChartData.collar_half_notMem`).
* `SymplecticGeometry.stratifiedChainsι_closedStratumBoundaryToSegmentCompl_f_succ`: it vanishes
  on the strata of `M^{<t}` of codimension at least one.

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

/-! ### The inclusion of the pair of a subset into the complement of a set -/

section PairToCompl

variable {M : Type w} [TopologicalSpace M] (p : M) {B A : Set M}

/-- For subsets `B` and `A` of `M` with `B ∩ A ⊆ {p}`, the inclusion of pairs
`(B, B \ {p}) ⟶ (M, M \ A)`. -/
def boundaryPointPairToCompl (hA : B ∩ A ⊆ {p}) :
    boundaryPointPair p B ⟶ TopPair.ofSubset (Aᶜ : Set (TopCat.of M)) :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.subtypeVal B))
    (TopCat.ofHom ⟨fun x ↦ ⟨x.val, fun hx ↦ x.property.2 (hA ⟨x.property.1, hx⟩)⟩,
      by fun_prop⟩)
    (by ext; rfl)

/-- The map of ambient spaces of `boundaryPointPairToCompl` is the inclusion `B ⊆ M`. -/
theorem boundaryPointPairToCompl_fst (hA : B ∩ A ⊆ {p}) :
    TopPair.Hom.fst (boundaryPointPairToCompl p hA) =
      TopCat.ofHom (ContinuousMap.subtypeVal B) :=
  (rfl)

/-- For `A = {p}`, the inclusion `boundaryPointPairToCompl` is `boundaryPointPairMap`. -/
theorem boundaryPointPairToCompl_singleton :
    boundaryPointPairToCompl p (inter_subset_right : B ∩ {p} ⊆ {p}) = boundaryPointPairMap p B :=
  TopPair.hom_ext_of_fst _ (by rw [boundaryPointPairToCompl_fst, boundaryPointPairMap_fst])

/-- For `A' ⊆ A`, the inclusion of pairs into `(M, M \ A)` followed by the inclusion
`(M, M \ A) ⟶ (M, M \ A')` is the inclusion into `(M, M \ A')`. -/
@[reassoc]
theorem boundaryPointPairToCompl_comp_ofSubsetMap {A' : Set M} (hA'A : A' ⊆ A)
    (hA : B ∩ A ⊆ {p}) :
    boundaryPointPairToCompl p hA ≫
        TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 hA'A) =
      boundaryPointPairToCompl p ((inter_subset_inter_right _ hA'A).trans hA) :=
  TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp]
    exact (congrArg (_ ≫ ·) (TopPair.ofSubsetMap_fst _ _)).trans (Category.comp_id _))

/-- When `B` misses `A`, the map of relative chains along the inclusion of pairs
`(B, B \ {p}) ⟶ (M, M \ A)` vanishes: its map of ambient spaces lands in `M \ A`. -/
theorem map_boundaryPointPairToCompl_eq_zero {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Preadditive C] (hA : B ∩ A ⊆ {p}) (hBA : B ∩ A = ∅) (R : C) :
    ((TopPair.singularChainComplexFunctor C).obj R).map (boundaryPointPairToCompl p hA) = 0 := by
  rw [TopPair.singularChainComplexFunctor_obj_map,
    TopPair.singularChainComplexMap_eq_zero_of_fac (boundaryPointPairToCompl p hA) R
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, fun hx ↦ hBA.subset ⟨x.property, hx⟩⟩, by fun_prop⟩)
      (TopCat.ext fun _ ↦ rfl),
    zero_comp, comp_zero]

end PairToCompl

/-! ### The map from the boundary of a closed stratum -/

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] [Finite S] {M : Type w} [TopologicalSpace M] {σ : M → S}
  {t : S} (p : σ ⁻¹' Iio t) (L : StratumLines σ dim C) (h : TauCeti.IsCellLike σ dim)
  (hM : TauCeti.IsManifoldBoundaryPair (univ : Set (σ ⁻¹' Iio t)) ∅ (dim t - 1))
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) (p : M) E)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The chain map from the stratified chains of the boundary `M^{<t}` of the closed stratum
`Y = M^{≤t}` at `p`, of dimension `dim t - 1`, to the relative chains of `(Y, Y \ c.segment)` with
coefficients in the line of `t`, for collar data `c` of `M^{<t}` in `Y` at `p`, when `M^{<t}` is
a manifold without boundary of dimension `dim t - 1`: the map `stratifiedChainsToPointCompl` of
`M^{<t}` for the coboundaries into the line of `t`, followed by the identification of the
relative chains of `M^{<t}` with those of `M^{<t}` as a subset of `Y`, and by the map induced by
the inclusion of pairs into `(Y, Y \ c.segment)`. -/
def closedStratumBoundaryToSegmentCompl :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ((Subtype.val ⁻¹' c.segment)ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
      (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p) (L.coboundaryToTop t)
      (L.isTopSignCompatible_coboundaryToTop t p) ≫
    (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
    ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
      (boundaryPointPairToCompl (closedStratumPoint p)
        c.preimage_val_inter_preimage_val_segment_subset)

theorem closedStratumBoundaryToSegmentCompl_def :
    closedStratumBoundaryToSegmentCompl p L h hM c =
      stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p) (L.coboundaryToTop t)
          (L.isTopSignCompatible_coboundaryToTop t p) ≫
        (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (boundaryPointPairToCompl (closedStratumPoint p)
            c.preimage_val_inter_preimage_val_segment_subset) :=
  (rfl)

/-- The map `closedStratumBoundaryToSegmentCompl`, to the relative chains of
`(Y, Y \ c.segment)`, followed by the map to the relative chains of `(Y, Y \ {p})`, is
`closedStratumBoundaryToPointCompl`. -/
@[reassoc]
theorem closedStratumBoundaryToSegmentCompl_comp_map_singleton :
    closedStratumBoundaryToSegmentCompl p L h hM c ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2 c.mem_segment))) =
      closedStratumBoundaryToPointCompl p L h hM := by
  rw [closedStratumBoundaryToSegmentCompl_def, closedStratumBoundaryToPointCompl_def,
    Category.assoc, Category.assoc, ← Functor.map_comp, boundaryPointChainsMap_def]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Functor.congr_map _
    ((boundaryPointPairToCompl_comp_ofSubsetMap (A' := {closedStratumPoint p}) _
      (singleton_subset_iff.2 c.mem_segment) _).trans
      (boundaryPointPairToCompl_singleton _))))

/-- The map `closedStratumBoundaryToSegmentCompl`, to the relative chains of
`(Y, Y \ c.segment)`, followed by the map to the relative chains of `(Y, Y \ {q})`, for the point
`q` of the collar segment at depth `1 / 2`, vanishes: `M^{<t}` does not contain `q`. -/
@[reassoc]
theorem closedStratumBoundaryToSegmentCompl_comp_map_collar_half :
    closedStratumBoundaryToSegmentCompl p L h hM c ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment))) =
      0 := by
  have hq : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩
      {c.collar (c.base, TauCeti.CollarModel.half)} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ c.collar_half_notMem ((mem_singleton_iff.1 hx.2) ▸ hx.1)
  rw [closedStratumBoundaryToSegmentCompl_def, Category.assoc, Category.assoc, ← Functor.map_comp]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Functor.congr_map
    ((TopPair.singularChainComplexFunctor C).obj (L.line t))
    (boundaryPointPairToCompl_comp_ofSubsetMap (closedStratumPoint p)
      (singleton_subset_iff.2 c.collar_half_mem_segment) _)).trans
      (map_boundaryPointPairToCompl_eq_zero _ _ hq _)))).trans ?_
  rw [comp_zero, comp_zero]

/-- On the chains of a stratum of codimension at least one of `M^{<t}`, the map
`closedStratumBoundaryToSegmentCompl` vanishes. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumBoundaryToSegmentCompl_f_succ (s : Iio t) (i j n : ℕ)
    (hs : dim s = dim t - 1 - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) s (i + 1) j n hs hn ≫
        (closedStratumBoundaryToSegmentCompl p L h hM c).f n = 0 := by
  rw [closedStratumBoundaryToSegmentCompl_def, comp_f,
    stratifiedChainsι_stratifiedChainsToPointCompl_f_succ_assoc, zero_comp]

end SymplecticGeometry

end
