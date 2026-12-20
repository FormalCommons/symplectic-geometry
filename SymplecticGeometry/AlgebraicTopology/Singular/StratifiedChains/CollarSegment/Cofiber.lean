/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.ClosedStratumSegment
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.Columns
public import TauCeti.Algebra.Homology.HomotopyCofiber
import SymplecticGeometry.Algebra.Homology.TotalComplex.HomotopyCofiber
import TauCeti.Topology.Stratification.Dimension

/-!
# The stratified chains of a closed stratum along the collar segment family as a homotopy cofiber

Let `σ : M → S` be a cell-like stratification by a finite poset, `t : S`, and `p` a point of the
boundary `M^{<t}` of the closed stratum `Y = M^{≤t}`, with `M^{<t}` a manifold without boundary
of dimension `dim t - 1`. For collar data `c` of `M^{<t}` in `Y` at `p`, this file identifies the
stratified chains of `Y` along the preimage `s ↦ Subtype.val ⁻¹' c.segmentFamily s` of the family
of the collar segment, of dimension `dim t`, with the homotopy cofiber of the chain map
`SymplecticGeometry.closedStratumBoundaryToSegmentCompl`, from the stratified chains of `M^{<t}`
at `p` to the relative chains of `(Y, Y \ c.segment)`. This is the variant along the collar
segment of `SymplecticGeometry.closedStratumChainsIsoHomotopyCofiber`, a step of Pardon's
Example 6.2.1 and proof of Proposition 6.2.3, and it is built in the same way, from the
comparisons of columns of `CollarSegment/Columns.lean`.

* `SymplecticGeometry.CollarChartData.segmentChainsIsoHomotopyCofiber`: the isomorphism, an
  instance of `HomologicalComplex₂.totalIsoHomotopyCofiber` for the comparisons of columns
  `SymplecticGeometry.CollarChartData.segmentColumnSuccIso` and
  `SymplecticGeometry.CollarChartData.segmentColumnZeroIso`. On the chains of `t` it is the map
  of relative chains into `(Y, Y \ c.segment)`
  (`CollarChartData.stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_zero`),
  and on the chains of a stratum `s < t` of codimension `i + 1` it is `(-1) ^ i` times the map to
  the chains at `p`, followed by `SymplecticGeometry.closedStratumPieceIso`, into the summand of
  the source
  (`CollarChartData.stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_succ`).
* `SymplecticGeometry.CollarChartData.segmentChainsIsoHomotopyCofiber_hom_comp_mapArrowHom`: the
  isomorphism is compatible with the one at `p`. Followed by the map of homotopy cofibers given by
  the identity of the stratified chains of `M^{<t}` and the map
  `(Y, Y \ c.segment) ⟶ (Y, Y \ {p})` (the map of arrows
  `SymplecticGeometry.CollarChartData.segmentArrowHom`, a square by
  `SymplecticGeometry.closedStratumBoundaryToSegmentCompl_comp_map_singleton`), it is the map of
  the chains along the family to the chains at `p`
  (`SymplecticGeometry.stratifiedChainsAlongHom`) followed by
  `SymplecticGeometry.closedStratumChainsIsoHomotopyCofiber`.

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

namespace CollarChartData

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] [Finite S] {M : Type w} [TopologicalSpace M] {σ : M → S}
  {t : S} (p : σ ⁻¹' Iio t) (L : StratumLines σ dim C) (h : TauCeti.IsCellLike σ dim)
  (hM : TauCeti.IsManifoldBoundaryPair (univ : Set (σ ⁻¹' Iio t)) ∅ (dim t - 1))
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) (p : M) E)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The double complex of stratified chains of the closed stratum `M^{≤t}` along the preimage of
the family of the collar segment, of dimension `dim t`. -/
local notation "Kseg" => stratifiedChainsAlongDoubleComplex
  (K := fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val) (L.restrictPreimage (Iic t))
  (dim t) c.preimage_Iic_inter_preimage_val_segmentFamily_subset
  (h.restrictPreimage (IsLowerSet.Iic t))

/-- The double complex of stratified chains of the boundary `M^{<t}` at `p`, of dimension
`dim t - 1`. -/
local notation "Klt" => stratifiedChainsDoubleComplex p (L.restrictPreimage (Iio t)) (dim t - 1)
  (h.restrictPreimage (IsLowerSet.Iio t))

/-- The isomorphisms of the columns of index `i + 1` of the double complex of `M^{≤t}` along the
family with the columns of index `i` of that of `M^{<t}`. -/
private def segmentDoubleComplexXSuccIso (i : ℕ) : (Kseg).X (i + 1) ≅ (Klt).X i :=
  stratifiedChainsAlongDoubleComplexXIso _ _ _ _ (i + 1) ≪≫ c.segmentColumnSuccIso p L i ≪≫
    (stratifiedChainsDoubleComplexXIso _ _ _ _ i).symm

/-- The isomorphism of the column of index `0` of the double complex of `M^{≤t}` along the family
with the relative chains of `(M^{≤t}, M^{≤t} \ c.segment)`. -/
private def segmentDoubleComplexXZeroIso :
    (Kseg).X 0 ≅ ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ((Subtype.val ⁻¹' c.segment)ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  stratifiedChainsAlongDoubleComplexXIso _ _ _ _ 0 ≪≫ c.segmentColumnZeroIso p L h

private lemma segmentDoubleComplexXZeroIso_hom :
    (segmentDoubleComplexXZeroIso p L h c).hom =
      (stratifiedChainsAlongDoubleComplexXIso _ _
          c.preimage_Iic_inter_preimage_val_segmentFamily_subset
          (h.restrictPreimage (IsLowerSet.Iic t)) 0).hom ≫ (c.segmentColumnZeroIso p L h).hom :=
  (rfl)

private lemma segmentDoubleComplex_d_comm (i : ℕ) :
    (Kseg).d (i + 2) (i + 1) ≫ (segmentDoubleComplexXSuccIso p L h c i).hom =
      (segmentDoubleComplexXSuccIso p L h c (i + 1)).hom ≫ (Klt).d (i + 1) i := by
  rw [stratifiedChainsAlongDoubleComplex_d, stratifiedChainsDoubleComplex_d]
  simp only [segmentDoubleComplexXSuccIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, stratifiedChainsAlongColumnD_comp_segmentColumnSuccIso_hom_assoc]

private lemma ιTotal_closedStratumBoundaryToSegmentCompl_f_succ (i j n : ℕ)
    (hn : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i + 1, j) = n) :
    (Klt).ιTotal (ComplexShape.down ℕ) (i + 1) j n hn ≫
      (closedStratumBoundaryToSegmentCompl p L h hM c).f n = 0 := by
  rw [closedStratumBoundaryToSegmentCompl_def, comp_f, stratifiedChainsToPointCompl_def,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_succ_assoc, zero_comp]

/-- On the column of index `1` of the double complex along the family, the comparison of columns
followed by the map of `M^{<t}` on its column `0` is the first differential followed by the
comparison of the column `0`. -/
private lemma segmentColumnSuccIso_hom_comp_closedStratumBoundaryToSegmentCompl :
    (c.segmentColumnSuccIso p L 0).hom ≫
        stratifiedChainsColumnZeroToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (L.coboundaryToTop t) ≫
        (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (boundaryPointPairToCompl (closedStratumPoint p)
            c.preimage_val_inter_preimage_val_segment_subset) =
      stratifiedChainsAlongColumnD (L.restrictPreimage (Iic t)) (dim t)
          c.preimage_Iic_inter_preimage_val_segmentFamily_subset 0 ≫
        (c.segmentColumnZeroIso p L h).hom := by
  refine biproduct.hom_ext' _ _ fun s ↦ ?_
  obtain ⟨⟨s, hsle⟩, hs⟩ := s
  have hst : s < t := lt_of_le_of_ne hsle fun e ↦ by
    subst e; push_cast at hs; omega
  -- The summand of `s` in `ι_segmentColumnSuccIso_hom` is written with the lines of `L`, where
  -- `ι_stratifiedChainsColumnZeroToPointCompl` has those of `L.restrictPreimage (Iio t)`; they
  -- agree by unfolding `StratumLines.restrictPreimage`, which `rw` does not do, so the latter is
  -- restated here.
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
  rw [ι_segmentColumnSuccIso_hom_assoc p c L 0 hst hs, reassoc_of% hι,
    stratumChainsToPair_comp_boundaryPointChainsRestrictPreimageIso_hom_assoc (IsLowerSet.Iio t)
      p Iio_subset_Iic_self (IsLowerSet.Iic t), stratumChainsToPair_comp_map,
    closedStratumPieceIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [stratumChainsAlongHom_def, map_comp_stratumChainsAlongToPair,
    segmentColumnZeroIso_hom,
    ι_stratifiedChainsAlongColumnD_π_of_lt_assoc (L.restrictPreimage (Iic t)) (dim t) _ 0
      ⟨⟨s, hsle⟩, hs⟩ ⟨⟨t, le_rfl⟩, by simp⟩ (Subtype.mk_lt_mk.2 hst),
    stratumChainsAlongMap_def, stratumChainsAlongToPair_comp_map,
    stratumPairAlongMap_comp_stratumPairAlongToCompl (hs := fun x hx ↦ by
      rw [mem_preimage, c.segmentFamily_of_ne hst.ne]
      exact congrArg Subtype.val (c.preimage_val_inter_preimage_val_segment_subset
        ⟨lt_of_le_of_lt (show σ x.val ≤ s from hx.1) hst, hx.2⟩)),
    StratumLines.coboundaryToTop_def]
  congr 1
  exact eq_stratumPairAlongToCompl _ _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, stratumPairAlongMap_fst,
      stratumPairToBoundary_fst, boundaryPointPairToCompl_fst]
    exact TopCat.ext fun _ ↦ rfl)

private lemma ιTotal_closedStratumBoundaryToSegmentCompl_f_zero (q : ℕ) :
    (Klt).ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫
        (closedStratumBoundaryToSegmentCompl p L h hM c).f q =
      (segmentDoubleComplexXSuccIso p L h c 0).inv.f q ≫ ((Kseg).d 1 0).f q ≫
        (segmentDoubleComplexXZeroIso p L h c).hom.f q := by
  have key : (segmentDoubleComplexXSuccIso p L h c 0).hom.f q ≫
      (Klt).ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫
        (closedStratumBoundaryToSegmentCompl p L h hM c).f q =
      ((Kseg).d 1 0).f q ≫ (segmentDoubleComplexXZeroIso p L h c).hom.f q := by
    rw [closedStratumBoundaryToSegmentCompl_def, comp_f, comp_f, stratifiedChainsToPointCompl_def,
      HomologicalComplex₂.ιTotal_totalAugmentation_f_zero_assoc, segmentDoubleComplexXZeroIso_hom,
      stratifiedChainsAlongDoubleComplex_d]
    simp only [segmentDoubleComplexXSuccIso, Iso.trans_hom, Iso.symm_hom, ← comp_f,
      Category.assoc, Iso.inv_hom_id_assoc,
      segmentColumnSuccIso_hom_comp_closedStratumBoundaryToSegmentCompl p L h c]
  rw [← key, ← comp_f_assoc, Iso.inv_hom_id, id_f, Category.id_comp]

/-- **The stratified chains of a closed stratum along the collar segment family as a homotopy
cofiber** (Pardon, Example 6.2.1 and the proof of Proposition 6.2.3). Let `σ` be a cell-like
stratification by a finite poset, `t` a stratum, `p` a point of the boundary `M^{<t}` of the
closed stratum `M^{≤t}`, with `M^{<t}` a manifold without boundary of dimension `dim t - 1`, and
`c` collar data of `M^{<t}` in `M^{≤t}` at `p`. Then the stratified chains of `M^{≤t}` along the
preimage of the family of the collar segment, of dimension `dim t`, are isomorphic to the
homotopy cofiber of `closedStratumBoundaryToSegmentCompl`, from the stratified chains of `M^{<t}`
at `p`, of dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ c.segment)` with
coefficients in the line of `t`. Pardon splits off the closed stratum in this way inside his
proof, for the complexes of an implicit atlas; here it is stated for relative chains. -/
def segmentChainsIsoHomotopyCofiber :
    stratifiedChainsAlong (K := fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val)
        (L.restrictPreimage (Iic t)) (dim t) c.preimage_Iic_inter_preimage_val_segmentFamily_subset
        (h.restrictPreimage (IsLowerSet.Iic t)) ≅
      homotopyCofiber (closedStratumBoundaryToSegmentCompl p L h hM c) :=
  HomologicalComplex₂.totalIsoHomotopyCofiber (segmentDoubleComplexXSuccIso p L h c)
    (segmentDoubleComplexXZeroIso p L h c) (closedStratumBoundaryToSegmentCompl p L h hM c)
    (segmentDoubleComplex_d_comm p L h c)
    (ιTotal_closedStratumBoundaryToSegmentCompl_f_zero p L h hM c)
    (ιTotal_closedStratumBoundaryToSegmentCompl_f_succ p L h hM c)

/-- On the chains of `t` along the family, the stratum of codimension `0` of `M^{≤t}`, the
isomorphism `segmentChainsIsoHomotopyCofiber` is the map of relative chains of the inclusion of
pairs into `(M^{≤t}, M^{≤t} \ c.segment)`, followed by the inclusion of these in the homotopy
cofiber. -/
@[reassoc]
theorem stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_zero (n : ℕ) :
    stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
        c.preimage_Iic_inter_preimage_val_segmentFamily_subset
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨t, le_rfl⟩ 0 n n (by simp) (zero_add n) ≫
        (c.segmentChainsIsoHomotopyCofiber p L h hM).hom.f n =
      (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (stratumPairAlongToCompl (σ := (Iic t).restrictPreimage σ)
            (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val) (Subtype.val ⁻¹' c.segment)
            c.preimage_Iic_inter_preimage_val_segment_subset)).f n ≫
        homotopyCofiber.inrX (closedStratumBoundaryToSegmentCompl p L h hM c) n := by
  rw [stratifiedChainsAlongι_def, Category.assoc, Category.assoc, segmentChainsIsoHomotopyCofiber,
    HomologicalComplex₂.ιTotal_totalIsoHomotopyCofiber_hom_f_zero,
    segmentDoubleComplexXZeroIso_hom]
  simp only [← comp_f_assoc, Iso.inv_hom_id_assoc, segmentColumnZeroIso_hom,
    biproduct.ι_π_self_assoc]

/-- On the chains along the family of a stratum `s < t` of codimension `i + 1` of `M^{≤t}`, the
isomorphism `segmentChainsIsoHomotopyCofiber` is `(-1) ^ i` times the map to the chains of `s` at
`p`, followed by `closedStratumPieceIso`, to the chains of `s` as a stratum of codimension `i` of
`M^{<t}`, by the inclusion of these in the stratified chains of `M^{<t}`, one degree down, and by
the inclusion of those in the homotopy cofiber. -/
@[reassoc]
theorem stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_succ {s : S} (hst : s < t)
    (i j n : ℕ) (hs : dim s = dim t - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
        c.preimage_Iic_inter_preimage_val_segmentFamily_subset
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst.le⟩ (i + 1) j n hs hn ≫
        (c.segmentChainsIsoHomotopyCofiber p L h hM).hom.f n =
      ((-1 : ℤˣ) ^ i) • ((stratumChainsAlongHom ((Iic t).restrictPreimage σ)
          (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val) (fun _ ↦ {closedStratumPoint p})
          (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p) (L.line s)
          ⟨s, hst.le⟩).f j ≫ (closedStratumPieceIso p L hst).hom.f j ≫
        stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) ⟨s, hst⟩ i j (i + j)
          (by push_cast at hs ⊢; omega) rfl ≫
        homotopyCofiber.inlX (closedStratumBoundaryToSegmentCompl p L h hM c) (i + j) n
          (ComplexShape.down_mk _ _ (by omega))) := by
  rw [stratifiedChainsAlongι_def, Category.assoc, Category.assoc,
    segmentChainsIsoHomotopyCofiber,
    HomologicalComplex₂.ιTotal_totalIsoHomotopyCofiber_hom_f_succ _ _ _ _ _ _ i j (i + j) n hn rfl
      (ComplexShape.down_mk _ _ (by omega))]
  simp only [segmentDoubleComplexXSuccIso, Iso.trans_hom, Iso.symm_hom, comp_f,
    Units.smul_def, Preadditive.comp_zsmul, Category.assoc, stratifiedChainsι_def]
  congr 1
  simp only [← comp_f_assoc, Iso.inv_hom_id_assoc]
  rw [ι_segmentColumnSuccIso_hom_assoc p c L i hst hs]

/-- The square of chain maps from `closedStratumBoundaryToSegmentCompl` to
`closedStratumBoundaryToPointCompl`, given by the identity of the stratified chains of `M^{<t}`
and the map of relative chains of `(M^{≤t}, M^{≤t} \ c.segment) ⟶ (M^{≤t}, M^{≤t} \ {p})`. -/
def segmentArrowHom :
    Arrow.mk (closedStratumBoundaryToSegmentCompl p L h hM c) ⟶
      Arrow.mk (closedStratumBoundaryToPointCompl p L h hM) :=
  Arrow.homMk' (𝟙 _)
    (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
        (compl_subset_compl.2 (singleton_subset_iff.2 c.mem_segment))))
    (by rw [Category.id_comp, closedStratumBoundaryToSegmentCompl_comp_map_singleton])

/-- The map of sources of `segmentArrowHom` is the identity of the stratified chains of
`M^{<t}`. -/
@[simp]
theorem segmentArrowHom_left : (c.segmentArrowHom p L h hM).left = 𝟙 _ :=
  (rfl)

/-- The map of targets of `segmentArrowHom` is the map of relative chains of
`(M^{≤t}, M^{≤t} \ c.segment) ⟶ (M^{≤t}, M^{≤t} \ {p})`. -/
@[simp]
theorem segmentArrowHom_right :
    (c.segmentArrowHom p L h hM).right =
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
        (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
          (compl_subset_compl.2 (singleton_subset_iff.2 c.mem_segment))) :=
  (rfl)

/-- The isomorphism `segmentChainsIsoHomotopyCofiber`, followed by the map of homotopy cofibers of
`segmentArrowHom`, is the map of the stratified chains of `M^{≤t}` along the preimage of the
family of the collar segment to those at `p`, followed by
`closedStratumChainsIsoHomotopyCofiber`. -/
theorem segmentChainsIsoHomotopyCofiber_hom_comp_mapArrowHom :
    (c.segmentChainsIsoHomotopyCofiber p L h hM).hom ≫
        homotopyCofiber.mapArrowHom _ _ (fun j ↦ ⟨j + 1, by simp⟩) (c.segmentArrowHom p L h hM) =
      stratifiedChainsAlongHom (L.restrictPreimage (Iic t)) (dim t)
          c.preimage_Iic_inter_preimage_val_segmentFamily_subset (fun _ ↦ {closedStratumPoint p})
          (fun _ _ _ ↦ inter_subset_right)
          (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p)
          (h.restrictPreimage (IsLowerSet.Iic t)) ≫
        (closedStratumChainsIsoHomotopyCofiber p L h hM).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  refine stratifiedChainsAlong_hom_ext (L.restrictPreimage (Iic t)) (dim t)
    c.preimage_Iic_inter_preimage_val_segmentFamily_subset (h.restrictPreimage (IsLowerSet.Iic t))
    fun s i j hs hn ↦ ?_
  simp only [comp_f]
  rw [stratifiedChainsAlongι_stratifiedChainsAlongHom_f_assoc]
  obtain ⟨s, hsle⟩ := s
  rcases i with _ | i
  · obtain rfl : j = n := by omega
    by_cases hst : s = t
    · subst hst
      rw [stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_zero_assoc,
        homotopyCofiber.inrX_mapArrowHom_f, segmentArrowHom_right,
        stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_zero, ← comp_f_assoc,
        ← comp_f_assoc, ← Functor.map_comp, stratumChainsAlongHom_def]
      congr 2
      rw [stratumChainsIsoOfForallLE_hom (σ := (Iic s).restrictPreimage σ) (t := ⟨s, le_rfl⟩)
        (closedStratumPoint p) (fun x ↦ x.property), ← Functor.map_comp]
      congr 1
      rw [stratumPairAlongToCompl_comp_ofSubsetMap, ← stratumPairAlongToCompl_const,
        stratumPairAlongMap_comp_stratumPairAlongToCompl]
      exacts [inter_subset_right,
        singleton_subset_iff.2 (c.closedStratumPoint_mem_preimage_val_segment p)]
    · -- A stratum `s < t` of the dimension of `t` is empty, as `σ` is cell-like, so its chains
      -- vanish.
      have hlt : s < t := lt_of_le_of_ne hsle hst
      have hempty : σ ⁻¹' Iic s = ∅ := by
        rw [h.preimage_Iic_eq_empty_iff]
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        have := h.dim_lt_of_lt (x := x) ((mem_singleton_iff.1 hx).symm ▸ hlt)
        rw [mem_singleton_iff.1 hx] at this
        simp only [CharP.cast_eq_zero, sub_zero] at hs
        omega
      refine ((HomologicalComplex.eval C _ j).map_isZero
        (isZero_stratumChainsAlong ?_ _)).eq_of_src _ _
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      exact hempty.subset (show σ x.val ∈ Iic s from hx.1)
  · have hst : s < t := lt_of_le_of_ne hsle fun e ↦ by
      subst e; push_cast at hs; omega
    rw [stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_succ_assoc p L h hM c hst,
      stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_succ p L h hM hst]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
      homotopyCofiber.inlX_mapArrowHom_f, segmentArrowHom_left, id_f, Category.id_comp]

end CollarChartData

end SymplecticGeometry

end
