/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.ClosedStratumSegment
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.Columns
public import TauCeti.Algebra.Homology.HomotopyCofiber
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
Example 6.2.1 and proof of Proposition 6.2.3. Both are cases of
`SymplecticGeometry.closedStratumAlongChainsIsoHomotopyCofiber`, for a family that is `{p}` away
from `t`.

* `SymplecticGeometry.CollarChartData.segmentChainsIsoHomotopyCofiber`: the isomorphism, the case
  of `SymplecticGeometry.closedStratumAlongChainsIsoHomotopyCofiber` for the preimage of the
  family of the collar segment
  (`segmentChainsIsoHomotopyCofiber_eq_closedStratumAlongChainsIsoHomotopyCofiber`). On the chains
  of `t` it is the map of relative chains into `(Y, Y \ c.segment)`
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

/-- **The stratified chains of a closed stratum along the collar segment family as a homotopy
cofiber** (Pardon, Example 6.2.1 and the proof of Proposition 6.2.3). Let `σ` be a cell-like
stratification by a finite poset, `t` a stratum, `p` a point of the boundary `M^{<t}` of the
closed stratum `M^{≤t}`, with `M^{<t}` a manifold without boundary of dimension `dim t - 1`, and
`c` collar data of `M^{<t}` in `M^{≤t}` at `p`. Then the stratified chains of `M^{≤t}` along the
preimage of the family of the collar segment, of dimension `dim t`, are isomorphic to the
homotopy cofiber of `closedStratumBoundaryToSegmentCompl`, from the stratified chains of `M^{<t}`
at `p`, of dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ c.segment)` with
coefficients in the line of `t`. It is `closedStratumAlongChainsIsoHomotopyCofiber` for this
family. Pardon splits off the closed stratum in this way inside his proof, for the complexes of
an implicit atlas; here it is stated for relative chains. -/
def segmentChainsIsoHomotopyCofiber :
    stratifiedChainsAlong (K := fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val)
        (L.restrictPreimage (Iic t)) (dim t) c.preimage_Iic_inter_preimage_val_segmentFamily_subset
        (h.restrictPreimage (IsLowerSet.Iic t)) ≅
      homotopyCofiber (closedStratumBoundaryToSegmentCompl p L h hM c) :=
  closedStratumAlongChainsIsoHomotopyCofiber p L h hM (c.preimage_val_segmentFamily_of_ne p)
    (c.mem_segmentFamily t) (by rw [segmentFamily_self])
    c.preimage_val_inter_preimage_val_segment_subset
    (closedStratumBoundaryToSegmentCompl_eq_closedStratumBoundaryToCompl p L h hM c)

theorem segmentChainsIsoHomotopyCofiber_eq_closedStratumAlongChainsIsoHomotopyCofiber :
    c.segmentChainsIsoHomotopyCofiber p L h hM =
      closedStratumAlongChainsIsoHomotopyCofiber p L h hM (c.preimage_val_segmentFamily_of_ne p)
        (c.mem_segmentFamily t) (by rw [segmentFamily_self])
        c.preimage_val_inter_preimage_val_segment_subset
        (closedStratumBoundaryToSegmentCompl_eq_closedStratumBoundaryToCompl p L h hM c) :=
  (rfl)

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
          (TopPair.inclusionToCompl c.preimage_Iic_inter_preimage_val_segment_subset)).f n ≫
        homotopyCofiber.inrX (closedStratumBoundaryToSegmentCompl p L h hM c) n := by
  rw [segmentChainsIsoHomotopyCofiber_eq_closedStratumAlongChainsIsoHomotopyCofiber,
    stratifiedChainsAlongι_closedStratumAlongChainsIsoHomotopyCofiber_hom_f_zero]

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
  rw [segmentChainsIsoHomotopyCofiber_eq_closedStratumAlongChainsIsoHomotopyCofiber,
    stratifiedChainsAlongι_closedStratumAlongChainsIsoHomotopyCofiber_hom_f_succ]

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
      have key := biproduct.ι _ ⟨⟨s, le_rfl⟩, by simp⟩ ≫=
        closedStratumAlongColumnZeroIsoOfEq_hom_comp_map_ofSubsetMap L p
          (c.preimage_val_segmentFamily_of_ne p) (by rw [segmentFamily_self])
          (c.closedStratumPoint_mem_preimage_val_segment p) h
      rw [closedStratumAlongColumnZeroIsoOfEq_hom, closedStratumColumnZeroIso_hom, Category.assoc,
        biproduct.ι_π_self_assoc,
        ι_stratifiedChainsAlongColumnHom_assoc (L.restrictPreimage (Iic s)),
        biproduct.ι_π_self_assoc, stratumChainsAlongHom_def, ← Functor.map_comp] at key
      exact key
    · -- A stratum `s < t` of the dimension of `t` is empty, as `σ` is cell-like, so its chains
      -- vanish.
      have hlt : s < t := lt_of_le_of_ne hsle hst
      have hempty : σ ⁻¹' Iic s = ∅ := h.preimage_Iic_eq_empty_of_lt_of_dim_le hlt (by
        simp only [CharP.cast_eq_zero, sub_zero] at hs
        omega)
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
