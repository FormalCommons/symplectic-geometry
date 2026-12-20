/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.ClosedStratumHomology
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.AlongRestrict
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.Cofiber
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
public import SymplecticGeometry.Topology.Category.TopTriple
import SymplecticGeometry.Algebra.Homology.HomotopyCofiber.Desc
import TauCeti.Topology.Stratification.Dimension

/-!
# The collar segment homotopy cofiber, the collar point and the triple of the segment

Let `σ : M → S` be a cell-like stratification by a finite poset, `t : S`, `p` a point of the
boundary `M^{<t}` of the closed stratum `Y = M^{≤t}`, with `M^{<t}` a manifold without boundary of
dimension `dim t - 1`, and `c` collar data of `M^{<t}` in `Y` at `p`, with collar segment `seg`
and point `q` of the segment at depth `1 / 2`. Write
`f' = SymplecticGeometry.closedStratumBoundaryToSegmentCompl p L h hM c`, from the stratified
chains of `M^{<t}` at `p` to the relative chains of `(Y, Y \ seg)`. The stratified chains of `Y`
along the family of the collar segment are the homotopy cofiber of `f'`
(`SymplecticGeometry.CollarChartData.segmentChainsIsoHomotopyCofiber`). This file maps that
homotopy cofiber to the relative chains of `(Y, Y \ {q})`, and factors `f'` through the first term
of the chain sequence of the triple `(Y, Y \ {q}, Y \ seg)`. It then compares, in homology, that
map followed by the connecting map of the triple with the isomorphism
`SymplecticGeometry.closedStratumHomologyIso`. These are steps of Pardon's proof of
Proposition 6.2.3, which compares the boundary map of the cofiber with the connecting map of this
triple.

* `SymplecticGeometry.CollarChartData.segmentCofiberDesc`: the chain map from the
  homotopy cofiber of `f'` to the relative chains of `(Y, Y \ {q})` that is zero on the shifted
  source and the map of the inclusion `(Y, Y \ seg) ⟶ (Y, Y \ {q})` on the target; it is
  well defined since that inclusion kills `f'`
  (`SymplecticGeometry.closedStratumBoundaryToSegmentCompl_comp_map_collar_half`).
* In `SymplecticGeometry.CollarChartData`, the lemmas
  `stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_comp_segmentCofiberDesc_f_self`,
  `…_f_of_ne` and `…_f_succ`: composed with `segmentChainsIsoHomotopyCofiber`, this map is the map
  of relative chains of the inclusion of pairs into `(Y, Y \ {q})` on the chains of `t` along the
  family, and vanishes on the chains of every other stratum.
* `SymplecticGeometry.CollarChartData.closedStratumBoundaryPairToCollarTriple`: the inclusion of
  pairs `(M^{<t}, M^{<t} \ {p}) ⟶ (Y \ {q}, Y \ seg)` into the inner pair of the triple, defined
  since `M^{<t}` misses `q` (`SymplecticGeometry.CollarChartData.collar_half_notMem`) and meets
  `seg` only in `p`.
* `SymplecticGeometry.CollarChartData.closedStratumBoundaryToCollarTriple`: the chain map `g` from
  the stratified chains of `M^{<t}` at `p` to the relative chains of `(Y \ {q}, Y \ seg)`, the map
  `stratifiedChainsToPointCompl` of `M^{<t}` followed by that inclusion, and its factorization
  `g ≫ S.f = f'` through the chain sequence `S` of the triple
  (`SymplecticGeometry.CollarChartData.closedStratumBoundaryToCollarTriple_comp_f`). The chains
  of `S` are Tau Ceti's `TopPair.singularChainComplex`, which agree with the values of the functor
  `TopPair.singularChainComplexFunctor` in which `f'` is written only up to
  `TopPair.singularChainComplexFunctor_obj_obj`, so the equation is read through `eqToHom`. Read
  in the same way, the second map of `S` is the map of relative chains of the inclusion
  `(Y, Y \ seg) ⟶ (Y, Y \ {q})` that defines `segmentCofiberDesc`, for any triple of nested
  subsets (`TauCeti.TopTriple.eqToHom_comp_singularChainComplexShortComplexOfSubset_g`).
* `SymplecticGeometry.CollarChartData.singularHomologyMap_closedStratumBoundaryPairToCollarTriple`:
  in a Hausdorff space, the inclusion `closedStratumBoundaryPairToCollarTriple` induces in homology
  the first two steps of `SymplecticGeometry.CollarChartData.localHomologyIso` (the homeomorphism
  of `M^{<t}` with its preimage in `Y`, then the collar suspension
  `TauCeti.IsCollar.localHomologyCollarSuspensionIso`) followed by the connecting map of the
  triple `(Y, Y \ {q}, Y \ seg)`. The triple of the collar suspension is that of the segment
  `TauCeti.IsCollar.collarSegment` in `Y`, which is the preimage of `seg` only up to
  `SymplecticGeometry.CollarChartData.preimage_val_segment`; the proof generalizes the segment to
  pass from one to the other, and compares the two inclusions of pairs on points.
* In `SymplecticGeometry.CollarChartData`, the theorems
  `homologyMap_closedStratumBoundaryToCollarTriple_comp_singularHomologyCoefficientMap` and
  `…_eq_δ`: for a morphism `φ : L.line t ⟶ R`, the map induced by `g`
  followed by the change of coefficients along `φ` is the map induced by
  `stratifiedChainsToPointCompl` of `M^{<t}` for the coboundaries into the line of `t` followed
  by `φ`, then by the inclusion `closedStratumBoundaryPairToCollarTriple` with coefficients in `R`,
  or equivalently, in a Hausdorff space, then by the two steps of `localHomologyIso` and the
  connecting map of the triple with coefficients in `R`. The change of coefficients passes
  through `stratifiedChainsToPointCompl` by `SymplecticGeometry.stratifiedChainsToPointCompl_comp`
  and through maps of pairs by `TopPair.singularHomologyMap_singularHomologyCoefficientMap`.
* `SymplecticGeometry.CollarChartData.segmentTripleArrowHom` and
  `SymplecticGeometry.CollarChartData.segmentCofiberDesc_comp_eqToHom`: the square from `f'` to
  `g ≫ S.f` given by the identity and `eqToHom`, and the factorization of `segmentCofiberDesc`,
  read in Tau Ceti's chains, as the map of homotopy cofibers of that square followed by
  `homotopyCofiber.desc (g ≫ S.f) S.g`.
* In `SymplecticGeometry.CollarChartData`, the theorem
  `homologyMap_segmentCofiberDesc_comp_singularHomologyδOfSubset`:
  in a Hausdorff space and in degree `k + 1`, the map induced by
  `segmentChainsIsoHomotopyCofiber` followed by `segmentCofiberDesc`, composed with the connecting
  map of the triple (`TauCeti.TopTriple.singularHomologyδOfSubset`), is `-1` times the map to
  the stratified chains of `Y` at `p`, followed by
  `SymplecticGeometry.closedStratumHomologyIso` and the map induced by `g` in degree `k`. The
  sign comes from the differential of the homotopy cofiber
  (`HomologicalComplex.homotopyCofiber.homologyMap_desc_comp_δ`).
* In `SymplecticGeometry.CollarChartData`, the theorem
  `homologyMap_stratifiedChainsAlongRestrictIic_comp_singularHomologyδOfSubset`: the same
  identity read in the stratified chains of `M`, for `t` of any codimension `k`, in degree
  `j + 1 + k`. On the left, the restriction
  `SymplecticGeometry.stratifiedChainsAlongRestrictIic` from the chains of `M` along
  the family of the collar segment comes first; on the right, the map of `M` to its chains at `p`
  and the restriction `SymplecticGeometry.stratifiedChainsRestrictIic` replace the map of `Y`
  to its chains at `p`, by
  `stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom_singleton`
  and Mathlib's `HomologicalComplex.extendHomologyIso_hom_naturality`. The two restrictions
  carry the same sign, so the only sign is the `-1` of the homotopy cofiber.
* In `SymplecticGeometry.CollarChartData`, the theorem
  `homologyMap_stratifiedChainsAlongRestrictIic_comp_singularHomologyCoefficientMap`: the
  comparison of the summand of `t` at the collar point with the collar suspension of the boundary
  of `M^{≤t}`. For a morphism `φ : L.line t ⟶ R`, the left side of the previous identity with
  the connecting map replaced by the change of coefficients along `φ` into
  `Hⱼ₊₁(M^{≤t}, M^{≤t} \ {q}; R)` is `-1` times the map to the stratified chains of `M` at `p`,
  then the restriction to `M^{≤t}` at `p`, then
  `closedStratumHomologyIso`, then the map induced by `stratifiedChainsToPointCompl` of `M^{<t}`
  for the coboundaries into the line of `t` followed by `φ`, and the first two steps of
  `SymplecticGeometry.CollarChartData.localHomologyIso`. Both sides are compared after the
  connecting map of the triple with coefficients in `R`, which is an isomorphism
  (`SymplecticGeometry.CollarChartData.isIso_singularHomologyδOfSubset_compl_preimage_val_segment`),
  and the change of coefficients passes through that connecting map by
  `TauCeti.TopTriple.singularHomologyδOfSubset_coefficient_naturality`. So the collar suspension
  and `closedStratumHomologyIso`, both connecting maps, differ by the sign `-1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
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

/-! ### The map from the homotopy cofiber to the chains of `(Y, Y \ {q})` -/

/-- The chain map from the homotopy cofiber of `closedStratumBoundaryToSegmentCompl` to the
relative chains of `(M^{≤t}, M^{≤t} \ {q})`, for the point `q` of the collar segment at depth
`1 / 2`, with coefficients in the line of `t`: `homotopyCofiber.desc` of the map of relative
chains of the inclusion `(M^{≤t}, M^{≤t} \ c.segment) ⟶ (M^{≤t}, M^{≤t} \ {q})`, which kills
`closedStratumBoundaryToSegmentCompl`, with the zero homotopy. -/
def segmentCofiberDesc :
    homotopyCofiber (closedStratumBoundaryToSegmentCompl p L h hM c) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ({c.collar (c.base, TauCeti.CollarModel.half)}ᶜ :
          Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  homotopyCofiber.desc _
    (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
        c.compl_preimage_val_segment_subset))
    (Homotopy.ofEq (closedStratumBoundaryToSegmentCompl_comp_map_collar_half p L h hM c))

theorem segmentCofiberDesc_def :
    c.segmentCofiberDesc p L h hM =
      homotopyCofiber.desc _
        (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            c.compl_preimage_val_segment_subset))
        (Homotopy.ofEq (closedStratumBoundaryToSegmentCompl_comp_map_collar_half p L h hM c)) :=
  (rfl)

/-- On the shifted stratified chains of `M^{<t}` in the homotopy cofiber, the map
`segmentCofiberDesc` vanishes. -/
@[reassoc (attr := simp)]
theorem inlX_segmentCofiberDesc_f (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    homotopyCofiber.inlX (closedStratumBoundaryToSegmentCompl p L h hM c) i j hij ≫
      (c.segmentCofiberDesc p L h hM).f j = 0 := by
  simp [segmentCofiberDesc_def]

/-- On the relative chains of `(M^{≤t}, M^{≤t} \ c.segment)` in the homotopy cofiber, the map
`segmentCofiberDesc` is the map of relative chains of the inclusion
`(M^{≤t}, M^{≤t} \ c.segment) ⟶ (M^{≤t}, M^{≤t} \ {q})`. -/
@[reassoc (attr := simp)]
theorem inrX_segmentCofiberDesc_f (n : ℕ) :
    homotopyCofiber.inrX (closedStratumBoundaryToSegmentCompl p L h hM c) n ≫
        (c.segmentCofiberDesc p L h hM).f n =
      (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
        (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
          c.compl_preimage_val_segment_subset)).f n := by
  simp [segmentCofiberDesc_def]

/-! ### Its composite with `segmentChainsIsoHomotopyCofiber`, piece by piece -/

/-- On the chains of `t` along the family of the collar segment, in the column `0`, the
isomorphism `segmentChainsIsoHomotopyCofiber` followed by `segmentCofiberDesc` is
the map of relative chains of the inclusion of pairs into `(M^{≤t}, M^{≤t} \ {q})`, for the
point `q` of the collar segment at depth `1 / 2`. -/
theorem
    stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_comp_segmentCofiberDesc_f_self
    (n : ℕ) :
    stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
        c.preimage_Iic_inter_preimage_val_segmentFamily_subset
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨t, le_rfl⟩ 0 n n (by simp) (zero_add n) ≫
        ((c.segmentChainsIsoHomotopyCofiber p L h hM).hom ≫
          c.segmentCofiberDesc p L h hM).f n =
      (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl
            ((inter_subset_inter_right _
                (compl_subset_compl.1 c.compl_preimage_val_segment_subset)).trans
              c.preimage_Iic_inter_preimage_val_segment_subset))).f n := by
  rw [comp_f, stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_zero_assoc,
    inrX_segmentCofiberDesc_f, ← comp_f, ← Functor.map_comp,
    TopPair.inclusionToCompl_comp_ofSubsetMap]

/-- On the chains along the family of the collar segment of a stratum `s ≠ t` of the dimension of
`t`, the isomorphism `segmentChainsIsoHomotopyCofiber` followed by
`segmentCofiberDesc` vanishes: such a stratum of `M^{≤t}` lies below `t`, so it is
empty, as `σ` is cell-like. -/
theorem
    stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_comp_segmentCofiberDesc_f_of_ne
    {s : S} (hst : s ≤ t) (hs : s ≠ t) (n : ℕ) (hsd : dim s = dim t - ↑(0 : ℕ)) :
    stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
        c.preimage_Iic_inter_preimage_val_segmentFamily_subset
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst⟩ 0 n n hsd (zero_add n) ≫
        ((c.segmentChainsIsoHomotopyCofiber p L h hM).hom ≫
          c.segmentCofiberDesc p L h hM).f n =
      0 := by
  have hempty : σ ⁻¹' Iic s = ∅ :=
    h.preimage_Iic_eq_empty_of_lt_of_dim_le (lt_of_le_of_ne hst hs) (by simp [hsd])
  rw [stratifiedChainsAlongι_def]
  refine ((HomologicalComplex.eval C _ n).map_isZero
    (isZero_stratumChainsAlong ?_ _)).eq_of_src _ _
  exact eq_empty_of_forall_notMem fun x hx ↦ hempty.subset (show σ x.val ∈ Iic s from hx.1)

/-- On the chains along the family of the collar segment of a stratum of codimension at least
one of `M^{≤t}`, the isomorphism `segmentChainsIsoHomotopyCofiber` followed by
`segmentCofiberDesc` vanishes: the isomorphism sends these chains into the shifted
stratified chains of `M^{<t}`. -/
theorem
    stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_comp_segmentCofiberDesc_f_succ
    (s : Iic t) (i j n : ℕ) (hs : dim s = dim t - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
        c.preimage_Iic_inter_preimage_val_segmentFamily_subset
        (h.restrictPreimage (IsLowerSet.Iic t)) s (i + 1) j n hs hn ≫
        ((c.segmentChainsIsoHomotopyCofiber p L h hM).hom ≫
          c.segmentCofiberDesc p L h hM).f n =
      0 := by
  obtain ⟨s, hsle⟩ := s
  have hst : s < t := lt_of_le_of_ne hsle fun e ↦ by
    subst e; push_cast at hs; omega
  rw [comp_f, stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_succ_assoc p L h hM c
    hst]
  simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
    inlX_segmentCofiberDesc_f, comp_zero, zsmul_zero]

/-! ### The factorization through the triple `(Y, Y \ {q}, Y \ seg)` -/

/-- The inclusion of pairs `(M^{<t}, M^{<t} \ {p}) ⟶ (M^{≤t} \ {q}, M^{≤t} \ c.segment)`, into
the inner pair of the triple `(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`, for the point `q` of
the collar segment at depth `1 / 2`: `M^{<t}` misses `q` and meets the segment only in `p`. -/
def closedStratumBoundaryPairToCollarTriple :
    TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (σ ⁻¹' Iio t))) ⟶
      TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset (X := TopCat.of (σ ⁻¹' Iic t))
        c.compl_preimage_val_segment_subset) :=
  TauCeti.TopTriple.ofSubsetInnerPairMap _
    (TopCat.ofHom (ContinuousMap.inclusion (preimage_mono Iio_subset_Iic_self)))
    (fun x hx ↦ c.collar_half_notMem (congrArg Subtype.val (mem_singleton_iff.1 hx) ▸ x.property))
    (fun x hx hxK ↦ hx (Subtype.ext (c.inter_segment_subset ⟨x.property, hxK⟩)))

omit [Finite S] in
/-- The inclusion `closedStratumBoundaryPairToCollarTriple` sends `x ∈ M^{<t}` to `x`. -/
theorem closedStratumBoundaryPairToCollarTriple_fst_apply (x : σ ⁻¹' Iio t) :
    (TopPair.Hom.fst (c.closedStratumBoundaryPairToCollarTriple p) x).val =
      ⟨x, preimage_mono Iio_subset_Iic_self x.property⟩ := by
  rw [closedStratumBoundaryPairToCollarTriple]
  exact TauCeti.TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _

/-- The chain map from the stratified chains of the boundary `M^{<t}` at `p`, of dimension
`dim t - 1`, to the relative chains of `(M^{≤t} \ {q}, M^{≤t} \ c.segment)` with coefficients in
the line of `t`, the first term of the chain sequence of the triple
`(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`, for the point `q` of the collar segment at depth
`1 / 2`: the map `stratifiedChainsToPointCompl` of `M^{<t}` for the coboundaries into the line of
`t`, read in Tau Ceti's relative singular chains, followed by the map of relative chains of
`closedStratumBoundaryPairToCollarTriple`. -/
def closedStratumBoundaryToCollarTriple :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      (TauCeti.TopTriple.singularChainComplexShortComplexOfSubset (L.line t)
        (X := TopCat.of (σ ⁻¹' Iic t)) c.compl_preimage_val_segment_subset).X₁ :=
  stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
      (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p) (L.coboundaryToTop t)
      (L.isTopSignCompatible_coboundaryToTop t p) ≫
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
    TopPair.singularChainComplexMap (c.closedStratumBoundaryPairToCollarTriple p) (L.line t)

theorem closedStratumBoundaryToCollarTriple_def :
    c.closedStratumBoundaryToCollarTriple p L h hM =
      stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p) (L.coboundaryToTop t)
          (L.isTopSignCompatible_coboundaryToTop t p) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (c.closedStratumBoundaryPairToCollarTriple p) (L.line t) :=
  (rfl)

/-- The map `closedStratumBoundaryToSegmentCompl`, to the relative chains of
`(M^{≤t}, M^{≤t} \ c.segment)` read in Tau Ceti's relative singular chains, factors through the
first map of the chain sequence of the triple `(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`, for
the point `q` of the collar segment at depth `1 / 2`: it is `closedStratumBoundaryToCollarTriple`
followed by the map of relative chains of
`(M^{≤t} \ {q}, M^{≤t} \ c.segment) ⟶ (M^{≤t}, M^{≤t} \ c.segment)`. -/
@[reassoc]
theorem closedStratumBoundaryToCollarTriple_comp_f :
    c.closedStratumBoundaryToCollarTriple p L h hM ≫
        (TauCeti.TopTriple.singularChainComplexShortComplexOfSubset (L.line t)
          (X := TopCat.of (σ ⁻¹' Iic t)) c.compl_preimage_val_segment_subset).f =
      closedStratumBoundaryToSegmentCompl p L h hM c ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) := by
  rw [closedStratumBoundaryToCollarTriple_def, closedStratumBoundaryToSegmentCompl_def,
    boundaryPointChainsRestrictPreimageIso_hom, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom,
    TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom_assoc,
    ← TopPair.singularChainComplexMap_comp, ← TopPair.singularChainComplexMap_comp]
  refine congrArg (fun φ ↦ _ ≫ _ ≫ TopPair.singularChainComplexMap φ (L.line t))
    (TopPair.hom_ext_of_fst _ ?_)
  ext x
  refine Subtype.ext ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, TauCeti.TopTriple.innerToTotal_app_fst,
    TopPair.inclusionToCompl_fst, TopCat.ofHom_apply]
  refine (congrArg Subtype.val (c.closedStratumBoundaryPairToCollarTriple_fst_apply p x)).trans ?_
  exact (TopPair.ofSubsetComplSingletonPreimageValIso_hom_fst_apply
    (X := TopCat.of M) (preimage_mono Iio_subset_Iic_self) p.property x).symm

/-! ### The map `g` with other coefficients, against the collar suspension -/

omit [Finite S] in
/-- In a Hausdorff space, the map in homology of the inclusion of pairs
`closedStratumBoundaryPairToCollarTriple`, from `(M^{<t}, M^{<t} \ {p})` to
`(M^{≤t} \ {q}, M^{≤t} \ c.segment)` for the point `q` of the collar segment at depth `1 / 2`, is
the map of the homeomorphism of `M^{<t}` with its preimage in `M^{≤t}`, followed by the collar
suspension `TauCeti.IsCollar.localHomologyCollarSuspensionIso` onto `Hₖ₊₁(M^{≤t}, M^{≤t} \ {q})`
and by the connecting map of the triple `(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`: the first
two steps of `SymplecticGeometry.CollarChartData.localHomologyIso`, then that connecting map. -/
theorem singularHomologyMap_closedStratumBoundaryPairToCollarTriple [T2Space M] (R : C)
    (k : ℕ) :
    TopPair.singularHomologyMap (c.closedStratumBoundaryPairToCollarTriple p) R k =
      TauCeti.localHomologyMap R _ c.preimageVal_symm_preimage_subset k ≫
        (TauCeti.IsCollar.localHomologyCollarSuspensionIso c.isCollar c.base c.subset_preimage
          c.inter_collarSegment_subset R c.domain_mem_nhdsWithin k).hom ≫
        TauCeti.TopTriple.singularHomologyδOfSubset R (X := TopCat.of (σ ⁻¹' Iic t))
          c.compl_preimage_val_segment_subset (k + 1) k := by
  -- The preimage of `c.segment` in `M^{≤t}` is `TauCeti.IsCollar.collarSegment` only up to
  -- `c.preimage_val_segment`, so the segment is generalized to rewrite along that equality.
  suffices key : ∀ K : Set (σ ⁻¹' Iic t),
      K = TauCeti.IsCollar.collarSegment c.collar c.base →
      ∀ (hKq : Kᶜ ⊆ {c.collar (c.base, TauCeti.CollarModel.half)}ᶜ)
      (f : TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (σ ⁻¹' Iio t))) ⟶
        TauCeti.TopTriple.innerPair.obj
          (TauCeti.TopTriple.ofSubset (X := TopCat.of (σ ⁻¹' Iic t)) hKq)),
      (∀ x : σ ⁻¹' Iio t, ((TopPair.Hom.fst f x).val : M) = x) →
      TopPair.singularHomologyMap f R k =
        TauCeti.localHomologyMap R _ c.preimageVal_symm_preimage_subset k ≫
          (TauCeti.IsCollar.localHomologyCollarSuspensionIso c.isCollar c.base c.subset_preimage
            c.inter_collarSegment_subset R c.domain_mem_nhdsWithin k).hom ≫
          TauCeti.TopTriple.singularHomologyδOfSubset R (X := TopCat.of (σ ⁻¹' Iic t)) hKq
            (k + 1) k from
    key _ c.preimage_val_segment _ _ fun x ↦
      congrArg Subtype.val (c.closedStratumBoundaryPairToCollarTriple_fst_apply p x)
  rintro K rfl hKq f hf
  rw [TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset,
    TauCeti.localHomologyMap_def, ← TopPair.singularHomologyMap_comp]
  congr 1
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  refine Subtype.ext (Subtype.ext ?_)
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    TauCeti.IsCollar.boundaryCollarSegmentMap_fst_apply, TopPair.ofSubsetMap_fst_apply, hf]
  simp

/-- **The map `g` with coefficients `φ`.** For a morphism `φ : L.line t ⟶ R`, the map induced in
degree `j` by `g = closedStratumBoundaryToCollarTriple`, followed by the change of coefficients
along `φ`, is the map induced by `stratifiedChainsToPointCompl` of `M^{<t}` for the coboundaries
into the line of `t` followed by `φ`, read in Tau Ceti's relative chains of
`(M^{<t}, M^{<t} \ {p})`, followed by the map of the inclusion of pairs
`closedStratumBoundaryPairToCollarTriple` with coefficients in `R`. -/
@[reassoc]
theorem homologyMap_closedStratumBoundaryToCollarTriple_comp_singularHomologyCoefficientMap
    {R : C} (φ : L.line t ⟶ R) (j : ℕ) :
    homologyMap (c.closedStratumBoundaryToCollarTriple p L h hM) j ≫
        TopPair.singularHomologyCoefficientMap φ _ j =
      homologyMap (stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p)
          (fun s hs ↦ L.coboundaryToTop t s hs ≫ φ)
          ((L.isTopSignCompatible_coboundaryToTop t p).comp φ) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) j ≫
        TopPair.singularHomologyMap (c.closedStratumBoundaryPairToCollarTriple p) R j := by
  rw [closedStratumBoundaryToCollarTriple_def, ← Category.assoc, homologyMap_comp,
    Category.assoc]
  -- the homology map of `TopPair.singularChainComplexMap` is `TopPair.singularHomologyMap` only
  -- after unfolding both, so the naturality is applied as a term
  refine (congrArg (_ ≫ ·) (TopPair.singularHomologyMap_singularHomologyCoefficientMap φ
    (c.closedStratumBoundaryPairToCollarTriple p) j)).trans ?_
  rw [← Category.assoc,
    stratifiedChainsToPointCompl_comp (he := L.isTopSignCompatible_coboundaryToTop t p),
    TopPair.singularHomologyCoefficientMap_def, ← homologyMap_comp,
    TopPair.singularChainComplexFunctor_map_app]
  simp

/-- **The map `g` with coefficients `φ`, against the collar suspension.** In a Hausdorff space,
for a morphism `φ : L.line t ⟶ R`, the map induced in degree `j` by
`g = closedStratumBoundaryToCollarTriple`, followed by the change of coefficients along `φ`, is
the map induced by `stratifiedChainsToPointCompl` of `M^{<t}` for the coboundaries into the line of
`t` followed by `φ`, to the local homology `Hⱼ(M^{<t}, M^{<t} \ {p}; R)`, followed by the first two
steps of `SymplecticGeometry.CollarChartData.localHomologyIso` (the homeomorphism of `M^{<t}` with
its preimage in `M^{≤t}`, and the collar suspension onto `Hⱼ₊₁(M^{≤t}, M^{≤t} \ {q}; R)` for the
point `q` of the collar segment at depth `1 / 2`) and by the connecting map of the triple
`(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)` with coefficients in `R`. -/
@[reassoc]
theorem homologyMap_closedStratumBoundaryToCollarTriple_comp_singularHomologyCoefficientMap_eq_δ
    [T2Space M] {R : C} (φ : L.line t ⟶ R) (j : ℕ) :
    homologyMap (c.closedStratumBoundaryToCollarTriple p L h hM) j ≫
        TopPair.singularHomologyCoefficientMap φ _ j =
      homologyMap (stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p)
          (fun s hs ↦ L.coboundaryToTop t s hs ≫ φ)
          ((L.isTopSignCompatible_coboundaryToTop t p).comp φ) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) j ≫
        TauCeti.localHomologyMap R _ c.preimageVal_symm_preimage_subset j ≫
        (TauCeti.IsCollar.localHomologyCollarSuspensionIso c.isCollar c.base c.subset_preimage
          c.inter_collarSegment_subset R c.domain_mem_nhdsWithin j).hom ≫
        TauCeti.TopTriple.singularHomologyδOfSubset R (X := TopCat.of (σ ⁻¹' Iic t))
          c.compl_preimage_val_segment_subset (j + 1) j := by
  rw [homologyMap_closedStratumBoundaryToCollarTriple_comp_singularHomologyCoefficientMap,
    singularHomologyMap_closedStratumBoundaryPairToCollarTriple]

/-! ### The map at the collar point against the connecting map of the triple -/

/-- The chain sequence of the triple `(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`, for the point
`q` of the collar segment at depth `1 / 2`, with coefficients in the line of `t`. -/
local notation "Sq" => TauCeti.TopTriple.singularChainComplexShortComplexOfSubset (L.line t)
  (X := TopCat.of (σ ⁻¹' Iic t)) c.compl_preimage_val_segment_subset

/-- The square of chain maps from `closedStratumBoundaryToSegmentCompl` to
`closedStratumBoundaryToCollarTriple` followed by the first map of the chain sequence of the
triple `(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`, given by the identity of the stratified chains
of `M^{<t}` and the identification `TopPair.singularChainComplexFunctor_obj_obj` of the relative
chains of `(M^{≤t}, M^{≤t} \ c.segment)` with Tau Ceti's; it commutes by
`closedStratumBoundaryToCollarTriple_comp_f`. -/
def segmentTripleArrowHom :
    Arrow.mk (closedStratumBoundaryToSegmentCompl p L h hM c) ⟶
      Arrow.mk (c.closedStratumBoundaryToCollarTriple p L h hM ≫ (Sq).f) :=
  Arrow.homMk' (𝟙 _) (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _))
    (by rw [Category.id_comp]; exact closedStratumBoundaryToCollarTriple_comp_f p L h hM c)

/-- The map of sources of `segmentTripleArrowHom` is the identity of the stratified chains of
`M^{<t}`. -/
@[simp]
theorem segmentTripleArrowHom_left : (c.segmentTripleArrowHom p L h hM).left = 𝟙 _ :=
  (rfl)

/-- The map of targets of `segmentTripleArrowHom` is the identification
`TopPair.singularChainComplexFunctor_obj_obj` of the relative chains of
`(M^{≤t}, M^{≤t} \ c.segment)`. -/
@[simp]
theorem segmentTripleArrowHom_right :
    (c.segmentTripleArrowHom p L h hM).right =
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) :=
  (rfl)

/-- The map `segmentCofiberDesc`, read in Tau Ceti's relative chains of
`(M^{≤t}, M^{≤t} \ {q})`, is the map of homotopy cofibers of `segmentTripleArrowHom` followed by
the map `homotopyCofiber.desc (g ≫ S.f) S.g` that the second map of the chain sequence `S` of the
triple induces on the homotopy cofiber of `g ≫ S.f`, for
`g = closedStratumBoundaryToCollarTriple`. -/
theorem segmentCofiberDesc_comp_eqToHom :
    c.segmentCofiberDesc p L h hM ≫ eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) =
      homotopyCofiber.mapArrowHom _ _ (fun j ↦ ⟨j + 1, by simp⟩)
          (c.segmentTripleArrowHom p L h hM) ≫
        homotopyCofiber.desc _ (Sq).g
          (Homotopy.ofEq (by rw [Category.assoc, (Sq).zero, comp_zero])) := by
  rw [segmentCofiberDesc_def, homotopyCofiber.desc_ofEq_comp,
    homotopyCofiber.mapArrowHom_desc_ofEq]
  refine homotopyCofiber.desc_congr _ _ _ ?_ rfl
  rw [segmentTripleArrowHom_right]
  exact (TauCeti.TopTriple.eqToHom_comp_singularChainComplexShortComplexOfSubset_g (L.line t)
    (X := TopCat.of (σ ⁻¹' Iic t)) c.compl_preimage_val_segment_subset).symm

/-- **The map at the collar point against the connecting map of the triple.** In a Hausdorff
space, let `χ` be `segmentCofiberDesc`, from the homotopy cofiber of
`closedStratumBoundaryToSegmentCompl` to the relative chains of `(M^{≤t}, M^{≤t} \ {q})` for the
point `q` of the collar segment at depth `1 / 2`, and let `g` be
`closedStratumBoundaryToCollarTriple`. In homology, the map induced in degree `k + 1` by
`segmentChainsIsoHomotopyCofiber` followed by `χ`, composed with the connecting map
`Hₖ₊₁(M^{≤t}, M^{≤t} \ {q}) ⟶ Hₖ(M^{≤t} \ {q}, M^{≤t} \ c.segment)` of the triple
`(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`, is `-1` times the map induced by
`stratifiedChainsAlongHom`, to the stratified chains of `M^{≤t}` at `p`, followed by
`closedStratumHomologyIso` and by the map induced by `g` in degree `k`.

The sign is that of the differential of the homotopy cofiber
(`HomologicalComplex.homotopyCofiber.homologyMap_desc_comp_δ`). This is a step of Pardon's proof
of Proposition 6.2.3, stated here in `M^{≤t}`. -/
theorem homologyMap_segmentCofiberDesc_comp_singularHomologyδOfSubset [T2Space M] (k : ℕ) :
    homologyMap ((c.segmentChainsIsoHomotopyCofiber p L h hM).hom ≫
          c.segmentCofiberDesc p L h hM ≫
            eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) (k + 1) ≫
        TauCeti.TopTriple.singularHomologyδOfSubset (L.line t)
          (X := TopCat.of (σ ⁻¹' Iic t)) c.compl_preimage_val_segment_subset (k + 1) k =
      -(homologyMap (stratifiedChainsAlongHom (L.restrictPreimage (Iic t)) (dim t)
            c.preimage_Iic_inter_preimage_val_segmentFamily_subset
            (fun _ ↦ {closedStratumPoint p}) (fun _ _ _ ↦ inter_subset_right)
            (c.preimage_Iic_inter_singleton_subset_preimage_val_segmentFamily p)
            (h.restrictPreimage (IsLowerSet.Iic t))) (k + 1) ≫
          (closedStratumHomologyIso p L h hM (k + 1) k rfl).hom ≫
          homologyMap (c.closedStratumBoundaryToCollarTriple p L h hM) k) := by
  have hc : ∀ j, ∃ i, (ComplexShape.down ℕ).Rel i j := fun j ↦ ⟨j + 1, rfl⟩
  have hG₂ : (Sq).X₂.Acyclic :=
    c.acyclic_singularChainComplex_compl_preimage_val_segment (L.line t)
  have hG : (((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
      (TopPair.ofSubset ((Subtype.val ⁻¹' c.segment)ᶜ :
        Set (TopCat.of (σ ⁻¹' Iic t))))).Acyclic := by
    rw [TopPair.singularChainComplexFunctor_obj_obj]
    exact hG₂
  -- `homologyIsoOfAcyclic` of `closedStratumBoundaryToSegmentCompl` through that of
  -- `closedStratumBoundaryToPointCompl`
  have nat := homotopyCofiber.homologyMap_mapArrowHom_comp_homologyIsoOfAcyclic_hom _ _ hc hG
    (acyclic_closedStratumBoundaryToPointCompl_target p h (L.line t))
    (c.segmentArrowHom p L h hM) (k + 1) k rfl
  simp only [segmentArrowHom_left, homologyMap_id, Arrow.mk_left, Category.comp_id] at nat
  rw [TauCeti.TopTriple.singularHomologyδOfSubset_def, segmentCofiberDesc_comp_eqToHom,
    homologyMap_comp, homologyMap_comp, Category.assoc, Category.assoc,
    homotopyCofiber.homologyMap_desc_comp_δ
      (TauCeti.TopTriple.shortExact_singularChainComplexShortComplexOfSubset _ _) _ hc hG₂,
    Preadditive.comp_neg, Preadditive.comp_neg,
    homotopyCofiber.homologyMap_mapArrowHom_comp_homologyIsoOfAcyclic_hom_assoc _ _ hc hG hG₂,
    segmentTripleArrowHom_left, homologyMap_id]
  -- the identity of `(Arrow.mk _).left.homology k` is that of the homology of the stratified
  -- chains of `M^{<t}` only after `Arrow.mk_left`
  simp only [Arrow.mk_left, Category.id_comp]
  rw [← nat, Category.assoc, ← homologyMap_comp_assoc,
    segmentChainsIsoHomotopyCofiber_hom_comp_mapArrowHom, homologyMap_comp, Category.assoc,
    closedStratumHomologyIso_hom, Category.assoc]

/-! ### The same map, read in the stratified chains of `M` -/

/-- **The map at the collar point, read in the stratified chains of `M`, against the connecting
map of the triple.** In a Hausdorff space, let `t` be a stratum of codimension `k = d - dim t`, let
`χ` be `segmentCofiberDesc`, for the point `q` of the collar segment at depth `1 / 2`, and let `g`
be `closedStratumBoundaryToCollarTriple`. Consider, in degree `j + 1 + k`, the restriction
`stratifiedChainsAlongRestrictIic` from the stratified chains of `M` along the family of the
collar segment to those of `M^{≤t}` along its preimage, read through
`HomologicalComplex.extendHomologyIso` in degree `j + 1`, followed by the map induced by
`segmentChainsIsoHomotopyCofiber` and `χ`, and by the connecting map
`Hⱼ₊₁(M^{≤t}, M^{≤t} \ {q}) ⟶ Hⱼ(M^{≤t} \ {q}, M^{≤t} \ c.segment)` of the triple
`(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`. This composite is `-1` times the map induced by
`stratifiedChainsAlongHom`, to the stratified chains of `M` at `p`, followed by the restriction
`stratifiedChainsRestrictIic` to the stratified chains of `M^{≤t}` at `p`, read through
`HomologicalComplex.extendHomologyIso`, by `closedStratumHomologyIso` and by the map induced by
`g` in degree `j`.

On chains, the restriction followed by `segmentChainsIsoHomotopyCofiber` and `χ` sends the
summand of `t` in the column `k`, the column `0` of `M^{≤t}`, to the relative chains of
`(M^{≤t}, M^{≤t} \ {q})`, by `(-1) ^ (k * (j + 1))` times the inverse of
`stratumChainsAlongRestrictPreimageIso` and the map of the inclusion of pairs, and kills every
other piece
(`stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_comp_segmentCofiberDesc_f_self`,
`…_f_of_ne` and `…_f_succ`, with `stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_le`
and `…_f_of_not`). The restriction at `p` on the right carries the same sign
(`stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom_singleton` holds for
every `k` with no sign), so the identity holds in every codimension, and its sign `-1` is that of
`homologyMap_segmentCofiberDesc_comp_singularHomologyδOfSubset`, which comes from the
differential of the homotopy cofiber alone. For a stratum of the total dimension, take `k := 0`.
This is a step of Pardon's proof of Proposition 6.2.3. -/
@[reassoc]
theorem
    homologyMap_stratifiedChainsAlongRestrictIic_comp_singularHomologyδOfSubset [T2Space M]
    {d : ℤ} {k : ℕ} (hk : (k : ℤ) = d - dim t) (j : ℕ) :
    homologyMap (stratifiedChainsAlongRestrictIic L d c.inter_segmentFamily_subset h hk
          c.preimage_Iic_inter_preimage_val_segmentFamily_subset
          (fun _ ↦ inter_subset_right) (fun _ ↦ inter_subset_right)) (j + 1 + k) ≫
        ((stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t)
            c.preimage_Iic_inter_preimage_val_segmentFamily_subset
            (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
          (ComplexShape.embeddingDownNatAdd k)
          (ComplexShape.embeddingDownNatAdd_f k (j + 1))).hom ≫
        homologyMap ((c.segmentChainsIsoHomotopyCofiber p L h hM).hom ≫
          c.segmentCofiberDesc p L h hM ≫
            eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) (j + 1) ≫
        TauCeti.TopTriple.singularHomologyδOfSubset (L.line t)
          (X := TopCat.of (σ ⁻¹' Iic t)) c.compl_preimage_val_segment_subset (j + 1) j =
      -(homologyMap (stratifiedChainsAlongHom L d c.inter_segmentFamily_subset
            (fun _ ↦ {(p : M)}) (fun _ _ _ ↦ inter_subset_right)
            c.inter_singleton_subset_segmentFamily h) (j + 1 + k) ≫
          homologyMap (stratifiedChainsRestrictIic L d h (closedStratumPoint p) hk) (j + 1 + k) ≫
          ((stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
              (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
            (ComplexShape.embeddingDownNatAdd k)
            (ComplexShape.embeddingDownNatAdd_f k (j + 1))).hom ≫
          (closedStratumHomologyIso p L h hM (j + 1) j rfl).hom ≫
          homologyMap (c.closedStratumBoundaryToCollarTriple p L h hM) j) := by
  rw [homologyMap_segmentCofiberDesc_comp_singularHomologyδOfSubset, Preadditive.comp_neg,
    Preadditive.comp_neg, neg_inj, ← extendHomologyIso_hom_naturality_assoc,
    ← homologyMap_comp_assoc, ← homologyMap_comp_assoc,
    stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom_singleton L d
      (hK := c.inter_segmentFamily_subset) h (p := closedStratumPoint p)
      (hK' := c.preimage_Iic_inter_preimage_val_segmentFamily_subset)
      (hKK' := fun _ ↦ inter_subset_right) (hK'K := fun _ ↦ inter_subset_right)
      (hKp := c.inter_singleton_subset_segmentFamily)]

/-! ### The summand of `t` at the collar point against the collar suspension -/

/-- **The summand of a top closed stratum at the collar point against the collar suspension of
its boundary.** In a Hausdorff space, let `t` be a stratum of codimension `k = d - dim t`, `q` the
point of the collar segment at depth `1 / 2`, `χ` the map `segmentCofiberDesc`, and
`φ : L.line t ⟶ R` a morphism. Consider, in degree `j + 1 + k`, the restriction
`stratifiedChainsAlongRestrictIic` from the stratified chains of `M` along the family of the
collar segment to those of `M^{≤t}` along its preimage, read through
`HomologicalComplex.extendHomologyIso` in degree `j + 1`, followed by the map induced by
`segmentChainsIsoHomotopyCofiber` and `χ` to `Hⱼ₊₁(M^{≤t}, M^{≤t} \ {q})`, and by the change of
coefficients along `φ`. On chains this reads the summand of `t` in the column `k`, the column `0`
of `M^{≤t}` (see `homologyMap_stratifiedChainsAlongRestrictIic_comp_singularHomologyδOfSubset`).
This composite is `-1` times the map induced by `stratifiedChainsAlongHom`, to the stratified
chains of `M` at `p`, followed by the restriction `stratifiedChainsRestrictIic` to the stratified
chains of `M^{≤t}` at `p`, read through `HomologicalComplex.extendHomologyIso`, by
`closedStratumHomologyIso` onto degree `j` of the stratified chains of `M^{<t}` at `p`, by the map
induced by `stratifiedChainsToPointCompl` of `M^{<t}` for the coboundaries into the line of `t`
followed by `φ`, to `Hⱼ(M^{<t}, M^{<t} \ {p}; R)`, and by the first two steps of
`SymplecticGeometry.CollarChartData.localHomologyIso`: the homeomorphism of `M^{<t}` with its
preimage in `M^{≤t}`, and the collar suspension onto `Hⱼ₊₁(M^{≤t}, M^{≤t} \ {q}; R)`.

The sign `-1` is that of the differential of the homotopy cofiber, through
`homologyMap_segmentCofiberDesc_comp_singularHomologyδOfSubset`. For a stratum of the total
dimension, take `k := 0`. This is a step of Pardon's proof of Proposition 6.2.3. -/
@[reassoc]
theorem homologyMap_stratifiedChainsAlongRestrictIic_comp_singularHomologyCoefficientMap
    [T2Space M] {d : ℤ} {k : ℕ} (hk : (k : ℤ) = d - dim t) (j : ℕ) {R : C}
    (φ : L.line t ⟶ R) :
    homologyMap (stratifiedChainsAlongRestrictIic L d c.inter_segmentFamily_subset h hk
          c.preimage_Iic_inter_preimage_val_segmentFamily_subset
          (fun _ ↦ inter_subset_right) (fun _ ↦ inter_subset_right)) (j + 1 + k) ≫
        ((stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t)
            c.preimage_Iic_inter_preimage_val_segmentFamily_subset
            (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
          (ComplexShape.embeddingDownNatAdd k)
          (ComplexShape.embeddingDownNatAdd_f k (j + 1))).hom ≫
        homologyMap ((c.segmentChainsIsoHomotopyCofiber p L h hM).hom ≫
          c.segmentCofiberDesc p L h hM ≫
            eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) (j + 1) ≫
        TopPair.singularHomologyCoefficientMap φ _ (j + 1) =
      -(homologyMap (stratifiedChainsAlongHom L d c.inter_segmentFamily_subset
            (fun _ ↦ {(p : M)}) (fun _ _ _ ↦ inter_subset_right)
            c.inter_singleton_subset_segmentFamily h) (j + 1 + k) ≫
          homologyMap (stratifiedChainsRestrictIic L d h (closedStratumPoint p) hk) (j + 1 + k) ≫
          ((stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
              (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
            (ComplexShape.embeddingDownNatAdd k)
            (ComplexShape.embeddingDownNatAdd_f k (j + 1))).hom ≫
          (closedStratumHomologyIso p L h hM (j + 1) j rfl).hom ≫
          homologyMap (stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
              (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p)
              (fun s hs ↦ L.coboundaryToTop t s hs ≫ φ)
              ((L.isTopSignCompatible_coboundaryToTop t p).comp φ) ≫
            eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) j ≫
          TauCeti.localHomologyMap R _ c.preimageVal_symm_preimage_subset j ≫
          (TauCeti.IsCollar.localHomologyCollarSuspensionIso c.isCollar c.base c.subset_preimage
            c.inter_collarSegment_subset R c.domain_mem_nhdsWithin j).hom) := by
  rw [← cancel_mono (TauCeti.TopTriple.singularHomologyδOfSubset R
      (X := TopCat.of (σ ⁻¹' Iic t)) c.compl_preimage_val_segment_subset (j + 1) j)]
  simp only [Category.assoc, Preadditive.neg_comp]
  rw [← TauCeti.TopTriple.singularHomologyδOfSubset_coefficient_naturality,
    c.homologyMap_stratifiedChainsAlongRestrictIic_comp_singularHomologyδOfSubset_assoc
      p L h hM hk j,
    Preadditive.neg_comp, neg_inj]
  simp only [Category.assoc]
  -- the inner pair of the triple appears unfolded in the coefficient map after the rewrites, so
  -- the comparison of `g` with the collar suspension is applied as a term
  exact _ ≫= _ ≫= _ ≫= _ ≫=
    homologyMap_closedStratumBoundaryToCollarTriple_comp_singularHomologyCoefficientMap_eq_δ
      p L h hM c φ j

end CollarChartData

end SymplecticGeometry

end
