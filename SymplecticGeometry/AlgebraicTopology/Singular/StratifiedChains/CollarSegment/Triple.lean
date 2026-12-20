/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.Cofiber
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
public import SymplecticGeometry.Topology.Category.TopTriple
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
of the chain sequence of the triple `(Y, Y \ {q}, Y \ seg)`. These are steps of Pardon's proof of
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
  `TopPair.singularChainComplexFunctor_obj_obj`, so the equation is read through `eqToHom`.
* `SymplecticGeometry.CollarChartData.eqToHom_comp_singularChainComplexShortComplexOfSubset_g`:
  read in the same way, the second map of that chain sequence is the map of relative chains of
  the inclusion `(Y, Y \ seg) ⟶ (Y, Y \ {q})` that defines `segmentCofiberDesc`.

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
        (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment))))
    (Homotopy.ofEq (closedStratumBoundaryToSegmentCompl_comp_map_collar_half p L h hM c))

theorem segmentCofiberDesc_def :
    c.segmentCofiberDesc p L h hM =
      homotopyCofiber.desc _
        (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment))))
        (Homotopy.ofEq (closedStratumBoundaryToSegmentCompl_comp_map_collar_half p L h hM c)) :=
  (rfl)

/-- On the shifted stratified chains of `M^{<t}` in the homotopy cofiber, the map
`segmentCofiberDesc` vanishes. -/
@[reassoc (attr := simp)]
theorem inlX_segmentCofiberDesc_f (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    homotopyCofiber.inlX (closedStratumBoundaryToSegmentCompl p L h hM c) i j hij ≫
      (c.segmentCofiberDesc p L h hM).f j = 0 := by
  rw [segmentCofiberDesc_def, homotopyCofiber.inlX_desc_f]
  -- the homotopy `Homotopy.ofEq` is zero by its definition, for which Mathlib states no lemma
  rfl

/-- On the relative chains of `(M^{≤t}, M^{≤t} \ c.segment)` in the homotopy cofiber, the map
`segmentCofiberDesc` is the map of relative chains of the inclusion
`(M^{≤t}, M^{≤t} \ c.segment) ⟶ (M^{≤t}, M^{≤t} \ {q})`. -/
@[reassoc (attr := simp)]
theorem inrX_segmentCofiberDesc_f (n : ℕ) :
    homotopyCofiber.inrX (closedStratumBoundaryToSegmentCompl p L h hM c) n ≫
        (c.segmentCofiberDesc p L h hM).f n =
      (((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
        (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
          (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment)))).f n := by
  rw [segmentCofiberDesc_def, homotopyCofiber.inrX_desc_f]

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
          (stratumPairAlongToCompl (σ := (Iic t).restrictPreimage σ)
            (fun s : Iic t ↦ Subtype.val ⁻¹' c.segmentFamily s.val)
            {c.collar (c.base, TauCeti.CollarModel.half)}
            ((inter_subset_inter_right _
                (compl_subset_compl.1 c.compl_preimage_val_segment_subset)).trans
              c.preimage_Iic_inter_preimage_val_segment_subset))).f n := by
  rw [comp_f, stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_f_zero_assoc,
    inrX_segmentCofiberDesc_f, ← comp_f, ← Functor.map_comp,
    stratumPairAlongToCompl_comp_ofSubsetMap
      (compl_subset_compl.1 c.compl_preimage_val_segment_subset)]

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
  have hempty : σ ⁻¹' Iic s = ∅ := by
    rw [h.preimage_Iic_eq_empty_iff]
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have := h.dim_lt_of_lt (x := x) ((mem_singleton_iff.1 hx).symm ▸ lt_of_le_of_ne hst hs)
    rw [mem_singleton_iff.1 hx] at this
    simp only [CharP.cast_eq_zero, sub_zero] at hsd
    omega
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
    boundaryPointPairToCompl_fst, TopCat.ofHom_apply]
  refine (congrArg Subtype.val (c.closedStratumBoundaryPairToCollarTriple_fst_apply p x)).trans ?_
  exact (TopPair.ofSubsetComplSingletonPreimageValIso_hom_fst_apply
    (X := TopCat.of M) (preimage_mono Iio_subset_Iic_self) p.property x).symm

omit [Finite S] in
/-- The second map of the chain sequence of the triple
`(M^{≤t}, M^{≤t} \ {q}, M^{≤t} \ c.segment)`, read in the relative chains that the functor
`TopPair.singularChainComplexFunctor` gives, is the map of relative chains of the inclusion
`(M^{≤t}, M^{≤t} \ c.segment) ⟶ (M^{≤t}, M^{≤t} \ {q})` that defines `segmentCofiberDesc`. -/
theorem eqToHom_comp_singularChainComplexShortComplexOfSubset_g :
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        (TauCeti.TopTriple.singularChainComplexShortComplexOfSubset (L.line t)
          (X := TopCat.of (σ ⁻¹' Iic t)) c.compl_preimage_val_segment_subset).g =
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment))) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) := by
  rw [TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom]
  exact congrArg (_ ≫ TopPair.singularChainComplexMap · (L.line t))
    (TauCeti.TopTriple.totalToOuter_app_ofSubset _)

end CollarChartData

end SymplecticGeometry

end
