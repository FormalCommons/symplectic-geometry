/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.CollarPoint
public import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair

/-!
# The map at an interior point against the boundary of a top closed stratum

Let `σ : M → S` be a cell-like stratification by a finite poset of a Hausdorff manifold `M` of
dimension `d` with boundary `B`, `p ∉ B` a point, `t` a stratum with `σ p < t` and `dim t = d`, and
`c` collar data of the boundary `M^{<t}` in `Y = M^{≤t}` at `p`. This file shows that, in each
degree `j + 1`, the map induced by `SymplecticGeometry.stratifiedChainsToPointCompl` for `M`, from
the homology of the stratified chains at `p` to the local homology `Hⱼ₊₁(M, M \ {p})`, is `-1`
times the composite of

* the restriction `SymplecticGeometry.stratifiedChainsRestrictIic` to `M^{≤t}`, with `k = 0`,
  read through `HomologicalComplex.extendHomologyIso`;
* `SymplecticGeometry.closedStratumHomologyIso`, from degree `j + 1` of the stratified chains of
  `M^{≤t}` at `p` to degree `j` of those of `M^{<t}`;
* the map induced by `stratifiedChainsToPointCompl` for `M^{<t}`, with the coboundaries into the
  line of `t` followed by `e t` as coefficients
  (`StratumLines.isTopSignCompatible_coboundaryToTop`);
* the isomorphism `SymplecticGeometry.CollarChartData.localHomologyIso`, from
  `Hⱼ(M^{<t}, M^{<t} \ {p})` to `Hⱼ₊₁(M, M \ {p})`.

This is `SymplecticGeometry.CollarChartData.homologyMap_stratifiedChainsToPointCompl_eq_neg`.

Read on the chains of the stratum of `p`, this is the step from a closed stratum to its boundary
(`CollarChartData.stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToPointCompl`).
Let `i + 1 = dim t - dim (σ p)`. Through `SymplecticGeometry.stratifiedChainsHomologyIso`, the
homology of the chains of `σ p` in degree `j` is that of the stratified chains of `M` in degree
`i + j + 1` and that of the stratified chains of `M^{<t}` in degree `i + j`, the chains of `σ p` in
`M` and in `M^{<t}` agreeing through `SymplecticGeometry.stratumChainsRestrictPreimageIso`. In
these readings, the map of `M` is `(-1) ^ (i + j + 1)` times the map of `M^{<t}` followed by
`localHomologyIso`. Besides the identity above, this uses the restriction to `M^{≤t}` and
`closedStratumHomologyIso` read on the chains of `σ p`
(`stratifiedChainsHomologyIso_hom_comp_restrictIic_comp_closedStratumHomologyIso_hom`,
from `homologyMap_stratifiedChainsRestrictIic_comp_stratifiedChainsHomologyIso_inv` and
`closedStratumHomologyIso_hom_comp_stratifiedChainsHomologyIso_inv`), which brings in the sign
`(-1) ^ (i + j)`. That `M^{<t}` is a manifold without boundary of dimension `dim t - 1` is
`TauCeti.IsCellLike.isManifoldBoundaryPair_univ_preimage_Iio`.

## How the proof goes

Both sides are composed on the left with the map from the stratified chains along the collar
segment to those at `p`, a quasi-isomorphism
(`SymplecticGeometry.CollarChartData.quasiIso_stratifiedChainsAlongHom_segmentFamily`). By
`SymplecticGeometry.stratifiedChainsAlongHom_comp_stratifiedChainsAlongToCompl`, the left side
becomes the map to `(M, M \ c.segment)` followed by the restriction to `p`. That restriction is
the restriction to the collar point `q` followed by the chart comparison from `q` to `p`
(`CollarChartData.localHomologyRestriction_segment_comp_localHomologyChartIso_hom`).
So the pieces of the top strata other than `t` are shown to vanish through the pair
`(M, M \ c.segment)`, which each of their closed strata meets only inside the family of the
collar segment. Read at `q`, the map to `(M, M \ c.segment)` is the summand of `t`, read in
`(Y, Y \ {q})` and included into `(M, M \ {q})`
(`CollarChartData.homologyMap_stratifiedChainsAlongToCompl_segment_comp_map`).
For `k = 0` and the coefficients `e t`, the identity
`homologyMap_stratifiedChainsAlongRestrictIic_comp_singularHomologyCoefficientMap` compares that
reading with the collar suspension of the boundary and brings in the sign `-1`, which comes from
comparing the connecting map of the triple `(Y, Y \ {q}, Y \ c.segment)` with the one behind
`closedStratumHomologyIso`. Last, the inclusion `(Y, Y \ {q}) ⟶ (M, M \ {q})` is the middle step
of `localHomologyIso` (`TopPair.singularHomologyMap_ofSubsetComplSingletonSubtypeValMap`).
The proof does not use that `q` lies in the stratum `t`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] [Finite S] {M : Type w} [TopologicalSpace M] [T2Space M]
  {σ : M → S} {t : S} (p : σ ⁻¹' Iio t) (L : StratumLines σ dim C) (h : TauCeti.IsCellLike σ dim)
  (hM : TauCeti.IsManifoldBoundaryPair (univ : Set (σ ⁻¹' Iio t)) ∅ (dim t - 1))
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) (p : M) E)
  {d : ℤ} {R : C} {B : Set M} (hMd : TauCeti.IsManifoldBoundaryPair univ B d)
  (hpB : (p : M) ∉ B) (htd : dim t = d) (e : ∀ t, dim t = d → (L.line t ⟶ R))
  (he : L.IsTopSignCompatible (p : M) d e)

attribute [local instance] Abelian.hasFiniteBiproducts

namespace CollarChartData

/-- **The map at an interior point through the boundary of a top closed stratum.** Let `M` be a
Hausdorff manifold of dimension `d` with boundary `B` and a cell-like stratification `σ` by a
finite poset, `p ∉ B`, and `t` a stratum with `σ p < t` and `dim t = d`. Let `c` be collar data of
`M^{<t}`, a manifold without boundary of dimension `dim t - 1`, in `M^{≤t}` at `p`. In each degree
`j + 1`, the map induced by `stratifiedChainsToPointCompl` for `M` to `Hⱼ₊₁(M, M \ {p}; R)` is
`-1` times: the restriction `stratifiedChainsRestrictIic` to `M^{≤t}` (with `k = 0`, read through
`HomologicalComplex.extendHomologyIso`), then `closedStratumHomologyIso` to degree `j` of the
stratified chains of `M^{<t}` at `p`, then the map induced by `stratifiedChainsToPointCompl` for
`M^{<t}` with the coboundaries into the line of `t` followed by `e t` as coefficients, then the
isomorphism `CollarChartData.localHomologyIso` from `Hⱼ(M^{<t}, M^{<t} \ {p}; R)`.

This is a step of Pardon's proof of Proposition 6.2.3. The sign `-1` comes from the sign
conventions of the library's homotopy cofibers. -/
theorem homologyMap_stratifiedChainsToPointCompl_eq_neg (j : ℕ) :
    homologyMap (stratifiedChainsToPointCompl (p : M) L d h hMd hpB e he ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) (j + 1) =
      -(homologyMap (stratifiedChainsRestrictIic L d h (closedStratumPoint p) (k := 0)
            (by simp [htd])) (j + 1) ≫
          ((stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
              (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
            (ComplexShape.embeddingDownNatAdd 0)
            (ComplexShape.embeddingDownNatAdd_f 0 (j + 1))).hom ≫
          (closedStratumHomologyIso p L h hM (j + 1) j rfl).hom ≫
          homologyMap (stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
              (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p)
              (fun s hs ↦ L.coboundaryToTop t s hs ≫ e t htd)
              ((L.isTopSignCompatible_coboundaryToTop t p).comp (e t htd)) ≫
            eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) j ≫
          (c.localHomologyIso R j).hom) := by
  set α := stratifiedChainsAlongHom L d c.inter_segmentFamily_subset (fun _ ↦ {(p : M)})
    (fun _ _ _ ↦ inter_subset_right) c.inter_singleton_subset_segmentFamily h
  have : QuasiIso α := c.quasiIso_stratifiedChainsAlongHom_segmentFamily L d h
  have T := c.homologyMap_stratifiedChainsAlongRestrictIic_comp_singularHomologyCoefficientMap
    p L h hM (d := d) (k := 0) (by simp [htd]) j (e t htd)
  have P := c.homologyMap_stratifiedChainsAlongToCompl_segment_comp_map p L h hM hMd hpB htd e he
    (j + 1)
  have N := stratifiedChainsAlongHom_comp_stratifiedChainsAlongToCompl L d
    c.inter_segmentFamily_subset h hMd hpB c.segmentFamily_subset_preimage_Ici e he
    (fun _ _ _ ↦ inter_subset_right) c.inter_singleton_subset_segmentFamily
    (fun _ ↦ singleton_subset_iff.2 (le_refl (σ p))) (singleton_subset_iff.2 c.mem_segment)
    (fun _ hs ↦ c.preimage_Iic_inter_segment_subset_segmentFamily h (hs.trans htd.symm))
    (fun _ _ ↦ inter_subset_right)
  rw [← cancel_epi (homologyMap α (j + 1)), ← homologyMap_comp, ← Category.assoc, N,
    Category.assoc, TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom, ← Category.assoc,
    homologyMap_comp, c.localHomologyIso_hom,
    ← TopPair.singularHomologyMap_ofSubsetComplSingletonSubtypeValMap, Preadditive.comp_neg]
  rw [show homologyMap (TopPair.singularChainComplexMap _ R) (j + 1) =
      localHomologyRestriction R (singleton_subset_iff.2 c.mem_segment) (j + 1) by
        rw [localHomologyRestriction_def],
    ← c.localHomologyRestriction_segment_comp_localHomologyChartIso_hom R,
    localHomologyRestriction_def, reassoc_of% P]
  simp only [Nat.add_zero] at T
  rw [reassoc_of% T]
  simp only [Preadditive.neg_comp, Category.assoc, α]

end CollarChartData

omit [T2Space M] in
/-- **The restriction to a closed top stratum and the passage to its boundary, against
`stratifiedChainsHomologyIso`** (Pardon, proof of Proposition 6.2.3). Let `t` be a stratum with
`σ p < t` and `dim t = d`, and `i + 1 = dim t - dim (σ p)`. Then `stratifiedChainsHomologyIso` for
`M` in column `i + 1` and degree `j`, followed by the restriction `stratifiedChainsRestrictIic` to
`M^{≤t}` (with `k = 0`, read through `HomologicalComplex.extendHomologyIso`) and by
`closedStratumHomologyIso` from degree `i + 1 + j` to degree `i + j`, is `(-1) ^ (i + j)` times
the map induced in degree `j` by the inverse of `stratumChainsRestrictPreimageIso`, from the
chains of `σ p` in `M` to those in `M^{<t}`, followed by `stratifiedChainsHomologyIso` for
`M^{<t}` in column `i`. -/
theorem stratifiedChainsHomologyIso_hom_comp_restrictIic_comp_closedStratumHomologyIso_hom
    {i : ℕ} (hi : (i : ℤ) + 1 = dim t - dim (σ p)) (j : ℕ) :
    (stratifiedChainsHomologyIso (p : M) L d h (i + 1) j (i + 1 + j)
        (by push_cast; omega) rfl).hom ≫
        homologyMap (stratifiedChainsRestrictIic L d h (closedStratumPoint p) (k := 0)
          (by simp [htd])) (i + 1 + j) ≫
        ((stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
          (ComplexShape.embeddingDownNatAdd 0)
          (ComplexShape.embeddingDownNatAdd_f 0 _)).hom ≫
        (closedStratumHomologyIso p L h hM (i + 1 + j) (i + j) (by omega)).hom =
      ((-1 : ℤ) ^ (i + j)) •
        (homologyMap (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p (L.line (σ p))
            ⟨σ p, p.property⟩).inv j ≫
          (stratifiedChainsHomologyIso p (L.restrictPreimage (Iio t)) (dim t - 1)
            (h.restrictPreimage (IsLowerSet.Iio t)) i j (i + j)
            (by rw [Set.restrictPreimage_coe]; omega) rfl).hom) := by
  have hR := homologyMap_stratifiedChainsRestrictIic_comp_stratifiedChainsHomologyIso_inv L d h
    (closedStratumPoint p) (k := 0) (by simp [htd]) (i' := i + 1)
    (by push_cast; omega) j
  simp only [Nat.add_zero] at hR
  have hC := closedStratumHomologyIso_hom_comp_stratifiedChainsHomologyIso_inv p L h hM hi j
  -- The strata `⟨σ p, _⟩` and `(Iio t).restrictPreimage σ p` of the composites agree only by
  -- definition, so `rw` cannot reach the composites once `hC` is used: the steps are applied as
  -- terms.
  refine Eq.trans ?_ (Preadditive.zsmul_comp _ _ _)
  refine (Iso.comp_inv_eq _).1 ?_
  simp only [Category.assoc]
  refine (congrArg (_ ≫ _ ≫ _ ≫ ·) hC).trans ?_
  refine ((congrArg (_ ≫ _ ≫ ·) (Preadditive.comp_zsmul _ _ _)).trans
    ((congrArg (_ ≫ ·) (Preadditive.comp_zsmul _ _ _)).trans
      (Preadditive.comp_zsmul _ _ _))).trans (congrArg (_ • ·) ?_)
  refine (congrArg (_ ≫ ·) (((reassoc_of% hR) _).trans (Category.assoc _ _ _))).trans
    ((Iso.hom_inv_id_assoc _ _).trans ?_)
  exact (homologyMap_comp _ _ _).symm.trans (congrArg (homologyMap · j)
    (by rw [closedStratumPieceIso_hom, Iso.inv_hom_id_assoc]))

namespace CollarChartData

/-- **The map at an interior point on the chains of its stratum, through the boundary of a top
closed stratum.** Let `M` be a Hausdorff manifold of dimension `d` with boundary `B` and a
cell-like stratification `σ` by a finite poset, `p ∉ B`, and `t` a stratum with `σ p < t` and
`dim t = d`. Let `i + 1 = dim t - dim (σ p)`, and let `c` be collar data of the boundary `M^{<t}`
in `M^{≤t}` at `p`. Read on the homology of the chains of `σ p` in degree `j` through
`stratifiedChainsHomologyIso`, the map induced by `stratifiedChainsToPointCompl` for `M` to
`Hᵢ₊ⱼ₊₁(M, M \ {p}; R)` is `(-1) ^ (i + j + 1)` times: the map induced by the inverse of
`stratumChainsRestrictPreimageIso`, from the chains of `σ p` in `M` to those in `M^{<t}`; then
`stratifiedChainsHomologyIso` for `M^{<t}`, a manifold without boundary of dimension `dim t - 1`
(`TauCeti.IsCellLike.isManifoldBoundaryPair_univ_preimage_Iio`), in column `i`; then the map
induced by `stratifiedChainsToPointCompl` for `M^{<t}`, with the coboundaries into the line of `t`
followed by `e t` as coefficients; then the isomorphism `CollarChartData.localHomologyIso` from
`Hᵢ₊ⱼ(M^{<t}, M^{<t} \ {p}; R)`.

This is the step from a closed stratum to its boundary in Pardon's proof of Proposition 6.2.3,
for the relative chains at a single point. The sign comes from the sign conventions of the
library's homotopy cofibers and total complexes. -/
theorem stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToPointCompl {i : ℕ}
    (hi : (i : ℤ) + 1 = dim t - dim (σ p)) (j : ℕ) :
    (stratifiedChainsHomologyIso (p : M) L d h (i + 1) j (i + j + 1)
        (by push_cast; omega) (by omega)).hom ≫
        homologyMap (stratifiedChainsToPointCompl (p : M) L d h hMd hpB e he ≫
          eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) (i + j + 1) =
      ((-1 : ℤ) ^ (i + j + 1)) •
        (homologyMap (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p (L.line (σ p))
            ⟨σ p, p.property⟩).inv j ≫
          (stratifiedChainsHomologyIso p (L.restrictPreimage (Iio t)) (dim t - 1)
            (h.restrictPreimage (IsLowerSet.Iio t)) i j (i + j)
            (by rw [Set.restrictPreimage_coe]; omega) rfl).hom ≫
          homologyMap (stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
              (h.restrictPreimage (IsLowerSet.Iio t))
              (h.isManifoldBoundaryPair_univ_preimage_Iio t) (notMem_empty p)
              (fun s hs ↦ L.coboundaryToTop t s hs ≫ e t htd)
              ((L.isTopSignCompatible_coboundaryToTop t p).comp (e t htd)) ≫
            eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) (i + j) ≫
          (c.localHomologyIso R (i + j)).hom) := by
  have hM := h.isManifoldBoundaryPair_univ_preimage_Iio t
  -- The lemma above is stated in degree `i + 1 + j`; it is restated in every degree `n`, to be
  -- used in degree `i + j + 1`, where `homologyMap_stratifiedChainsToPointCompl_eq_neg` is.
  have key : ∀ n (hn : i + 1 + j = n) (hn' : i + j + 1 = n),
      (stratifiedChainsHomologyIso (p : M) L d h (i + 1) j n (by push_cast; omega) hn).hom ≫
        homologyMap (stratifiedChainsRestrictIic L d h (closedStratumPoint p) (k := 0)
          (by simp [htd])) n ≫
        ((stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
          (ComplexShape.embeddingDownNatAdd 0)
          (ComplexShape.embeddingDownNatAdd_f 0 _)).hom ≫
        (closedStratumHomologyIso p L h hM n (i + j) hn').hom =
      ((-1 : ℤ) ^ (i + j)) •
        (homologyMap (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p (L.line (σ p))
            ⟨σ p, p.property⟩).inv j ≫
          (stratifiedChainsHomologyIso p (L.restrictPreimage (Iio t)) (dim t - 1)
            (h.restrictPreimage (IsLowerSet.Iio t)) i j (i + j)
            (by rw [Set.restrictPreimage_coe]; omega) rfl).hom) := by
    rintro _ rfl -
    exact stratifiedChainsHomologyIso_hom_comp_restrictIic_comp_closedStratumHomologyIso_hom
      p L h hM htd hi j
  rw [c.homologyMap_stratifiedChainsToPointCompl_eq_neg p L h hM hMd hpB htd e he (i + j),
    Preadditive.comp_neg, reassoc_of% key (i + j + 1) (by omega) rfl, pow_succ, mul_neg_one,
    neg_smul]
  -- As in the step above, the strata of the composites agree only by definition, so the last
  -- steps are applied as terms.
  exact congrArg (-·) ((Preadditive.zsmul_comp _ _ _).trans
    (congrArg (_ • ·) (Category.assoc _ _ _)))

end CollarChartData

end SymplecticGeometry

end
