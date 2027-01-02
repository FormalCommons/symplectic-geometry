/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Inr.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.Empty

/-!
# The two ends of the radial homotopy under the Thom cap

Let `P` be a circle pair, `Y` a circle MF-set, `e` a section of the family of equivariant maps
of `Y` to $ES^1$, and `σ` an equivariant map over an index `i`, with model map
$K_\sigma : \mathrm{cell}(i) \times \mathbb C \to L_X$
(`SymplecticGeometry.CircleMFSet.lineBundleModelMap`). Write $A$ for the chain map
`TopPair.absolutePushforwardCapChainMap` along the first projection
$(\mathrm{cell}(i) \times \mathbb C, \emptyset) \to (\mathrm{cell}(i), \emptyset)$ that caps with
the pull-back $K_\sigma^*\tau$ of the Thom cochain `SymplecticGeometry.circleBorel.thomCochain R P`,
as in `SymplecticGeometry.CircleMFSet.radialThomCapChain` (`Inl/Basic.lean`). The results below are
in the namespace `SymplecticGeometry.CircleMFSet`.

The radial homotopy `SymplecticGeometry.CircleMFSet.totalCellRadialPairHomotopy` goes from
`totalCellZeroMap`, $(p, a) \mapsto (p, 0)$, to `totalCellUnitCircleMap`,
$(p, a) \mapsto (p, \mathrm{toCircle}(a))$. This file computes $A$ on the chains pushed forward
along each of these two maps, the two ends that appear when the boundary of
$c_\sigma(x) = \mathrm{fst}_*(H^{\mathrm{rad}}(x) ⌢ K_\sigma^*\tau)$ is computed from the
homotopy relation of the chain homotopy $H^{\mathrm{rad}}$.

* At the end $t = 1$, $A$ vanishes on every chain pushed forward along `totalCellUnitCircleMap`
  (`singularChainComplexMap_totalCellUnitCircleMap_comp_absolutePushforwardCapChainMap_eq_zero`):
  on the unit circle, $K_\sigma$ factors through the inclusion of the unit circle bundle
  (`SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_totalCellUnitCircleMap`), on whose
  chains the Thom cochain vanishes
  (`SymplecticGeometry.circleBorel.chainComplexMap_sphereBundleIncl_comp_thomCochain`), so that
  `TopPair.singularChainComplexMap_comp_absolutePushforwardCapChainMap_eq_zero` applies.
* At the end $t = 0$, `totalCellZeroMap` is the first projection followed by the zero section
  $\iota_0 : p \mapsto (p, 0)$, so $A$ on the chain pushed forward along it is
  `SymplecticGeometry.CircleMFSet.lineBundleModelThomCap` of the chain pushed forward along the
  first projection
  (`singularChainsIsoOfIsEmpty_inv_absolutePushforwardCapChainMap_totalCellZeroMap`).

These are the two ends of the radial homotopy in the computation of the boundary of the chains
of the total space in the proof of [Pardon2016, Lemma 8.7.10].

## Main results

* `singularChainComplexMap_totalCellUnitCircleMap_comp_absolutePushforwardCapChainMap_eq_zero`:
  the end $t = 1$ vanishes.
* `singularChainsIsoOfIsEmpty_inv_absolutePushforwardCapChainMap_totalCellZeroMap`:
  the end $t = 0$ is `lineBundleModelThomCap` of the projected chain.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory TauCeti Module HomologicalComplex

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction

variable {Y : CircleMFSet.{0}} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section) {i : Y.base.ι}
  (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj i)

/-- **The end $t = 1$ of the radial homotopy under the Thom cap.** Pushing the relative chains of
the total cell $\mathrm{cell}(i) \times S^1$ forward along `totalCellUnitCircleMap`, into the
unit circle of the fibre of $\mathrm{cell}(i) \times \mathbb C$, and then capping with the
pull-back $K_\sigma^*\tau$ of the Thom cochain along the model map and pushing forward along the
first projection, is the zero chain map. -/
theorem singularChainComplexMap_totalCellUnitCircleMap_comp_absolutePushforwardCapChainMap_eq_zero :
    TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
          (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ))))
          (TopCat.ofHom (totalCellUnitCircleMap Y i)) (Set.mapsTo_empty _ _))
        (ModuleCat.of R R) ≫
      TopPair.absolutePushforwardCapChainMap (TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ)
        (ModuleCat.of R R) (finrank ℝ (ULift.{0} ℂ))
        ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopPair.Hom.fst (lineBundleModelPairMap P e σ))) (ModuleCat.of R R)).f _ ≫
            thomCochain R P)
        (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P)) = 0 := by
  refine TopPair.singularChainComplexMap_comp_absolutePushforwardCapChainMap_eq_zero _ _ _ _ _ _ ?_
  -- On the unit circle, the model map is `ψ` followed by the inclusion of the circle bundle.
  have h : TopPair.Hom.fst
        (TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
          (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ))))
          (TopCat.ofHom (totalCellUnitCircleMap Y i)) (Set.mapsTo_empty _ _)) ≫
      TopPair.Hom.fst (lineBundleModelPairMap P e σ) =
        TopCat.ofHom (Y := ((circleBorel.total ⋙ CirclePair.forget).obj P).fst)
          (ContinuousMap.fst.comp (σ.pair (e.val i)).map) ≫
          TopPair.Hom.fst (sphereBundleIncl.app P) := by
    rw [TopPair.ofSubsetMap_fst, lineBundleModelPairMap_fst, sphereBundleIncl_app_fst]
    exact TopCat.hom_ext (lineBundleModelMap_comp_totalCellUnitCircleMap P e σ)
  rw [← Category.assoc, ← comp_f, ← Functor.map_comp, ← Functor.map_comp, h,
    Functor.map_comp, Functor.map_comp, comp_f, Category.assoc,
    chainComplexMap_sphereBundleIncl_comp_thomCochain, Limits.comp_zero]

/-- **The end $t = 0$ of the radial homotopy under the Thom cap.** For a singular `(m+2)`-chain
`x` of the total cell $\mathrm{cell}(i) \times S^1$, push its relative chain forward along
`totalCellZeroMap`, $(p, a) \mapsto (p, 0)$, cap with the pull-back $K_\sigma^*\tau$ of the Thom
cochain along the model map and push forward along the first projection, read the result in
degree `m`, and read it back in the absolute chains of $\mathrm{cell}(i)$ through the inverse of
`TopPair.singularChainsIsoOfIsEmpty`. This is `lineBundleModelThomCap P R e σ m` of the
push-forward of `x` along the first projection $\mathrm{cell}(i) \times S^1 \to \mathrm{cell}(i)$.
-/
theorem singularChainsIsoOfIsEmpty_inv_absolutePushforwardCapChainMap_totalCellZeroMap (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.circleCell i).total)).X (m + 2)) :
    (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainsIsoOfIsEmpty
        (ModuleCat.of R R)).inv.f m).hom
      ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
        (ModuleCat.of R R)).extendXIso (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))
          (i := m) (by simp)).hom.hom
        (((TopPair.absolutePushforwardCapChainMap (TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ)
          (ModuleCat.of R R) (finrank ℝ (ULift.{0} ℂ))
          ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopPair.Hom.fst (lineBundleModelPairMap P e σ))) (ModuleCat.of R R)).f _ ≫
              thomCochain R P)
          (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))).f (m + 2)).hom
          (((TopPair.singularChainComplexMap
            (TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
              (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ))))
              (TopCat.ofHom (totalCellZeroMap Y i)) (Set.mapsTo_empty _ _))
            (ModuleCat.of R R)).f (m + 2)).hom
            (((TopPair.singularChainComplexπ
              (TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total)))
              (ModuleCat.of R R)).f (m + 2)).hom x)))) =
      (lineBundleModelThomCap P R e σ m).hom
        ((((singularChains R).map (TopCat.ofHom
          (ContinuousMap.fst : C((Y.circleCell i).total, Y.base.cell i)))).f (m + 2)).hom x) := by
  -- `totalCellZeroMap` is the first projection followed by the zero section `p ↦ (p, 0)`.
  have hfac : TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
      (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ))))
      (TopCat.ofHom (totalCellZeroMap Y i)) (Set.mapsTo_empty _ _) =
        TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
          (B' := (∅ : Set (TopCat.of (Y.base.cell i))))
          (TopCat.ofHom (ContinuousMap.fst : C((Y.circleCell i).total, Y.base.cell i)))
          (Set.mapsTo_empty _ _) ≫
        TopPair.ofSubsetEmptyZeroSection (Y.base.cell i) ℂ := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetEmptyZeroSection_fst, ← TopCat.ofHom_comp]
    exact congrArg TopCat.ofHom (ContinuousMap.ext fun x ↦ totalCellZeroMap_apply x)
  -- Move the quotient maps onto relative chains past the push-forwards along the zero section and
  -- the first projection (`TopPair.singularChainComplexπ_f_singularChains_map_f_apply`). The
  -- chains of the total cell are written as `singularChains R` or as the chains of the ambient
  -- space of a pair, which agree only up to unfolding, so these rewrites are up to instances.
  rw [lineBundleModelThomCap_apply, ← TopPair.ofSubsetEmptyZeroSection_fst]
  erw [TopPair.singularChainComplexπ_f_singularChains_map_f_apply]
  rw [← TopPair.ofSubsetMap_fst (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
    (B' := (∅ : Set (TopCat.of (Y.base.cell i))))
    (TopCat.ofHom (ContinuousMap.fst : C((Y.circleCell i).total, Y.base.cell i)))
    (Set.mapsTo_empty _ _)]
  erw [TopPair.singularChainComplexπ_f_singularChains_map_f_apply]
  rw [hfac, TopPair.singularChainComplexMap_comp, comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  congr 1
  rw [← IsIso.Iso.inv_hom]
  simp only [TopPair.singularChainsIsoOfIsEmpty_hom]
  -- The two sides are the inverse of the same quotient map; they differ only in writing its
  -- source as `singularChainComplexFunctor` or as the chains of the singular simplicial set.
  rfl

end CircleMFSet

end SymplecticGeometry

end
