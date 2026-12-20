/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.ClosedStratumColumns

/-!
# The stratified chains of a closed stratum as a homotopy cofiber

Let `σ : M → S` be a cell-like stratification by a finite poset with a dimension function `dim`,
let `L : StratumLines σ dim C`, `t : S` and `p` a point of the boundary `M^{<t} = σ ⁻¹' Iio t` of
the closed stratum `M^{≤t} = σ ⁻¹' Iic t`. Suppose that `M^{<t}` is a manifold without boundary
of dimension `dim t - 1`. This file identifies the stratified chains of `M^{≤t}` at `p`, of
dimension `dim t`, with the homotopy cofiber of a chain map from the stratified chains of
`M^{<t}` at `p`, of dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ {p})`
with coefficients in the line of `t`, as in Pardon's Example 6.2.1 and proof of
Proposition 6.2.3.

* `SymplecticGeometry.closedStratumBoundaryToCompl`: for a set `A` of `M^{≤t}` that meets
  `M^{<t}` at most in `p`, the chain map from the stratified chains of `M^{<t}` at `p`, of
  dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ A)` with coefficients in the
  line of `t`. It is `SymplecticGeometry.stratifiedChainsToPointCompl` for `M^{<t}`, with the
  coboundaries into the line of `t` (`SymplecticGeometry.StratumLines.coboundaryToTop`), followed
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
* `SymplecticGeometry.closedStratumChainsIsoHomotopyCofiber`: the isomorphism, an instance of
  `HomologicalComplex₂.totalIsoHomotopyCofiber` for the comparison of columns of
  `SymplecticGeometry.closedStratumColumnSuccIso` and
  `SymplecticGeometry.closedStratumColumnZeroIso`. The chains of a stratum `s < t` of
  codimension `i + 1` in `M^{≤t}` go, with the sign `(-1) ^ i` and one degree down, to the chains
  of `s` in `M^{<t}`, of codimension `i`, in the summand of the source
  (`SymplecticGeometry.stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_succ`); the
  chains of `t` go to the relative chains of `M^{≤t}`, in the summand of the target
  (`SymplecticGeometry.stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_zero`).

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
  (hM : TauCeti.IsManifoldBoundaryPair (univ : Set (σ ⁻¹' Iio t)) ∅ (dim t - 1))

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The chain map from the stratified chains of the boundary `M^{<t}` of the closed stratum
`M^{≤t}` at `p`, of dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ A)` with
coefficients in the line of `t`, for a set `A` of `M^{≤t}` that meets `M^{<t}` at most in `p`,
when `M^{<t}` is a manifold without boundary of dimension `dim t - 1`: the map
`stratifiedChainsToPointCompl` of `M^{<t}` for the coboundaries into the line of `t`, followed by
the identification of the relative chains of `M^{<t}` with those of `M^{<t}` as a subset of
`M^{≤t}`, and by the map induced by the inclusion of pairs `TopPair.inclusionToCompl` into
`(M^{≤t}, M^{≤t} \ A)`. -/
def closedStratumBoundaryToCompl {A : Set (σ ⁻¹' Iic t)}
    (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p}) :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset (Aᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
      (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p) (L.coboundaryToTop t)
      (L.isTopSignCompatible_coboundaryToTop t p) ≫
    (boundaryPointChainsRestrictPreimageIso p Iio_subset_Iic_self (L.line t)).hom ≫
    ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map (TopPair.inclusionToCompl hA)

theorem closedStratumBoundaryToCompl_def {A : Set (σ ⁻¹' Iic t)}
    (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p}) :
    closedStratumBoundaryToCompl p L h hM hA =
      stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p) (L.coboundaryToTop t)
          (L.isTopSignCompatible_coboundaryToTop t p) ≫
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
    closedStratumBoundaryToCompl p L h hM hA ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 _) hAA) =
      closedStratumBoundaryToCompl p L h hM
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
        (closedStratumBoundaryToCompl p L h hM hA).f n =
      ((closedStratumPieceIso p L hst).inv ≫
        stratumChainsToPair (closedStratumPoint p)
          (TopPair.inclusionToCompl (B := (Iic t).restrictPreimage σ ⁻¹' Iic ⟨s, hst.le⟩)
            (fun x hx ↦ hA ⟨lt_of_le_of_lt (show σ x.val ≤ s from hx.1) hst, hx.2⟩))
          (L.coboundary hst (by push_cast at hs; omega)).hom).f n := by
  rw [closedStratumBoundaryToCompl_def, comp_f, comp_f,
    stratifiedChainsι_stratifiedChainsToPointCompl_f_zero_assoc, ← comp_f, ← comp_f,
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
        (closedStratumBoundaryToCompl p L h hM hA).f n = 0 := by
  rw [closedStratumBoundaryToCompl_def, comp_f,
    stratifiedChainsι_stratifiedChainsToPointCompl_f_succ_assoc, zero_comp]

/-- The chain map from the stratified chains of the boundary `M^{<t}` of the closed stratum
`M^{≤t}` at `p`, of dimension `dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ {p})` with
coefficients in the line of `t`, when `M^{<t}` is a manifold without boundary of dimension
`dim t - 1`: the case `A = {p}` of `closedStratumBoundaryToCompl`. It is the map
`stratifiedChainsToPointCompl` of `M^{<t}` for the coboundaries into the line of `t`, followed by
the identification of the relative chains of `M^{<t}` with those of `M^{<t}` as a subset of
`M^{≤t}`, and by the map induced by the inclusion of pairs into `(M^{≤t}, M^{≤t} \ {p})`
(`closedStratumBoundaryToPointCompl_def`). -/
def closedStratumBoundaryToPointCompl :
    stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ({closedStratumPoint p}ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  closedStratumBoundaryToCompl p L h hM inter_subset_right

theorem closedStratumBoundaryToPointCompl_eq_closedStratumBoundaryToCompl :
    closedStratumBoundaryToPointCompl p L h hM =
      closedStratumBoundaryToCompl p L h hM inter_subset_right :=
  (rfl)

theorem closedStratumBoundaryToPointCompl_def :
    closedStratumBoundaryToPointCompl p L h hM =
      stratifiedChainsToPointCompl p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) hM (notMem_empty p) (L.coboundaryToTop t)
          (L.isTopSignCompatible_coboundaryToTop t p) ≫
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
        (closedStratumBoundaryToPointCompl p L h hM).f n =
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
        (closedStratumBoundaryToPointCompl p L h hM).f n = 0 :=
  stratifiedChainsι_closedStratumBoundaryToCompl_f_succ p L h hM _ s i j n hs hn

section Iso

/-- The double complex of stratified chains of the closed stratum `M^{≤t}` at `p`, of dimension
`dim t`. -/
local notation "Kle" => stratifiedChainsDoubleComplex (closedStratumPoint p)
  (L.restrictPreimage (Iic t)) (dim t) (h.restrictPreimage (IsLowerSet.Iic t))

/-- The double complex of stratified chains of the boundary `M^{<t}` at `p`, of dimension
`dim t - 1`. -/
local notation "Klt" => stratifiedChainsDoubleComplex p (L.restrictPreimage (Iio t)) (dim t - 1)
  (h.restrictPreimage (IsLowerSet.Iio t))

/-- The isomorphisms of the columns of index `i + 1` of the double complex of `M^{≤t}` with the
columns of index `i` of that of `M^{<t}`. -/
private def closedStratumDoubleComplexXSuccIso (i : ℕ) : (Kle).X (i + 1) ≅ (Klt).X i :=
  stratifiedChainsDoubleComplexXIso _ _ _ _ (i + 1) ≪≫ closedStratumColumnSuccIso p L i ≪≫
    (stratifiedChainsDoubleComplexXIso _ _ _ _ i).symm

/-- The isomorphism of the column of index `0` of the double complex of `M^{≤t}` with the
relative chains of `(M^{≤t}, M^{≤t} \ {p})`. -/
private def closedStratumDoubleComplexXZeroIso :
    (Kle).X 0 ≅ ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ({closedStratumPoint p}ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  stratifiedChainsDoubleComplexXIso _ _ _ _ 0 ≪≫ closedStratumColumnZeroIso p L h ≪≫
    stratumChainsIsoOfForallLE (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
      (closedStratumPoint p) (fun x ↦ x.property) (L.line t)

private lemma closedStratumDoubleComplexXZeroIso_hom :
    (closedStratumDoubleComplexXZeroIso p L h).hom =
      (stratifiedChainsDoubleComplexXIso _ _ _ _ 0).hom ≫ (closedStratumColumnZeroIso p L h).hom ≫
        (stratumChainsIsoOfForallLE (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
          (closedStratumPoint p) (fun x ↦ x.property) (L.line t)).hom :=
  (rfl)

private lemma closedStratumDoubleComplex_d_comm (i : ℕ) :
    (Kle).d (i + 2) (i + 1) ≫ (closedStratumDoubleComplexXSuccIso p L h i).hom =
      (closedStratumDoubleComplexXSuccIso p L h (i + 1)).hom ≫ (Klt).d (i + 1) i := by
  rw [stratifiedChainsDoubleComplex_d, stratifiedChainsDoubleComplex_d]
  simp only [closedStratumDoubleComplexXSuccIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, stratifiedChainsColumnD_comp_closedStratumColumnSuccIso_hom_assoc]

private lemma ιTotal_closedStratumBoundaryToPointCompl_f_succ (i j n : ℕ)
    (hn : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i + 1, j) = n) :
    (Klt).ιTotal (ComplexShape.down ℕ) (i + 1) j n hn ≫
      (closedStratumBoundaryToPointCompl p L h hM).f n = 0 := by
  rw [closedStratumBoundaryToPointCompl_def, comp_f, stratifiedChainsToPointCompl_def,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_succ_assoc, zero_comp]

private lemma ιTotal_closedStratumBoundaryToPointCompl_f_zero (q : ℕ) :
    (Klt).ιTotal (ComplexShape.down ℕ) 0 q q (zero_add q) ≫
        (closedStratumBoundaryToPointCompl p L h hM).f q =
      (closedStratumDoubleComplexXSuccIso p L h 0).inv.f q ≫ ((Kle).d 1 0).f q ≫
        (closedStratumDoubleComplexXZeroIso p L h).hom.f q := by
  rw [closedStratumBoundaryToPointCompl_def, comp_f, stratifiedChainsToPointCompl_def,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_zero_assoc]
  simp only [closedStratumDoubleComplexXSuccIso, closedStratumDoubleComplexXZeroIso_hom,
    Iso.trans_inv, Iso.symm_inv, stratifiedChainsDoubleComplex_d, ← comp_f, Category.assoc,
    Iso.inv_hom_id_assoc]
  refine congrArg (fun f ↦ ((stratifiedChainsDoubleComplexXIso _ _ _ _ 0).hom ≫ f).f q)
    (biproduct.hom_ext' _ _ fun s ↦ ?_)
  obtain ⟨⟨s, hst⟩, hs⟩ := s
  rw [ι_stratifiedChainsColumnZeroToPointCompl_assoc,
    stratumChainsToPair_comp_boundaryPointChainsRestrictPreimageIso_hom_assoc (IsLowerSet.Iio t)
      p Iio_subset_Iic_self (IsLowerSet.Iic t), stratumChainsToPair_comp_boundaryPointChainsMap,
    stratumPairToBoundary_comp_inclusionToCompl,
    TopPair.inclusionToCompl_eq_restrictPreimagePairMap, StratumLines.coboundaryToTop_def,
    ← (Iso.inv_comp_eq _).2 (ι_closedStratumColumnSuccIso_hom p L 0 hst
      (by push_cast at hs ⊢; omega)), Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    closedStratumColumnZeroIso_hom,
    ι_stratifiedChainsColumnD_π_of_lt_assoc (closedStratumPoint p) (L.restrictPreimage (Iic t))
      (dim t) 0 ⟨⟨s, hst.le⟩, by push_cast at hs ⊢; omega⟩ ⟨⟨t, le_rfl⟩, by simp⟩
      (Subtype.mk_lt_mk.2 hst)]
  rw [closedStratumPieceIso_inv, Category.assoc]
  have hm := stratumChainsMap_comp_stratumChainsIsoOfForallLE_hom (closedStratumPoint p)
    (L.restrictPreimage (Iic t)) (s := (⟨s, hst.le⟩ : Iic t)) (t := (⟨t, le_rfl⟩ : Iic t))
    (fun x ↦ x.property) (Subtype.mk_lt_mk.2 hst) (by push_cast at hs ⊢; omega)
  -- `hm` has the line of `t` and the coboundary of `L.restrictPreimage (Iic t)` where the goal has
  -- those of `L`; they agree by unfolding the reducible `StratumLines.restrictPreimage`, which
  -- `rw` does not do, so the step is closed as a term.
  exact congrArg (fun f ↦ (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p (L.line s)
    ⟨s, hst⟩).hom ≫ (stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) (closedStratumPoint p)
      (L.line s) ⟨s, hst.le⟩).inv ≫ f) hm.symm

/-- **The stratified chains of a closed stratum as a homotopy cofiber** (Pardon, Example 6.2.1
and the proof of Proposition 6.2.3). Let `σ` be a cell-like stratification by a finite poset, `t`
a stratum and `p` a point of the boundary `M^{<t}` of the closed stratum `M^{≤t}`, and suppose
that `M^{<t}` is a manifold without boundary of dimension `dim t - 1`. Then the stratified chains
of `M^{≤t}` at `p`, of dimension `dim t`, are isomorphic to the homotopy cofiber of
`closedStratumBoundaryToPointCompl`, from the stratified chains of `M^{<t}` at `p`, of dimension
`dim t - 1`, to the relative chains of `(M^{≤t}, M^{≤t} \ {p})` with coefficients in the line of
`t`. Pardon uses this splitting of the closed stratum inside his proof, for the complexes of an
implicit atlas; here it is stated for the relative chains at a single point. -/
def closedStratumChainsIsoHomotopyCofiber :
    stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t)) ≅
      homotopyCofiber (closedStratumBoundaryToPointCompl p L h hM) :=
  HomologicalComplex₂.totalIsoHomotopyCofiber (closedStratumDoubleComplexXSuccIso p L h)
    (closedStratumDoubleComplexXZeroIso p L h) (closedStratumBoundaryToPointCompl p L h hM)
    (closedStratumDoubleComplex_d_comm p L h)
    (ιTotal_closedStratumBoundaryToPointCompl_f_zero p L h hM)
    (ιTotal_closedStratumBoundaryToPointCompl_f_succ p L h hM)

/-- On the chains of `t`, the stratum of codimension `0` of `M^{≤t}`, the isomorphism
`closedStratumChainsIsoHomotopyCofiber` is `stratumChainsIsoOfForallLE`, to the relative chains
of `(M^{≤t}, M^{≤t} \ {p})`, followed by the inclusion of these in the homotopy cofiber. -/
@[reassoc]
theorem stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_zero (n : ℕ) :
    stratifiedChainsι (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t)) ⟨t, le_rfl⟩ 0 n n (by simp) (zero_add n) ≫
        (closedStratumChainsIsoHomotopyCofiber p L h hM).hom.f n =
      (stratumChainsIsoOfForallLE (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
          (closedStratumPoint p) (fun x ↦ x.property) (L.line t)).hom.f n ≫
        homotopyCofiber.inrX (closedStratumBoundaryToPointCompl p L h hM) n := by
  rw [stratifiedChainsι_def, Category.assoc, Category.assoc, closedStratumChainsIsoHomotopyCofiber,
    HomologicalComplex₂.ιTotal_totalIsoHomotopyCofiber_hom_f_zero,
    closedStratumDoubleComplexXZeroIso_hom]
  simp only [← comp_f_assoc, Iso.inv_hom_id_assoc, closedStratumColumnZeroIso_hom,
    biproduct.ι_π_self_assoc]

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
        (closedStratumChainsIsoHomotopyCofiber p L h hM).hom.f n =
      ((-1 : ℤˣ) ^ i) • ((closedStratumPieceIso p L hst).hom.f j ≫
        stratifiedChainsι p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) ⟨s, hst⟩ i j (i + j)
          (by push_cast at hs ⊢; omega) rfl ≫
        homotopyCofiber.inlX (closedStratumBoundaryToPointCompl p L h hM) (i + j) n
          (ComplexShape.down_mk _ _ (by omega))) := by
  rw [stratifiedChainsι_def, Category.assoc, Category.assoc, closedStratumChainsIsoHomotopyCofiber,
    HomologicalComplex₂.ιTotal_totalIsoHomotopyCofiber_hom_f_succ _ _ _ _ _ _ i j (i + j) n hn rfl
      (ComplexShape.down_mk _ _ (by omega))]
  simp only [closedStratumDoubleComplexXSuccIso, Iso.trans_hom, Iso.symm_hom, comp_f,
    Units.smul_def, Preadditive.comp_zsmul, Category.assoc, stratifiedChainsι_def]
  congr 1
  simp only [← comp_f_assoc, Iso.inv_hom_id_assoc]
  rw [ι_closedStratumColumnSuccIso_hom_assoc p L i hst hs]

end Iso

end SymplecticGeometry

end
