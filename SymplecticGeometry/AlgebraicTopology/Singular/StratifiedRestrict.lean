/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
public import SymplecticGeometry.Data.Set.Restrict
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.Data.Set.Restrict

/-!
# Stratified chains on the preimage of a lower set of strata

Let `σ : M → S` be a stratification with a dimension function `dim : S → ℤ`, and let `T : Set S`.
The preimage `σ ⁻¹' T` is stratified by `T` through `T.restrictPreimage σ`; when `σ` is cell-like
for `dim` and `T` is a lower set, so is this restriction, for the dimension function
`fun t ↦ dim t` (Tau Ceti's `TauCeti.IsCellLike.restrictPreimage`). The cases used in Pardon's
proof of Proposition 6.2.3 are `T = Iic t`, the closed stratum `M^{≤t}`, and `T = Iio t`, its
boundary `M^{<t}`. This file passes the data of the stratified chains of
`SymplecticGeometry.stratifiedChains` from `M` to `σ ⁻¹' T`. The restriction of the stratified
chains to a closed stratum built from these data,
`SymplecticGeometry.stratifiedChainsRestrictIic`, is in `StratifiedChains/AlongRestrict.lean`,
as the case of a point of the restriction along a family.

* `SymplecticGeometry.StratumLines.restrictPreimage L T`: the lines of `L` on the strata in `T`,
  with the same coboundaries. Its sign condition is that of `L`, since a stratum of `σ ⁻¹' T` is
  nonempty exactly when the stratum of `M` is (`Set.nonempty_preimage_restrictPreimage_iff`).
* `SymplecticGeometry.StratumLines.coboundaryToTop L t`: the coboundaries of `L` from the strata
  of dimension `dim t - 1` below `t` into the line of `t`, as morphisms `L.line s ⟶ L.line t`
  for `s : Iio t`. They satisfy the sign condition
  `SymplecticGeometry.StratumLines.IsTopSignCompatible` on the boundary `M^{<t}` at every point
  (`SymplecticGeometry.StratumLines.isTopSignCompatible_coboundaryToTop`), by the sign condition
  of `L` for the diamonds with top `t`. This is the sign that lets the chains of `M^{≤t}` be
  compared with those of `M^{<t}`, as in the proof of Proposition 6.2.3.
* `SymplecticGeometry.stratumPairRestrictPreimageIso`: for `T` a lower set, a point `p` of
  `σ ⁻¹' T` and `s ∈ T`, the closed stratum of `s` in `σ ⁻¹' T` and its complement of `p` are
  homeomorphic to the closed stratum of `s` in `M` and its complement of `p`, as pairs, since the
  closed stratum lies in `σ ⁻¹' T`. The isomorphism commutes with the inclusions of closed strata
  (`SymplecticGeometry.stratumPairRestrictPreimageIso_hom_comp_stratumPairMap`), and with the
  inclusions into `(M, M \ {p})`
  (`SymplecticGeometry.stratumPairRestrictPreimageIso_hom_comp_restrictPreimagePairMap`).
  Tau Ceti's `TopCat.restrictPreimagePairRestrictPreimageIso` is the same isomorphism for pairs
  whose subspaces are written as preimages under the inclusion of `σ ⁻¹' T`, which those of
  `SymplecticGeometry.stratumPair` are not.
* `SymplecticGeometry.stratumChainsRestrictPreimageIso`: the induced isomorphism of the relative
  chains `SymplecticGeometry.stratumChains`, with any coefficients, the image of the isomorphism
  of pairs under Tau Ceti's `TopPair.singularChainComplexFunctor`. It commutes with the stratum
  maps `SymplecticGeometry.stratumChainsMap` of `L` and of its restriction
  (`SymplecticGeometry.stratumChainsRestrictPreimageIso_hom_comp_stratumChainsMap`), and turns the
  maps `SymplecticGeometry.stratumChainsToPair` along maps of pairs out of the closed strata of
  `M` into those along their composites with the isomorphism of pairs
  (`SymplecticGeometry.stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair`); in
  particular, followed by the map into the relative chains of `(M, M \ {p})`, it is the map of
  the closed stratum of `σ ⁻¹' T` into those of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` followed by the
  inclusion into `(M, M \ {p})`
  (`stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair_restrictPreimagePairMap`).
* `SymplecticGeometry.boundaryPointChainsRestrictPreimageIso`: for `T ⊆ T'` and a point `p` of
  `σ ⁻¹' T`, the isomorphism of the relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` with those of
  the pair `SymplecticGeometry.boundaryPointPair` of the preimage of `σ ⁻¹' T` in the space
  `σ ⁻¹' T'`, induced by the isomorphism of pairs `TopPair.ofSubsetComplSingletonPreimageValIso`.
  For `T = Iio t` and `T' = Iic t` it compares the boundary `M^{<t}` of the closed stratum, as a
  space, with the same boundary as a subset of `M^{≤t}`, as Pardon's proof of Proposition 6.2.3
  does. For lower sets `T ⊆ T'` it turns the map from the chains of a closed stratum of `σ ⁻¹' T`
  into those of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` into the map from the chains of the same closed
  stratum of `σ ⁻¹' T'` along `SymplecticGeometry.stratumPairToBoundary`, the two closed strata
  being compared by `SymplecticGeometry.stratumChainsRestrictPreimageIso`
  (`SymplecticGeometry.stratumChainsToPair_comp_boundaryPointChainsRestrictPreimageIso_hom`, from
  the same statement for pairs,
  `SymplecticGeometry.restrictPreimagePairMap_comp_ofSubsetComplSingletonPreimageValIso_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and the proof of
  Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} {σ : M → S}

section Lines

variable [Preadditive C]

/-- The restriction of coefficient lines on the strata of `σ : M → S` to the stratification
`T.restrictPreimage σ` of `σ ⁻¹' T` by `T`: the lines of the strata in `T`, with the same
coboundaries. It is exposed so that the lines and coboundaries of the restriction are those of `L`
by definition, as the chains of the restriction are compared with those of `M`, and reducible so
that rewriting sees the chains of a stratum for both lines as the same complex. As `simp` unfolds
`(L.restrictPreimage T).line s` to `L.line ↑s`, statements about the restriction write its lines in
that form, so that a lemma and its `@[reassoc]` form agree. -/
@[expose, reducible]
def StratumLines.restrictPreimage (L : StratumLines σ dim C) (T : Set S) :
    StratumLines (T.restrictPreimage σ) (fun t ↦ dim t) C where
  line t := L.line t
  coboundary _ _ hst hdim := L.coboundary (Subtype.coe_lt_coe.2 hst) hdim
  coboundary_comp_coboundary _ _ _ _ hs₀ hst htu hst' ht'u hne hs hu hs' hu' :=
    L.coboundary_comp_coboundary (nonempty_preimage_restrictPreimage_singleton_iff T |>.1 hs₀)
      (Subtype.coe_lt_coe.2 hst) (Subtype.coe_lt_coe.2 htu) (Subtype.coe_lt_coe.2 hst')
      (Subtype.coe_lt_coe.2 ht'u) (Subtype.coe_injective.ne hne) hs hu hs' hu'

variable (L : StratumLines σ dim C)

/-- The coboundaries into the line of a stratum `t` from the lines of the strata `s < t` of one
dimension less, indexed by the strata of the boundary `σ ⁻¹' Iio t` of the closed stratum of `t`. -/
def StratumLines.coboundaryToTop (t : S) (s : Iio t) (hs : dim s = dim t - 1) :
    L.line s ⟶ L.line t :=
  (L.coboundary (mem_Iio.1 s.property) (by omega)).hom

theorem StratumLines.coboundaryToTop_def (t : S) (s : Iio t) (hs : dim s = dim t - 1) :
    L.coboundaryToTop t s hs = (L.coboundary (mem_Iio.1 s.property) (by omega)).hom :=
  (rfl)

/-- The coboundaries into the line of `t` satisfy the sign condition, for the strata of dimension
`dim t - 1` of the boundary `σ ⁻¹' Iio t` of the closed stratum of `t`, at every point of that
boundary. This is `StratumLines.coboundary_comp_coboundary` for the diamonds with top `t`. -/
theorem StratumLines.isTopSignCompatible_coboundaryToTop (t : S) (p : σ ⁻¹' Iio t) :
    (L.restrictPreimage (Iio t)).IsTopSignCompatible p (dim t - 1) (L.coboundaryToTop t) := by
  refine (isTopSignCompatible_iff ..).2 fun s u u' _ hs₀ hsu hsu' hne hu hu' hud hu'd ↦ ?_
  simp only [coboundaryToTop_def]
  exact L.coboundary_comp_coboundary (nonempty_preimage_restrictPreimage_singleton_iff _ |>.1 hs₀)
    (Subtype.coe_lt_coe.2 hsu) (mem_Iio.1 u.property) (Subtype.coe_lt_coe.2 hsu')
    (mem_Iio.1 u'.property) (Subtype.coe_injective.ne hne) hu (by omega) hu' (by omega)

end Lines

variable [TopologicalSpace M]

section LowerSet

variable {T : Set S} (hT : IsLowerSet T) (p : σ ⁻¹' T)

section Pairs

include hT in
/-- For a lower set `T`, a point `p` of `σ ⁻¹' T` and `s ∈ T`, the isomorphism of the pair of the
closed stratum of `s` in `σ ⁻¹' T` and its complement of `p` with the pair of the closed stratum of
`s` in `M` and its complement of `p`, given by the inclusion of `σ ⁻¹' T` into `M`. -/
def stratumPairRestrictPreimageIso (s : T) :
    stratumPair (T.restrictPreimage σ) p s ≅ stratumPair σ p.val s where
  hom := TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨x.val.val, mem_preimage.1 ((preimage_restrictPreimage_Iic T s).subset x.property)⟩,
      by fun_prop⟩
    fun _ hx ↦ ⟨Subtype.property _, fun h ↦ hx.2 (Subtype.ext h)⟩
  inv := TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨⟨x.val, preimage_mono (hT.Iic_subset s.property) x.property⟩,
      (preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property)⟩, by fun_prop⟩
    fun _ hx ↦ ⟨Subtype.property _, fun h ↦ hx.2 (congrArg Subtype.val h)⟩
  hom_inv_id := (TopPair.ofInclusionMap_comp ..).symm.trans TopPair.ofInclusionMap_id
  inv_hom_id := (TopPair.ofInclusionMap_comp ..).symm.trans TopPair.ofInclusionMap_id

/-- The map of ambient spaces of `SymplecticGeometry.stratumPairRestrictPreimageIso` is the
inclusion of `σ ⁻¹' T` into `M`, on the closed stratum of `s`. -/
@[simp]
theorem stratumPairRestrictPreimageIso_hom_fst (s : T) :
    TopPair.Hom.fst (stratumPairRestrictPreimageIso hT p s).hom =
      TopCat.ofHom
        ⟨fun x ↦ ⟨x.val.val,
          mem_preimage.1 ((preimage_restrictPreimage_Iic T s).subset x.property)⟩, by fun_prop⟩ :=
  TopPair.ofInclusionMap_fst _ _

/-- The map of ambient spaces of the inverse of `SymplecticGeometry.stratumPairRestrictPreimageIso`
sends a point of the closed stratum of `s` in `M` to the same point of `σ ⁻¹' T`. -/
@[simp]
theorem stratumPairRestrictPreimageIso_inv_fst (s : T) :
    TopPair.Hom.fst (stratumPairRestrictPreimageIso hT p s).inv =
      TopCat.ofHom ⟨fun x ↦ ⟨⟨x.val, preimage_mono (hT.Iic_subset s.property) x.property⟩,
        (preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property)⟩,
        by fun_prop⟩ :=
  TopPair.ofInclusionMap_fst _ _

/-- `SymplecticGeometry.stratumPairRestrictPreimageIso` is the identity on points. -/
theorem stratumPairRestrictPreimageIso_hom_fst_apply (s : T)
    (x : (T.restrictPreimage σ ⁻¹' Iic s : Set (σ ⁻¹' T))) :
    (TopPair.Hom.fst (stratumPairRestrictPreimageIso hT p s).hom x).val = x.val.val := by
  rw [stratumPairRestrictPreimageIso_hom_fst, TopCat.ofHom_apply, ContinuousMap.coe_mk]

/-- The inverse of `SymplecticGeometry.stratumPairRestrictPreimageIso` is the identity on points. -/
theorem stratumPairRestrictPreimageIso_inv_fst_apply (s : T) (x : (σ ⁻¹' Iic (s : S) : Set M)) :
    ((TopPair.Hom.fst (stratumPairRestrictPreimageIso hT p s).inv x).val).val = x.val := by
  rw [stratumPairRestrictPreimageIso_inv_fst, TopCat.ofHom_apply, ContinuousMap.coe_mk]

/-- The isomorphism of pairs of closed strata commutes with the inclusions of closed strata. -/
@[reassoc (attr := simp)]
theorem stratumPairRestrictPreimageIso_hom_comp_stratumPairMap {s t : T} (hst : s ≤ t) :
    (stratumPairRestrictPreimageIso hT p s).hom ≫
        stratumPairMap σ p.val (Subtype.coe_le_coe.2 hst) =
      stratumPairMap (T.restrictPreimage σ) p hst ≫
        (stratumPairRestrictPreimageIso hT p t).hom := by
  rw [stratumPairMap_def, stratumPairMap_def]
  exact TopPair.ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ fun _ ↦ rfl

/-- The isomorphism of pairs of closed strata, followed by the inclusion of the pair of the closed
stratum of `s` in `M` into `(M, M \ {p})`, is the inclusion of the pair of the closed stratum of
`s` in `σ ⁻¹' T` into `(σ ⁻¹' T, σ ⁻¹' T \ {p})`, followed by the inclusion into
`(M, M \ {p})`. -/
@[reassoc]
theorem stratumPairRestrictPreimageIso_hom_comp_restrictPreimagePairMap (s : T) :
    (stratumPairRestrictPreimageIso hT p s).hom ≫
        TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p.val}ᶜ : Set M) (Iic (s : S)) =
      TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
          ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s) ≫
        TopPair.ofSubsetComplSingletonSubtypeValMap p :=
  TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.restrictPreimagePairMap_fst,
      TopCat.restrictPreimagePairMap_fst, TopPair.ofSubsetComplSingletonSubtypeValMap_fst,
      stratumPairRestrictPreimageIso_hom_fst]
    rfl)

end Pairs

section Chains

variable [HasCoproducts.{w} C] [Preadditive C]

/-- For a lower set `T`, a point `p` of `σ ⁻¹' T` and `s ∈ T`, the isomorphism of the relative
chains of the closed stratum of `s` in `σ ⁻¹' T` with those of the closed stratum of `s` in `M`,
both relative to the complement of `p` and with coefficients in `R`, induced by the isomorphism of
pairs `SymplecticGeometry.stratumPairRestrictPreimageIso`. -/
def stratumChainsRestrictPreimageIso (R : C) (s : T) :
    stratumChains C (T.restrictPreimage σ) p R s ≅ stratumChains C σ p.val R s :=
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso (stratumPairRestrictPreimageIso hT p s)

theorem stratumChainsRestrictPreimageIso_hom (R : C) (s : T) :
    (stratumChainsRestrictPreimageIso hT p R s).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairRestrictPreimageIso hT p s).hom :=
  (rfl)

theorem stratumChainsRestrictPreimageIso_inv (R : C) (s : T) :
    (stratumChainsRestrictPreimageIso hT p R s).inv =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairRestrictPreimageIso hT p s).inv :=
  (rfl)

/-- The isomorphism of chains of closed strata, followed by the map from the chains of the closed
stratum of `s` in `M` along a map of pairs `g` and a morphism `f` of coefficients, is the map from
the chains of the closed stratum of `s` in `σ ⁻¹' T` along the isomorphism of pairs followed by
`g`, and `f`. -/
@[reassoc]
theorem stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair {s : T} {P : TopPair.{w}}
    (g : stratumPair σ p.val s ⟶ P) {X R : C} (f : X ⟶ R) :
    (stratumChainsRestrictPreimageIso hT p X s).hom ≫ stratumChainsToPair p.val g f =
      stratumChainsToPair p ((stratumPairRestrictPreimageIso hT p s).hom ≫ g) f := by
  rw [stratumChainsRestrictPreimageIso_hom, stratumChainsToPair_def, stratumChainsToPair_def,
    NatTrans.naturality_assoc, Functor.map_comp]

/-- The isomorphism of chains of closed strata, followed by the map from the chains of the closed
stratum of `s` in `M` to the relative chains of `(M, M \ {p})` along the inclusion and a morphism
`f` of coefficients, is the map from the chains of the closed stratum of `s` in `σ ⁻¹' T` to the
relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` along the inclusion and `f`, followed by the map
induced by the inclusion of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` into `(M, M \ {p})`. -/
@[reassoc]
theorem stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair_restrictPreimagePairMap
    (s : T) {X R : C} (f : X ⟶ R) :
    (stratumChainsRestrictPreimageIso hT p X s).hom ≫
        stratumChainsToPair p.val
          (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p.val}ᶜ : Set M) (Iic (s : S)))
          f =
      stratumChainsToPair p
          (TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
            ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s)) f ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map
          (TopPair.ofSubsetComplSingletonSubtypeValMap p) := by
  rw [stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair,
    stratumPairRestrictPreimageIso_hom_comp_restrictPreimagePairMap, stratumChainsToPair_comp_map]

/-- The isomorphisms of chains of closed strata commute with the stratum maps of the restricted
lines `L.restrictPreimage T` and of `L`, which have the same coboundaries. -/
@[reassoc]
theorem stratumChainsRestrictPreimageIso_hom_comp_stratumChainsMap (L : StratumLines σ dim C)
    {s t : T} (hst : s < t) (hdim : dim t = dim s + 1) :
    (stratumChainsRestrictPreimageIso hT p (L.line s) s).hom ≫
        stratumChainsMap p.val L (Subtype.coe_lt_coe.2 hst) hdim =
      stratumChainsMap p (L.restrictPreimage T) hst hdim ≫
        (stratumChainsRestrictPreimageIso hT p (L.line t) t).hom := by
  rw [stratumChainsMap_def, stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair,
    stratumPairRestrictPreimageIso_hom_comp_stratumPairMap hT p hst.le, stratumChainsMap_def,
    stratumChainsRestrictPreimageIso_hom]
  exact (stratumChainsToPair_comp_map ..).symm

/-- The inverses of the isomorphisms of chains of closed strata commute with the stratum maps of
`L` and of the restricted lines `L.restrictPreimage T`. -/
@[reassoc]
theorem stratumChainsMap_comp_stratumChainsRestrictPreimageIso_inv (L : StratumLines σ dim C)
    {s t : T} (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumChainsMap p.val L (Subtype.coe_lt_coe.2 hst) hdim ≫
        (stratumChainsRestrictPreimageIso hT p (L.line t) t).inv =
      (stratumChainsRestrictPreimageIso hT p (L.line s) s).inv ≫
        stratumChainsMap p (L.restrictPreimage T) hst hdim := by
  rw [← cancel_epi (stratumChainsRestrictPreimageIso hT p (L.line s) s).hom, Iso.hom_inv_id_assoc,
    stratumChainsRestrictPreimageIso_hom_comp_stratumChainsMap_assoc, Iso.hom_inv_id,
    Category.comp_id]

end Chains

/-! ### The boundary of a larger lower set -/

section Boundary

variable {T' : Set S} (hTT' : T ⊆ T')

omit [TopologicalSpace M] in
include hT in
/-- For a lower set `T` and `s ∈ T ⊆ T'`, the closed stratum of `s` in `σ ⁻¹' T'` lies in the
preimage of `σ ⁻¹' T`. -/
theorem preimage_restrictPreimage_Iic_subset_preimage_val (s : T) :
    T'.restrictPreimage σ ⁻¹' Iic ⟨s.val, hTT' s.property⟩ ⊆
      ((↑) : σ ⁻¹' T' → M) ⁻¹' (σ ⁻¹' T) :=
  fun _ hx ↦ hT (Subtype.coe_le_coe.2 hx) s.property

/-- For lower sets `T ⊆ T'`, a point `p` of `σ ⁻¹' T` and `s ∈ T`, the inclusion of the pair of
the closed stratum of `s` in `σ ⁻¹' T` into `(σ ⁻¹' T, σ ⁻¹' T \ {p})`, followed by the
isomorphism `TopPair.ofSubsetComplSingletonPreimageValIso` onto the pair `boundaryPointPair` of
the preimage of `σ ⁻¹' T` in `σ ⁻¹' T'`, is the inclusion of the pair of the closed stratum of `s`
in `σ ⁻¹' T'` into `boundaryPointPair`, after the closed strata of `s` in `σ ⁻¹' T` and in
`σ ⁻¹' T'` are identified through those of `M`. For `T = Iio t` and `T' = Iic t`, the pair
`boundaryPointPair` is that of the boundary of the closed stratum of `t` inside it. -/
theorem restrictPreimagePairMap_comp_ofSubsetComplSingletonPreimageValIso_hom
    (hT' : IsLowerSet T') (s : T) :
    TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
          ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s) ≫
        (TopPair.ofSubsetComplSingletonPreimageValIso (X := TopCat.of M) (preimage_mono hTT')
          p.property).hom =
      (stratumPairRestrictPreimageIso hT p s).hom ≫
        (stratumPairRestrictPreimageIso hT' ⟨p.val, preimage_mono hTT' p.property⟩
          ⟨s.val, hTT' s.property⟩).inv ≫
        stratumPairToBoundary _ (preimage_restrictPreimage_Iic_subset_preimage_val hT hTT' s) :=
  TopPair.hom_ext_of_fst _ (by
    ext x
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      TopCat.restrictPreimagePairMap_fst_apply, stratumPairToBoundary_fst, TopCat.ofHom_apply]
    refine Subtype.ext (Subtype.ext ?_)
    rw [ContinuousMap.inclusion_apply_coe,
      TopPair.ofSubsetComplSingletonPreimageValIso_hom_fst_apply,
      stratumPairRestrictPreimageIso_inv_fst_apply, stratumPairRestrictPreimageIso_hom_fst_apply])

section Chains

variable [HasCoproducts.{w} C] [Preadditive C]

/-- For `T ⊆ T'` and a point `p` of `σ ⁻¹' T`, the isomorphism of the relative chains of
`(σ ⁻¹' T, σ ⁻¹' T \ {p})` with those of the pair `boundaryPointPair` of the preimage of
`σ ⁻¹' T` in `σ ⁻¹' T'` and its complement of `p`, with coefficients in `R`, induced by the
isomorphism of pairs `TopPair.ofSubsetComplSingletonPreimageValIso`. For `T = Iio t` and
`T' = Iic t`, these are the relative chains of the boundary of the closed stratum of `t`, as a
space and as a subset of the closed stratum. -/
def boundaryPointChainsRestrictPreimageIso (R : C) :
    ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (σ ⁻¹' T)))) ≅
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (boundaryPointPair (⟨p.val, preimage_mono hTT' p.property⟩ : σ ⁻¹' T')
          (((↑) : σ ⁻¹' T' → M) ⁻¹' (σ ⁻¹' T))) :=
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso
    (TopPair.ofSubsetComplSingletonPreimageValIso (X := TopCat.of M) (preimage_mono hTT')
      p.property)

omit [PartialOrder S] in
theorem boundaryPointChainsRestrictPreimageIso_hom (R : C) :
    (boundaryPointChainsRestrictPreimageIso (C := C) p hTT' R).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopPair.ofSubsetComplSingletonPreimageValIso (X := TopCat.of M) (preimage_mono hTT')
          p.property).hom :=
  (rfl)

omit [PartialOrder S] in
theorem boundaryPointChainsRestrictPreimageIso_inv (R : C) :
    (boundaryPointChainsRestrictPreimageIso (C := C) p hTT' R).inv =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopPair.ofSubsetComplSingletonPreimageValIso (X := TopCat.of M) (preimage_mono hTT')
          p.property).inv :=
  (rfl)

/-- For lower sets `T ⊆ T'`, a point `p` of `σ ⁻¹' T`, `s ∈ T` and a morphism `f` of
coefficients, the map from the chains of the closed stratum of `s` in `σ ⁻¹' T` to the relative
chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` along the inclusion and `f`, followed by
`SymplecticGeometry.boundaryPointChainsRestrictPreimageIso`, is the map from the chains of the
closed stratum of `s` in `σ ⁻¹' T'` into those of `boundaryPointPair` along
`SymplecticGeometry.stratumPairToBoundary` and `f`, after the chains of the closed strata of `s`
in `σ ⁻¹' T` and in `σ ⁻¹' T'` are identified through those of `M`. -/
@[reassoc]
theorem stratumChainsToPair_comp_boundaryPointChainsRestrictPreimageIso_hom
    (hT' : IsLowerSet T') (s : T) {X R : C} (f : X ⟶ R) :
    stratumChainsToPair p
          (TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
            ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s)) f ≫
        (boundaryPointChainsRestrictPreimageIso p hTT' R).hom =
      (stratumChainsRestrictPreimageIso hT p X s).hom ≫
        (stratumChainsRestrictPreimageIso hT' ⟨p.val, preimage_mono hTT' p.property⟩ X
          ⟨s.val, hTT' s.property⟩).inv ≫
        stratumChainsToPair _
          (stratumPairToBoundary _ (preimage_restrictPreimage_Iic_subset_preimage_val hT hTT' s))
          f := by
  rw [boundaryPointChainsRestrictPreimageIso_hom, stratumChainsToPair_comp_map,
    restrictPreimagePairMap_comp_ofSubsetComplSingletonPreimageValIso_hom hT p hTT' hT',
    ← stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair, stratumChainsToPair_def,
    stratumChainsToPair_def, stratumChainsRestrictPreimageIso_inv, NatTrans.naturality_assoc,
    Functor.map_comp]

end Chains

end Boundary

end LowerSet

end SymplecticGeometry

end
