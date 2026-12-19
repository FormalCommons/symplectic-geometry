/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
public import SymplecticGeometry.Data.Set.Restrict
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.Algebra.Homology.Embedding.DownNatAdd
public import TauCeti.Data.Set.Restrict
import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd
import SymplecticGeometry.Algebra.Homology.TotalComplex.Biproduct

/-!
# Stratified chains on the preimage of a lower set of strata

Let `σ : M → S` be a stratification with a dimension function `dim : S → ℤ`, and let `T : Set S`.
The preimage `σ ⁻¹' T` is stratified by `T` through `T.restrictPreimage σ`; when `σ` is cell-like
for `dim` and `T` is a lower set, so is this restriction, for the dimension function
`fun t ↦ dim t` (Tau Ceti's `TauCeti.IsCellLike.restrictPreimage`). The cases used in Pardon's
proof of Proposition 6.2.3 are `T = Iic t`, the closed stratum `M^{≤t}`, and `T = Iio t`, its
boundary `M^{<t}`. This file passes the data of the stratified chains of
`SymplecticGeometry.stratifiedChains` from `M` to `σ ⁻¹' T`.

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
* `SymplecticGeometry.stratifiedChainsRestrictIic`: for a stratum `t`, a point `p` of the closed
  stratum `M^{≤t}` and `k = d - dim t`, the chain map from the stratified chains of `M` at `p` to
  those of `M^{≤t}` at `p`, of total dimension `dim t`, that lowers degrees by `k`. Its target is
  the stratified chains of `M^{≤t}` extended by zero along Tau Ceti's embedding
  `ComplexShape.embeddingDownNatAdd k`, `n ↦ n + k`, and it is built from its degreewise maps by
  `ChainComplex.liftExtendDownNatAdd`, as Tau Ceti's `HomologicalComplex₂.dropRowZero` is. On the
  chains of a stratum `s ≤ t` of codimension `i ≥ k` in degree `j` it is `(-1) ^ (k * j)` times
  the inverse of `SymplecticGeometry.stratumChainsRestrictPreimageIso`, and on the other pieces
  it is zero (`SymplecticGeometry.stratifiedChainsι_stratifiedChainsRestrictIic_f_of_le`,
  `SymplecticGeometry.stratifiedChainsι_stratifiedChainsRestrictIic_f_of_not`).
* `SymplecticGeometry.stratifiedChainsRestrictIic_f_comp_totalToExtendOfDToEqZero_f`: the
  restriction is compatible with the projections of the stratified chains of `M` and of `M^{≤t}`
  onto the columns that hold the stratum of `p` (`HomologicalComplex₂.totalToExtendOfDToEqZero`,
  used for the inverse of `SymplecticGeometry.stratifiedChainsHomologyIso`), followed by the
  projections onto the summand of that stratum, up to
  `SymplecticGeometry.stratumChainsRestrictPreimageIso` and with no sign.
* `SymplecticGeometry.homologyMap_stratifiedChainsRestrictIic_comp_stratifiedChainsHomologyIso_inv`:
  hence, in homology, the restriction followed by `HomologicalComplex.extendHomologyIso` is
  compatible with the isomorphisms `SymplecticGeometry.stratifiedChainsHomologyIso` of `M` and of
  `M^{≤t}`, up to the map induced by `SymplecticGeometry.stratumChainsRestrictPreimageIso`, again
  with no sign. It is checked on classes, by Mathlib's `HomologicalComplex.homologyπ_naturality`
  and `HomologicalComplex.homologyπ_extendHomologyIso_hom`.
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

/-! ### The restriction to a closed stratum -/

section Restriction

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (L : StratumLines σ dim C) (d : ℤ)
  (h : TauCeti.IsCellLike σ dim) {t : S} (p : σ ⁻¹' Iic t) {k : ℕ} (hk : (k : ℤ) = d - dim t)

attribute [local instance] Abelian.hasFiniteBiproducts

include hk

open ComplexShape (embeddingDownNatAdd embeddingDownNatAdd_f)

open scoped Classical in
/-- The degreewise restriction map, from degree `n + k` of the stratified chains of `M` to
degree `n` of those of the closed stratum. -/
private def stratifiedChainsRestrictIicX (n : ℕ) :
    (stratifiedChains p.val L d h).X (n + k) ⟶
      (stratifiedChains p (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t))).X n :=
  (stratifiedChainsDoubleComplex p.val L d h).totalDescOfIsoBiproduct _
    (stratifiedChainsDoubleComplexXIso p.val L d h) fun i j hij s ↦
      if hs : s.val ≤ t ∧ k ≤ i then
        ((-1 : ℤ) ^ (k * j)) •
          ((stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) p (L.line s.val)
              ⟨s.val, hs.1⟩).inv.f j ≫
            stratifiedChainsι p (L.restrictPreimage (Iic t)) (dim t)
              (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s.val, hs.1⟩ (i - k) j n
              (by have := s.property; push_cast [Nat.cast_sub hs.2] at *; omega)
              (by simp at hij; omega))
      else 0

open scoped Classical in
private theorem stratifiedChainsι_stratifiedChainsRestrictIicX (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) :
    stratifiedChainsι p.val L d h s i j (n + k) hs hn ≫ stratifiedChainsRestrictIicX L d h p hk n =
      if hst : s ≤ t ∧ k ≤ i then
        ((-1 : ℤ) ^ (k * j)) •
          ((stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) p (L.line s)
              ⟨s, hst.1⟩).inv.f j ≫
            stratifiedChainsι p (L.restrictPreimage (Iic t)) (dim t)
              (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst.1⟩ (i - k) j n
              (by push_cast [Nat.cast_sub hst.2] at *; omega) (by omega))
      else 0 := by
  rw [stratifiedChainsι_def, stratifiedChainsRestrictIicX, Category.assoc, Category.assoc]
  exact (stratifiedChainsDoubleComplex p.val L d h).ι_totalDescOfIsoBiproduct _
    (stratifiedChainsDoubleComplexXIso p.val L d h) _ i j hn ⟨s, hs⟩

@[reassoc]
private theorem stratifiedChainsι_stratifiedChainsRestrictIicX_of_le (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (i' : ℕ) (hi : i = i' + k) (hst : s ≤ t) :
    stratifiedChainsι p.val L d h s i j (n + k) hs hn ≫ stratifiedChainsRestrictIicX L d h p hk n =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) p (L.line s) ⟨s, hst⟩).inv.f j ≫
          stratifiedChainsι p (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega)) := by
  subst hi
  rw [stratifiedChainsι_stratifiedChainsRestrictIicX]
  simp only [hst, show k ≤ i' + k by omega, and_self, ↓reduceDIte, Nat.add_sub_cancel]

@[reassoc]
private theorem stratifiedChainsι_stratifiedChainsRestrictIicX_of_not (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i)) :
    stratifiedChainsι p.val L d h s i j (n + k) hs hn ≫
      stratifiedChainsRestrictIicX L d h p hk n = 0 := by
  rw [stratifiedChainsι_stratifiedChainsRestrictIicX]
  simp only [hst, ↓reduceDIte]

/-- The degreewise restriction maps commute with the parts of the differentials that come from the
relative chains. -/
private theorem stratifiedChainsι_D₂_stratifiedChainsRestrictIicX (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + 1 + k) :
    stratifiedChainsι p.val L d h s i j (n + 1 + k) hs hn ≫
        (stratifiedChainsDoubleComplex p.val L d h).D₂ (ComplexShape.down ℕ) (n + 1 + k) (n + k) ≫
          stratifiedChainsRestrictIicX L d h p hk n =
      stratifiedChainsι p.val L d h s i j (n + 1 + k) hs hn ≫
        stratifiedChainsRestrictIicX L d h p hk (n + 1) ≫
          (stratifiedChainsDoubleComplex p (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t))).D₂ (ComplexShape.down ℕ) (n + 1) n := by
  by_cases hc : s ≤ t ∧ k ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [stratifiedChainsι_stratifiedChainsRestrictIicX_of_le_assoc L d h p hk s _ j (n + 1) hs hn i'
      rfl hc.1, Preadditive.zsmul_comp, Category.assoc]
    rcases j with _ | j
    · rw [← Category.assoc, stratifiedChainsι_D₂_zero, zero_comp, stratifiedChainsι_D₂_zero,
        comp_zero, smul_zero]
    · rw [← Category.assoc, stratifiedChainsι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsι_stratifiedChainsRestrictIicX_of_le L d h p hk s _ j n hs _ i' rfl hc.1,
        stratifiedChainsι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega), Preadditive.comp_zsmul,
        Preadditive.comp_zsmul, smul_smul, smul_smul, ← HomologicalComplex.Hom.comm_assoc]
      congr 1
      ring
  · rw [stratifiedChainsι_stratifiedChainsRestrictIicX_of_not_assoc L d h p hk s i j (n + 1) hs hn
      hc, zero_comp]
    rcases j with _ | j
    · rw [← Category.assoc, stratifiedChainsι_D₂_zero, zero_comp]
    · rw [← Category.assoc, stratifiedChainsι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsι_stratifiedChainsRestrictIicX_of_not L d h p hk s i j n hs _ hc,
        comp_zero, smul_zero]

private theorem comp_stratifiedChainsι_stratifiedChainsRestrictIicX_of_not {X : C} (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i))
    (f : X ⟶ (stratumChains C σ p.val (L.line s) s).X j) :
    (f ≫ stratifiedChainsι p.val L d h s i j (n + k) hs hn) ≫
      stratifiedChainsRestrictIicX L d h p hk n = 0 := by
  rw [Category.assoc, stratifiedChainsι_stratifiedChainsRestrictIicX_of_not L d h p hk _ _ _ _ _
    _ hst, comp_zero]

/-- The case of `stratifiedChainsι_D₁_stratifiedChainsRestrictIicX` for a stratum `s ≤ t` whose
codimension `i₁ + k + 1` is at least `k + 1`: the sum over the strata of `M` of codimension
`i₁ + k` above `s` is the sum over those of the closed stratum. -/
private theorem stratifiedChainsι_D₁_stratifiedChainsRestrictIicX_of_le (s : S) (i₁ j n : ℕ)
    (hs : dim s = d - ↑(i₁ + k + 1)) (hn : i₁ + k + 1 + j = n + 1 + k) (hst : s ≤ t) :
    stratifiedChainsι p.val L d h s (i₁ + k + 1) j (n + 1 + k) hs hn ≫
        (stratifiedChainsDoubleComplex p.val L d h).D₁ (ComplexShape.down ℕ) (n + 1 + k) (n + k) ≫
          stratifiedChainsRestrictIicX L d h p hk n =
      stratifiedChainsι p.val L d h s (i₁ + k + 1) j (n + 1 + k) hs hn ≫
        stratifiedChainsRestrictIicX L d h p hk (n + 1) ≫
          (stratifiedChainsDoubleComplex p (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t))).D₁ (ComplexShape.down ℕ) (n + 1) n := by
  classical
  have := Fintype.ofFinite S
  rw [stratifiedChainsι_D₁_assoc _ _ _ h s (i₁ + k) j _ _ hs hn (by omega), Preadditive.sum_comp,
    stratifiedChainsι_stratifiedChainsRestrictIicX_of_le_assoc L d h p hk s _ j (n + 1) hs hn
      (i₁ + 1) (by omega) hst, Preadditive.zsmul_comp, Category.assoc,
    stratifiedChainsι_D₁ _ _ _ _ _ _ _ _ _ _ _ (by omega),
    Preadditive.comp_sum, Finset.smul_sum]
  refine Eq.symm (Fintype.sum_of_injective
    (fun x ↦ ⟨x.val.val, by have := x.property; push_cast at *; omega⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val hab |>.trans rfl))) _ _ ?_
    fun x ↦ ?_)
  · -- The summand of a stratum above `s` that is not in the closed stratum vanishes.
    intro t' ht'
    by_cases hst' : s < t'.val
    · refine comp_stratifiedChainsι_stratifiedChainsRestrictIicX_of_not L d h p hk _ _ _ _ _ _
        (fun htt ↦ ht' ⟨⟨⟨t'.val, htt.1⟩, ?_⟩, rfl⟩) _
      have := t'.property
      push_cast at *
      omega
    · simp only [hst', ↓reduceDIte, zero_comp]
  -- Each summand of a stratum of the closed stratum is the corresponding summand there.
  by_cases hsx : s < x.val.val
  · have hsx' : (⟨s, hst⟩ : Iic t) < x.val := hsx
    simp only [hsx, hsx', ↓reduceDIte]
    rw [Category.assoc, stratifiedChainsι_stratifiedChainsRestrictIicX_of_le L d h p hk _ (i₁ + k) j
      n _ _ i₁ rfl x.val.property, Preadditive.comp_zsmul, ← HomologicalComplex.comp_f_assoc,
      ← stratumChainsMap_comp_stratumChainsRestrictPreimageIso_inv _ _ _ hsx',
      HomologicalComplex.comp_f, Category.assoc]
  · have hsx' : ¬(⟨s, hst⟩ : Iic t) < x.val := hsx
    simp only [hsx, hsx', ↓reduceDIte, zero_comp, comp_zero, smul_zero]

/-- The degreewise restriction maps commute with the parts of the differentials that come from the
stratum maps. -/
private theorem stratifiedChainsι_D₁_stratifiedChainsRestrictIicX (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + 1 + k) :
    stratifiedChainsι p.val L d h s i j (n + 1 + k) hs hn ≫
        (stratifiedChainsDoubleComplex p.val L d h).D₁ (ComplexShape.down ℕ) (n + 1 + k) (n + k) ≫
          stratifiedChainsRestrictIicX L d h p hk n =
      stratifiedChainsι p.val L d h s i j (n + 1 + k) hs hn ≫
        stratifiedChainsRestrictIicX L d h p hk (n + 1) ≫
          (stratifiedChainsDoubleComplex p (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t))).D₁ (ComplexShape.down ℕ) (n + 1) n := by
  classical
  have := Fintype.ofFinite S
  rcases i with _ | i₀
  · -- In codimension zero both sides vanish, since `D₁` vanishes there.
    rw [← Category.assoc, stratifiedChainsι_D₁_zero, zero_comp]
    by_cases hc : s ≤ t ∧ k ≤ 0
    · obtain rfl : k = 0 := by omega
      rw [stratifiedChainsι_stratifiedChainsRestrictIicX_of_le_assoc L d h p hk s 0 j (n + 1) hs hn
        0 rfl hc.1, Preadditive.zsmul_comp, Category.assoc, stratifiedChainsι_D₁_zero, comp_zero,
        smul_zero]
    · rw [stratifiedChainsι_stratifiedChainsRestrictIicX_of_not_assoc L d h p hk s 0 j (n + 1) hs hn
        hc, zero_comp]
  by_cases hc : s ≤ t ∧ k ≤ i₀ + 1
  swap
  · -- A piece that the restriction drops: every summand on the left is dropped too.
    rw [stratifiedChainsι_D₁_assoc _ _ _ h s i₀ j _ _ hs hn (by omega), Preadditive.sum_comp,
      stratifiedChainsι_stratifiedChainsRestrictIicX_of_not_assoc L d h p hk s _ j (n + 1) hs hn
        hc, zero_comp]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    by_cases hst : s < t'.val
    · exact comp_stratifiedChainsι_stratifiedChainsRestrictIicX_of_not L d h p hk _ _ _ _ _ _
        (fun ht' ↦ hc ⟨hst.le.trans ht'.1, by omega⟩) _
    · simp only [hst, ↓reduceDIte, zero_comp]
  by_cases hk0 : k = i₀ + 1
  · -- The piece lands in codimension zero of the closed stratum, where `D₁` vanishes, and the
    -- summands on the left have codimension `i₀ < k`.
    rw [stratifiedChainsι_D₁_assoc _ _ _ h s i₀ j _ _ hs hn (by omega), Preadditive.sum_comp,
      stratifiedChainsι_stratifiedChainsRestrictIicX_of_le_assoc L d h p hk s _ j (n + 1) hs hn
      0 (by omega) hc.1, Preadditive.zsmul_comp, Category.assoc, stratifiedChainsι_D₁_zero,
      comp_zero, smul_zero]
    exact Finset.sum_eq_zero fun t' _ ↦
      comp_stratifiedChainsι_stratifiedChainsRestrictIicX_of_not L d h p hk _ _ _ _ _ _
        (by omega) _
  obtain ⟨i₁, rfl⟩ : ∃ i₁, i₀ = i₁ + k := ⟨i₀ - k, by omega⟩
  exact stratifiedChainsι_D₁_stratifiedChainsRestrictIicX_of_le L d h p hk s i₁ j n hs hn hc.1

/-- The degreewise restriction maps commute with the differentials. -/
private theorem stratifiedChainsRestrictIicX_comm (n : ℕ) :
    (stratifiedChains p.val L d h).d (n + 1 + k) (n + k) ≫
        stratifiedChainsRestrictIicX L d h p hk n =
      stratifiedChainsRestrictIicX L d h p hk (n + 1) ≫
        (stratifiedChains p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t))).d (n + 1) n := by
  refine stratifiedChains_hom_ext p.val L d h fun s i j hs hn ↦ ?_
  rw [HomologicalComplex₂.total_d, HomologicalComplex₂.total_d, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
    stratifiedChainsι_D₁_stratifiedChainsRestrictIicX,
    stratifiedChainsι_D₂_stratifiedChainsRestrictIicX]

/-- **The restriction of stratified chains to a closed stratum** (Pardon, Example 6.2.1 and the
proof of Proposition 6.2.3). Let `σ : M → S` be cell-like for `dim` with `S` finite, let `t` be a
stratum, and let `p` be a point of the closed stratum `M^{≤t} = σ ⁻¹' Iic t`, which is stratified
by `(Iic t).restrictPreimage σ`, cell-like for the restriction of `dim`, with the lines
`L.restrictPreimage (Iic t)` and total dimension `dim t`. For `k = d - dim t`, this is the chain
map from the stratified chains of `M` at `p` to those of `M^{≤t}` at `p`, extended by zero along
`n ↦ n + k`, so that it lowers degrees by `k`.

A stratum `s ≤ t` of codimension `i ≥ k` in `M` has codimension `i - k` in `M^{≤t}`, and on its
degree-`j` chains the map is `(-1) ^ (k * j)` times the inverse of the isomorphism
`stratumChainsRestrictPreimageIso` followed by the inclusion of the chains of `s` into those of
`M^{≤t}` (`stratifiedChainsι_stratifiedChainsRestrictIic_f_of_le`). The sign makes the map
commute with the parts of the differentials that come from the relative chains, which carry the
sign `(-1) ^ i` in `M` and `(-1) ^ (i - k)` in `M^{≤t}` (`stratifiedChainsι_D₂`); the stratum
maps carry no sign (`stratifiedChainsι_D₁`).

On the other pieces the map is zero (`stratifiedChainsι_stratifiedChainsRestrictIic_f_of_not`).
The pieces of the strata not `≤ t` span a subcomplex, since a stratum above one that is not
`≤ t` is not `≤ t` either. A stratum `s ≤ t` of codimension `i < k`, that is `dim s > dim t`,
has no chains at all: either its stratum is empty, and then so are its chains
(`isZero_stratumChains`), or it has a point `x`, and `TauCeti.IsCellLike.dim_le_of_le` at `x`
gives `dim s ≤ dim t`. -/
def stratifiedChainsRestrictIic :
    stratifiedChains p.val L d h ⟶
      (stratifiedChains p (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t))).extend (embeddingDownNatAdd k) :=
  ChainComplex.liftExtendDownNatAdd k (stratifiedChainsRestrictIicX L d h p hk)
    (stratifiedChainsRestrictIicX_comm L d h p hk)

/-- On the degree-`j` chains of a stratum `s ≤ t` of codimension `i' + k` in `M`, the restriction
to the closed stratum `M^{≤t}` is `(-1) ^ (k * j)` times the inverse of
`stratumChainsRestrictPreimageIso` followed by the inclusion of the chains of `s`, of codimension
`i'` in `M^{≤t}`, into degree `n` of the stratified chains of `M^{≤t}`. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsRestrictIic_f_of_le (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (i' : ℕ) (hi : i = i' + k) (hst : s ≤ t) :
    stratifiedChainsι p.val L d h s i j (n + k) hs hn ≫
        (stratifiedChainsRestrictIic L d h p hk).f (n + k) =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) p (L.line s) ⟨s, hst⟩).inv.f j ≫
          stratifiedChainsι p (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega) ≫
          ((stratifiedChains p (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t))).extendXIso (embeddingDownNatAdd k)
              (embeddingDownNatAdd_f k n)).inv) := by
  rw [stratifiedChainsRestrictIic, ChainComplex.liftExtendDownNatAdd_f,
    stratifiedChainsι_stratifiedChainsRestrictIicX_of_le_assoc L d h p hk s i j n hs hn i' hi hst,
    Preadditive.zsmul_comp, Category.assoc]

/-- On the chains of a stratum `s` that is not `≤ t`, or of codimension less than `k`, the
restriction to the closed stratum `M^{≤t}` vanishes. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsRestrictIic_f_of_not (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i)) :
    stratifiedChainsι p.val L d h s i j (n + k) hs hn ≫
      (stratifiedChainsRestrictIic L d h p hk).f (n + k) = 0 := by
  rw [stratifiedChainsRestrictIic, ChainComplex.liftExtendDownNatAdd_f,
    stratifiedChainsι_stratifiedChainsRestrictIicX_of_not_assoc L d h p hk s i j n hs hn hst,
    zero_comp]

/-- **The restriction against the projections onto the column of `σ p`** (Pardon, Example 6.2.1
and the proof of Proposition 6.2.3). Let `i' = dim t - dim (σ p)`, so that the stratum of `p`
has codimension `i' + k` in `M` and `i'` in `M^{≤t}`, where it is `⟨σ p, p.property⟩`, that is
`(Iic t).restrictPreimage σ p` (`Set.restrictPreimage_mk`). In degree `n = (i' + j) + k`, the
restriction to the closed stratum, followed by the projection
`HomologicalComplex₂.totalToExtendOfDToEqZero` of the stratified chains of `M^{≤t}` onto their
column `i'` and then by the projection of that column onto the summand of the stratum of `p`,
is the projection of the stratified chains of `M` onto their column `i' + k` and then onto the
summand of the stratum of `p`, followed by the inverse of `stratumChainsRestrictPreimageIso`.

No sign remains: the sign `(-1) ^ (k * j)` of the restriction and the sign `(-1) ^ (i' * j)` of
the projection for `M^{≤t}` multiply to the sign `(-1) ^ ((i' + k) * j)` of the projection for
`M`. -/
@[reassoc]
theorem stratifiedChainsRestrictIic_f_comp_totalToExtendOfDToEqZero_f {i' : ℕ}
    (hi' : (i' : ℤ) = dim t - dim (σ p)) (j n : ℕ) (hn : i' + j + k = n) :
    (stratifiedChainsRestrictIic L d h p hk).f n ≫
        ((stratifiedChains p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t))).extendXIso (embeddingDownNatAdd k)
            (by simp [← hn])).hom ≫
        ((stratifiedChainsDoubleComplex p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t))).totalToExtendOfDToEqZero i'
            (stratifiedChainsDoubleComplex_d_eq_zero p (L.restrictPreimage (Iic t)) (dim t)
              (h.restrictPreimage (IsLowerSet.Iic t)) (by simp; omega))).f (i' + j) ≫
        (((stratifiedChainsDoubleComplex p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t))).X i').extendXIso (embeddingDownNatAdd i')
            (by simp [add_comm])).hom ≫
        ((stratifiedChainsDoubleComplexXIso p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t)) i').hom ≫
          biproduct.π (fun s : {s : Iic t // dim (s : S) = dim t - i'} ↦
            stratumChains C ((Iic t).restrictPreimage σ) p (L.line s.val.val) s.val)
            ⟨⟨σ p, p.property⟩, by dsimp only; omega⟩).f j =
      ((stratifiedChainsDoubleComplex p.val L d h).totalToExtendOfDToEqZero (i' + k)
          (stratifiedChainsDoubleComplex_d_eq_zero p.val L d h (by omega))).f n ≫
        (((stratifiedChainsDoubleComplex p.val L d h).X (i' + k)).extendXIso
          (embeddingDownNatAdd (i' + k)) (by simp [← hn]; omega)).hom ≫
        ((stratifiedChainsDoubleComplexXIso p.val L d h (i' + k)).hom ≫
          biproduct.π (fun s : {s : S // dim s = d - ↑(i' + k)} ↦
            stratumChains C σ p.val (L.line s.val) s.val) ⟨σ p, by push_cast; omega⟩).f j ≫
        (stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) p (L.line (σ p))
          ⟨σ p, p.property⟩).inv.f j := by
  subst hn
  refine stratifiedChains_hom_ext p.val L d h fun s i j₁ hs hn ↦ ?_
  by_cases hi : i = i' + k
  · subst hi
    obtain rfl : j = j₁ := by omega
    by_cases hst : s ≤ t
    · simp [stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom_assoc,
        stratifiedChainsι_stratifiedChainsRestrictIic_f_of_le_assoc L d h p hk s _ j _ hs hn i'
          rfl hst, ← HomologicalComplex.comp_f, smul_smul, ← pow_add, ← add_mul, add_comm k i']
      by_cases hsp : s = σ p
      · subst hsp
        simp
      · simp [Subtype.ext_iff, hsp]
    · have hsp : s ≠ σ p := fun e ↦ hst (e ▸ p.property)
      simp [stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom_assoc,
        stratifiedChainsι_stratifiedChainsRestrictIic_f_of_not_assoc L d h p hk s _ j _ hs hn
          (fun h' ↦ hst h'.1), ← HomologicalComplex.comp_f, Subtype.ext_iff, hsp]
  · simp only [stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne_assoc _ _ _ _ _ hi, zero_comp]
    by_cases hst : s ≤ t ∧ k ≤ i
    · obtain ⟨i₁, rfl⟩ : ∃ i₁, i = i₁ + k := ⟨i - k, by omega⟩
      simp [stratifiedChainsι_stratifiedChainsRestrictIic_f_of_le_assoc L d h p hk s _ j₁ _ hs hn
          i₁ rfl hst.1, stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne_assoc _ _ _ _ _
          (show i₁ ≠ i' by omega)]
    · simp [stratifiedChainsι_stratifiedChainsRestrictIic_f_of_not_assoc L d h p hk s _ j₁ _ hs hn
        hst]

open HomologicalComplex in
/-- The homology square of
`SymplecticGeometry.homologyMap_stratifiedChainsRestrictIic_comp_stratifiedChainsHomologyIso_inv`,
with the inverses of `SymplecticGeometry.stratifiedChainsHomologyIso` written out by
`SymplecticGeometry.stratifiedChainsHomologyIso_inv`, and the stratum of `p` in `M^{≤t}` written
as `⟨σ p, p.property⟩`, the form of
`SymplecticGeometry.stratifiedChainsRestrictIic_f_comp_totalToExtendOfDToEqZero_f`. -/
private theorem homologyMap_stratifiedChainsRestrictIic_comp_homologyIsoTotal_inv {i' : ℕ}
    (hi' : (i' : ℤ) = dim t - dim (σ p)) (j : ℕ)
    (hK' : ∀ i ≠ i', ((stratifiedChainsDoubleComplex p (L.restrictPreimage (Iic t)) (dim t)
      (h.restrictPreimage (IsLowerSet.Iic t))).X i).Acyclic)
    (hK : ∀ i ≠ i' + k, ((stratifiedChainsDoubleComplex p.val L d h).X i).Acyclic) :
    homologyMap (stratifiedChainsRestrictIic L d h p hk) (i' + k + j) ≫
        ((stratifiedChains p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso (embeddingDownNatAdd k)
            (by rw [embeddingDownNatAdd_f]; omega)).hom ≫
        ((stratifiedChainsDoubleComplex p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t))).homologyIsoTotalOfAcyclicOfDToEqZero i' hK'
            (stratifiedChainsDoubleComplex_d_eq_zero p (L.restrictPreimage (Iic t)) (dim t)
              (h.restrictPreimage (IsLowerSet.Iic t)) (by simp; omega)) j).inv ≫
        homologyMap ((stratifiedChainsDoubleComplexXIso p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t)) i').hom ≫
          biproduct.π (fun s : {s : Iic t // dim (s : S) = dim t - i'} ↦
            stratumChains C ((Iic t).restrictPreimage σ) p (L.line s.val.val) s.val)
            ⟨⟨σ p, p.property⟩, by dsimp only; omega⟩) j =
      ((stratifiedChainsDoubleComplex p.val L d h).homologyIsoTotalOfAcyclicOfDToEqZero (i' + k)
          hK (stratifiedChainsDoubleComplex_d_eq_zero p.val L d h (by omega)) j).inv ≫
        homologyMap ((stratifiedChainsDoubleComplexXIso p.val L d h (i' + k)).hom ≫
          biproduct.π (fun s : {s : S // dim s = d - ↑(i' + k)} ↦
            stratumChains C σ p.val (L.line s.val) s.val) ⟨σ p, by push_cast; omega⟩) j ≫
        homologyMap (stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) p (L.line (σ p))
          ⟨σ p, p.property⟩).inv j := by
  rw [← cancel_epi (homologyπ _ _),
    HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero_inv_eq,
    HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero_inv_eq]
  simp only [Category.assoc, homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom_assoc]
  rw [homologyπ_naturality, homologyπ_naturality]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono (iCycles _ _)]
  simp only [Category.assoc, cyclesMap_i, extendCyclesIso_hom_iCycles_assoc, cyclesMap_i_assoc]
  rw [stratifiedChainsRestrictIic_f_comp_totalToExtendOfDToEqZero_f L d h p hk hi' j _
    (by omega)]

open HomologicalComplex in
/-- **The restriction to a closed stratum against `stratifiedChainsHomologyIso`** (Pardon,
Example 6.2.1 and the proof of Proposition 6.2.3). Let `i' = dim t - dim (σ p)`, so that the
stratum of `p` has codimension `i' + k` in `M` and `i'` in `M^{≤t}`. In homology, the map induced
by the restriction `SymplecticGeometry.stratifiedChainsRestrictIic` in degree `(i' + k) + j`,
followed by Mathlib's `HomologicalComplex.extendHomologyIso` for the embedding
`ComplexShape.embeddingDownNatAdd k` and by the inverse of
`SymplecticGeometry.stratifiedChainsHomologyIso` for `M^{≤t}` in column `i'`, is the inverse of
`SymplecticGeometry.stratifiedChainsHomologyIso` for `M` in column `i' + k`, followed by the map
induced in degree `j` by the inverse of `SymplecticGeometry.stratumChainsRestrictPreimageIso`. No
sign appears, as in
`SymplecticGeometry.stratifiedChainsRestrictIic_f_comp_totalToExtendOfDToEqZero_f`. -/
@[reassoc]
theorem homologyMap_stratifiedChainsRestrictIic_comp_stratifiedChainsHomologyIso_inv {i' : ℕ}
    (hi' : (i' : ℤ) = dim t - dim (σ p)) (j : ℕ) :
    homologyMap (stratifiedChainsRestrictIic L d h p hk) (i' + k + j) ≫
        ((stratifiedChains p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso (embeddingDownNatAdd k)
            (by rw [embeddingDownNatAdd_f]; omega)).hom ≫
        (stratifiedChainsHomologyIso p (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t)) i' j (by rwa [Set.restrictPreimage_coe])).inv =
      (stratifiedChainsHomologyIso p.val L d h (i' + k) j (by push_cast; omega)).inv ≫
        homologyMap (stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) p (L.line (σ p))
          ⟨σ p, p.property⟩).inv j := by
  rw [stratifiedChainsHomologyIso_inv, stratifiedChainsHomologyIso_inv, Category.assoc]
  -- `exact` rather than `rw`: the stratum `(Iic t).restrictPreimage σ p` of the left side is
  -- `⟨σ p, p.property⟩` only by definition (`Set.restrictPreimage_mk`), and it occurs in the
  -- types of the complexes, where a rewrite cannot reach it.
  exact homologyMap_stratifiedChainsRestrictIic_comp_homologyIsoTotal_inv L d h p hk hi' j _ _

end Restriction

end SymplecticGeometry

end
