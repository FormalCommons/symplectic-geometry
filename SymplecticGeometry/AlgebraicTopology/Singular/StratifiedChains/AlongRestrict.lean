/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Along
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedRestrict
public import TauCeti.Algebra.Homology.Embedding.DownNatAdd
public import TauCeti.Data.Set.Image
import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd
import SymplecticGeometry.Algebra.Homology.TotalComplex.Biproduct

/-!
# Stratified chains along a family, restricted to a closed stratum

Let `σ : M → S` be a cell-like stratification by a finite poset with dimension function `dim`,
and let `K : S → Set M` be a family of sets with `M^{≤s} ∩ K t ⊆ K s` for `s < t`, so that the
stratified chains along `K` (`SymplecticGeometry.stratifiedChainsAlong`) are defined. This file
restricts them to the closed stratum `M^{≤t} = σ ⁻¹' Iic t` of a stratum `t`, which is
stratified by `(Iic t).restrictPreimage σ`, with the lines `L.restrictPreimage (Iic t)`. On
`M^{≤t}` it takes any family `K'` with the same property that agrees with `K` on the closed
strata: `M^{≤s} ∩ K s` and `M^{≤s} ∩ K' s` are the same subset of `M^{≤t}` for `s ≤ t`. Two
choices are the preimage family `s ↦ Subtype.val ⁻¹' K s`, whose hypothesis is
`Set.restrictPreimage_Iic_inter_preimage_val_subset_of_lt`, and, for the constant family
`{p}` with `p` in `M^{≤t}`, the constant family `{p}` of `M^{≤t}`. The latter case is the
restriction at a point of Pardon's construction, `SymplecticGeometry.stratifiedChainsRestrictIic`,
which this file defines as that case; the construction is Pardon's, with the pairs
`(M^{≤s}, M^{≤s} \ {p})` replaced by the pairs `(M^{≤s}, M^{≤s} \ K s)`.

* `SymplecticGeometry.stratumPairAlongRestrictPreimageIso`: for a lower set `T`, `s ∈ T` and
  a set `K' s` of `σ ⁻¹' T` that meets the closed stratum of `s` in `K s`, the pair of the closed
  stratum of `s` in `σ ⁻¹' T` and its complement of `K' s` is homeomorphic to the pair
  `(M^{≤s}, M^{≤s} \ K s)`. It commutes with the inclusions of pairs along two families
  (`stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap`). For the constant
  families of a point it is `SymplecticGeometry.stratumPairRestrictPreimageIso`
  (`SymplecticGeometry.stratumPairAlongRestrictPreimageIso_singleton`).
* `SymplecticGeometry.stratumChainsAlongRestrictPreimageIso`: the induced isomorphism of relative
  chains. Its inverse commutes with the stratum maps
  (`stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv`) and with the maps
  `SymplecticGeometry.stratumChainsAlongHom` between two families
  (`stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv`). For the constant
  families of a point it is `SymplecticGeometry.stratumChainsRestrictPreimageIso`
  (`SymplecticGeometry.stratumChainsAlongRestrictPreimageIso_singleton`).
* `SymplecticGeometry.stratifiedChainsAlongRestrictIic`: for `k = d - dim t`, the chain map from
  the stratified chains along `K` to those of `M^{≤t}` along `K'`, of total dimension `dim t`,
  extended by zero along Tau Ceti's `ComplexShape.embeddingDownNatAdd k`, and built from its
  degreewise maps by `ChainComplex.liftExtendDownNatAdd`, as Tau Ceti's
  `HomologicalComplex₂.dropRowZero` is. On the chains of a
  stratum `s ≤ t` of codimension `i ≥ k` in degree `j` it is `(-1) ^ (k * j)` times the inverse
  of `SymplecticGeometry.stratumChainsAlongRestrictPreimageIso`, and it is zero on the other
  pieces (`stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_le`,
  `stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_not`).
* `SymplecticGeometry.stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom`:
  the restriction commutes with the chain maps `SymplecticGeometry.stratifiedChainsAlongHom`
  between two families on `M` and between two families on `M^{≤t}`.
* `stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom_singleton`:
  for a point `p` of `M^{≤t}` that lies in `K s` whenever `σ p ≤ s`, the restriction along `K`
  followed by the map of `M^{≤t}` to its chains at `p` is the map of `M` to its chains at `p`
  followed by `SymplecticGeometry.stratifiedChainsRestrictIic`. For the family of a collar
  segment, `SymplecticGeometry.CollarChartData.segmentFamily`, its hypothesis on `K` is
  `SymplecticGeometry.CollarChartData.inter_singleton_subset_segmentFamily`.
* `SymplecticGeometry.stratifiedChainsRestrictIic`: for a stratum `t`, a point `p` of the closed
  stratum `M^{≤t}` and `k = d - dim t`, the chain map from the stratified chains of `M` at `p` to
  those of `M^{≤t}` at `p`, of total dimension `dim t`, that lowers degrees by `k`. It is
  `SymplecticGeometry.stratifiedChainsAlongRestrictIic` for the constant families `{p}` of `M`
  and of `M^{≤t}` (`SymplecticGeometry.stratifiedChainsAlongRestrictIic_singleton`). On the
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
  {M : Type w} {σ : M → S} [TopologicalSpace M]

section LowerSet

variable (σ) {T : Set S} (hT : IsLowerSet T) (K : S → Set M) (K' : T → Set (σ ⁻¹' T))

section Pairs

include hT in
/-- For a lower set `T`, `s ∈ T`, and sets `K s` of `M` and `K' s` of `σ ⁻¹' T` that meet the
closed stratum of `s` in the same points, the isomorphism of the pair of the closed stratum of `s`
in `σ ⁻¹' T` and its complement of `K' s` with the pair `(M^{≤s}, M^{≤s} \ K s)`, given by the
inclusion of `σ ⁻¹' T` into `M`. -/
def stratumPairAlongRestrictPreimageIso (s : T)
    (hKK' : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
    (hK'K : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s) :
    stratumPairAlong (T.restrictPreimage σ) K' s ≅ stratumPairAlong σ K s where
  hom := TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨x.val.val, mem_preimage.1 ((preimage_restrictPreimage_Iic T s).subset x.property)⟩,
      by fun_prop⟩
    fun _ hx ↦ ⟨Subtype.property _, fun hxK ↦ hx.2 (hKK' ⟨hx.1, hxK⟩)⟩
  inv := TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨⟨x.val, preimage_mono (hT.Iic_subset s.property) x.property⟩,
      (preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property)⟩, by fun_prop⟩
    fun x hx ↦ ⟨Subtype.property _, fun hxK ↦ hx.2 (hK'K
      ⟨(preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property), hxK⟩)⟩
  hom_inv_id := (TopPair.ofInclusionMap_comp ..).symm.trans TopPair.ofInclusionMap_id
  inv_hom_id := (TopPair.ofInclusionMap_comp ..).symm.trans TopPair.ofInclusionMap_id

variable (s : T) (hKK' : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
  (hK'K : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)

/-- The map of ambient spaces of `SymplecticGeometry.stratumPairAlongRestrictPreimageIso` is the
inclusion of `σ ⁻¹' T` into `M`, on the closed stratum of `s`. -/
@[simp]
theorem stratumPairAlongRestrictPreimageIso_hom_fst :
    TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).hom =
      TopCat.ofHom
        ⟨fun x ↦ ⟨x.val.val,
          mem_preimage.1 ((preimage_restrictPreimage_Iic T s).subset x.property)⟩, by fun_prop⟩ :=
  TopPair.ofInclusionMap_fst _ _

/-- The map of ambient spaces of the inverse of
`SymplecticGeometry.stratumPairAlongRestrictPreimageIso` sends a point of the closed stratum of
`s` in `M` to the same point of `σ ⁻¹' T`. -/
@[simp]
theorem stratumPairAlongRestrictPreimageIso_inv_fst :
    TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).inv =
      TopCat.ofHom ⟨fun x ↦ ⟨⟨x.val, preimage_mono (hT.Iic_subset s.property) x.property⟩,
        (preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property)⟩,
        by fun_prop⟩ :=
  TopPair.ofInclusionMap_fst _ _

/-- `SymplecticGeometry.stratumPairAlongRestrictPreimageIso` is the identity on points. -/
theorem stratumPairAlongRestrictPreimageIso_hom_fst_apply
    (x : (T.restrictPreimage σ ⁻¹' Iic s : Set (σ ⁻¹' T))) :
    (TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).hom x).val =
      x.val.val := by
  rw [stratumPairAlongRestrictPreimageIso_hom_fst, TopCat.ofHom_apply, ContinuousMap.coe_mk]

/-- The inverse of `SymplecticGeometry.stratumPairAlongRestrictPreimageIso` is the identity on
points. -/
theorem stratumPairAlongRestrictPreimageIso_inv_fst_apply (x : (σ ⁻¹' Iic (s : S) : Set M)) :
    ((TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).inv x).val).val =
      x.val := by
  rw [stratumPairAlongRestrictPreimageIso_inv_fst, TopCat.ofHom_apply, ContinuousMap.coe_mk]

/-- For the constant family `{p}` of `M` and the constant family `{p}` of `σ ⁻¹' T`, the
isomorphism of pairs along a family is `SymplecticGeometry.stratumPairRestrictPreimageIso`. -/
theorem stratumPairAlongRestrictPreimageIso_singleton (p : σ ⁻¹' T) :
    stratumPairAlongRestrictPreimageIso σ hT (fun _ ↦ {p.val}) (fun _ ↦ {p}) s
        (inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).subset)
        (inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).superset) =
      stratumPairRestrictPreimageIso hT p s :=
  Iso.ext (TopPair.hom_ext_of_fst _ (by
    rw [stratumPairAlongRestrictPreimageIso_hom_fst, stratumPairRestrictPreimageIso_hom_fst]))

variable {K K'}

/-- The isomorphisms of pairs along families commute with the inclusions of pairs along two
families `K₁` and `K₂` of `M`, and along two families `K₁'` and `K₂'` of `σ ⁻¹' T`. -/
@[reassoc]
theorem stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap {K₁ K₂ : S → Set M}
    {K₁' K₂' : T → Set (σ ⁻¹' T)} {s t : T}
    (hKK'₁ : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₁ s ⊆ K₁' s)
    (hK'K₁ : T.restrictPreimage σ ⁻¹' Iic s ∩ K₁' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₁ s)
    (hKK'₂ : T.restrictPreimage σ ⁻¹' Iic t ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ t ⊆ K₂' t)
    (hK'K₂ : T.restrictPreimage σ ⁻¹' Iic t ∩ K₂' t ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ t)
    (hst : s ≤ t) (hK : σ ⁻¹' Iic (s : S) ∩ K₂ t ⊆ K₁ s)
    (hK' : T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' t ⊆ K₁' s) :
    (stratumPairAlongRestrictPreimageIso σ hT K₁ K₁' s hKK'₁ hK'K₁).hom ≫
        stratumPairAlongMap K₁ K₂ (Subtype.coe_le_coe.2 hst) hK =
      stratumPairAlongMap K₁' K₂' hst hK' ≫
        (stratumPairAlongRestrictPreimageIso σ hT K₂ K₂' t hKK'₂ hK'K₂).hom := by
  rw [stratumPairAlongMap_def, stratumPairAlongMap_def]
  exact TopPair.ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ fun _ ↦ rfl

end Pairs

section Chains

variable [HasCoproducts.{w} C] [Preadditive C]

/-- For a lower set `T`, `s ∈ T`, and sets `K s` of `M` and `K' s` of `σ ⁻¹' T` that meet the
closed stratum of `s` in the same points, the isomorphism of the relative chains, with
coefficients in `R`, of the closed stratum of `s` in `σ ⁻¹' T` relative to the complement of
`K' s` with those of `(M^{≤s}, M^{≤s} \ K s)`, induced by the isomorphism of pairs
`SymplecticGeometry.stratumPairAlongRestrictPreimageIso`. -/
def stratumChainsAlongRestrictPreimageIso (R : C) (s : T)
    (hKK' : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
    (hK'K : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s) :
    stratumChainsAlong C (T.restrictPreimage σ) K' R s ≅ stratumChainsAlong C σ K R s :=
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso
    (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K)

variable (R : C) (s : T)
  (hKK' : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
  (hK'K : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)

theorem stratumChainsAlongRestrictPreimageIso_hom :
    (stratumChainsAlongRestrictPreimageIso σ hT K K' R s hKK' hK'K).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).hom :=
  (rfl)

theorem stratumChainsAlongRestrictPreimageIso_inv :
    (stratumChainsAlongRestrictPreimageIso σ hT K K' R s hKK' hK'K).inv =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).inv :=
  (rfl)

/-- For the constant family `{p}` of `M` and the constant family `{p}` of `σ ⁻¹' T`, the
isomorphism of chains along a family is `SymplecticGeometry.stratumChainsRestrictPreimageIso`. -/
theorem stratumChainsAlongRestrictPreimageIso_singleton (p : σ ⁻¹' T) :
    stratumChainsAlongRestrictPreimageIso σ hT (fun _ ↦ {p.val}) (fun _ ↦ {p}) R s
        (inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).subset)
        (inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).superset) =
      stratumChainsRestrictPreimageIso hT p R s :=
  Iso.ext (by
    rw [stratumChainsAlongRestrictPreimageIso_hom, stratumChainsRestrictPreimageIso_hom,
      stratumPairAlongRestrictPreimageIso_singleton])

variable {K K'}

/-- The inverses of the isomorphisms of chains along `K` and `K'` commute with the stratum maps
along `K` of `L` and along `K'` of the restricted lines `L.restrictPreimage T`. -/
@[reassoc]
theorem stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv
    (L : StratumLines σ dim C) {s t : T}
    (hKK's : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
    (hK'Ks : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)
    (hKK't : T.restrictPreimage σ ⁻¹' Iic t ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K t ⊆ K' t)
    (hK'Kt : T.restrictPreimage σ ⁻¹' Iic t ∩ K' t ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K t)
    (hst : s < t) (hdim : dim t = dim s + 1)
    (hK : σ ⁻¹' Iic (s : S) ∩ K t ⊆ K s) (hK' : T.restrictPreimage σ ⁻¹' Iic s ∩ K' t ⊆ K' s) :
    stratumChainsAlongMap L (Subtype.coe_lt_coe.2 hst) hdim hK ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line t) t hKK't hK'Kt).inv =
      (stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s) s hKK's hK'Ks).inv ≫
        stratumChainsAlongMap (L.restrictPreimage T) hst hdim hK' := by
  rw [← cancel_epi (stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s) s hKK's hK'Ks).hom,
    Iso.hom_inv_id_assoc]
  simp only [stratumChainsAlongMap_def, stratumChainsAlongToPair_def,
    stratumChainsAlongRestrictPreimageIso_hom, stratumChainsAlongRestrictPreimageIso_inv,
    Category.assoc]
  rw [NatTrans.naturality_assoc, ← Functor.map_comp, ← Functor.map_comp,
    stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap_assoc σ hT hKK's hK'Ks hKK't
      hK'Kt hst.le hK hK',
    Iso.hom_inv_id, Category.comp_id]

/-- The inverses of the isomorphisms of chains commute with the maps
`SymplecticGeometry.stratumChainsAlongHom` from the chains along `K₁` to those along `K₂` in `M`
and from the chains along `K₁'` to those along `K₂'` in `σ ⁻¹' T`. -/
@[reassoc]
theorem stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv {K₁ K₂ : S → Set M}
    {K₁' K₂' : T → Set (σ ⁻¹' T)}
    (hKK'₁ : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₁ s ⊆ K₁' s)
    (hK'K₁ : T.restrictPreimage σ ⁻¹' Iic s ∩ K₁' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₁ s)
    (hKK'₂ : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ s ⊆ K₂' s)
    (hK'K₂ : T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ s)
    (hK : ∀ s, σ ⁻¹' Iic s ∩ K₂ s ⊆ K₁ s)
    (hK' : ∀ s, T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' s ⊆ K₁' s) :
    stratumChainsAlongHom σ K₁ K₂ hK R s ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K₂ K₂' R s hKK'₂ hK'K₂).inv =
      (stratumChainsAlongRestrictPreimageIso σ hT K₁ K₁' R s hKK'₁ hK'K₁).inv ≫
        stratumChainsAlongHom (T.restrictPreimage σ) K₁' K₂' hK' R s := by
  rw [← cancel_epi (stratumChainsAlongRestrictPreimageIso σ hT K₁ K₁' R s hKK'₁ hK'K₁).hom,
    Iso.hom_inv_id_assoc, stratumChainsAlongHom_def, stratumChainsAlongHom_def,
    stratumChainsAlongRestrictPreimageIso_hom, stratumChainsAlongRestrictPreimageIso_inv,
    ← Functor.map_comp, ← Functor.map_comp,
    stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap_assoc σ hT hKK'₁ hK'K₁ hKK'₂
      hK'K₂ le_rfl,
    Iso.hom_inv_id, Category.comp_id]

end Chains

end LowerSet

/-! ### The restriction to a closed stratum -/

section Restriction

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (L : StratumLines σ dim C) (d : ℤ)
  {K : S → Set M} (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s)
  (h : TauCeti.IsCellLike σ dim) {t : S} {k : ℕ} (hk : (k : ℤ) = d - dim t)
  {K' : Iic t → Set (σ ⁻¹' Iic t)}
  (hK' : ∀ ⦃s u : Iic t⦄, s < u → (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K' u ⊆ K' s)
  (hKK' : ∀ s, (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' Iic t → M) ⁻¹' K s ⊆ K' s)
  (hK'K : ∀ s, (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' Iic t → M) ⁻¹' K s)

attribute [local instance] Abelian.hasFiniteBiproducts

include hk hKK' hK'K

open ComplexShape (embeddingDownNatAdd embeddingDownNatAdd_f)

open scoped Classical in
/-- The degreewise restriction map along `K`, from degree `n + k` of the stratified chains along
`K` to degree `n` of those of the closed stratum along `K'`. -/
private def stratifiedChainsAlongRestrictIicX (n : ℕ) :
    (stratifiedChainsAlong L d hK h).X (n + k) ⟶
      (stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t) hK'
        (h.restrictPreimage (IsLowerSet.Iic t))).X n :=
  (stratifiedChainsAlongDoubleComplex L d hK h).totalDescOfIsoBiproduct _
    (stratifiedChainsAlongDoubleComplexXIso L d hK h) fun i j hij s ↦
      if hs : s.val ≤ t ∧ k ≤ i then
        ((-1 : ℤ) ^ (k * j)) •
          ((stratumChainsAlongRestrictPreimageIso σ (IsLowerSet.Iic t) K K' (L.line s.val)
              ⟨s.val, hs.1⟩ (hKK' _) (hK'K _)).inv.f j ≫
            stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t) hK'
              (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s.val, hs.1⟩ (i - k) j n
              (by have := s.property; push_cast [Nat.cast_sub hs.2] at *; omega)
              (by simp at hij; omega))
      else 0

open scoped Classical in
private theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K n =
      if hst : s ≤ t ∧ k ≤ i then
        ((-1 : ℤ) ^ (k * j)) •
          ((stratumChainsAlongRestrictPreimageIso σ (IsLowerSet.Iic t) K K' (L.line s)
              ⟨s, hst.1⟩ (hKK' _) (hK'K _)).inv.f j ≫
            stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t) hK'
              (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst.1⟩ (i - k) j n
              (by push_cast [Nat.cast_sub hst.2] at *; omega) (by omega))
      else 0 := by
  rw [stratifiedChainsAlongι_def, stratifiedChainsAlongRestrictIicX, Category.assoc,
    Category.assoc]
  exact (stratifiedChainsAlongDoubleComplex L d hK h).ι_totalDescOfIsoBiproduct _
    (stratifiedChainsAlongDoubleComplexXIso L d hK h) _ i j hn ⟨s, hs⟩

@[reassoc]
private theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (i' : ℕ) (hi : i = i' + k)
    (hst : s ≤ t) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K n =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsAlongRestrictPreimageIso σ (IsLowerSet.Iic t) K K' (L.line s)
            ⟨s, hst⟩ (hKK' _) (hK'K _)).inv.f j ≫
          stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t) hK'
            (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega)) := by
  subst hi
  rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX]
  simp only [hst, show k ≤ i' + k by omega, and_self, ↓reduceDIte, Nat.add_sub_cancel]

@[reassoc]
private theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i)) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
      stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K n = 0 := by
  rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX]
  simp only [hst, ↓reduceDIte]

private theorem stratifiedChainsAlongι_D₂_stratifiedChainsAlongRestrictIicX (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + 1 + k) :
    stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₂ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K n =
      stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage (Iic t)) (dim t) hK'
            (h.restrictPreimage (IsLowerSet.Iic t))).D₂ (ComplexShape.down ℕ) (n + 1) n := by
  by_cases hc : s ≤ t ∧ k ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk hK' hKK'
      hK'K s _ j (n + 1) hs hn i' rfl hc.1, Preadditive.zsmul_comp, Category.assoc]
    rcases j with _ | j
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂_zero, zero_comp,
        stratifiedChainsAlongι_D₂_zero, comp_zero, smul_zero]
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le L d hK h hk hK' hKK' hK'K s
          _ j n hs _ i' rfl hc.1,
        stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega), Preadditive.comp_zsmul,
        Preadditive.comp_zsmul, smul_smul, smul_smul, ← HomologicalComplex.Hom.comm_assoc]
      congr 1
      ring
  · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk hK' hKK'
      hK'K s i j (n + 1) hs hn hc, zero_comp]
    rcases j with _ | j
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂_zero, zero_comp]
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk hK' hKK' hK'K s
          i j n hs _ hc, comp_zero, smul_zero]

private theorem comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not {X : C}
    (s : S) (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i))
    (f : X ⟶ (stratumChainsAlong C σ K (L.line s) s).X j) :
    (f ≫ stratifiedChainsAlongι L d hK h s i j (n + k) hs hn) ≫
      stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K n = 0 := by
  rw [Category.assoc, stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk
    hK' hKK' hK'K _ _ _ _ _ _ hst, comp_zero]

private theorem stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictIicX_of_le (s : S)
    (i₁ j n : ℕ) (hs : dim s = d - ↑(i₁ + k + 1)) (hn : i₁ + k + 1 + j = n + 1 + k)
    (hst : s ≤ t) :
    stratifiedChainsAlongι L d hK h s (i₁ + k + 1) j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₁ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K n =
      stratifiedChainsAlongι L d hK h s (i₁ + k + 1) j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage (Iic t)) (dim t) hK'
            (h.restrictPreimage (IsLowerSet.Iic t))).D₁ (ComplexShape.down ℕ) (n + 1) n := by
  classical
  have := Fintype.ofFinite S
  rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s (i₁ + k) j _ _ hs hn (by omega),
    Preadditive.sum_comp,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk hK' hKK' hK'K
      s _ j (n + 1) hs hn (i₁ + 1) (by omega) hst, Preadditive.zsmul_comp, Category.assoc,
    stratifiedChainsAlongι_D₁ _ _ _ _ _ _ _ _ _ _ _ (by omega),
    Preadditive.comp_sum, Finset.smul_sum]
  refine Eq.symm (Fintype.sum_of_injective
    (fun x ↦ ⟨x.val.val, by have := x.property; push_cast at *; omega⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val hab |>.trans rfl))) _ _ ?_
    fun x ↦ ?_)
  · -- The summand of a stratum above `s` that is not in the closed stratum vanishes.
    intro t' ht'
    by_cases hst' : s < t'.val
    · refine comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk hK'
        hKK' hK'K _ _ _ _ _ _ (fun htt ↦ ht' ⟨⟨⟨t'.val, htt.1⟩, ?_⟩, rfl⟩) _
      have := t'.property
      push_cast at *
      omega
    · simp only [hst', ↓reduceDIte, zero_comp]
  -- Each summand of a stratum of the closed stratum is the corresponding summand there.
  by_cases hsx : s < x.val.val
  · have hsx' : (⟨s, hst⟩ : Iic t) < x.val := hsx
    simp only [hsx, hsx', ↓reduceDIte]
    rw [Category.assoc, stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le L d hK h hk
      hK' hKK' hK'K _ (i₁ + k) j n _ _ i₁ rfl x.val.property, Preadditive.comp_zsmul,
      ← HomologicalComplex.comp_f_assoc,
      ← stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv _ _ _ (hKK' _)
        (hK'K _) (hKK' _) (hK'K _) hsx',
      HomologicalComplex.comp_f, Category.assoc]
  · have hsx' : ¬(⟨s, hst⟩ : Iic t) < x.val := hsx
    simp only [hsx, hsx', ↓reduceDIte, zero_comp, comp_zero, smul_zero]

private theorem stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictIicX (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + 1 + k) :
    stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₁ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K n =
      stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage (Iic t)) (dim t) hK'
            (h.restrictPreimage (IsLowerSet.Iic t))).D₁ (ComplexShape.down ℕ) (n + 1) n := by
  classical
  have := Fintype.ofFinite S
  rcases i with _ | i₀
  · -- In codimension zero both sides vanish, since `D₁` vanishes there.
    rw [← Category.assoc, stratifiedChainsAlongι_D₁_zero, zero_comp]
    by_cases hc : s ≤ t ∧ k ≤ 0
    · obtain rfl : k = 0 := by omega
      rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk hK' hKK'
        hK'K s 0 j (n + 1) hs hn 0 rfl hc.1, Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_D₁_zero, comp_zero, smul_zero]
    · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk hK'
        hKK' hK'K s 0 j (n + 1) hs hn hc, zero_comp]
  by_cases hc : s ≤ t ∧ k ≤ i₀ + 1
  swap
  · -- A piece that the restriction drops: every summand on the left is dropped too.
    rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s i₀ j _ _ hs hn (by omega), Preadditive.sum_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk hK' hKK'
        hK'K s _ j (n + 1) hs hn hc, zero_comp]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    by_cases hst : s < t'.val
    · exact comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk hK'
        hKK' hK'K _ _ _ _ _ _ (fun ht' ↦ hc ⟨hst.le.trans ht'.1, by omega⟩) _
    · simp only [hst, ↓reduceDIte, zero_comp]
  by_cases hk0 : k = i₀ + 1
  · -- The piece lands in codimension zero of the closed stratum, where `D₁` vanishes, and the
    -- summands on the left have codimension `i₀ < k`.
    rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s i₀ j _ _ hs hn (by omega), Preadditive.sum_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk hK' hKK'
        hK'K s _ j (n + 1) hs hn 0 (by omega) hc.1, Preadditive.zsmul_comp, Category.assoc,
      stratifiedChainsAlongι_D₁_zero, comp_zero, smul_zero]
    exact Finset.sum_eq_zero fun t' _ ↦
      comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk hK' hKK'
        hK'K _ _ _ _ _ _ (by omega) _
  obtain ⟨i₁, rfl⟩ : ∃ i₁, i₀ = i₁ + k := ⟨i₀ - k, by omega⟩
  exact stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictIicX_of_le L d hK h hk hK' hKK' hK'K
    s i₁ j n hs hn hc.1

private theorem stratifiedChainsAlongRestrictIicX_comm (n : ℕ) :
    (stratifiedChainsAlong L d hK h).d (n + 1 + k) (n + k) ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K n =
      stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K (n + 1) ≫
        (stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t) hK'
          (h.restrictPreimage (IsLowerSet.Iic t))).d (n + 1) n := by
  refine stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rw [HomologicalComplex₂.total_d, HomologicalComplex₂.total_d, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
    stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictIicX,
    stratifiedChainsAlongι_D₂_stratifiedChainsAlongRestrictIicX]

/-- **The restriction of stratified chains along a family to a closed stratum** (Pardon,
Example 6.2.1 and the proof of Proposition 6.2.3, where the family is that of a point). Let
`σ : M → S` be cell-like for `dim` with `S` finite, let `K` be a family with
`M^{≤s} ∩ K u ⊆ K s` for `s < u`, and let `t` be a stratum. The closed stratum
`M^{≤t} = σ ⁻¹' Iic t` is stratified by `(Iic t).restrictPreimage σ`, cell-like for the
restriction of `dim`, with the lines `L.restrictPreimage (Iic t)` and total dimension `dim t`; let
`K'` be a family on it with the same property whose sets meet each closed stratum of `M^{≤t}` in
the same points as those of `K`, such as `s ↦ Subtype.val ⁻¹' K s`. For `k = d - dim t`, this is
the chain map from the stratified chains along `K` to those of `M^{≤t}` along `K'`, extended by
zero along `n ↦ n + k`, so that it lowers degrees by `k`.

On the degree-`j` chains of a stratum `s ≤ t` of codimension `i ≥ k` in `M`, which has
codimension `i - k` in `M^{≤t}`, it is `(-1) ^ (k * j)` times the inverse of
`stratumChainsAlongRestrictPreimageIso`, followed by the inclusion of these chains into those of
`M^{≤t}` (`stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_le`). On the other pieces
it is zero (`stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_not`). For the constant
families `{p}` it is `SymplecticGeometry.stratifiedChainsRestrictIic`
(`SymplecticGeometry.stratifiedChainsAlongRestrictIic_singleton`).

The sign makes the map commute with the parts of the differentials that come from the relative
chains, which carry the sign `(-1) ^ i` in `M` and `(-1) ^ (i - k)` in `M^{≤t}`
(`stratifiedChainsAlongι_D₂`); the stratum maps carry no sign (`stratifiedChainsAlongι_D₁`). The
pieces of the strata not `≤ t` span a subcomplex, since a stratum above one that is not `≤ t` is
not `≤ t` either. Sending a stratum `s ≤ t` of codimension `i < k`, that is `dim s > dim t`, to
zero loses nothing, since its chains along `K` vanish: either its stratum is empty, and then so is
its closed stratum (`TauCeti.IsCellLike.preimage_Iic_eq_empty_iff`) and its chains vanish
(`isZero_stratumChainsAlong`), or it has a point `x`, and `TauCeti.IsCellLike.dim_le_of_le` at `x`
gives `dim s ≤ dim t`. -/
def stratifiedChainsAlongRestrictIic :
    stratifiedChainsAlong L d hK h ⟶
      (stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t) hK'
        (h.restrictPreimage (IsLowerSet.Iic t))).extend (embeddingDownNatAdd k) :=
  ChainComplex.liftExtendDownNatAdd k
    (stratifiedChainsAlongRestrictIicX L d hK h hk hK' hKK' hK'K)
    (stratifiedChainsAlongRestrictIicX_comm L d hK h hk hK' hKK' hK'K)

/-- On the degree-`j` chains of a stratum `s ≤ t` of codimension `i' + k` in `M`, the restriction
along `K` to the closed stratum `M^{≤t}` is `(-1) ^ (k * j)` times the inverse of
`stratumChainsAlongRestrictPreimageIso` followed by the inclusion of the chains of `s`, of
codimension `i'` in `M^{≤t}`, into degree `n` of the stratified chains of `M^{≤t}` along
`K'`. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_le (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (i' : ℕ) (hi : i = i' + k) (hst : s ≤ t) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
        (stratifiedChainsAlongRestrictIic L d hK h hk hK' hKK' hK'K).f (n + k) =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsAlongRestrictPreimageIso σ (IsLowerSet.Iic t) K K' (L.line s)
            ⟨s, hst⟩ (hKK' _) (hK'K _)).inv.f j ≫
          stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t) hK'
            (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega) ≫
          ((stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t) hK'
            (h.restrictPreimage (IsLowerSet.Iic t))).extendXIso (embeddingDownNatAdd k)
              (embeddingDownNatAdd_f k n)).inv) := by
  rw [stratifiedChainsAlongRestrictIic, ChainComplex.liftExtendDownNatAdd_f,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk hK' hKK' hK'K
      s i j n hs hn i' hi hst, Preadditive.zsmul_comp, Category.assoc]

/-- On the chains of a stratum `s` that is not `≤ t`, or of codimension less than `k`, the
restriction along `K` to the closed stratum `M^{≤t}` vanishes. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_not (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i)) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
      (stratifiedChainsAlongRestrictIic L d hK h hk hK' hKK' hK'K).f (n + k) = 0 := by
  rw [stratifiedChainsAlongRestrictIic, ChainComplex.liftExtendDownNatAdd_f,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk hK' hKK'
      hK'K s i j n hs hn hst, zero_comp]

/-- **The restriction to a closed stratum commutes with the maps between families.** Let `K₂` be
a second family on `M` with `M^{≤s} ∩ K₂ s ⊆ K s` for every `s`, and `K₂'` a second family on
`M^{≤t}` whose sets meet each closed stratum of `M^{≤t}` in the same points as those of `K₂`, with
`M^{≤s} ∩ K₂' s ⊆ K' s` for every stratum `s` of `M^{≤t}`. Then the restriction from the chains
along `K` to those along `K'`, followed by the map of `M^{≤t}` from the chains along `K'` to those
along `K₂'` (extended along `n ↦ n + k`), is the map of `M` from the chains along `K` to those
along `K₂` followed by the restriction from the chains along `K₂` to those along `K₂'`. -/
theorem stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom
    {K₂ : S → Set M} (hK₂ : ∀ ⦃s u : S⦄, s < u → σ ⁻¹' Iic s ∩ K₂ u ⊆ K₂ s)
    (hKK₂ : ∀ s, σ ⁻¹' Iic s ∩ K₂ s ⊆ K s) {K₂' : Iic t → Set (σ ⁻¹' Iic t)}
    (hK₂' : ∀ ⦃s u : Iic t⦄, s < u → (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K₂' u ⊆ K₂' s)
    (hKK₂' : ∀ s,
      (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' Iic t → M) ⁻¹' K₂ s ⊆ K₂' s)
    (hK₂'K : ∀ s,
      (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K₂' s ⊆ ((↑) : σ ⁻¹' Iic t → M) ⁻¹' K₂ s)
    (hK'K₂' : ∀ s, (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K₂' s ⊆ K' s) :
    stratifiedChainsAlongRestrictIic L d hK h hk hK' hKK' hK'K ≫
        HomologicalComplex.extendMap
          (stratifiedChainsAlongHom (L.restrictPreimage (Iic t)) (dim t) hK' K₂' hK₂' hK'K₂'
            (h.restrictPreimage (IsLowerSet.Iic t)))
          (embeddingDownNatAdd k) =
      stratifiedChainsAlongHom L d hK K₂ hK₂ hKK₂ h ≫
        stratifiedChainsAlongRestrictIic L d hK₂ h hk hK₂' hKK₂' hK₂'K := by
  rw [stratifiedChainsAlongRestrictIic, stratifiedChainsAlongRestrictIic,
    ChainComplex.liftExtendDownNatAdd_comp_extendMap, ChainComplex.comp_liftExtendDownNatAdd]
  congr 1
  funext n
  refine stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rw [stratifiedChainsAlongι_stratifiedChainsAlongHom_f_assoc]
  by_cases hc : s ≤ t ∧ k ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk hK' hKK'
        hK'K s _ j n hs hn i' rfl hc.1,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le L d hK₂ h hk hK₂' hKK₂' hK₂'K
        s _ j n hs hn i' rfl hc.1,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongHom_f, ← HomologicalComplex.comp_f_assoc,
      ← HomologicalComplex.comp_f_assoc,
      stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv σ (IsLowerSet.Iic t)
        (L.line s) ⟨s, hc.1⟩ (hKK' _) (hK'K _) (hKK₂' _) (hK₂'K _) hKK₂ hK'K₂']
  · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk hK' hKK'
        hK'K s i j n hs hn hc, zero_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK₂ h hk hK₂' hKK₂'
        hK₂'K s i j n hs hn hc, comp_zero]

end Restriction

/-! ### The restriction at a point -/

section PointRestriction

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (L : StratumLines σ dim C) (d : ℤ)
  {K : S → Set M} (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s)
  (h : TauCeti.IsCellLike σ dim) {t : S} (p : σ ⁻¹' Iic t) {k : ℕ} (hk : (k : ℤ) = d - dim t)
  {K' : Iic t → Set (σ ⁻¹' Iic t)}
  (hK' : ∀ ⦃s u : Iic t⦄, s < u → (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K' u ⊆ K' s)
  (hKK' : ∀ s, (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' Iic t → M) ⁻¹' K s ⊆ K' s)
  (hK'K : ∀ s, (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' Iic t → M) ⁻¹' K s)

attribute [local instance] Abelian.hasFiniteBiproducts

include hk

open ComplexShape (embeddingDownNatAdd embeddingDownNatAdd_f)

/-- **The restriction of stratified chains to a closed stratum** (Pardon, Example 6.2.1 and the
proof of Proposition 6.2.3). Let `σ : M → S` be cell-like for `dim` with `S` finite, let `t` be a
stratum, and let `p` be a point of the closed stratum `M^{≤t} = σ ⁻¹' Iic t`, which is stratified
by `(Iic t).restrictPreimage σ`, cell-like for the restriction of `dim`, with the lines
`L.restrictPreimage (Iic t)` and total dimension `dim t`. For `k = d - dim t`, this is the chain
map from the stratified chains of `M` at `p` to those of `M^{≤t}` at `p`, extended by zero along
`n ↦ n + k`, so that it lowers degrees by `k`. It is the restriction along a family,
`SymplecticGeometry.stratifiedChainsAlongRestrictIic`, for the constant family `{p}` of `M` and
the constant family `{p}` of `M^{≤t}`
(`SymplecticGeometry.stratifiedChainsAlongRestrictIic_singleton`).

A stratum `s ≤ t` of codimension `i ≥ k` in `M` has codimension `i - k` in `M^{≤t}`, and on its
degree-`j` chains the map is `(-1) ^ (k * j)` times the inverse of the isomorphism
`stratumChainsRestrictPreimageIso` followed by the inclusion of the chains of `s` into those of
`M^{≤t}` (`stratifiedChainsι_stratifiedChainsRestrictIic_f_of_le`). On the other pieces the map
is zero (`stratifiedChainsι_stratifiedChainsRestrictIic_f_of_not`). -/
def stratifiedChainsRestrictIic :
    stratifiedChains p.val L d h ⟶
      (stratifiedChains p (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t))).extend (embeddingDownNatAdd k) :=
  stratifiedChainsAlongRestrictIic (K := fun _ ↦ {p.val}) L d (fun _ _ _ ↦ inter_subset_right) h
    hk (K' := fun _ ↦ {p}) (fun _ _ _ ↦ inter_subset_right)
    (fun _ ↦ inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).subset)
    (fun _ ↦ inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).superset)

/-- For the constant family `{p.val}` of `M` and the constant family `{p}` of `M^{≤t}`, at a point
`p` of `M^{≤t}`, the restriction along a family to `M^{≤t}` is the restriction at a point,
`SymplecticGeometry.stratifiedChainsRestrictIic`. -/
theorem stratifiedChainsAlongRestrictIic_singleton :
    stratifiedChainsAlongRestrictIic (K := fun _ ↦ {p.val}) L d (fun _ _ _ ↦ inter_subset_right) h
        hk (K' := fun _ ↦ {p}) (fun _ _ _ ↦ inter_subset_right)
        (fun _ ↦ inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).subset)
        (fun _ ↦ inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).superset) =
      stratifiedChainsRestrictIic L d h p hk :=
  (rfl)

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
  rw [← stratifiedChainsAlongRestrictIic_singleton,
    ← stratumChainsAlongRestrictPreimageIso_singleton σ (IsLowerSet.Iic t) (L.line s) ⟨s, hst⟩ p]
  exact stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_le L d _ h hk _ _ _ s i j n hs
    hn i' hi hst

/-- On the chains of a stratum `s` that is not `≤ t`, or of codimension less than `k`, the
restriction to the closed stratum `M^{≤t}` vanishes. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsRestrictIic_f_of_not (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i)) :
    stratifiedChainsι p.val L d h s i j (n + k) hs hn ≫
      (stratifiedChainsRestrictIic L d h p hk).f (n + k) = 0 :=
  stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_not L d _ h hk _ _ _ s i j n hs hn
    hst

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

/-- **The restriction along a family against the restriction at a point** (Pardon, proof of
Proposition 6.2.3). Let `p` be a point of the closed stratum `M^{≤t}` that lies in `K s` for every
stratum `s ≥ σ p`. The restriction from the chains along `K` to those of `M^{≤t}` along `K'`,
followed by the map of `M^{≤t}` from the chains along `K'` to the chains at `p` (extended along
`n ↦ n + k`), is the map of `M` from the chains along `K` to the chains at `p` followed by the
restriction `SymplecticGeometry.stratifiedChainsRestrictIic` at `p`. -/
theorem stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom_singleton
    (hKp : ∀ s, σ ⁻¹' Iic s ∩ {p.val} ⊆ K s) :
    stratifiedChainsAlongRestrictIic L d hK h hk hK' hKK' hK'K ≫
        HomologicalComplex.extendMap
          (stratifiedChainsAlongHom (L.restrictPreimage (Iic t)) (dim t) hK' (fun _ ↦ {p})
            (fun _ _ _ ↦ inter_subset_right)
            (fun s _ ⟨hx, hxp⟩ ↦ hKK' s ⟨hx, hKp s ⟨hx, congrArg Subtype.val hxp⟩⟩)
            (h.restrictPreimage (IsLowerSet.Iic t)))
          (embeddingDownNatAdd k) =
      stratifiedChainsAlongHom L d hK (fun _ ↦ {p.val}) (fun _ _ _ ↦ inter_subset_right) hKp h ≫
        stratifiedChainsRestrictIic L d h p hk := by
  rw [← stratifiedChainsAlongRestrictIic_singleton]
  exact stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom L d hK h hk hK'
    hKK' hK'K _ hKp _ _ _ _

end PointRestriction

end SymplecticGeometry

end
