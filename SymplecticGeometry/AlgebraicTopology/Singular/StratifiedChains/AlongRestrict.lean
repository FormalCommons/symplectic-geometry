/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Along
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedRestrict
import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd
import SymplecticGeometry.Algebra.Homology.TotalComplex.Biproduct

/-!
# Stratified chains along a family, restricted to a closed stratum

Let `σ : M → S` be a cell-like stratification by a finite poset with dimension function `dim`,
and let `K : S → Set M` be a family of sets with `M^{≤s} ∩ K t ⊆ K s` for `s < t`, so that the
stratified chains along `K` (`SymplecticGeometry.stratifiedChainsAlong`) are defined. This file
restricts them to the closed stratum `M^{≤t} = σ ⁻¹' Iic t` of a stratum `t`, which is
stratified by `(Iic t).restrictPreimage σ`, with the lines `L.restrictPreimage (Iic t)`, and
carries the family `s ↦ Subtype.val ⁻¹' K s`. It extends the restriction
`SymplecticGeometry.stratifiedChainsRestrictIic` of `StratifiedRestrict.lean` at a point `p` from
the constant family `{p}` to any family, and its construction and proofs follow those of that
file, with the pairs `(M^{≤s}, M^{≤s} \ {p})` replaced by the pairs `(M^{≤s}, M^{≤s} \ K s)`.

* `SymplecticGeometry.restrictPreimage_Iic_inter_preimage_val_subset_of_lt`: the family
  `s ↦ Subtype.val ⁻¹' K s` on `σ ⁻¹' T` satisfies the hypothesis of the stratified chains along
  a family when `K` does, by `Set.restrictPreimage_Iic_inter_preimage_val_subset`.
* `SymplecticGeometry.stratumPairAlongRestrictPreimageIso`: for a lower set `T` and `s ∈ T`, the
  pair of the closed stratum of `s` in `σ ⁻¹' T` and its complement of `Subtype.val ⁻¹' K s` is
  homeomorphic to the pair `(M^{≤s}, M^{≤s} \ K s)`. It commutes with the inclusions of pairs
  along two families (`stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap`), and
  with those into the pairs at a point
  (`stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap_singleton`).
* `SymplecticGeometry.stratumChainsAlongRestrictPreimageIso`: the induced isomorphism of relative
  chains. Its inverse commutes with the stratum maps
  (`stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv`), with the maps
  `SymplecticGeometry.stratumChainsAlongHom` between two families
  (`stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv`), and, for the maps to
  the chains at a point, with `SymplecticGeometry.stratumChainsRestrictPreimageIso`
  (`stratumChainsAlongHom_comp_stratumChainsRestrictPreimageIso_inv`).
* `SymplecticGeometry.stratifiedChainsAlongRestrictIic`: for `k = d - dim t`, the chain map from
  the stratified chains along `K` to those of `M^{≤t}` along `s ↦ Subtype.val ⁻¹' K s`, of total
  dimension `dim t`, extended by zero along Tau Ceti's `ComplexShape.embeddingDownNatAdd k`. On
  the chains of a stratum `s ≤ t` of codimension `i ≥ k` in degree `j` it is `(-1) ^ (k * j)`
  times the inverse of `SymplecticGeometry.stratumChainsAlongRestrictPreimageIso`, and it is zero
  on the other pieces (`stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_le`,
  `stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_not`).
* `SymplecticGeometry.stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom`:
  the restriction commutes with the chain maps `SymplecticGeometry.stratifiedChainsAlongHom`
  between two families `K` and `K'`.
* `stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom_singleton`:
  for a point `p` of `M^{≤t}` that lies in every `K s` with `σ p ≤ s`, the restriction along `K`
  followed by the map of `M^{≤t}` to its chains at `p` is the map of `M` to its chains at `p`
  followed by `SymplecticGeometry.stratifiedChainsRestrictIic`. For the family of a collar
  segment, `SymplecticGeometry.CollarChartData.segmentFamily`, its hypothesis is
  `SymplecticGeometry.CollarChartData.inter_singleton_subset_segmentFamily`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and the proof of
  Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace Set

variable {S : Type*} [Preorder S] {M : Type*} {σ : M → S}

/-- If the closed stratum `σ ⁻¹' Iic s` of a point `s` of `T` meets `B` only in `A`, then the
closed stratum of `s` for `T.restrictPreimage σ` meets `Subtype.val ⁻¹' B` only in
`Subtype.val ⁻¹' A`. -/
theorem restrictPreimage_Iic_inter_preimage_val_subset {T : Set S} {A B : Set M} {s : T}
    (h : σ ⁻¹' Iic (s : S) ∩ B ⊆ A) :
    T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' B ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' A :=
  fun _ hx ↦ h ⟨hx.1, hx.2⟩

/-- If the closed stratum `σ ⁻¹' Iic s` of a point `s` of `T` meets `{p}` only in `A`, for a point
`p` of `σ ⁻¹' T`, then the closed stratum of `s` for `T.restrictPreimage σ` meets `{p}` only in
`Subtype.val ⁻¹' A`. -/
theorem restrictPreimage_Iic_inter_singleton_subset {T : Set S} {A : Set M} (p : σ ⁻¹' T)
    {s : T} (h : σ ⁻¹' Iic (s : S) ∩ {p.val} ⊆ A) :
    T.restrictPreimage σ ⁻¹' Iic s ∩ {p} ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' A :=
  fun _ hx ↦ h ⟨hx.1, congrArg Subtype.val hx.2⟩

end Set

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} {σ : M → S}

/-- For a family `K` with `M^{≤s} ∩ K t ⊆ K s` whenever `s < t`, the family
`s ↦ Subtype.val ⁻¹' K s` on `σ ⁻¹' T`, stratified by `T.restrictPreimage σ`, has the same
property. -/
theorem restrictPreimage_Iic_inter_preimage_val_subset_of_lt {T : Set S}
    {K : S → Set M} (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s) ⦃s t : T⦄
    (hst : s < t) :
    T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K t ⊆
      ((↑) : σ ⁻¹' T → M) ⁻¹' K s :=
  restrictPreimage_Iic_inter_preimage_val_subset (hK hst)

variable [TopologicalSpace M]

section LowerSet

variable (σ) {T : Set S} (hT : IsLowerSet T) (K : S → Set M)

section Pairs

include hT in
/-- For a lower set `T`, a family `K` and `s ∈ T`, the isomorphism of the pair of the closed
stratum of `s` in `σ ⁻¹' T` and its complement of `Subtype.val ⁻¹' K s` with the pair
`(M^{≤s}, M^{≤s} \ K s)`, given by the inclusion of `σ ⁻¹' T` into `M`. -/
def stratumPairAlongRestrictPreimageIso (s : T) :
    stratumPairAlong (T.restrictPreimage σ) (fun s : T ↦ ((↑) : σ ⁻¹' T → M) ⁻¹' K s) s ≅
      stratumPairAlong σ K s where
  hom := TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨x.val.val, mem_preimage.1 ((preimage_restrictPreimage_Iic T s).subset x.property)⟩,
      by fun_prop⟩
    fun _ hx ↦ ⟨Subtype.property _, hx.2⟩
  inv := TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨⟨x.val, preimage_mono (hT.Iic_subset s.property) x.property⟩,
      (preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property)⟩, by fun_prop⟩
    fun _ hx ↦ ⟨Subtype.property _, hx.2⟩
  hom_inv_id := (TopPair.ofInclusionMap_comp ..).symm.trans TopPair.ofInclusionMap_id
  inv_hom_id := (TopPair.ofInclusionMap_comp ..).symm.trans TopPair.ofInclusionMap_id

/-- The map of ambient spaces of `SymplecticGeometry.stratumPairAlongRestrictPreimageIso` is the
inclusion of `σ ⁻¹' T` into `M`, on the closed stratum of `s`. -/
@[simp]
theorem stratumPairAlongRestrictPreimageIso_hom_fst (s : T) :
    TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K s).hom =
      TopCat.ofHom
        ⟨fun x ↦ ⟨x.val.val,
          mem_preimage.1 ((preimage_restrictPreimage_Iic T s).subset x.property)⟩, by fun_prop⟩ :=
  TopPair.ofInclusionMap_fst _ _

/-- The isomorphism of pairs along a family commutes with the inclusions of pairs along two
families `K` and `K'`. -/
@[reassoc]
theorem stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap (K' : S → Set M)
    {s t : T} (hst : s ≤ t) (hK : σ ⁻¹' Iic (s : S) ∩ K' t ⊆ K s) :
    (stratumPairAlongRestrictPreimageIso σ hT K s).hom ≫
        stratumPairAlongMap K K' (Subtype.coe_le_coe.2 hst) hK =
      stratumPairAlongMap (fun s : T ↦ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)
          (fun s : T ↦ ((↑) : σ ⁻¹' T → M) ⁻¹' K' s) hst
          (restrictPreimage_Iic_inter_preimage_val_subset hK) ≫
        (stratumPairAlongRestrictPreimageIso σ hT K' t).hom := by
  rw [stratumPairAlongMap_def, stratumPairAlongMap_def]
  exact TopPair.ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ fun _ ↦ rfl

/-- For a point `p` of `σ ⁻¹' T` that lies in `K s`, the isomorphism of pairs along `K`, followed
by the inclusion into the pair `(M^{≤s}, M^{≤s} \ {p})`, is the inclusion into the pair of the
closed stratum of `s` in `σ ⁻¹' T` and its complement of `p`, followed by
`SymplecticGeometry.stratumPairRestrictPreimageIso`. -/
@[reassoc]
theorem stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap_singleton
    (p : σ ⁻¹' T) (s : T) (hK : σ ⁻¹' Iic (s : S) ∩ (fun _ : S ↦ ({p.val} : Set M)) s ⊆ K s) :
    (stratumPairAlongRestrictPreimageIso σ hT K s).hom ≫ stratumPairAlongMap K _ le_rfl hK =
      stratumPairAlongMap (fun s : T ↦ ((↑) : σ ⁻¹' T → M) ⁻¹' K s) (fun _ ↦ {p}) le_rfl
          (restrictPreimage_Iic_inter_singleton_subset p hK) ≫
        (stratumPairRestrictPreimageIso hT p s).hom :=
  TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, stratumPairAlongMap_fst,
      stratumPairAlongMap_fst, stratumPairAlongRestrictPreimageIso_hom_fst,
      stratumPairRestrictPreimageIso_hom_fst]
    rfl)

end Pairs

section Chains

variable [HasCoproducts.{w} C] [Preadditive C]

/-- For a lower set `T`, a family `K` and `s ∈ T`, the isomorphism of the relative chains, with
coefficients in `R`, of the closed stratum of `s` in `σ ⁻¹' T` relative to the complement of
`Subtype.val ⁻¹' K s` with those of `(M^{≤s}, M^{≤s} \ K s)`, induced by the isomorphism of pairs
`SymplecticGeometry.stratumPairAlongRestrictPreimageIso`. -/
def stratumChainsAlongRestrictPreimageIso (R : C) (s : T) :
    stratumChainsAlong C (T.restrictPreimage σ) (fun s : T ↦ ((↑) : σ ⁻¹' T → M) ⁻¹' K s) R s ≅
      stratumChainsAlong C σ K R s :=
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso
    (stratumPairAlongRestrictPreimageIso σ hT K s)

theorem stratumChainsAlongRestrictPreimageIso_hom (R : C) (s : T) :
    (stratumChainsAlongRestrictPreimageIso σ hT K R s).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairAlongRestrictPreimageIso σ hT K s).hom :=
  (rfl)

theorem stratumChainsAlongRestrictPreimageIso_inv (R : C) (s : T) :
    (stratumChainsAlongRestrictPreimageIso σ hT K R s).inv =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairAlongRestrictPreimageIso σ hT K s).inv :=
  (rfl)

variable {K}

/-- The inverses of the isomorphisms of chains along `K` commute with the stratum maps along `K`
of `L` and of the restricted lines `L.restrictPreimage T`. -/
@[reassoc]
theorem stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv
    (L : StratumLines σ dim C) {s t : T} (hst : s < t) (hdim : dim t = dim s + 1)
    (hK : σ ⁻¹' Iic (s : S) ∩ K t ⊆ K s) :
    stratumChainsAlongMap L (Subtype.coe_lt_coe.2 hst) hdim hK ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K (L.line t) t).inv =
      (stratumChainsAlongRestrictPreimageIso σ hT K (L.line s) s).inv ≫
        stratumChainsAlongMap (L.restrictPreimage T) hst hdim
          (restrictPreimage_Iic_inter_preimage_val_subset hK) := by
  rw [← cancel_epi (stratumChainsAlongRestrictPreimageIso σ hT K (L.line s) s).hom,
    Iso.hom_inv_id_assoc]
  simp only [stratumChainsAlongMap_def, stratumChainsAlongToPair_def,
    stratumChainsAlongRestrictPreimageIso_hom, stratumChainsAlongRestrictPreimageIso_inv,
    Category.assoc]
  rw [NatTrans.naturality_assoc, ← Functor.map_comp, ← Functor.map_comp,
    stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap_assoc σ hT K K hst.le hK,
    Iso.hom_inv_id, Category.comp_id]

/-- The inverses of the isomorphisms of chains along `K` and `K'` commute with the maps
`SymplecticGeometry.stratumChainsAlongHom` from the chains along `K` to those along `K'`, in `M`
and in `σ ⁻¹' T`. -/
@[reassoc]
theorem stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv (K' : S → Set M)
    (hKK' : ∀ s, σ ⁻¹' Iic s ∩ K' s ⊆ K s) (R : C) (s : T) :
    stratumChainsAlongHom σ K K' hKK' R s ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K' R s).inv =
      (stratumChainsAlongRestrictPreimageIso σ hT K R s).inv ≫
        stratumChainsAlongHom (T.restrictPreimage σ) (fun s : T ↦ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)
          (fun s : T ↦ ((↑) : σ ⁻¹' T → M) ⁻¹' K' s)
          (fun s ↦ restrictPreimage_Iic_inter_preimage_val_subset (hKK' s)) R s := by
  rw [← cancel_epi (stratumChainsAlongRestrictPreimageIso σ hT K R s).hom, Iso.hom_inv_id_assoc,
    stratumChainsAlongHom_def, stratumChainsAlongHom_def, stratumChainsAlongRestrictPreimageIso_hom,
    stratumChainsAlongRestrictPreimageIso_inv, ← Functor.map_comp, ← Functor.map_comp,
    stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap_assoc σ hT K K' le_rfl,
    Iso.hom_inv_id, Category.comp_id]

/-- For a point `p` of `σ ⁻¹' T` that lies in `K s`, the map from the chains of `s` along `K` to
its chains at `p`, followed by the inverse of `SymplecticGeometry.stratumChainsRestrictPreimageIso`,
is the inverse of `SymplecticGeometry.stratumChainsAlongRestrictPreimageIso` followed by the map
from the chains along `Subtype.val ⁻¹' K` to the chains at `p` in `σ ⁻¹' T`. -/
@[reassoc]
theorem stratumChainsAlongHom_comp_stratumChainsRestrictPreimageIso_inv (p : σ ⁻¹' T)
    (hKp : ∀ s, σ ⁻¹' Iic s ∩ (fun _ : S ↦ ({p.val} : Set M)) s ⊆ K s) (R : C) (s : T) :
    stratumChainsAlongHom σ K _ hKp R s ≫ (stratumChainsRestrictPreimageIso hT p R s).inv =
      (stratumChainsAlongRestrictPreimageIso σ hT K R s).inv ≫
        stratumChainsAlongHom (T.restrictPreimage σ) (fun s : T ↦ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)
          (fun _ ↦ {p}) (fun s ↦ restrictPreimage_Iic_inter_singleton_subset p (hKp s)) R s := by
  rw [← cancel_epi (stratumChainsAlongRestrictPreimageIso σ hT K R s).hom, Iso.hom_inv_id_assoc,
    stratumChainsAlongHom_def, stratumChainsAlongHom_def, stratumChainsAlongRestrictPreimageIso_hom,
    stratumChainsRestrictPreimageIso_inv, ← Functor.map_comp, ← Functor.map_comp,
    stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap_singleton_assoc σ hT K p s,
    Iso.hom_inv_id, Category.comp_id]

end Chains

end LowerSet

/-! ### The restriction to a closed stratum -/

section Restriction

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (L : StratumLines σ dim C) (d : ℤ)
  {K : S → Set M} (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s)
  (h : TauCeti.IsCellLike σ dim) {t : S} {k : ℕ} (hk : (k : ℤ) = d - dim t)

attribute [local instance] Abelian.hasFiniteBiproducts

include hk

open ComplexShape (embeddingDownNatAdd embeddingDownNatAdd_f)

open scoped Classical in
/-- The degreewise restriction map along `K`, from degree `n + k` of the stratified chains along
`K` to degree `n` of those of the closed stratum along `Subtype.val ⁻¹' K`. -/
private def stratifiedChainsAlongRestrictIicX (n : ℕ) :
    (stratifiedChainsAlong L d hK h).X (n + k) ⟶
      (stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t)
        (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
        (h.restrictPreimage (IsLowerSet.Iic t))).X n :=
  (stratifiedChainsAlongDoubleComplex L d hK h).totalDescOfIsoBiproduct _
    (stratifiedChainsAlongDoubleComplexXIso L d hK h) fun i j hij s ↦
      if hs : s.val ≤ t ∧ k ≤ i then
        ((-1 : ℤ) ^ (k * j)) •
          ((stratumChainsAlongRestrictPreimageIso σ (IsLowerSet.Iic t) K (L.line s.val)
              ⟨s.val, hs.1⟩).inv.f j ≫
            stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
              (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
              (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s.val, hs.1⟩ (i - k) j n
              (by have := s.property; push_cast [Nat.cast_sub hs.2] at *; omega)
              (by simp at hij; omega))
      else 0

open scoped Classical in
private theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk n =
      if hst : s ≤ t ∧ k ≤ i then
        ((-1 : ℤ) ^ (k * j)) •
          ((stratumChainsAlongRestrictPreimageIso σ (IsLowerSet.Iic t) K (L.line s)
              ⟨s, hst.1⟩).inv.f j ≫
            stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
              (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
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
        stratifiedChainsAlongRestrictIicX L d hK h hk n =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsAlongRestrictPreimageIso σ (IsLowerSet.Iic t) K (L.line s)
            ⟨s, hst⟩).inv.f j ≫
          stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
            (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega)) := by
  subst hi
  rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX]
  simp only [hst, show k ≤ i' + k by omega, and_self, ↓reduceDIte, Nat.add_sub_cancel]

@[reassoc]
private theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i)) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
      stratifiedChainsAlongRestrictIicX L d hK h hk n = 0 := by
  rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX]
  simp only [hst, ↓reduceDIte]

private theorem stratifiedChainsAlongι_D₂_stratifiedChainsAlongRestrictIicX (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + 1 + k) :
    stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₂ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictIicX L d hK h hk n =
      stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage (Iic t)) (dim t)
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
            (h.restrictPreimage (IsLowerSet.Iic t))).D₂ (ComplexShape.down ℕ) (n + 1) n := by
  by_cases hc : s ≤ t ∧ k ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk s _ j
      (n + 1) hs hn i' rfl hc.1, Preadditive.zsmul_comp, Category.assoc]
    rcases j with _ | j
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂_zero, zero_comp,
        stratifiedChainsAlongι_D₂_zero, comp_zero, smul_zero]
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le L d hK h hk s _ j n hs _ i'
          rfl hc.1,
        stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega), Preadditive.comp_zsmul,
        Preadditive.comp_zsmul, smul_smul, smul_smul, ← HomologicalComplex.Hom.comm_assoc]
      congr 1
      ring
  · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk s i j
      (n + 1) hs hn hc, zero_comp]
    rcases j with _ | j
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂_zero, zero_comp]
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk s i j n hs _
          hc, comp_zero, smul_zero]

private theorem comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not {X : C}
    (s : S) (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i))
    (f : X ⟶ (stratumChainsAlong C σ K (L.line s) s).X j) :
    (f ≫ stratifiedChainsAlongι L d hK h s i j (n + k) hs hn) ≫
      stratifiedChainsAlongRestrictIicX L d hK h hk n = 0 := by
  rw [Category.assoc, stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk
    _ _ _ _ _ _ hst, comp_zero]

private theorem stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictIicX_of_le (s : S)
    (i₁ j n : ℕ) (hs : dim s = d - ↑(i₁ + k + 1)) (hn : i₁ + k + 1 + j = n + 1 + k)
    (hst : s ≤ t) :
    stratifiedChainsAlongι L d hK h s (i₁ + k + 1) j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₁ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictIicX L d hK h hk n =
      stratifiedChainsAlongι L d hK h s (i₁ + k + 1) j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage (Iic t)) (dim t)
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
            (h.restrictPreimage (IsLowerSet.Iic t))).D₁ (ComplexShape.down ℕ) (n + 1) n := by
  classical
  have := Fintype.ofFinite S
  rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s (i₁ + k) j _ _ hs hn (by omega),
    Preadditive.sum_comp,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk s _ j (n + 1)
      hs hn (i₁ + 1) (by omega) hst, Preadditive.zsmul_comp, Category.assoc,
    stratifiedChainsAlongι_D₁ _ _ _ _ _ _ _ _ _ _ _ (by omega),
    Preadditive.comp_sum, Finset.smul_sum]
  refine Eq.symm (Fintype.sum_of_injective
    (fun x ↦ ⟨x.val.val, by have := x.property; push_cast at *; omega⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val hab |>.trans rfl))) _ _ ?_
    fun x ↦ ?_)
  · -- The summand of a stratum above `s` that is not in the closed stratum vanishes.
    intro t' ht'
    by_cases hst' : s < t'.val
    · refine comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk _ _
        _ _ _ _ (fun htt ↦ ht' ⟨⟨⟨t'.val, htt.1⟩, ?_⟩, rfl⟩) _
      have := t'.property
      push_cast at *
      omega
    · simp only [hst', ↓reduceDIte, zero_comp]
  -- Each summand of a stratum of the closed stratum is the corresponding summand there.
  by_cases hsx : s < x.val.val
  · have hsx' : (⟨s, hst⟩ : Iic t) < x.val := hsx
    simp only [hsx, hsx', ↓reduceDIte]
    rw [Category.assoc, stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le L d hK h hk
      _ (i₁ + k) j n _ _ i₁ rfl x.val.property, Preadditive.comp_zsmul,
      ← HomologicalComplex.comp_f_assoc,
      ← stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv _ _ _ hsx',
      HomologicalComplex.comp_f, Category.assoc]
  · have hsx' : ¬(⟨s, hst⟩ : Iic t) < x.val := hsx
    simp only [hsx, hsx', ↓reduceDIte, zero_comp, comp_zero, smul_zero]

private theorem stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictIicX (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + 1 + k) :
    stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₁ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictIicX L d hK h hk n =
      stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage (Iic t)) (dim t)
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
            (h.restrictPreimage (IsLowerSet.Iic t))).D₁ (ComplexShape.down ℕ) (n + 1) n := by
  classical
  have := Fintype.ofFinite S
  rcases i with _ | i₀
  · -- In codimension zero both sides vanish, since `D₁` vanishes there.
    rw [← Category.assoc, stratifiedChainsAlongι_D₁_zero, zero_comp]
    by_cases hc : s ≤ t ∧ k ≤ 0
    · obtain rfl : k = 0 := by omega
      rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk s 0 j
        (n + 1) hs hn 0 rfl hc.1, Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_D₁_zero, comp_zero, smul_zero]
    · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk s 0 j
        (n + 1) hs hn hc, zero_comp]
  by_cases hc : s ≤ t ∧ k ≤ i₀ + 1
  swap
  · -- A piece that the restriction drops: every summand on the left is dropped too.
    rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s i₀ j _ _ hs hn (by omega), Preadditive.sum_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk s _ j
        (n + 1) hs hn hc, zero_comp]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    by_cases hst : s < t'.val
    · exact comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk _ _ _
        _ _ _ (fun ht' ↦ hc ⟨hst.le.trans ht'.1, by omega⟩) _
    · simp only [hst, ↓reduceDIte, zero_comp]
  by_cases hk0 : k = i₀ + 1
  · -- The piece lands in codimension zero of the closed stratum, where `D₁` vanishes, and the
    -- summands on the left have codimension `i₀ < k`.
    rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s i₀ j _ _ hs hn (by omega), Preadditive.sum_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk s _ j
        (n + 1) hs hn 0 (by omega) hc.1, Preadditive.zsmul_comp, Category.assoc,
      stratifiedChainsAlongι_D₁_zero, comp_zero, smul_zero]
    exact Finset.sum_eq_zero fun t' _ ↦
      comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK h hk _ _ _ _ _ _
        (by omega) _
  obtain ⟨i₁, rfl⟩ : ∃ i₁, i₀ = i₁ + k := ⟨i₀ - k, by omega⟩
  exact stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictIicX_of_le L d hK h hk s i₁ j n hs
    hn hc.1

private theorem stratifiedChainsAlongRestrictIicX_comm (n : ℕ) :
    (stratifiedChainsAlong L d hK h).d (n + 1 + k) (n + k) ≫
        stratifiedChainsAlongRestrictIicX L d hK h hk n =
      stratifiedChainsAlongRestrictIicX L d hK h hk (n + 1) ≫
        (stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t)
          (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
          (h.restrictPreimage (IsLowerSet.Iic t))).d (n + 1) n := by
  refine stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rw [HomologicalComplex₂.total_d, HomologicalComplex₂.total_d, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
    stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictIicX,
    stratifiedChainsAlongι_D₂_stratifiedChainsAlongRestrictIicX]

/-- **The restriction of stratified chains along a family to a closed stratum** (Pardon,
Example 6.2.1 and the proof of Proposition 6.2.3, where the family is that of a point). Let
`σ : M → S` be cell-like for `dim` with `S` finite, let `K` be a family with
`M^{≤s} ∩ K t' ⊆ K s` for `s < t'`, and let `t` be a stratum. The closed stratum
`M^{≤t} = σ ⁻¹' Iic t` is stratified by `(Iic t).restrictPreimage σ`, cell-like for the
restriction of `dim`, with the lines `L.restrictPreimage (Iic t)`, total dimension `dim t` and the
family `s ↦ Subtype.val ⁻¹' K s`. For `k = d - dim t`, this is the chain map from the stratified
chains along `K` to those of `M^{≤t}`, extended by zero along `n ↦ n + k`, so that it lowers
degrees by `k`.

On the degree-`j` chains of a stratum `s ≤ t` of codimension `i ≥ k` in `M`, which has
codimension `i - k` in `M^{≤t}`, it is `(-1) ^ (k * j)` times the inverse of
`stratumChainsAlongRestrictPreimageIso`, followed by the inclusion of these chains into those of
`M^{≤t}` (`stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_le`). On the other pieces
it is zero (`stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_not`). For the constant
family `{p}` these are the formulas of `SymplecticGeometry.stratifiedChainsRestrictIic`. -/
def stratifiedChainsAlongRestrictIic :
    stratifiedChainsAlong L d hK h ⟶
      (stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t)
        (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
        (h.restrictPreimage (IsLowerSet.Iic t))).extend (embeddingDownNatAdd k) :=
  ChainComplex.liftExtendDownNatAdd k (stratifiedChainsAlongRestrictIicX L d hK h hk)
    (stratifiedChainsAlongRestrictIicX_comm L d hK h hk)

/-- On the degree-`j` chains of a stratum `s ≤ t` of codimension `i' + k` in `M`, the restriction
along `K` to the closed stratum `M^{≤t}` is `(-1) ^ (k * j)` times the inverse of
`stratumChainsAlongRestrictPreimageIso` followed by the inclusion of the chains of `s`, of
codimension `i'` in `M^{≤t}`, into degree `n` of the stratified chains of `M^{≤t}` along
`Subtype.val ⁻¹' K`. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_le (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (i' : ℕ) (hi : i = i' + k) (hst : s ≤ t) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
        (stratifiedChainsAlongRestrictIic L d hK h hk).f (n + k) =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsAlongRestrictPreimageIso σ (IsLowerSet.Iic t) K (L.line s)
            ⟨s, hst⟩).inv.f j ≫
          stratifiedChainsAlongι (L.restrictPreimage (Iic t)) (dim t)
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
            (h.restrictPreimage (IsLowerSet.Iic t)) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega) ≫
          ((stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t)
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK)
            (h.restrictPreimage (IsLowerSet.Iic t))).extendXIso (embeddingDownNatAdd k)
              (embeddingDownNatAdd_f k n)).inv) := by
  rw [stratifiedChainsAlongRestrictIic, ChainComplex.liftExtendDownNatAdd_f,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk s i j n hs hn
      i' hi hst, Preadditive.zsmul_comp, Category.assoc]

/-- On the chains of a stratum `s` that is not `≤ t`, or of codimension less than `k`, the
restriction along `K` to the closed stratum `M^{≤t}` vanishes. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictIic_f_of_not (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ≤ t ∧ k ≤ i)) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
      (stratifiedChainsAlongRestrictIic L d hK h hk).f (n + k) = 0 := by
  rw [stratifiedChainsAlongRestrictIic, ChainComplex.liftExtendDownNatAdd_f,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk s i j n hs
      hn hst, zero_comp]

/-- **The restriction to a closed stratum commutes with the maps between families.** For families
`K` and `K'` with `M^{≤s} ∩ K' s ⊆ K s` for every `s`, the restriction along `K` to `M^{≤t}`
followed by the map of `M^{≤t}` from the chains along `Subtype.val ⁻¹' K` to those along
`Subtype.val ⁻¹' K'` (extended along `n ↦ n + k`) is the map of `M` from the chains along `K` to
those along `K'` followed by the restriction along `K'`. -/
theorem stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom
    {K' : S → Set M} (hK' : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K' t ⊆ K' s)
    (hKK' : ∀ s, σ ⁻¹' Iic s ∩ K' s ⊆ K s) :
    stratifiedChainsAlongRestrictIic L d hK h hk ≫
        HomologicalComplex.extendMap
          (stratifiedChainsAlongHom (L.restrictPreimage (Iic t)) (dim t)
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK) _
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK')
            (fun s ↦ restrictPreimage_Iic_inter_preimage_val_subset (hKK' s))
            (h.restrictPreimage (IsLowerSet.Iic t)))
          (embeddingDownNatAdd k) =
      stratifiedChainsAlongHom L d hK K' hK' hKK' h ≫
        stratifiedChainsAlongRestrictIic L d hK' h hk := by
  rw [stratifiedChainsAlongRestrictIic, stratifiedChainsAlongRestrictIic,
    ChainComplex.liftExtendDownNatAdd_comp_extendMap, ChainComplex.comp_liftExtendDownNatAdd]
  congr 1
  funext n
  refine stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rw [stratifiedChainsAlongι_stratifiedChainsAlongHom_f_assoc]
  by_cases hc : s ≤ t ∧ k ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk s _ j n
        hs hn i' rfl hc.1,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le L d hK' h hk s _ j n
        hs hn i' rfl hc.1,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongHom_f, ← HomologicalComplex.comp_f_assoc,
      ← HomologicalComplex.comp_f_assoc,
      stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv σ (IsLowerSet.Iic t) K'
        hKK' (L.line s) ⟨s, hc.1⟩]
  · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk s i j n
        hs hn hc, zero_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not L d hK' h hk s i j n hs hn
        hc, comp_zero]

/-- **The restriction along a family against the restriction at a point** (Pardon, proof of
Proposition 6.2.3). Let `p` be a point of the closed stratum `M^{≤t}` that lies in `K s` for every
stratum `s ≥ σ p`. The restriction along `K` to `M^{≤t}`, followed by the map of `M^{≤t}` from the
chains along `Subtype.val ⁻¹' K` to the chains at `p` (extended along `n ↦ n + k`), is the map of
`M` from the chains along `K` to the chains at `p` followed by the restriction
`SymplecticGeometry.stratifiedChainsRestrictIic` at `p`. -/
theorem stratifiedChainsAlongRestrictIic_comp_extendMap_stratifiedChainsAlongHom_singleton
    (p : σ ⁻¹' Iic t) (hKp : ∀ s, σ ⁻¹' Iic s ∩ (fun _ : S ↦ ({p.val} : Set M)) s ⊆ K s) :
    stratifiedChainsAlongRestrictIic L d hK h hk ≫
        HomologicalComplex.extendMap
          (stratifiedChainsAlongHom (L.restrictPreimage (Iic t)) (dim t)
            (restrictPreimage_Iic_inter_preimage_val_subset_of_lt hK) (fun _ ↦ {p})
            (fun _ _ _ ↦ inter_subset_right)
            (fun s ↦ restrictPreimage_Iic_inter_singleton_subset p (hKp s))
            (h.restrictPreimage (IsLowerSet.Iic t)))
          (embeddingDownNatAdd k) =
      stratifiedChainsAlongHom L d hK _ (fun _ _ _ ↦ inter_subset_right) hKp h ≫
        stratifiedChainsRestrictIic L d h p hk := by
  rw [stratifiedChainsAlongRestrictIic, ChainComplex.liftExtendDownNatAdd_comp_extendMap]
  refine (ChainComplex.eq_liftExtendDownNatAdd _ _ _ fun n ↦ ?_).symm
  refine stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rw [HomologicalComplex.comp_f, Category.assoc,
    stratifiedChainsAlongι_stratifiedChainsAlongHom_f_assoc]
  by_cases hc : s ≤ t ∧ k ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_le_assoc L d hK h hk s _ j n
        hs hn i' rfl hc.1]
    rw [stratifiedChainsι_stratifiedChainsRestrictIic_f_of_le_assoc L d h p hk s _ j n hs hn i' rfl
      hc.1]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, stratifiedChainsAlongι_stratifiedChainsAlongHom_f]
    rw [      ← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f_assoc,
      stratumChainsAlongHom_comp_stratumChainsRestrictPreimageIso_inv σ (IsLowerSet.Iic t) p hKp
        (L.line s) ⟨s, hc.1⟩]
  · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictIicX_of_not_assoc L d hK h hk s i j n
        hs hn hc, zero_comp]
    rw [stratifiedChainsι_stratifiedChainsRestrictIic_f_of_not_assoc L d h p hk s i j n hs hn hc]
    rw [zero_comp, comp_zero]

end Restriction

end SymplecticGeometry

end
