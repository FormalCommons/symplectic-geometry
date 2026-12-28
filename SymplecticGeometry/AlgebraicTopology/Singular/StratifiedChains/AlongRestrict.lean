/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Along
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedRestrict
public import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd.FromTauCeti
import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd
import SymplecticGeometry.Algebra.Homology.TotalComplex.Biproduct

/-!
# Stratified chains along a family, restricted to a lower set of strata

Let `σ : M → S` be a cell-like stratification by a finite poset with dimension function `dim`,
and let `K : S → Set M` be a family of sets with `M^{≤s} ∩ K u ⊆ K s` for `s < u`, so that the
stratified chains along `K` (`SymplecticGeometry.stratifiedChainsAlong`) are defined. This file
restricts them to the union `σ ⁻¹' T` of the strata in a lower set `T` of strata, which is
stratified by `T.restrictPreimage σ`, cell-like by `TauCeti.IsCellLike.restrictPreimage`, with the
lines `L.restrictPreimage T`, and to which we give a total dimension `d'` of our choice, with
`d = d' + k` for a natural number `k`. On `σ ⁻¹' T` it takes any family `K'` with the same
property that agrees with `K` on the closed strata: `M^{≤s} ∩ K s` and `M^{≤s} ∩ K' s` are the
same subset of `σ ⁻¹' T` for `s ∈ T`. Two choices are the preimage family
`s ↦ Subtype.val ⁻¹' K s`, and, for the constant family `{p}` with `p` in `σ ⁻¹' T`, the constant
family `{p}` of `σ ⁻¹' T`. The latter case is the restriction at a point of Pardon's
construction, `SymplecticGeometry.stratifiedChainsRestrict`, which this file defines as that
case; the construction is Pardon's, with the pairs `(M^{≤s}, M^{≤s} \ {p})` replaced by the pairs
`(M^{≤s}, M^{≤s} \ K s)`. Pardon restricts to a closed stratum `M^{≤t}`, the case `T = Iic t` and
`d' = dim t`; the proof uses of `T` only that it is a lower set.

The degreewise maps are the inverses of the isomorphisms of chains of closed strata along two
families, `SymplecticGeometry.stratumChainsAlongRestrictPreimageIso` in `StratifiedRestrict.lean`.

* `SymplecticGeometry.stratifiedChainsAlongRestrict`: for `k = d - d'`, the chain map from the
  stratified chains along `K` to those of `σ ⁻¹' T` along `K'`, of total dimension `d'`,
  extended by zero along Tau Ceti's `ComplexShape.embeddingDownNatAdd k`, and built from its
  degreewise maps by `ChainComplex.liftExtendDownNatAdd`, as Tau Ceti's
  `HomologicalComplex₂.dropRowZero` is. On the chains of a stratum `s ∈ T` of codimension
  `i ≥ k` in degree `j` it is `(-1) ^ (k * j)` times the inverse of
  `SymplecticGeometry.stratumChainsAlongRestrictPreimageIso`, and it is zero on the other pieces
  (`stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_le`,
  `stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_not`).
* `SymplecticGeometry.stratifiedChainsAlongRestrict_comp_extendMap_stratifiedChainsAlongHom`: the
  restriction commutes with the chain maps `SymplecticGeometry.stratifiedChainsAlongHom` between
  two families on `M` and between two families on `σ ⁻¹' T`.
* `stratifiedChainsAlongRestrict_comp_extendMap_stratifiedChainsAlongHom_singleton`: for a point
  `p` of `σ ⁻¹' T` that lies in `K s` whenever `σ p ≤ s`, the restriction along `K` followed by
  the map of `σ ⁻¹' T` to its chains at `p` is the map of `M` to its chains at `p` followed by
  `SymplecticGeometry.stratifiedChainsRestrict`.
* `SymplecticGeometry.stratifiedChainsRestrict`: for a point `p` of `σ ⁻¹' T` and `k = d - d'`,
  the chain map from the stratified chains of `M` at `p` to those of `σ ⁻¹' T` at `p`, of total
  dimension `d'`, that lowers degrees by `k`. It is
  `SymplecticGeometry.stratifiedChainsAlongRestrict` for the constant families `{p}` of `M` and of
  `σ ⁻¹' T` (`SymplecticGeometry.stratifiedChainsAlongRestrict_singleton`). On the chains of a
  stratum `s ∈ T` of codimension `i ≥ k` in degree `j` it is `(-1) ^ (k * j)` times the inverse
  of `SymplecticGeometry.stratumChainsRestrictPreimageIso`, and on the other pieces it is zero
  (`SymplecticGeometry.stratifiedChainsι_stratifiedChainsRestrict_f_of_le`,
  `SymplecticGeometry.stratifiedChainsι_stratifiedChainsRestrict_f_of_not`).
* `SymplecticGeometry.stratifiedChainsRestrict_f_comp_totalToExtendOfDToEqZero_f`: the restriction
  is compatible with the projections of the stratified chains of `M` and of `σ ⁻¹' T` onto the
  columns that hold the stratum of `p` (`HomologicalComplex₂.totalToExtendOfDToEqZero`, used for
  the inverse of `SymplecticGeometry.stratifiedChainsHomologyIso`), followed by the projections
  onto the summand of that stratum, up to `SymplecticGeometry.stratumChainsRestrictPreimageIso`
  and with no sign.
* `SymplecticGeometry.homologyMap_stratifiedChainsRestrict_comp_stratifiedChainsHomologyIso_inv`:
  hence, in homology, the restriction followed by `HomologicalComplex.extendHomologyIso` is
  compatible with the isomorphisms `SymplecticGeometry.stratifiedChainsHomologyIso` of `M` and of
  `σ ⁻¹' T`, up to the map induced by
  `SymplecticGeometry.pointStratumChainsRestrictPreimageIso`, again with no sign. It is checked
  on classes, by Mathlib's `HomologicalComplex.homologyπ_naturality` and
  `HomologicalComplex.homologyπ_extendHomologyIso_hom`, which reduce it to the previous formula
  through `SymplecticGeometry.comp_homologyπ_stratifiedChainsHomologyIso_inv`.
* `SymplecticGeometry.stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsRestrict`:
  the same identity with the two `SymplecticGeometry.stratifiedChainsHomologyIso` moved across.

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

/-! ### The restriction to a lower set of strata -/

section Restriction

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (L : StratumLines σ dim C) (d : ℤ)
  {K : S → Set M} (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s)
  (h : TauCeti.IsCellLike σ dim) {T : Set S} (hT : IsLowerSet T) {d' : ℤ} {k : ℕ}
  (hk : (k : ℤ) = d - d')
  {K' : T → Set (σ ⁻¹' T)}
  (hK' : ∀ ⦃s u : T⦄, s < u → T.restrictPreimage σ ⁻¹' Iic s ∩ K' u ⊆ K' s)
  (hKK' : ∀ s, T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
  (hK'K : ∀ s, T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)

attribute [local instance] Abelian.hasFiniteBiproducts

include hk hKK' hK'K

open ComplexShape (embeddingDownNatAdd embeddingDownNatAdd_f)

open scoped Classical in
/-- The degreewise restriction map along `K`, from degree `n + k` of the stratified chains along
`K` to degree `n` of those of `σ ⁻¹' T` along `K'`. -/
private def stratifiedChainsAlongRestrictX (n : ℕ) :
    (stratifiedChainsAlong L d hK h).X (n + k) ⟶
      (stratifiedChainsAlong (L.restrictPreimage T) d' hK'
        (h.restrictPreimage hT)).X n :=
  (stratifiedChainsAlongDoubleComplex L d hK h).totalDescOfIsoBiproduct _
    (stratifiedChainsAlongDoubleComplexXIso L d hK h) fun i j hij s ↦
      if hs : s.val ∈ T ∧ k ≤ i then
        ((-1 : ℤ) ^ (k * j)) •
          ((stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s.val)
              ⟨s.val, hs.1⟩ (hKK' _) (hK'K _)).inv.f j ≫
            stratifiedChainsAlongι (L.restrictPreimage T) d' hK'
              (h.restrictPreimage hT) ⟨s.val, hs.1⟩ (i - k) j n
              (by have := s.property; push_cast [Nat.cast_sub hs.2] at *; omega)
              (by simp at hij; omega))
      else 0

open scoped Classical in
private theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictX (s : S) (i j n : ℕ)
    (hs : dim s = d - i) (hn : i + j = n + k) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
        stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K n =
      if hst : s ∈ T ∧ k ≤ i then
        ((-1 : ℤ) ^ (k * j)) •
          ((stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s)
              ⟨s, hst.1⟩ (hKK' _) (hK'K _)).inv.f j ≫
            stratifiedChainsAlongι (L.restrictPreimage T) d' hK'
              (h.restrictPreimage hT) ⟨s, hst.1⟩ (i - k) j n
              (by push_cast [Nat.cast_sub hst.2] at *; omega) (by omega))
      else 0 := by
  rw [stratifiedChainsAlongι_def, stratifiedChainsAlongRestrictX, Category.assoc,
    Category.assoc]
  exact (stratifiedChainsAlongDoubleComplex L d hK h).ι_totalDescOfIsoBiproduct _
    (stratifiedChainsAlongDoubleComplexXIso L d hK h) _ i j hn ⟨s, hs⟩

@[reassoc]
private theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (i' : ℕ) (hi : i = i' + k)
    (hst : s ∈ T) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
        stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K n =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s)
            ⟨s, hst⟩ (hKK' _) (hK'K _)).inv.f j ≫
          stratifiedChainsAlongι (L.restrictPreimage T) d' hK'
            (h.restrictPreimage hT) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega)) := by
  subst hi
  rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictX]
  simp only [hst, show k ≤ i' + k by omega, and_self, ↓reduceDIte, Nat.add_sub_cancel]

@[reassoc]
private theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ∈ T ∧ k ≤ i)) :
    stratifiedChainsAlongι L d hK h s i j (n + k) hs hn ≫
      stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K n = 0 := by
  rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictX]
  simp only [hst, ↓reduceDIte]

private theorem stratifiedChainsAlongι_D₂_stratifiedChainsAlongRestrictX (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + 1 + k) :
    stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₂ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K n =
      stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage T) d' hK'
            (h.restrictPreimage hT)).D₂ (ComplexShape.down ℕ) (n + 1) n := by
  by_cases hc : s ∈ T ∧ k ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le_assoc L d hK h hT hk hK' hKK'
      hK'K s _ j (n + 1) hs hn i' rfl hc.1, Preadditive.zsmul_comp, Category.assoc]
    rcases j with _ | j
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂_zero, zero_comp,
        stratifiedChainsAlongι_D₂_zero, comp_zero, smul_zero]
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le L d hK h hT hk hK' hKK' hK'K s
          _ j n hs _ i' rfl hc.1,
        stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega), Preadditive.comp_zsmul,
        Preadditive.comp_zsmul, smul_smul, smul_smul, ← HomologicalComplex.Hom.comm_assoc]
      congr 1
      ring
  · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not_assoc L d hK h hT hk hK' hKK'
      hK'K s i j (n + 1) hs hn hc, zero_comp]
    rcases j with _ | j
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂_zero, zero_comp]
    · rw [← Category.assoc, stratifiedChainsAlongι_D₂ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not L d hK h hT hk hK' hKK' hK'K s
          i j n hs _ hc, comp_zero, smul_zero]

private theorem comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not {X : C}
    (s : S) (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + k) (hst : ¬(s ∈ T ∧ k ≤ i))
    (f : X ⟶ (stratumChainsAlong C σ K (L.line s) s).X j) :
    (f ≫ stratifiedChainsAlongι L d hK h s i j (n + k) hs hn) ≫
      stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K n = 0 := by
  rw [Category.assoc, stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not L d hK h hT hk
    hK' hKK' hK'K _ _ _ _ _ _ hst, comp_zero]

private theorem stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictX_of_le (s : S)
    (i₁ j n : ℕ) (hs : dim s = d - ↑(i₁ + k + 1)) (hn : i₁ + k + 1 + j = n + 1 + k)
    (hst : s ∈ T) :
    stratifiedChainsAlongι L d hK h s (i₁ + k + 1) j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₁ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K n =
      stratifiedChainsAlongι L d hK h s (i₁ + k + 1) j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage T) d' hK'
            (h.restrictPreimage hT)).D₁ (ComplexShape.down ℕ) (n + 1) n := by
  classical
  have := Fintype.ofFinite S
  rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s (i₁ + k) j _ _ hs hn (by omega),
    Preadditive.sum_comp,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le_assoc L d hK h hT hk hK' hKK' hK'K
      s _ j (n + 1) hs hn (i₁ + 1) (by omega) hst, Preadditive.zsmul_comp, Category.assoc,
    stratifiedChainsAlongι_D₁ _ _ _ _ _ _ _ _ _ _ _ (by omega),
    Preadditive.comp_sum, Finset.smul_sum]
  refine Eq.symm (Fintype.sum_of_injective
    (fun x ↦ ⟨x.val.val, by have := x.property; push_cast at *; omega⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val hab |>.trans rfl))) _ _ ?_
    fun x ↦ ?_)
  · -- The summand of a stratum above `s` that is not in `T` vanishes.
    intro t' ht'
    by_cases hst' : s < t'.val
    · refine comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not L d hK h hT hk hK'
        hKK' hK'K _ _ _ _ _ _ (fun htt ↦ ht' ⟨⟨⟨t'.val, htt.1⟩, ?_⟩, rfl⟩) _
      have := t'.property
      push_cast at *
      omega
    · simp only [hst', ↓reduceDIte, zero_comp]
  -- Each summand of a stratum in `T` is the corresponding summand there.
  by_cases hsx : s < x.val.val
  · have hsx' : (⟨s, hst⟩ : T) < x.val := hsx
    simp only [hsx, hsx', ↓reduceDIte]
    rw [Category.assoc, stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le L d hK h hT hk
      hK' hKK' hK'K _ (i₁ + k) j n _ _ i₁ rfl x.val.property, Preadditive.comp_zsmul,
      ← HomologicalComplex.comp_f_assoc,
      ← stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv _ _ _ (hKK' _)
        (hK'K _) (hKK' _) (hK'K _) hsx',
      HomologicalComplex.comp_f, Category.assoc]
  · have hsx' : ¬(⟨s, hst⟩ : T) < x.val := hsx
    simp only [hsx, hsx', ↓reduceDIte, zero_comp, comp_zero, smul_zero]

private theorem stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictX (s : S)
    (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n + 1 + k) :
    stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        (stratifiedChainsAlongDoubleComplex L d hK h).D₁ (ComplexShape.down ℕ) (n + 1 + k)
          (n + k) ≫ stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K n =
      stratifiedChainsAlongι L d hK h s i j (n + 1 + k) hs hn ≫
        stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K (n + 1) ≫
          (stratifiedChainsAlongDoubleComplex (L.restrictPreimage T) d' hK'
            (h.restrictPreimage hT)).D₁ (ComplexShape.down ℕ) (n + 1) n := by
  classical
  have := Fintype.ofFinite S
  rcases i with _ | i₀
  · -- In codimension zero both sides vanish, since `D₁` vanishes there.
    rw [← Category.assoc, stratifiedChainsAlongι_D₁_zero, zero_comp]
    by_cases hc : s ∈ T ∧ k ≤ 0
    · obtain rfl : k = 0 := by omega
      rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le_assoc L d hK h hT hk hK' hKK'
        hK'K s 0 j (n + 1) hs hn 0 rfl hc.1, Preadditive.zsmul_comp, Category.assoc,
        stratifiedChainsAlongι_D₁_zero, comp_zero, smul_zero]
    · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not_assoc L d hK h hT hk hK'
        hKK' hK'K s 0 j (n + 1) hs hn hc, zero_comp]
  by_cases hc : s ∈ T ∧ k ≤ i₀ + 1
  swap
  · -- A piece that the restriction drops: every summand on the left is dropped too.
    rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s i₀ j _ _ hs hn (by omega), Preadditive.sum_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not_assoc L d hK h hT hk hK' hKK'
        hK'K s _ j (n + 1) hs hn hc, zero_comp]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    by_cases hst : s < t'.val
    · exact comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not L d hK h hT hk hK'
        hKK' hK'K _ _ _ _ _ _ (fun ht' ↦ hc ⟨hT hst.le ht'.1, by omega⟩) _
    · simp only [hst, ↓reduceDIte, zero_comp]
  by_cases hk0 : k = i₀ + 1
  · -- The piece lands in codimension zero of `σ ⁻¹' T`, where `D₁` vanishes, and the
    -- summands on the left have codimension `i₀ < k`.
    rw [stratifiedChainsAlongι_D₁_assoc _ _ _ h s i₀ j _ _ hs hn (by omega), Preadditive.sum_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le_assoc L d hK h hT hk hK' hKK'
        hK'K s _ j (n + 1) hs hn 0 (by omega) hc.1, Preadditive.zsmul_comp, Category.assoc,
      stratifiedChainsAlongι_D₁_zero, comp_zero, smul_zero]
    exact Finset.sum_eq_zero fun t' _ ↦
      comp_stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not L d hK h hT hk hK' hKK'
        hK'K _ _ _ _ _ _ (by omega) _
  obtain ⟨i₁, rfl⟩ : ∃ i₁, i₀ = i₁ + k := ⟨i₀ - k, by omega⟩
  exact stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictX_of_le L d hK h hT hk hK' hKK' hK'K
    s i₁ j n hs hn hc.1

private theorem stratifiedChainsAlongRestrictX_comm (n : ℕ) :
    (stratifiedChainsAlong L d hK h).d (n + 1 + k) (n + k) ≫
        stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K n =
      stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K (n + 1) ≫
        (stratifiedChainsAlong (L.restrictPreimage T) d' hK'
          (h.restrictPreimage hT)).d (n + 1) n := by
  refine stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rw [HomologicalComplex₂.total_d, HomologicalComplex₂.total_d, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
    stratifiedChainsAlongι_D₁_stratifiedChainsAlongRestrictX,
    stratifiedChainsAlongι_D₂_stratifiedChainsAlongRestrictX]

/-- **The restriction of stratified chains along a family to a lower set of strata** (Pardon,
Example 6.2.1 and the proof of Proposition 6.2.3, where `T = Iic t`, `d' = dim t` and the family
is that of a point). Let `σ : M → S` be cell-like for `dim` with `S` finite, let `K` be a family
with `M^{≤s} ∩ K u ⊆ K s` for `s < u`, and let `T` be a lower set of strata. The union
`σ ⁻¹' T` of its strata is stratified by `T.restrictPreimage σ`, cell-like for the restriction of
`dim`, with the lines `L.restrictPreimage T`, and we give it the total dimension `d'`; let `K'` be
a family on it with the same property whose sets meet each closed stratum of `σ ⁻¹' T` in the
same points as those of `K`, such as `s ↦ Subtype.val ⁻¹' K s`. For `k = d - d'`, this is the
chain map from the stratified chains along `K` to those of `σ ⁻¹' T` along `K'`, extended by zero
along `n ↦ n + k`, so that it lowers degrees by `k`.

On the degree-`j` chains of a stratum `s ∈ T` of codimension `i ≥ k` in `M`, which has
codimension `i - k` in `σ ⁻¹' T`, it is `(-1) ^ (k * j)` times the inverse of
`stratumChainsAlongRestrictPreimageIso`, followed by the inclusion of these chains into those of
`σ ⁻¹' T` (`stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_le`). On the other pieces
it is zero (`stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_not`). For the constant
families `{p}` it is `SymplecticGeometry.stratifiedChainsRestrict`
(`SymplecticGeometry.stratifiedChainsAlongRestrict_singleton`).

The sign makes the map commute with the parts of the differentials that come from the relative
chains, which carry the sign `(-1) ^ i` in `M` and `(-1) ^ (i - k)` in `σ ⁻¹' T`
(`stratifiedChainsAlongι_D₂`); the stratum maps carry no sign (`stratifiedChainsAlongι_D₁`). The
pieces of the strata not in `T` span a subcomplex, since a stratum above one that is not in `T`
is not in `T` either, `T` being a lower set. For `T = Iic t` and `d' = dim t`, sending a stratum
`s ≤ t` of codimension `i < k`, that is `dim s > dim t`, to zero loses nothing, since its chains
along `K` vanish: either its stratum is empty, and then so is its closed stratum
(`TauCeti.IsCellLike.preimage_Iic_eq_empty_iff`) and its chains vanish
(`isZero_stratumChainsAlong`), or it has a point `x`, and `TauCeti.IsCellLike.dim_le_of_le` at `x`
gives `dim s ≤ dim t`. -/
def stratifiedChainsAlongRestrict :
    stratifiedChainsAlong L d hK h ⟶
      (stratifiedChainsAlong (L.restrictPreimage T) d' hK'
        (h.restrictPreimage hT)).extend (embeddingDownNatAdd k) :=
  ChainComplex.liftExtendDownNatAdd k
    (stratifiedChainsAlongRestrictX L d hK h hT hk hK' hKK' hK'K)
    (stratifiedChainsAlongRestrictX_comm L d hK h hT hk hK' hKK' hK'K)

/-- On the degree-`j` chains of a stratum `s ∈ T` of codimension `i' + k` in `M`, in total degree
`m = n + k`, the restriction along `K` to `σ ⁻¹' T` is `(-1) ^ (k * j)` times the inverse of
`stratumChainsAlongRestrictPreimageIso` followed by the inclusion of the chains of `s`, of
codimension `i'` in `σ ⁻¹' T`, into degree `n` of the stratified chains of `σ ⁻¹' T` along
`K'`. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_le (s : S) (i j n m : ℕ)
    (hm : n + k = m) (hs : dim s = d - i) (hn : i + j = m) (i' : ℕ) (hi : i = i' + k)
    (hst : s ∈ T) :
    stratifiedChainsAlongι L d hK h s i j m hs hn ≫
        (stratifiedChainsAlongRestrict L d hK h hT hk hK' hKK' hK'K).f m =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s)
            ⟨s, hst⟩ (hKK' _) (hK'K _)).inv.f j ≫
          stratifiedChainsAlongι (L.restrictPreimage T) d' hK'
            (h.restrictPreimage hT) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega) ≫
          ((stratifiedChainsAlong (L.restrictPreimage T) d' hK'
            (h.restrictPreimage hT)).extendXIso (embeddingDownNatAdd k)
              ((embeddingDownNatAdd_f k n).trans hm)).inv) := by
  subst hm
  rw [stratifiedChainsAlongRestrict, ChainComplex.liftExtendDownNatAdd_f,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le_assoc L d hK h hT hk hK' hKK' hK'K
      s i j n hs hn i' hi hst, Preadditive.zsmul_comp, Category.assoc]

/-- On the chains of a stratum `s` that is not in `T`, or of codimension less than `k`, the
restriction along `K` to `σ ⁻¹' T` vanishes, in each total degree `m = n + k`. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_not (s : S) (i j n m : ℕ)
    (hm : n + k = m) (hs : dim s = d - i) (hn : i + j = m) (hst : ¬(s ∈ T ∧ k ≤ i)) :
    stratifiedChainsAlongι L d hK h s i j m hs hn ≫
      (stratifiedChainsAlongRestrict L d hK h hT hk hK' hKK' hK'K).f m = 0 := by
  subst hm
  rw [stratifiedChainsAlongRestrict, ChainComplex.liftExtendDownNatAdd_f,
    stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not_assoc L d hK h hT hk hK' hKK'
      hK'K s i j n hs hn hst, zero_comp]

/-- **The restriction to a lower set of strata commutes with the maps between families.** Let
`K₂` be a second family on `M` with `M^{≤s} ∩ K₂ s ⊆ K s` for every `s`, and `K₂'` a second
family on `σ ⁻¹' T` whose sets meet each closed stratum of `σ ⁻¹' T` in the same points as those
of `K₂`, with `M^{≤s} ∩ K₂' s ⊆ K' s` for every `s ∈ T`. Then the restriction from the chains
along `K` to those along `K'`, followed by the map of `σ ⁻¹' T` from the chains along `K'` to those
along `K₂'` (extended along `n ↦ n + k`), is the map of `M` from the chains along `K` to those
along `K₂` followed by the restriction from the chains along `K₂` to those along `K₂'`. -/
theorem stratifiedChainsAlongRestrict_comp_extendMap_stratifiedChainsAlongHom
    {K₂ : S → Set M} (hK₂ : ∀ ⦃s u : S⦄, s < u → σ ⁻¹' Iic s ∩ K₂ u ⊆ K₂ s)
    (hKK₂ : ∀ s, σ ⁻¹' Iic s ∩ K₂ s ⊆ K s) {K₂' : T → Set (σ ⁻¹' T)}
    (hK₂' : ∀ ⦃s u : T⦄, s < u → T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' u ⊆ K₂' s)
    (hKK₂' : ∀ s,
      T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ s ⊆ K₂' s)
    (hK₂'K : ∀ s,
      T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ s)
    (hK'K₂' : ∀ s, T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' s ⊆ K' s) :
    stratifiedChainsAlongRestrict L d hK h hT hk hK' hKK' hK'K ≫
        HomologicalComplex.extendMap
          (stratifiedChainsAlongHom (L.restrictPreimage T) d' hK' K₂' hK₂' hK'K₂'
            (h.restrictPreimage hT))
          (embeddingDownNatAdd k) =
      stratifiedChainsAlongHom L d hK K₂ hK₂ hKK₂ h ≫
        stratifiedChainsAlongRestrict L d hK₂ h hT hk hK₂' hKK₂' hK₂'K := by
  rw [stratifiedChainsAlongRestrict, stratifiedChainsAlongRestrict,
    ChainComplex.liftExtendDownNatAdd_comp_extendMap, ChainComplex.comp_liftExtendDownNatAdd]
  congr 1
  funext n
  refine stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rw [stratifiedChainsAlongι_stratifiedChainsAlongHom_f_assoc]
  by_cases hc : s ∈ T ∧ k ≤ i
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le_assoc L d hK h hT hk hK' hKK'
        hK'K s _ j n hs hn i' rfl hc.1,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_le L d hK₂ h hT hk hK₂' hKK₂' hK₂'K
        s _ j n hs hn i' rfl hc.1,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongHom_f, ← HomologicalComplex.comp_f_assoc,
      ← HomologicalComplex.comp_f_assoc,
      stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv σ hT
        (L.line s) ⟨s, hc.1⟩ (hKK' _) (hK'K _) (hKK₂' _) (hK₂'K _) hKK₂ hK'K₂']
  · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not_assoc L d hK h hT hk hK' hKK'
        hK'K s i j n hs hn hc, zero_comp,
      stratifiedChainsAlongι_stratifiedChainsAlongRestrictX_of_not L d hK₂ h hT hk hK₂' hKK₂'
        hK₂'K s i j n hs hn hc, comp_zero]

end Restriction

/-! ### The restriction at a point -/

section PointRestriction

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (L : StratumLines σ dim C) (d : ℤ)
  {K : S → Set M} (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s)
  (h : TauCeti.IsCellLike σ dim) {T : Set S} (hT : IsLowerSet T) (p : σ ⁻¹' T) {d' : ℤ} {k : ℕ}
  (hk : (k : ℤ) = d - d')
  {K' : T → Set (σ ⁻¹' T)}
  (hK' : ∀ ⦃s u : T⦄, s < u → T.restrictPreimage σ ⁻¹' Iic s ∩ K' u ⊆ K' s)
  (hKK' : ∀ s, T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
  (hK'K : ∀ s, T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)

attribute [local instance] Abelian.hasFiniteBiproducts

include hk

open ComplexShape (embeddingDownNatAdd embeddingDownNatAdd_f)

/-- **The restriction of stratified chains to a lower set of strata** (Pardon, Example 6.2.1 and
the proof of Proposition 6.2.3, where `T = Iic t` and `d' = dim t`). Let `σ : M → S` be
cell-like for `dim` with `S` finite, let `T` be a lower set of strata, and let `p` be a point
of `σ ⁻¹' T`, which is stratified by `T.restrictPreimage σ`, cell-like for the restriction of
`dim`, with the lines `L.restrictPreimage T`, and to which we give the total dimension `d'`. For
`k = d - d'`, this is the chain map from the stratified chains of `M` at `p` to those of
`σ ⁻¹' T` at `p`, extended by zero along `n ↦ n + k`, so that it lowers degrees by `k`. It is
the restriction along a family, `SymplecticGeometry.stratifiedChainsAlongRestrict`, for the
constant family `{p}` of `M` and the constant family `{p}` of `σ ⁻¹' T`
(`SymplecticGeometry.stratifiedChainsAlongRestrict_singleton`).

A stratum `s ∈ T` of codimension `i ≥ k` in `M` has codimension `i - k` in `σ ⁻¹' T`, and on
its degree-`j` chains the map is `(-1) ^ (k * j)` times the inverse of the isomorphism
`stratumChainsRestrictPreimageIso` followed by the inclusion of the chains of `s` into those of
`σ ⁻¹' T` (`stratifiedChainsι_stratifiedChainsRestrict_f_of_le`). On the other pieces the map
is zero (`stratifiedChainsι_stratifiedChainsRestrict_f_of_not`). -/
def stratifiedChainsRestrict :
    stratifiedChains p.val L d h ⟶
      (stratifiedChains p (L.restrictPreimage T) d'
        (h.restrictPreimage hT)).extend (embeddingDownNatAdd k) :=
  stratifiedChainsAlongRestrict (K := fun _ ↦ {p.val}) L d (fun _ _ _ ↦ inter_subset_right) h
    hT hk (K' := fun _ ↦ {p}) (fun _ _ _ ↦ inter_subset_right)
    (fun _ ↦ inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).subset)
    (fun _ ↦ inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).superset)

/-- For the constant family `{p.val}` of `M` and the constant family `{p}` of `σ ⁻¹' T`, at a
point `p` of `σ ⁻¹' T`, the restriction along a family to `σ ⁻¹' T` is the restriction at a point,
`SymplecticGeometry.stratifiedChainsRestrict`. -/
theorem stratifiedChainsAlongRestrict_singleton :
    stratifiedChainsAlongRestrict (K := fun _ ↦ {p.val}) L d (fun _ _ _ ↦ inter_subset_right) h
        hT hk (K' := fun _ ↦ {p}) (fun _ _ _ ↦ inter_subset_right)
        (fun _ ↦ inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).subset)
        (fun _ ↦ inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).superset) =
      stratifiedChainsRestrict L d h hT p hk :=
  (rfl)

/-- On the degree-`j` chains of a stratum `s ∈ T` of codimension `i' + k` in `M`, the restriction
to `σ ⁻¹' T` is `(-1) ^ (k * j)` times the inverse of
`stratumChainsRestrictPreimageIso` followed by the inclusion of the chains of `s`, of codimension
`i'` in `σ ⁻¹' T`, into degree `n` of the stratified chains of `σ ⁻¹' T`, in total degree
`m = n + k`. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsRestrict_f_of_le (s : S) (i j n m : ℕ)
    (hm : n + k = m) (hs : dim s = d - i) (hn : i + j = m) (i' : ℕ) (hi : i = i' + k)
    (hst : s ∈ T) :
    stratifiedChainsι p.val L d h s i j m hs hn ≫
        (stratifiedChainsRestrict L d h hT p hk).f m =
      ((-1 : ℤ) ^ (k * j)) •
        ((stratumChainsRestrictPreimageIso hT p (L.line s) ⟨s, hst⟩).inv.f j ≫
          stratifiedChainsι p (L.restrictPreimage T) d'
            (h.restrictPreimage hT) ⟨s, hst⟩ i' j n
            (by push_cast at *; omega) (by omega) ≫
          ((stratifiedChains p (L.restrictPreimage T) d'
            (h.restrictPreimage hT)).extendXIso (embeddingDownNatAdd k)
              ((embeddingDownNatAdd_f k n).trans hm)).inv) := by
  rw [← stratifiedChainsAlongRestrict_singleton]
  exact stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_le L d _ h hT hk _ _ _ s i j n m
    hm hs hn i' hi hst

/-- On the chains of a stratum `s` that is not in `T`, or of codimension less than `k`, the
restriction to `σ ⁻¹' T` vanishes, in each total degree `m = n + k`. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsRestrict_f_of_not (s : S) (i j n m : ℕ)
    (hm : n + k = m) (hs : dim s = d - i) (hn : i + j = m) (hst : ¬(s ∈ T ∧ k ≤ i)) :
    stratifiedChainsι p.val L d h s i j m hs hn ≫
      (stratifiedChainsRestrict L d h hT p hk).f m = 0 :=
  stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_not L d _ h hT hk _ _ _ s i j n m hm
    hs hn hst

/-- **The restriction against the projections onto the column of `σ p`** (Pardon, Example 6.2.1
and the proof of Proposition 6.2.3). Let `i' = d' - dim (σ p)`, so that the stratum of `p`
has codimension `i' + k` in `M` and `i'` in `σ ⁻¹' T`, where it is
`T.restrictPreimage σ p`. In degree `n = (i' + j) + k`, the
restriction to `σ ⁻¹' T`, followed by the projection
`HomologicalComplex₂.totalToExtendOfDToEqZero` of the stratified chains of `σ ⁻¹' T` onto their
column `i'` and then by the projection of that column onto the summand of the stratum of `p`,
is the projection of the stratified chains of `M` onto their column `i' + k` and then onto the
summand of the stratum of `p`, followed by the inverse of `stratumChainsRestrictPreimageIso`.

No sign remains: the sign `(-1) ^ (k * j)` of the restriction and the sign `(-1) ^ (i' * j)` of
the projection for `σ ⁻¹' T` multiply to the sign `(-1) ^ ((i' + k) * j)` of the projection for
`M`. -/
@[reassoc]
theorem stratifiedChainsRestrict_f_comp_totalToExtendOfDToEqZero_f {i' : ℕ}
    (hi' : (i' : ℤ) = d' - dim (σ p)) (j n : ℕ) (hn : i' + j + k = n) :
    (stratifiedChainsRestrict L d h hT p hk).f n ≫
        ((stratifiedChains p (L.restrictPreimage T) d'
          (h.restrictPreimage hT)).extendXIso (embeddingDownNatAdd k)
            (by simp [← hn])).hom ≫
        ((stratifiedChainsDoubleComplex p (L.restrictPreimage T) d'
          (h.restrictPreimage hT)).totalToExtendOfDToEqZero i'
            (stratifiedChainsDoubleComplex_d_eq_zero p (L.restrictPreimage T) d'
              (h.restrictPreimage hT) (by simp; omega))).f (i' + j) ≫
        (((stratifiedChainsDoubleComplex p (L.restrictPreimage T) d'
          (h.restrictPreimage hT)).X i').extendXIso (embeddingDownNatAdd i')
            (by simp [add_comm])).hom ≫
        ((stratifiedChainsDoubleComplexXIso p (L.restrictPreimage T) d'
          (h.restrictPreimage hT) i').hom ≫
          biproduct.π (fun s : {s : T // dim (s : S) = d' - i'} ↦
            stratumChains C (T.restrictPreimage σ) p (L.line s.val.val) s.val)
            ⟨T.restrictPreimage σ p, by rw [Set.restrictPreimage_coe]; omega⟩).f j =
      ((stratifiedChainsDoubleComplex p.val L d h).totalToExtendOfDToEqZero (i' + k)
          (stratifiedChainsDoubleComplex_d_eq_zero p.val L d h (by omega))).f n ≫
        (((stratifiedChainsDoubleComplex p.val L d h).X (i' + k)).extendXIso
          (embeddingDownNatAdd (i' + k)) (by simp [← hn]; omega)).hom ≫
        ((stratifiedChainsDoubleComplexXIso p.val L d h (i' + k)).hom ≫
          biproduct.π (fun s : {s : S // dim s = d - ↑(i' + k)} ↦
            stratumChains C σ p.val (L.line s.val) s.val)
            ⟨(T.restrictPreimage σ p : S), by
              rw [Set.restrictPreimage_coe]; push_cast; omega⟩).f j ≫
        (stratumChainsRestrictPreimageIso hT p
          (L.line (T.restrictPreimage σ p)) (T.restrictPreimage σ p)).inv.f j := by
  subst hn
  -- Unfold the stratum `T.restrictPreimage σ p` to `⟨σ p, _⟩`, the form in which the
  -- lemmas on the restriction of a summand give it.
  obtain ⟨x, hx⟩ := p
  dsimp only [Set.restrictPreimage_mk]
  refine stratifiedChains_hom_ext x L d h fun s i j₁ hs hn ↦ ?_
  by_cases hi : i = i' + k
  · subst hi
    obtain rfl : j = j₁ := by omega
    by_cases hst : s ∈ T
    · simp [stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom_assoc,
        stratifiedChainsι_stratifiedChainsRestrict_f_of_le_assoc L d h hT ⟨x, hx⟩ hk s _ j _ _ rfl
          hs hn i' rfl hst, ← HomologicalComplex.comp_f, smul_smul, ← pow_add, ← add_mul,
          add_comm k i']
      by_cases hsp : s = σ x
      · subst hsp
        simp
      · simp [Subtype.ext_iff, hsp]
    · have hsp : s ≠ σ x := fun e ↦ hst (e ▸ hx)
      simp [stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom_assoc,
        stratifiedChainsι_stratifiedChainsRestrict_f_of_not_assoc L d h hT ⟨x, hx⟩ hk s _ j _ _ rfl
          hs hn (fun h' ↦ hst h'.1), ← HomologicalComplex.comp_f, Subtype.ext_iff, hsp]
  · simp only [stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne_assoc _ _ _ _ _ hi, zero_comp]
    by_cases hst : s ∈ T ∧ k ≤ i
    · obtain ⟨i₁, rfl⟩ : ∃ i₁, i = i₁ + k := ⟨i - k, by omega⟩
      simp [stratifiedChainsι_stratifiedChainsRestrict_f_of_le_assoc L d h hT ⟨x, hx⟩ hk s _ j₁ _ _
          rfl hs hn i₁ rfl hst.1, stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne_assoc _ _ _ _ _
          (show i₁ ≠ i' by omega)]
    · simp [stratifiedChainsι_stratifiedChainsRestrict_f_of_not_assoc L d h hT ⟨x, hx⟩ hk s _ j₁ _ _
        rfl hs hn hst]

open HomologicalComplex in
/-- **The restriction to a lower set of strata against `stratifiedChainsHomologyIso`** (Pardon,
Example 6.2.1 and the proof of Proposition 6.2.3). Let `i' = d' - dim (σ p)`, so that the
stratum of `p` has codimension `i' + k` in `M` and `i'` in `σ ⁻¹' T`. In homology, the map induced
by the restriction `SymplecticGeometry.stratifiedChainsRestrict` in degree `m = (i' + k) + j`,
followed by Mathlib's `HomologicalComplex.extendHomologyIso` for the embedding
`ComplexShape.embeddingDownNatAdd k` and by the inverse of
`SymplecticGeometry.stratifiedChainsHomologyIso` for `σ ⁻¹' T` in column `i'`, is the inverse of
`SymplecticGeometry.stratifiedChainsHomologyIso` for `M` in column `i' + k`, followed by the map
induced in degree `j` by the inverse of
`SymplecticGeometry.pointStratumChainsRestrictPreimageIso`. No sign appears, as in
`SymplecticGeometry.stratifiedChainsRestrict_f_comp_totalToExtendOfDToEqZero_f`. -/
@[reassoc]
theorem homologyMap_stratifiedChainsRestrict_comp_stratifiedChainsHomologyIso_inv {i' : ℕ}
    (hi' : (i' : ℤ) = d' - dim (σ p)) (j : ℕ) {m : ℕ} (hm : i' + k + j = m) :
    homologyMap (stratifiedChainsRestrict L d h hT p hk) m ≫
        ((stratifiedChains p (L.restrictPreimage T) d'
          (h.restrictPreimage hT)).extendHomologyIso (embeddingDownNatAdd k)
            (by rw [embeddingDownNatAdd_f]; omega)).hom ≫
        (stratifiedChainsHomologyIso p (L.restrictPreimage T) d'
          (h.restrictPreimage hT) i' j (i' + j) (by rwa [Set.restrictPreimage_coe])
          rfl).inv =
      (stratifiedChainsHomologyIso p.val L d h (i' + k) j m (by push_cast; omega) hm).inv ≫
        homologyMap (pointStratumChainsRestrictPreimageIso hT p L).inv j := by
  subst hm
  refine (cancel_epi (homologyπ _ _)).1 ?_
  rw [homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom_assoc]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine comp_homologyπ_stratifiedChainsHomologyIso_inv p.val L d p (L.restrictPreimage T)
    d' h (h.restrictPreimage hT) j _ _ _ _ _ _ _ _ ?_
  simp only [Category.assoc, cyclesMap_i_assoc, extendCyclesIso_hom_iCycles_assoc,
    stratifiedChainsRestrict_f_comp_totalToExtendOfDToEqZero_f L d h hT p hk hi' j (i' + k + j)
      (by omega)]
  -- The two sides differ only in the index of the summand: `↑(T.restrictPreimage σ p)`
  -- against `σ ↑p`, at which `comp_homologyπ_stratifiedChainsHomologyIso_inv` projects.
  obtain ⟨x, hx⟩ := p
  rw [pointStratumChainsRestrictPreimageIso_def]
  dsimp only [Set.restrictPreimage_mk]

open HomologicalComplex in
/-- **The restriction to a lower set of strata against `stratifiedChainsHomologyIso`, direct
form.** With `i' = d' - dim (σ p)` and `i' + k + j = m`, the isomorphism
`SymplecticGeometry.stratifiedChainsHomologyIso` for `M` in column `i' + k` and degree `j`,
followed by the map induced in degree `m` by the restriction
`SymplecticGeometry.stratifiedChainsRestrict` and by `HomologicalComplex.extendHomologyIso`, is
the map induced in degree `j` by the inverse of
`SymplecticGeometry.pointStratumChainsRestrictPreimageIso`, followed by
`SymplecticGeometry.stratifiedChainsHomologyIso` for `σ ⁻¹' T` in column `i'`. It is
`homologyMap_stratifiedChainsRestrict_comp_stratifiedChainsHomologyIso_inv` with the two
isomorphisms moved across. -/
@[reassoc]
theorem stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsRestrict {i' : ℕ}
    (hi' : (i' : ℤ) = d' - dim (σ p)) (j : ℕ) {m : ℕ} (hm : i' + k + j = m) :
    (stratifiedChainsHomologyIso p.val L d h (i' + k) j m (by push_cast; omega) hm).hom ≫
        homologyMap (stratifiedChainsRestrict L d h hT p hk) m ≫
        ((stratifiedChains p (L.restrictPreimage T) d'
          (h.restrictPreimage hT)).extendHomologyIso (embeddingDownNatAdd k)
            (by rw [embeddingDownNatAdd_f]; omega)).hom =
      homologyMap (pointStratumChainsRestrictPreimageIso hT p L).inv j ≫
        (stratifiedChainsHomologyIso p (L.restrictPreimage T) d'
          (h.restrictPreimage hT) i' j (i' + j) (by rwa [Set.restrictPreimage_coe])
          rfl).hom := by
  rw [← cancel_mono (stratifiedChainsHomologyIso p (L.restrictPreimage T) d'
    (h.restrictPreimage hT) i' j (i' + j) (by rwa [Set.restrictPreimage_coe]) rfl).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [homologyMap_stratifiedChainsRestrict_comp_stratifiedChainsHomologyIso_inv L d h hT p hk hi' j
    hm, Iso.hom_inv_id_assoc]

/-- **The restriction along a family against the restriction at a point** (Pardon, proof of
Proposition 6.2.3). Let `p` be a point of `σ ⁻¹' T` that lies in `K s` for every stratum
`s ≥ σ p`. The restriction from the chains along `K` to those of `σ ⁻¹' T` along `K'`,
followed by the map of `σ ⁻¹' T` from the chains along `K'` to the chains at `p` (extended along
`n ↦ n + k`), is the map of `M` from the chains along `K` to the chains at `p` followed by the
restriction `SymplecticGeometry.stratifiedChainsRestrict` at `p`. -/
theorem stratifiedChainsAlongRestrict_comp_extendMap_stratifiedChainsAlongHom_singleton
    (hKp : ∀ s, σ ⁻¹' Iic s ∩ {p.val} ⊆ K s) :
    stratifiedChainsAlongRestrict L d hK h hT hk hK' hKK' hK'K ≫
        HomologicalComplex.extendMap
          (stratifiedChainsAlongHom (L.restrictPreimage T) d' hK' (fun _ ↦ {p})
            (fun _ _ _ ↦ inter_subset_right)
            (fun s _ ⟨hx, hxp⟩ ↦ hKK' s ⟨hx, hKp s ⟨hx, congrArg Subtype.val hxp⟩⟩)
            (h.restrictPreimage hT))
          (embeddingDownNatAdd k) =
      stratifiedChainsAlongHom L d hK (fun _ ↦ {p.val}) (fun _ _ _ ↦ inter_subset_right) hKp h ≫
        stratifiedChainsRestrict L d h hT p hk := by
  rw [← stratifiedChainsAlongRestrict_singleton]
  exact stratifiedChainsAlongRestrict_comp_extendMap_stratifiedChainsAlongHom L d hK h hT hk hK'
    hKK' hK'K _ hKp _ _ _ _

end PointRestriction

end SymplecticGeometry

end
