/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedRestrict
import TauCeti.Topology.Stratification.Dimension

/-!
# The columns of stratified chains on a closed stratum and on its boundary

Let `σ : M → S` be a stratification by a finite poset with a dimension function `dim`, let
`L : StratumLines σ dim C`, `t : S` and `p` a point of the boundary `M^{<t} = σ ⁻¹' Iio t` of the
closed stratum `M^{≤t} = σ ⁻¹' Iic t`. Both are stratified, by `Iic t` and by `Iio t`, with the
restricted lines of `SymplecticGeometry.StratumLines.restrictPreimage`. This file compares the
columns `SymplecticGeometry.stratifiedChainsColumn` of the double complexes of stratified chains
of `M^{≤t}` at `p`, of dimension `dim t`, and of `M^{<t}` at `p`, of dimension `dim t - 1`, as in
Pardon's proof of Proposition 6.2.3.

* `SymplecticGeometry.closedStratumPieceIso`: for `s < t`, the chains of the closed stratum of
  `s` in `M^{≤t}` and in `M^{<t}`, both relative to the complement of `p`, are isomorphic, since
  both are isomorphic to those of the closed stratum of `s` in `M`
  (`SymplecticGeometry.stratumChainsRestrictPreimageIso`). These isomorphisms commute with the
  stratum maps (`SymplecticGeometry.closedStratumPieceIso_hom_comp_stratumChainsMap`).
* `SymplecticGeometry.closedStratumColumnSuccIso`: the column of index `i + 1` of `M^{≤t}` is
  isomorphic to the column of index `i` of `M^{<t}`. Both are sums over the strata `s < t` with
  `dim s = dim t - 1 - i`, since a stratum `s ≤ t` with `dim s < dim t` is not `t`, and the
  isomorphism is the sum of the `closedStratumPieceIso`. It carries the first differential
  `SymplecticGeometry.stratifiedChainsColumnD` of `M^{≤t}` to that of `M^{<t}`, without a sign
  (`SymplecticGeometry.stratifiedChainsColumnD_comp_closedStratumColumnSuccIso_hom`). The
  vertical differentials of the two total complexes differ by a sign, since Mathlib's total
  complex puts the sign `(-1) ^ i` on the column of index `i`
  (`SymplecticGeometry.stratifiedChainsι_D₂`); this file adds no sign to account for it.
* `SymplecticGeometry.stratifiedChainsColumnZeroIsoOfIsTop`: for a cell-like stratification with a
  greatest stratum `t`, the column of index `0`, of dimension `dim t`, is the relative chains of
  the closed stratum of `t`: a stratum `s < t` has `dim s < dim t` if it is nonempty, and its
  chains vanish if it is empty. For `M^{≤t}`, stratified by `Iic t` with the cell-like
  stratification `TauCeti.IsCellLike.restrictPreimage`, `t` is the greatest stratum, so the
  column of index `0` of `M^{≤t}` is the relative chains of the stratum `t`
  (`SymplecticGeometry.closedStratumColumnZeroIso`).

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
  [HasCoproducts.{w} C] {M : Type w} [TopologicalSpace M] {σ : M → S}

section ColumnZero

variable [Abelian C] [Finite S] (p : M) (L : StratumLines σ dim C)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- For a cell-like stratification with a greatest stratum `t`, the column of index `0` of the
double complex of stratified chains at `p`, of dimension `dim t`, is isomorphic to the relative
chains of the closed stratum of `t`, with coefficients in its line: the other strata of dimension
`dim t` contribute zero. The isomorphism is the projection to the summand of `t`. -/
def stratifiedChainsColumnZeroIsoOfIsTop (h : TauCeti.IsCellLike σ dim) {t : S} (ht : IsTop t) :
    stratifiedChainsColumn p L (dim t) 0 ≅ stratumChains C σ p (L.line t) t where
  hom := biproduct.π (fun s : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦
        stratumChains C σ p (L.line s.val) s.val)
      ⟨t, by simp⟩
  inv := biproduct.ι (fun s : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦
        stratumChains C σ p (L.line s.val) s.val)
      ⟨t, by simp⟩
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun s ↦ ?_
    by_cases hs : s.val = t
    · obtain ⟨s, hs'⟩ := s
      obtain rfl : s = t := hs
      rw [biproduct.ι_π_self_assoc, Category.comp_id]
    · refine IsZero.eq_of_src ?_ _ _
      by_cases h0 : σ ⁻¹' {s.val} = ∅
      · exact isZero_stratumChains h h0 _
      obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 h0
      have hlt := h.dim_lt_of_lt ((mem_singleton_iff.1 hx).symm ▸ lt_of_le_of_ne (ht s.val) hs)
      rw [mem_preimage.1 hx |> mem_singleton_iff.1, s.property] at hlt
      simp at hlt
  inv_hom_id := biproduct.ι_π_self _ _

theorem stratifiedChainsColumnZeroIsoOfIsTop_hom (h : TauCeti.IsCellLike σ dim) {t : S}
    (ht : IsTop t) :
    (stratifiedChainsColumnZeroIsoOfIsTop p L h ht).hom =
      biproduct.π (fun s : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦
        stratumChains C σ p (L.line s.val) s.val)
      ⟨t, by simp⟩ :=
  (rfl)

theorem stratifiedChainsColumnZeroIsoOfIsTop_inv (h : TauCeti.IsCellLike σ dim) {t : S}
    (ht : IsTop t) :
    (stratifiedChainsColumnZeroIsoOfIsTop p L h ht).inv =
      biproduct.ι (fun s : {s : S // dim s = dim t - ↑(0 : ℕ)} ↦
        stratumChains C σ p (L.line s.val) s.val)
      ⟨t, by simp⟩ :=
  (rfl)

end ColumnZero

variable {t : S} (p : σ ⁻¹' Iio t)

/-- The point `p` of the boundary `M^{<t}` as a point of the closed stratum `M^{≤t}`. -/
abbrev closedStratumPoint : σ ⁻¹' Iic t :=
  ⟨p.val, preimage_mono Iio_subset_Iic_self p.property⟩

/-- The strata of codimension `i + 1` in `M^{≤t}`, of dimension `dim t`, are those of codimension
`i` in `M^{<t}`, of dimension `dim t - 1`: a stratum `s ≤ t` with `dim s < dim t` is not `t`. -/
def closedStratumColumnSuccEquiv (i : ℕ) :
    {s : Iic t // dim s = dim t - ↑(i + 1)} ≃ {s : Iio t // dim s = dim t - 1 - ↑i} where
  toFun s := ⟨⟨s.val.val, lt_of_le_of_ne s.val.property fun h ↦ by
    have := s.property; rw [h] at this; push_cast at this; omega⟩, by
    have := s.property; dsimp only; push_cast at this ⊢; omega⟩
  invFun s := ⟨⟨s.val.val, le_of_lt s.val.property⟩, by
    have := s.property; dsimp only; push_cast; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem closedStratumColumnSuccEquiv_apply_val_val (i : ℕ)
    (s : {s : Iic t // dim s = dim t - ↑(i + 1)}) :
    (closedStratumColumnSuccEquiv i s).val.val = s.val.val :=
  (rfl)

@[simp]
theorem closedStratumColumnSuccEquiv_symm_apply_val_val (i : ℕ)
    (s : {s : Iio t // dim s = dim t - 1 - ↑i}) :
    ((closedStratumColumnSuccEquiv i).symm s).val.val = s.val.val :=
  (rfl)

section Pieces

variable [Preadditive C] (L : StratumLines σ dim C)

/-- For `s < t` and a point `p` of `M^{<t}`, the isomorphism of the relative chains of the closed
stratum of `s` in `M^{≤t}` with those of the closed stratum of `s` in `M^{<t}`, both relative to
the complement of `p` and with coefficients in the line of `s`: both are isomorphic to the
relative chains of the closed stratum of `s` in `M`. -/
def closedStratumPieceIso {s : S} (hst : s < t) :
    stratumChains C ((Iic t).restrictPreimage σ) (closedStratumPoint p)
        ((L.restrictPreimage (Iic t)).line ⟨s, hst.le⟩) ⟨s, hst.le⟩ ≅
      stratumChains C ((Iio t).restrictPreimage σ) p
        ((L.restrictPreimage (Iio t)).line ⟨s, hst⟩) ⟨s, hst⟩ :=
  stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) (closedStratumPoint p) (L.line s)
      ⟨s, hst.le⟩ ≪≫
    (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p (L.line s) ⟨s, hst⟩).symm

theorem closedStratumPieceIso_hom {s : S} (hst : s < t) :
    (closedStratumPieceIso p L hst).hom =
      (stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) (closedStratumPoint p) (L.line s)
          ⟨s, hst.le⟩).hom ≫
        (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p (L.line s) ⟨s, hst⟩).inv :=
  (rfl)

theorem closedStratumPieceIso_inv {s : S} (hst : s < t) :
    (closedStratumPieceIso p L hst).inv =
      (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p (L.line s) ⟨s, hst⟩).hom ≫
        (stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) (closedStratumPoint p) (L.line s)
          ⟨s, hst.le⟩).inv :=
  (rfl)

/-- The isomorphisms of chains of closed strata of `M^{≤t}` and `M^{<t}` commute with the stratum
maps of the restricted lines. -/
@[reassoc]
theorem closedStratumPieceIso_hom_comp_stratumChainsMap {s u : S} (hst : s < t) (hut : u < t)
    (hsu : s < u) (hdim : dim u = dim s + 1) :
    (closedStratumPieceIso p L hst).hom ≫
        stratumChainsMap p (L.restrictPreimage (Iio t)) (s := ⟨s, hst⟩) (t := ⟨u, hut⟩) hsu
          hdim =
      stratumChainsMap (closedStratumPoint p) (L.restrictPreimage (Iic t))
          (s := ⟨s, hst.le⟩) (t := ⟨u, hut.le⟩) hsu hdim ≫
        (closedStratumPieceIso p L hut).hom := by
  -- The lines of the two restrictions are those of `L` only after unfolding
  -- `StratumLines.restrictPreimage`, which `rw` does not do, so the steps are composed as terms.
  have h₁ := stratumChainsRestrictPreimageIso_hom_comp_stratumChainsMap (IsLowerSet.Iio t) p L
    (s := ⟨s, hst⟩) (t := ⟨u, hut⟩) hsu hdim
  have h₂ := stratumChainsRestrictPreimageIso_hom_comp_stratumChainsMap (IsLowerSet.Iic t)
    (closedStratumPoint p) L (s := ⟨s, hst.le⟩) (t := ⟨u, hut.le⟩) hsu hdim
  have h₁' := (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 h₁.symm).trans (Category.assoc ..))
  rw [closedStratumPieceIso_hom, closedStratumPieceIso_hom]
  exact (Category.assoc ..).trans ((congrArg (_ ≫ ·) h₁').trans ((Category.assoc ..).symm.trans
    ((congrArg (· ≫ _) h₂).trans (Category.assoc ..))))

end Pieces

section Columns

variable [Abelian C] [Finite S] (L : StratumLines σ dim C)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The column of index `i + 1` of the double complex of stratified chains of the closed stratum
`M^{≤t}` at `p`, of dimension `dim t`, is isomorphic to the column of index `i` of that of its
boundary `M^{<t}` at `p`, of dimension `dim t - 1`: on the summand of each stratum `s < t` with
`dim s = dim t - 1 - i` it is `SymplecticGeometry.closedStratumPieceIso`, without a sign. -/
def closedStratumColumnSuccIso (i : ℕ) :
    stratifiedChainsColumn (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t) (i + 1) ≅
      stratifiedChainsColumn p (L.restrictPreimage (Iio t)) (dim t - 1) i :=
  biproduct.whiskerEquiv (closedStratumColumnSuccEquiv i) fun s ↦
    (closedStratumPieceIso p L (closedStratumColumnSuccEquiv i s).val.property).symm

/-- On the summand of a stratum `s < t`, the isomorphism of columns is
`SymplecticGeometry.closedStratumPieceIso` into the summand of `s`. -/
@[reassoc]
theorem ι_closedStratumColumnSuccIso_hom (i : ℕ) {s : S} (hst : s < t)
    (hs : dim s = dim t - ↑(i + 1)) :
    biproduct.ι (fun s : {s : Iic t // dim s = dim t - ↑(i + 1)} ↦
          stratumChains C ((Iic t).restrictPreimage σ) (closedStratumPoint p)
            ((L.restrictPreimage (Iic t)).line s.val) s.val)
        ⟨⟨s, hst.le⟩, hs⟩ ≫
        (closedStratumColumnSuccIso p L i).hom =
      (closedStratumPieceIso p L hst).hom ≫
        biproduct.ι (fun s : {s : Iio t // dim s = dim t - 1 - ↑i} ↦
          stratumChains C ((Iio t).restrictPreimage σ) p ((L.restrictPreimage (Iio t)).line s.val)
            s.val)
          ⟨⟨s, hst⟩, by dsimp only; push_cast at hs; omega⟩ := by
  -- The summands of `biproduct.whiskerEquiv` are indexed by `closedStratumColumnSuccEquiv i`
  -- applied to the index, which is the index of the right side only after unfolding the
  -- equivalence; `rw` does not see this, so the step is closed as a term.
  exact biproduct.ι_desc _ _

/-- The projection of the isomorphism of columns to the summand of a stratum `s < t` is the
projection to the summand of `s` followed by `SymplecticGeometry.closedStratumPieceIso`. -/
@[reassoc]
theorem closedStratumColumnSuccIso_hom_π (i : ℕ) {s : S} (hst : s < t)
    (hs : dim s = dim t - 1 - ↑i) :
    (closedStratumColumnSuccIso p L i).hom ≫
        biproduct.π (fun s : {s : Iio t // dim s = dim t - 1 - ↑i} ↦
          stratumChains C ((Iio t).restrictPreimage σ) p ((L.restrictPreimage (Iio t)).line s.val)
            s.val)
          ⟨⟨s, hst⟩, hs⟩ =
      biproduct.π (fun s : {s : Iic t // dim s = dim t - ↑(i + 1)} ↦
          stratumChains C ((Iic t).restrictPreimage σ) (closedStratumPoint p)
            ((L.restrictPreimage (Iic t)).line s.val) s.val)
          ⟨⟨s, hst.le⟩, by dsimp only; push_cast; omega⟩ ≫
        (closedStratumPieceIso p L hst).hom := by
  refine biproduct.hom_ext' _ _ fun r ↦ ?_
  obtain ⟨⟨r, hrt⟩, hr⟩ := r
  have hrt' : r < t := lt_of_le_of_ne hrt (ne_of_apply_ne dim (by
    have : dim r = _ := hr; push_cast at this; omega))
  rw [ι_closedStratumColumnSuccIso_hom_assoc p L i hrt' hr]
  by_cases hrs : r = s
  · subst hrs
    rw [biproduct.ι_π_self, Category.comp_id, biproduct.ι_π_self_assoc]
  · have hne {J : Set S} {k : ℤ} {a b : {s : J // dim s = k}} (h : a.val.val ≠ b.val.val) :
        a ≠ b := fun e ↦ h (congrArg (fun x ↦ x.val.val) e)
    rw [biproduct.ι_π_ne _ (hne hrs), comp_zero, biproduct.ι_π_ne_assoc _ (hne hrs), zero_comp]

/-- The isomorphisms of columns carry the first differential of the double complex of
`M^{≤t}`, from the column of index `i + 2` to that of index `i + 1`, to that of `M^{<t}`, from
the column of index `i + 1` to that of index `i`. -/
@[reassoc]
theorem stratifiedChainsColumnD_comp_closedStratumColumnSuccIso_hom (i : ℕ) :
    stratifiedChainsColumnD (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t) (i + 1) ≫
        (closedStratumColumnSuccIso p L i).hom =
      (closedStratumColumnSuccIso p L (i + 1)).hom ≫
        stratifiedChainsColumnD p (L.restrictPreimage (Iio t)) (dim t - 1) i := by
  refine biproduct.hom_ext' _ _ fun r ↦ biproduct.hom_ext _ _ fun u ↦ ?_
  obtain ⟨⟨r, hrt⟩, hr⟩ := r
  obtain ⟨⟨u, hut⟩, hu⟩ := u
  have hrt' : r < t := lt_of_le_of_ne hrt (ne_of_apply_ne dim (by
    have : dim r = _ := hr; push_cast at this; omega))
  rw [Category.assoc, Category.assoc, closedStratumColumnSuccIso_hom_π p L i hut hu,
    ι_closedStratumColumnSuccIso_hom_assoc p L (i + 1) hrt' hr]
  simp only [Category.assoc]
  by_cases hru : r < u
  · rw [ι_stratifiedChainsColumnD_π_of_lt_assoc _ _ _ _ _ _ hru,
      ι_stratifiedChainsColumnD_π_of_lt _ _ _ _ _ _ hru,
      closedStratumPieceIso_hom_comp_stratumChainsMap]
  · rw [ι_stratifiedChainsColumnD_π_of_not_lt_assoc _ _ _ _ _ _ hru,
      ι_stratifiedChainsColumnD_π_of_not_lt _ _ _ _ _ _ hru, zero_comp, comp_zero]

/-- The column of index `0` of the double complex of stratified chains of the closed stratum
`M^{≤t}` at `p`, of dimension `dim t`, is isomorphic to the relative chains of
`(M^{≤t}, M^{≤t} \ {p})`, the closed stratum of `t` in `M^{≤t}`, with coefficients in the line of
`t`. -/
def closedStratumColumnZeroIso (h : TauCeti.IsCellLike σ dim) :
    stratifiedChainsColumn (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t) 0 ≅
      stratumChains C ((Iic t).restrictPreimage σ) (closedStratumPoint p) (L.line t)
        ⟨t, le_rfl⟩ :=
  stratifiedChainsColumnZeroIsoOfIsTop (closedStratumPoint p) (L.restrictPreimage (Iic t))
    (h.restrictPreimage (IsLowerSet.Iic t)) (t := ⟨t, le_rfl⟩) fun s ↦ s.property

theorem closedStratumColumnZeroIso_hom (h : TauCeti.IsCellLike σ dim) :
    (closedStratumColumnZeroIso p L h).hom =
      biproduct.π (fun s : {s : Iic t // dim s = dim t - ↑(0 : ℕ)} ↦
          stratumChains C ((Iic t).restrictPreimage σ) (closedStratumPoint p)
            ((L.restrictPreimage (Iic t)).line s.val) s.val)
        ⟨⟨t, le_rfl⟩, by simp⟩ :=
  (rfl)

theorem closedStratumColumnZeroIso_inv (h : TauCeti.IsCellLike σ dim) :
    (closedStratumColumnZeroIso p L h).inv =
      biproduct.ι (fun s : {s : Iic t // dim s = dim t - ↑(0 : ℕ)} ↦
          stratumChains C ((Iic t).restrictPreimage σ) (closedStratumPoint p)
            ((L.restrictPreimage (Iic t)).line s.val) s.val)
        ⟨⟨t, le_rfl⟩, by simp⟩ :=
  (rfl)

end Columns

end SymplecticGeometry

end
