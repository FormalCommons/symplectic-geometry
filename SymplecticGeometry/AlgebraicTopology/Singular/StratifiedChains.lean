/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.TotalComplex
public import SymplecticGeometry.Topology.Stratification.CellLike
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.Topology.Stratification.Dimension

/-!
# Stratified relative chains at a point

Let `M` be a space with a cell-like stratification `σ : M → S` by a finite poset, with dimension
function `dim : S → ℤ` (`TauCeti.IsCellLike`), and let `p : M`. This file builds the stratified
relative singular chains of `(M, M \ {p})` of Pardon's Example 6.2.1 as the total complex of a
double complex, and, at a point off the boundary of a manifold, their map to the relative singular
chains of `(M, M \ {p})`.

* `SymplecticGeometry.StratumLines σ dim C`: a coefficient object `line s` of a preadditive
  category for each stratum, with isomorphisms `line s ≅ line t` (the coboundaries) for `s < t`
  and `dim t = dim s + 1`. The hypothesis on them (`coboundary_comp_coboundary`) is that for
  `s < u` with `dim u = dim s + 2`, the stratum of `s` nonempty, and two distinct strata
  `t ≠ t'` in between, the composites through `t` and through `t'` differ by the sign `-1`.
  Nothing is asked when the stratum of `s` is empty: a cell-like stratification constrains
  nothing there, and may then have any number of strata in between. For the orientation lines
  of an implicit atlas, this is derived later from the orientation data; here it is a datum.
* `SymplecticGeometry.stratumPair σ p s`: the pair `(M^{≤s}, M^{≤s} \ {p})`, and
  `SymplecticGeometry.stratumChains`: its relative singular chains with coefficients in
  `line s`, Tau Ceti's `TopPair.singularChainComplexFunctor`. For `ℤ`-modules these are the
  chains with integer coefficients tensored with the line.
* `SymplecticGeometry.stratumChainsMap`: for `s < t` with `dim t = dim s + 1`, the map induced by
  the inclusion `M^{≤s} ⊆ M^{≤t}` and the coboundary. The composite of two of them through a
  stratum of dimension `dim s + 1` depends only on the two ends and the composite of the
  coboundaries (`SymplecticGeometry.stratumChainsMap_comp_stratumChainsMap`).
* `SymplecticGeometry.stratifiedChainsDoubleComplex p L d h`: the double complex whose column
  of index `i : ℕ` is the sum over the strata of codimension `i` (that is, `dim s = d - i`) of
  their chains, with the stratum maps as first differential. Its square vanishes
  (`SymplecticGeometry.stratifiedChainsColumnD_comp_stratifiedChainsColumnD`): through the
  diamond property of cell-like stratifications (`TauCeti.IsCellLike.ncard_Ioo_eq_two`) exactly
  two strata lie between two strata of codimension two when the lower stratum is nonempty, and
  their contributions cancel by the sign hypothesis; when the lower stratum is empty, so is its
  closed stratum (`TauCeti.IsCellLike.preimage_Iic_eq_empty_iff`), and its relative chains vanish.
* `SymplecticGeometry.stratifiedChains`: the total complex, with Mathlib's signs
  (`HomologicalComplex₂.total`). Its degree `n` is the sum of the pieces of the strata `s` of
  codimension `i` in degree `j` with `i + j = n` (`SymplecticGeometry.stratifiedChainsι` and
  `SymplecticGeometry.stratifiedChains_hom_ext`), and its differential is given on each piece by
  `SymplecticGeometry.stratifiedChainsι_D₁` and `SymplecticGeometry.stratifiedChainsι_D₂`.
* `SymplecticGeometry.stratifiedChainsToPointCompl`: when `M` is a manifold with boundary
  `(univ, B)` of dimension `d` (`TauCeti.IsManifoldBoundaryPair`) and `p ∉ B`, the chain map
  to the relative chains `SymplecticGeometry.pointComplChains` of `(M, M \ {p})` with
  coefficients in `R` that Pardon's proof of Proposition 6.2.3 uses at a point. It is given by
  morphisms `e t : L.line t ⟶ R` for the strata `t` of codimension `0`: on their chains it is
  `e t` on the coefficients followed by the map of the inclusion `M^{≤t} ⊆ M`
  (`SymplecticGeometry.stratifiedChainsι_stratifiedChainsToPointCompl_f_zero`), and on the
  chains of the other strata it is zero
  (`SymplecticGeometry.stratifiedChainsι_stratifiedChainsToPointCompl_f_succ`). It is Tau
  Ceti's `HomologicalComplex₂.totalAugmentation` of the map from the column `0`. The morphisms
  `e t` are asked to satisfy a sign condition like `StratumLines.coboundary_comp_coboundary`:
  for a nonempty stratum `s` of dimension `d - 1` and distinct strata `t ≠ t'` above it, the
  coboundary of `s` followed by `e t` is minus the one followed by `e t'`. The map commutes
  with the differentials because the strata of dimension `d - 1` contribute nothing
  (`SymplecticGeometry.stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl`).
  If `p` is not in the closed stratum of such a stratum `s`, its chains vanish. Otherwise a
  chart at `p` missing `B`
  (`TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_of_notMem`) contains a point of
  the open stratum of `s` off `B` (`TauCeti.IsManifoldBoundaryPair.inter_diff_nonempty`), so
  exactly two strata lie above `s` (`TauCeti.IsCellLikeOn.ncard_Ioi_eq_two`), both of
  dimension `d` (`TauCeti.IsCellLikeOn.dim_eq_of_lt`), and their terms cancel by the sign
  condition. For an implicit atlas, the lines of the top strata are identified with the
  coefficients only locally, through locally constant signs; at the single point `p` the
  identification is one morphism per stratum, given as data, so nothing local is needed here.

Strata of dimension larger than `d` appear in no column. For a manifold of dimension `d` those
strata are empty (Pardon, Lemma 6.1.5, `TauCeti.IsCellLikeOn.dim_le_of_isManifoldBoundaryPair`).

## Signs

On the piece of a stratum `s` of codimension `i = d - dim s`, the differential of the total
complex is the sum of the stratum maps, with no sign, and of `(-1) ^ i` times the boundary of
relative chains (`SymplecticGeometry.stratifiedChainsι_D₂`). Pardon gives the line of `s` the
parity `d - dim s` and makes the coboundaries odd. With the line written to the left of the
chains, `o_s ⊗ C_*`, the Koszul rule gives exactly these signs: the odd coboundary meets nothing
before it, and the boundary of chains passes the line, of parity `i`. With the line written to
the right, `C_* ⊗ o_s`, as the plan writes its lines, the Koszul isomorphism
`c ⊗ o ↦ (-1) ^ (i * j) o ⊗ c`, for `c` of degree `j`, identifies that complex with this one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and
  Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

/-- Coefficient lines on the strata of a stratification `σ : M → S` with a dimension function:
an object `line s` for each stratum, an isomorphism `line s ≅ line t` (a coboundary) for `s < t`
with `dim t = dim s + 1`, and the condition that the two composites of coboundaries around a
diamond `s < t, t' < u` with `t ≠ t'`, `dim u = dim s + 2` and the stratum of `s` nonempty
differ by the sign `-1`. -/
structure StratumLines {S : Type} [PartialOrder S] {M : Type w} (σ : M → S) (dim : S → ℤ)
    (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- The line of a stratum. -/
  line : S → C
  /-- The coboundary from the line of `s` to the line of a stratum `t > s` of one dimension
  more. -/
  coboundary ⦃s t : S⦄ (hst : s < t) (hdim : dim t = dim s + 1) : line s ≅ line t
  /-- The composites of coboundaries through two distinct strata of a diamond whose bottom
  stratum is nonempty differ by the sign `-1`. -/
  coboundary_comp_coboundary ⦃s t t' u : S⦄ (hs₀ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (htu : t < u)
    (hst' : s < t') (ht'u : t' < u) (hne : t ≠ t') (hs : dim t = dim s + 1) (hu : dim u = dim t + 1)
    (hs' : dim t' = dim s + 1) (hu' : dim u = dim t' + 1) :
    (coboundary hst hs).hom ≫ (coboundary htu hu).hom =
      -((coboundary hst' hs').hom ≫ (coboundary ht'u hu').hom)

variable {S : Type} [PartialOrder S] (dim : S → ℤ) (C : Type u) [Category.{v} C]
  {M : Type w} [TopologicalSpace M] (σ : M → S) (p : M)

/-- The pair `(M^{≤s}, M^{≤s} \ {p})` of the closed stratum of `s` and its complement of `p`. -/
abbrev stratumPair (s : S) : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of M) (sdiff_subset : σ ⁻¹' Iic s \ {p} ⊆ σ ⁻¹' Iic s)

/-- The inclusion of pairs `(M^{≤s}, M^{≤s} \ {p}) ⟶ (M^{≤t}, M^{≤t} \ {p})` for `s ≤ t`. -/
def stratumPairMap {s t : S} (hst : s ≤ t) : stratumPair σ p s ⟶ stratumPair σ p t :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (preimage_mono (Iic_subset_Iic.2 hst)))
    fun _ hx ↦ sdiff_subset_sdiff_left (preimage_mono (Iic_subset_Iic.2 hst)) hx

theorem stratumPairMap_def {s t : S} (hst : s ≤ t) :
    stratumPairMap σ p hst =
      TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (preimage_mono (Iic_subset_Iic.2 hst)))
        fun _ hx ↦ sdiff_subset_sdiff_left (preimage_mono (Iic_subset_Iic.2 hst)) hx :=
  (rfl)

/-- The inclusions of pairs of closed strata compose. -/
@[reassoc (attr := simp)]
theorem stratumPairMap_comp_stratumPairMap {s t u : S} (hst : s ≤ t) (htu : t ≤ u) :
    stratumPairMap σ p hst ≫ stratumPairMap σ p htu = stratumPairMap σ p (hst.trans htu) := by
  rw [stratumPairMap, stratumPairMap, stratumPairMap, ← TopPair.ofInclusionMap_comp]
  simp only [ContinuousMap.inclusion_comp_inclusion]

section Preadditive

variable [HasCoproducts.{w} C] [Preadditive C]

/-- The relative singular chains of `(M^{≤s}, M^{≤s} \ {p})` with coefficients in `R`. -/
abbrev stratumChains (R : C) (s : S) : ChainComplex C ℕ :=
  ((TopPair.singularChainComplexFunctor C).obj R).obj (stratumPair σ p s)

variable {σ dim C} (L : StratumLines σ dim C)

/-- The map from the chains of `s` to those of `t`, for `s < t` with `dim t = dim s + 1`: the
coboundary on the coefficients, followed by the map induced by the inclusion `M^{≤s} ⊆ M^{≤t}`. -/
def stratumChainsMap {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumChains C σ p (L.line s) s ⟶ stratumChains C σ p (L.line t) t :=
  ((TopPair.singularChainComplexFunctor C).map (L.coboundary hst hdim).hom).app _ ≫
    ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map (stratumPairMap σ p hst.le)

theorem stratumChainsMap_def {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumChainsMap p L hst hdim =
      ((TopPair.singularChainComplexFunctor C).map (L.coboundary hst hdim).hom).app _ ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (stratumPairMap σ p hst.le) :=
  (rfl)

/-- The composite of two stratum maps is the map induced by the inclusion `M^{≤s} ⊆ M^{≤u}` and
the composite of the coboundaries. -/
@[reassoc]
theorem stratumChainsMap_comp_stratumChainsMap {s t u : S} (hst : s < t) (htu : t < u)
    (hs : dim t = dim s + 1) (hu : dim u = dim t + 1) :
    stratumChainsMap p L hst hs ≫ stratumChainsMap p L htu hu =
      ((TopPair.singularChainComplexFunctor C).map
          ((L.coboundary hst hs).hom ≫ (L.coboundary htu hu).hom)).app _ ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line u)).map
          (stratumPairMap σ p (hst.trans htu).le) := by
  simp only [stratumChainsMap, Category.assoc, Functor.map_comp, NatTrans.comp_app]
  rw [((TopPair.singularChainComplexFunctor C).map (L.coboundary htu hu).hom).naturality_assoc,
    ← Functor.map_comp, stratumPairMap_comp_stratumPairMap]

variable {p} in
/-- The chains of an empty stratum of a cell-like stratification vanish, since its closed
stratum is empty. -/
theorem isZero_stratumChains (h : TauCeti.IsCellLike σ dim) {s : S} (hs : σ ⁻¹' {s} = ∅)
    (R : C) : IsZero (stratumChains C σ p R s) := by
  dsimp only [stratumChains]
  rw [TopPair.singularChainComplexFunctor_obj_obj]
  refine TopPair.isZero_singularChainComplex_of_surjective_map _ _ fun x ↦ ?_
  have hx : (x : σ ⁻¹' Iic s).val ∈ σ ⁻¹' Iic s := (x : σ ⁻¹' Iic s).property
  exact (eq_empty_iff_forall_notMem.1 ((h.preimage_Iic_eq_empty_iff).2 hs) _ hx).elim

end Preadditive

section Abelian

variable {σ dim C} [HasCoproducts.{w} C] [Abelian C] (L : StratumLines σ dim C) (d : ℤ)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The column of index `i` of the double complex: the sum over the strata of codimension `i`,
those with `dim s = d - i`, of their chains with coefficients in their lines. -/
abbrev stratifiedChainsColumn [Finite S] (i : ℕ) : ChainComplex C ℕ :=
  ⨁ fun s : {s : S // dim s = d - i} ↦ stratumChains C σ p (L.line s.val) s.val

/-- The first differential of the double complex, from the column of codimension `i + 1` to that
of codimension `i`: the matrix of the stratum maps. -/
def stratifiedChainsColumnD [Finite S] (i : ℕ) :
    stratifiedChainsColumn p L d (i + 1) ⟶ stratifiedChainsColumn p L d i :=
  open scoped Classical in
  biproduct.matrix fun (s : {s : S // dim s = d - ↑(i + 1)}) (t : {t : S // dim t = d - ↑i}) ↦
    if hst : s.val < t.val then
      stratumChainsMap p L hst (by have := s.property; have := t.property; push_cast at *; omega)
    else 0

/-- The component of the first differential from the chains of `s` to those of `t > s` is the
stratum map. -/
@[reassoc]
theorem ι_stratifiedChainsColumnD_π_of_lt [Finite S] (i : ℕ)
    (s : {s : S // dim s = d - ↑(i + 1)}) (t : {s : S // dim s = d - i}) (hst : s.val < t.val) :
    biproduct.ι _ s ≫ stratifiedChainsColumnD p L d i ≫ biproduct.π _ t =
      stratumChainsMap p L hst
        (by have := s.property; have := t.property; push_cast at *; omega) := by
  rw [stratifiedChainsColumnD, biproduct.matrix_π, biproduct.ι_desc]
  simp only [hst, ↓reduceDIte]

/-- The component of the first differential from the chains of `s` to those of `t` vanishes
unless `s < t`. -/
@[reassoc]
theorem ι_stratifiedChainsColumnD_π_of_not_lt [Finite S] (i : ℕ)
    (s : {s : S // dim s = d - ↑(i + 1)}) (t : {s : S // dim s = d - i})
    (hst : ¬s.val < t.val) :
    biproduct.ι _ s ≫ stratifiedChainsColumnD p L d i ≫ biproduct.π _ t = 0 := by
  rw [stratifiedChainsColumnD, biproduct.matrix_π, biproduct.ι_desc]
  simp only [hst, ↓reduceDIte]

/-- The first differential of the double complex squares to zero. -/
theorem stratifiedChainsColumnD_comp_stratifiedChainsColumnD [Finite S]
    (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    stratifiedChainsColumnD p L d (i + 1) ≫ stratifiedChainsColumnD p L d i = 0 := by
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun s ↦ biproduct.hom_ext _ _ fun u ↦ ?_
  rw [comp_zero, zero_comp, ← Category.id_comp (stratifiedChainsColumnD p L d i),
    ← biproduct.total]
  have hι (k : ℕ) (s : {s : S // dim s = d - ↑(k + 1)}) (t : {t : S // dim t = d - ↑k})
      {Z : ChainComplex C ℕ} (g : stratumChains C σ p (L.line t.val) t.val ⟶ Z) :
      biproduct.ι _ s ≫ stratifiedChainsColumnD p L d k ≫ biproduct.π _ t ≫ g =
        (if hst : s.val < t.val then stratumChainsMap p L hst
          (by have := s.property; have := t.property; push_cast at *; omega) else 0) ≫ g := by
    split_ifs with hst
    · exact ι_stratifiedChainsColumnD_π_of_lt_assoc p L d k s t hst g
    · rw [ι_stratifiedChainsColumnD_π_of_not_lt_assoc p L d k s t hst g, zero_comp]
  have hι₀ (k : ℕ) (s : {s : S // dim s = d - ↑(k + 1)}) (t : {t : S // dim t = d - ↑k}) :
      biproduct.ι _ s ≫ stratifiedChainsColumnD p L d k ≫ biproduct.π _ t =
        if hst : s.val < t.val then stratumChainsMap p L hst
          (by have := s.property; have := t.property; push_cast at *; omega) else 0 := by
    simpa only [Category.comp_id] using hι k s t (𝟙 _)
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, hι, hι₀]
  -- If the stratum of `s` is empty, its chains vanish.
  by_cases hs0 : σ ⁻¹' {s.val} = ∅
  · exact (isZero_stratumChains h hs0 _).eq_of_src _ _
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hs0
  rw [mem_preimage, mem_singleton_iff] at hx
  by_cases hsu : s.val < u.val
  swap
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with h₁ h₂
    · exact absurd (h₁.trans h₂) hsu
    all_goals simp
  have hdim : dim u.val = dim (σ x) + 2 := by
    have := s.property; have := u.property; rw [hx]; push_cast at *; omega
  obtain ⟨a, b, hab, hIoo⟩ := ncard_eq_two.1 (h.ncard_Ioo_eq_two (hx ▸ hsu) hdim)
  rw [hx] at hIoo
  have ha : a ∈ Ioo s.val u.val := hIoo ▸ mem_insert a {b}
  have hb : b ∈ Ioo s.val u.val := hIoo ▸ mem_insert_of_mem a rfl
  have hda := h.dim_eq_add_one_of_mem_Ioo (hx ▸ ha) hdim
  have hdb := h.dim_eq_add_one_of_mem_Ioo (hx ▸ hb) hdim
  rw [hx] at hda hdb
  have hs := s.property
  have hu := u.property
  let a' : {s : S // dim s = d - ↑(i + 1)} := ⟨a, by push_cast at *; omega⟩
  let b' : {s : S // dim s = d - ↑(i + 1)} := ⟨b, by push_cast at *; omega⟩
  rw [Fintype.sum_eq_add a' b' (fun e ↦ hab (congrArg Subtype.val e)) fun t ht ↦ ?_]
  · rw [hx] at hdim
    simp only [a', b', ha.1, ha.2, hb.1, hb.2, ↓reduceDIte]
    rw [stratumChainsMap_comp_stratumChainsMap, stratumChainsMap_comp_stratumChainsMap,
      ← Preadditive.add_comp, ← NatTrans.app_add, ← Functor.map_add,
      L.coboundary_comp_coboundary ⟨x, hx⟩ ha.1 ha.2 hb.1 hb.2 hab, neg_add_cancel,
      Functor.map_zero,
      NatTrans.app_zero, zero_comp]
    all_goals omega
  · have htIoo : t.val ∉ Ioo s.val u.val := by
      rw [hIoo]
      rintro (e | e)
      · exact ht.1 (Subtype.ext e)
      · exact ht.2 (Subtype.ext e)
    split_ifs with h₁ h₂
    · exact absurd ⟨h₁, h₂⟩ htIoo
    all_goals simp

section FiniteStrata

variable [Finite S]

/-- The double complex of stratified relative chains at `p`: its column of index `i` is the sum
of the relative chains of the strata of codimension `i`, those with `dim s = d - i`, with
coefficients in their lines, and its first differential is given by the stratum maps. -/
def stratifiedChainsDoubleComplex (h : TauCeti.IsCellLike σ dim) :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (stratifiedChainsColumn p L d) (stratifiedChainsColumnD p L d)
    (stratifiedChainsColumnD_comp_stratifiedChainsColumnD p L d h)

/-- The column of index `i` of `stratifiedChainsDoubleComplex` is `stratifiedChainsColumn`. -/
def stratifiedChainsDoubleComplexXIso (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    (stratifiedChainsDoubleComplex p L d h).X i ≅ stratifiedChainsColumn p L d i :=
  Iso.refl _

/-- The first differential of `stratifiedChainsDoubleComplex` is the matrix of stratum maps
`stratifiedChainsColumnD`. -/
theorem stratifiedChainsDoubleComplex_d (h : TauCeti.IsCellLike σ dim) (i : ℕ) :
    (stratifiedChainsDoubleComplex p L d h).d (i + 1) i =
      (stratifiedChainsDoubleComplexXIso p L d h (i + 1)).hom ≫
        stratifiedChainsColumnD p L d i ≫ (stratifiedChainsDoubleComplexXIso p L d h i).inv := by
  -- `stratifiedChainsDoubleComplexXIso` is the identity, so this is `ChainComplex.of_d`.
  exact (ChainComplex.of_d _ _ i).trans (Category.id_comp _).symm |>.trans
    (congrArg _ (Category.comp_id _).symm)

/-- The stratified relative singular chains of `(M, M \ {p})` (Pardon, Example 6.2.1): the total
complex of `stratifiedChainsDoubleComplex`, with Mathlib's signs. -/
abbrev stratifiedChains (h : TauCeti.IsCellLike σ dim) : ChainComplex C ℕ :=
  (stratifiedChainsDoubleComplex p L d h).total (ComplexShape.down ℕ)

/-- The inclusion of the degree-`j` chains of a stratum `s` of codimension `i` into the degree
`n = i + j` of the stratified chains. -/
def stratifiedChainsι (h : TauCeti.IsCellLike σ dim) (s : S) (i j n : ℕ) (hs : dim s = d - i)
    (hn : i + j = n) :
    (stratumChains C σ p (L.line s) s).X j ⟶ (stratifiedChains p L d h).X n :=
  (biproduct.ι (fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)
      ⟨s, hs⟩).f j ≫ (stratifiedChainsDoubleComplexXIso p L d h i).inv.f j ≫
    (stratifiedChainsDoubleComplex p L d h).ιTotal (ComplexShape.down ℕ) i j n hn

/-- The degree `n` of the stratified chains is the sum of the degree-`j` chains of the strata of
codimension `i`, over `i + j = n`: morphisms out of it agree when they agree on each of these
pieces. -/
theorem stratifiedChains_hom_ext (h : TauCeti.IsCellLike σ dim) {n : ℕ} {A : C}
    {f g : (stratifiedChains p L d h).X n ⟶ A}
    (H : ∀ (s : S) (i j : ℕ) (hs : dim s = d - i) (hn : i + j = n),
      stratifiedChainsι p L d h s i j n hs hn ≫ f = stratifiedChainsι p L d h s i j n hs hn ≫ g) :
    f = g := by
  refine HomologicalComplex₂.total.hom_ext _ fun i j hn ↦ ?_
  classical
  have := Fintype.ofFinite S
  let F := fun s : {s : S // dim s = d - ↑i} ↦ stratumChains C σ p (L.line s.val) s.val
  let e := stratifiedChainsDoubleComplexXIso p L d h i
  have hid : 𝟙 (((stratifiedChainsDoubleComplex p L d h).X i).X j) =
      ∑ s, e.hom.f j ≫ (biproduct.π F s).f j ≫ (biproduct.ι F s).f j ≫ e.inv.f j := by
    have h₁ : 𝟙 ((stratifiedChainsDoubleComplex p L d h).X i) =
        e.hom ≫ (∑ s, biproduct.π F s ≫ biproduct.ι F s) ≫ e.inv := by
      rw [biproduct.total, Category.id_comp, Iso.hom_inv_id]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc] at h₁
    simpa using congrArg (fun φ ↦ φ.f j) h₁ |>.trans
      ((HomologicalComplex.eval C (ComplexShape.down ℕ) j).map_sum _ Finset.univ)
  rw [← Category.id_comp (HomologicalComplex₂.ιTotal _ _ i j n hn ≫ f),
    ← Category.id_comp (HomologicalComplex₂.ιTotal _ _ i j n hn ≫ g), hid]
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine congrArg _ (congrArg _ ?_)
  simpa only [stratifiedChainsι, Category.assoc] using H s.val i j s.property hn

/-- **The vertical sign.** On the degree-`(j + 1)` chains of a stratum `s` of codimension `i`,
the part of the differential of the stratified chains that comes from the relative chains of `s`
is `(-1) ^ i` times their boundary. -/
@[reassoc]
theorem stratifiedChainsι_D₂ (h : TauCeti.IsCellLike σ dim) (s : S) (i j n n' : ℕ)
    (hs : dim s = d - i) (hn : i + (j + 1) = n) (hn' : i + j = n') :
    stratifiedChainsι p L d h s i (j + 1) n hs hn ≫
        (stratifiedChainsDoubleComplex p L d h).D₂ (ComplexShape.down ℕ) n n' =
      ((-1 : ℤ) ^ i) • ((stratumChains C σ p (L.line s) s).d (j + 1) j ≫
        stratifiedChainsι p L d h s i j n' hs hn') := by
  simp only [stratifiedChainsι, Category.assoc, HomologicalComplex₂.ι_D₂]
  rw [
    HomologicalComplex₂.d₂_eq _ _ _ (by simp : (ComplexShape.down ℕ).Rel (j + 1) j) _ hn']
  rw [Units.smul_def, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    HomologicalComplex.Hom.comm_assoc, HomologicalComplex.Hom.comm_assoc]
  congr 1

/-- On the degree-`0` chains, the part of the differential of the stratified chains that comes
from the relative chains vanishes. -/
theorem stratifiedChainsι_D₂_zero (h : TauCeti.IsCellLike σ dim) (s : S) (i n n' : ℕ)
    (hs : dim s = d - i) (hn : i + 0 = n) :
    stratifiedChainsι p L d h s i 0 n hs hn ≫
        (stratifiedChainsDoubleComplex p L d h).D₂ (ComplexShape.down ℕ) n n' = 0 := by
  simp only [stratifiedChainsι, Category.assoc, HomologicalComplex₂.ι_D₂]
  rw [
    HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), comp_zero, comp_zero]

/-- On the chains of a stratum of codimension `0`, the part of the differential of the
stratified chains that comes from the first differential vanishes. -/
theorem stratifiedChainsι_D₁_zero (h : TauCeti.IsCellLike σ dim) (s : S) (j n n' : ℕ)
    (hs : dim s = d - ↑(0 : ℕ)) (hn : 0 + j = n) :
    stratifiedChainsι p L d h s 0 j n hs hn ≫
        (stratifiedChainsDoubleComplex p L d h).D₁ (ComplexShape.down ℕ) n n' = 0 := by
  simp only [stratifiedChainsι, Category.assoc, HomologicalComplex₂.ι_D₁]
  rw [
    HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), comp_zero, comp_zero]

end FiniteStrata

/-- **The horizontal sign.** On the degree-`j` chains of a stratum `s` of codimension `i + 1`,
the part of the differential of the stratified chains that comes from the first differential is
the sum, with no sign, of the stratum maps to the strata `t > s` of codimension `i`. -/
@[reassoc]
theorem stratifiedChainsι_D₁ [Fintype S] [DecidableRel (α := S) (· < ·)]
    (h : TauCeti.IsCellLike σ dim) (s : S) (i j n n' : ℕ)
    (hs : dim s = d - ↑(i + 1)) (hn : i + 1 + j = n) (hn' : i + j = n') :
    stratifiedChainsι p L d h s (i + 1) j n hs hn ≫
        (stratifiedChainsDoubleComplex p L d h).D₁ (ComplexShape.down ℕ) n n' =
      ∑ t : {t : S // dim t = d - i},
        (if hst : s < t.val then
          (stratumChainsMap p L hst (by have := t.property; push_cast at *; omega)).f j
        else 0) ≫ stratifiedChainsι p L d h t.val i j n' t.property hn' := by
  simp only [stratifiedChainsι, Category.assoc, HomologicalComplex₂.ι_D₁]
  rw [
    HomologicalComplex₂.d₁_eq _ _ (by simp : (ComplexShape.down ℕ).Rel (i + 1) i) _ _ hn']
  have hε : (ComplexShape.down ℕ).ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (i + 1, j) = 1 :=
    by simp
  have hinv : (stratifiedChainsDoubleComplexXIso p L d h (i + 1)).inv.f j ≫
      (stratifiedChainsDoubleComplexXIso p L d h (i + 1)).hom.f j = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [hε, one_smul, stratifiedChainsDoubleComplex_d, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, Category.assoc, reassoc_of% hinv, Category.assoc,
    ← HomologicalComplex.comp_f_assoc, stratifiedChainsColumnD, biproduct.ι_matrix,
    biproduct.lift_eq,
    ← HomologicalComplex.eval_map, Functor.map_sum, Preadditive.sum_comp]
  refine Finset.sum_congr (by congr) fun t _ ↦ ?_
  split_ifs <;> simp

end Abelian

/-! ### The map to the relative chains at an interior point -/

section Interior

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} [TopologicalSpace M] (σ : M → S) (p : M)

/-- The pair `(M, M \ {p})`, as the pair of subsets `univ \ {p} ⊆ univ` of `M`. It is the pair
`TopPair.ofSubset {p}ᶜ` of local homology up to `TopPair.ofInclusionIsoOfSubset`. -/
abbrev pointComplPair : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of M) (sdiff_subset : (univ : Set M) \ {p} ⊆ univ)

/-- The inclusion of pairs `(M^{≤s}, M^{≤s} \ {p}) ⟶ (M, M \ {p})`. -/
def stratumPairToPointComplPair (s : S) : stratumPair σ p s ⟶ pointComplPair p :=
  TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M) _ _
    (ContinuousMap.inclusion (subset_univ (σ ⁻¹' Iic s)))
    fun _ hx ↦ sdiff_subset_sdiff_left (subset_univ _) hx

theorem stratumPairToPointComplPair_def (s : S) :
    stratumPairToPointComplPair σ p s =
      TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M) _ _
    (ContinuousMap.inclusion (subset_univ (σ ⁻¹' Iic s)))
        fun _ hx ↦ sdiff_subset_sdiff_left (subset_univ _) hx :=
  (rfl)

/-- The inclusions of pairs of closed strata are compatible with the inclusions into
`(M, M \ {p})`. -/
@[reassoc (attr := simp)]
theorem stratumPairMap_comp_stratumPairToPointComplPair {s t : S} (hst : s ≤ t) :
    stratumPairMap σ p hst ≫ stratumPairToPointComplPair σ p t =
      stratumPairToPointComplPair σ p s := by
  rw [stratumPairMap, stratumPairToPointComplPair, stratumPairToPointComplPair,
    ← TopPair.ofInclusionMap_comp]
  simp only [ContinuousMap.inclusion_comp_inclusion]

section Preadditive

variable [HasCoproducts.{w} C] [Preadditive C]

variable (C) in
/-- The relative singular chains of `(M, M \ {p})` with coefficients in `R`. -/
abbrev pointComplChains (R : C) : ChainComplex C ℕ :=
  ((TopPair.singularChainComplexFunctor C).obj R).obj (pointComplPair p)

/-- The map from the chains of a stratum `t` with coefficients in `X` to the relative chains of
`(M, M \ {p})` with coefficients in `R`: the map `f : X ⟶ R` on the coefficients, followed by the
map induced by the inclusion `M^{≤t} ⊆ M`. -/
def stratumChainsToPointCompl (t : S) {X R : C} (f : X ⟶ R) :
    stratumChains C σ p X t ⟶ pointComplChains C p R :=
  ((TopPair.singularChainComplexFunctor C).map f).app _ ≫
    ((TopPair.singularChainComplexFunctor C).obj R).map (stratumPairToPointComplPair σ p t)

theorem stratumChainsToPointCompl_def (t : S) {X R : C} (f : X ⟶ R) :
    stratumChainsToPointCompl σ p t f =
      ((TopPair.singularChainComplexFunctor C).map f).app _ ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map
          (stratumPairToPointComplPair σ p t) :=
  (rfl)

/-- The map from the chains of a stratum induced by the zero coefficient map is zero. -/
@[simp]
theorem stratumChainsToPointCompl_zero (t : S) (X R : C) :
    stratumChainsToPointCompl σ p t (0 : X ⟶ R) = 0 := by
  simp [stratumChainsToPointCompl]

/-- The map from the chains of a stratum is additive in the coefficient map. -/
theorem stratumChainsToPointCompl_add (t : S) {X R : C} (f g : X ⟶ R) :
    stratumChainsToPointCompl σ p t (f + g) =
      stratumChainsToPointCompl σ p t f + stratumChainsToPointCompl σ p t g := by
  simp [stratumChainsToPointCompl, Preadditive.add_comp]

variable {σ p} in
/-- The relative chains of `(M^{≤t}, M^{≤t} \ {p})` vanish when `p` does not lie in the closed
stratum of `t`. -/
theorem isZero_stratumChains_of_not_le {t : S} (ht : ¬σ p ≤ t) (X : C) :
    IsZero (stratumChains C σ p X t) := by
  dsimp only [stratumChains]
  rw [TopPair.singularChainComplexFunctor_obj_obj]
  refine TopPair.isZero_singularChainComplex_of_surjective_map _ _ fun x ↦ ⟨⟨x.val, ?_⟩, rfl⟩
  exact ⟨x.property, fun hx ↦ ht (mem_singleton_iff.1 hx ▸ x.property)⟩

variable {σ} (L : StratumLines σ dim C)

/-- A stratum map followed by the map to the relative chains of `(M, M \ {p})` is the map to them
from the lower stratum, with the coboundary composed into the coefficients. -/
@[reassoc]
theorem stratumChainsMap_comp_stratumChainsToPointCompl {s t : S} (hst : s < t)
    (hdim : dim t = dim s + 1) {R : C} (f : L.line t ⟶ R) :
    stratumChainsMap p L hst hdim ≫ stratumChainsToPointCompl σ p t f =
      stratumChainsToPointCompl σ p s ((L.coboundary hst hdim).hom ≫ f) := by
  simp only [stratumChainsMap, stratumChainsToPointCompl, Category.assoc, Functor.map_comp,
    NatTrans.comp_app]
  rw [((TopPair.singularChainComplexFunctor C).map f).naturality_assoc, ← Functor.map_comp,
    stratumPairMap_comp_stratumPairToPointComplPair]

end Preadditive

section Abelian

variable {σ} [HasCoproducts.{w} C] [Abelian C] (L : StratumLines σ dim C) (d : ℤ) [Finite S]
  {R : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The map from the column of codimension `0` of the double complex to the relative chains of
`(M, M \ {p})` with coefficients in `R`: on the chains of a stratum `t` with `dim t = d`, the map
`stratumChainsToPointCompl` for the given morphism `e t : L.line t ⟶ R`. -/
def stratifiedChainsColumnZeroToPointCompl (e : ∀ t, dim t = d → (L.line t ⟶ R)) :
    stratifiedChainsColumn p L d 0 ⟶ pointComplChains C p R :=
  biproduct.desc fun t ↦ stratumChainsToPointCompl σ p t.val
    (e t.val (by simpa using t.property))

/-- On the chains of a stratum `t` of codimension `0`, `stratifiedChainsColumnZeroToPointCompl` is
`stratumChainsToPointCompl` for `e t`. -/
@[reassoc]
theorem ι_stratifiedChainsColumnZeroToPointCompl (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (t : {t : S // dim t = d - ↑(0 : ℕ)}) :
    biproduct.ι _ t ≫ stratifiedChainsColumnZeroToPointCompl p L d e =
      stratumChainsToPointCompl σ p t.val (e t.val (by simpa using t.property)) :=
  biproduct.ι_desc _ _

variable {p}

/-- **The codimension-one strata cancel at an interior point.** Let `M` be a manifold with
boundary `(univ, B)` of dimension `d` with a cell-like stratification by a finite poset, and let
`p ∉ B`. Let the morphisms `e t : L.line t ⟶ R`, for `dim t = d`, satisfy the sign condition: for
a nonempty stratum `s` of dimension `d - 1` and distinct strata `t ≠ t'` above it, the composites
of the coboundaries of `s` with `e t` and with `e t'` differ by the sign `-1`. Then the first
differential of the double complex, followed by `stratifiedChainsColumnZeroToPointCompl`,
vanishes. -/
theorem stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl
    (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (hpB : p ∉ B) (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (he : ∀ ⦃s t t' : S⦄ (_ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (hst' : s < t') (_ : t ≠ t')
      (ht : dim t = dim s + 1) (ht' : dim t' = dim s + 1) (htd : dim t = d) (ht'd : dim t' = d),
      (L.coboundary hst ht).hom ≫ e t htd = -((L.coboundary hst' ht').hom ≫ e t' ht'd)) :
    stratifiedChainsColumnD p L d 0 ≫ stratifiedChainsColumnZeroToPointCompl p L d e = 0 := by
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun s ↦ ?_
  have hsd : dim s.val + 1 = d := by have := s.property; push_cast at this; omega
  rw [comp_zero, stratifiedChainsColumnD, stratifiedChainsColumnZeroToPointCompl,
    biproduct.matrix_desc, biproduct.ι_desc]
  have hterm (t : {t : S // dim t = d - ↑(0 : ℕ)}) :
      (if hst : s.val < t.val then
          stratumChainsMap p L hst
            (by have := s.property; have := t.property; push_cast at *; omega)
        else 0) ≫ stratumChainsToPointCompl σ p t.val (e t.val (by simpa using t.property)) =
        if hst : s.val < t.val then
          stratumChainsToPointCompl σ p s.val
            ((L.coboundary hst (by have := t.property; push_cast at *; omega)).hom ≫
              e t.val (by simpa using t.property))
        else 0 := by
    split_ifs with hst
    · exact stratumChainsMap_comp_stratumChainsToPointCompl p L hst _ _
    · exact zero_comp
  simp only [hterm]
  -- If `p` is not in the closed stratum of `s`, the chains of `s` vanish.
  by_cases hps : σ p ≤ s.val
  swap
  · exact (isZero_stratumChains_of_not_le hps _).eq_of_src _ _
  -- Otherwise an interior chart at `p` meets the open stratum of `s` at a point `z ∉ B`.
  obtain ⟨m, -, c, hpc, hcB⟩ := hM.exists_openPartialHomeomorph_of_notMem (mem_univ p) hpB
  obtain ⟨y, ⟨⟨z, hz, rfl⟩, hy⟩, hys⟩ := (h.isManifoldBoundaryPair s.val).inter_diff_nonempty
    hps (isOpen_univ.isOpenMap_subtypeVal _ c.open_source) ⟨⟨p, mem_univ p⟩, hpc, rfl⟩
  have hσy : σ z = s.val := (mem_Iic.1 hy).eq_of_not_lt hys
  have hyB : (z : M) ∉ B := hcB z hz
  -- Exactly two strata lie above `s`, both of dimension `d`.
  have hdim : dim (σ z) + 1 = d := hσy ▸ hsd
  obtain ⟨a, b, hab, hIoi⟩ := ncard_eq_two.1
    (h.isCellLikeOn_univ.ncard_Ioi_eq_two h.isStratification hM (mem_univ _) hyB hdim)
  rw [hσy] at hIoi
  have ha : s.val < a := mem_Ioi.1 (hIoi ▸ mem_insert a {b})
  have hb : s.val < b := mem_Ioi.1 (hIoi ▸ mem_insert_of_mem a rfl)
  have hda : dim a = d := h.isCellLikeOn_univ.dim_eq_of_lt hM (mem_univ _) hdim (hσy ▸ ha)
  have hdb : dim b = d := h.isCellLikeOn_univ.dim_eq_of_lt hM (mem_univ _) hdim (hσy ▸ hb)
  let a' : {t : S // dim t = d - ↑(0 : ℕ)} := ⟨a, by simpa using hda⟩
  let b' : {t : S // dim t = d - ↑(0 : ℕ)} := ⟨b, by simpa using hdb⟩
  rw [Fintype.sum_eq_add a' b' (fun h' ↦ hab (congrArg Subtype.val h')) fun t ht ↦ ?_]
  · simp only [a', b', ha, hb, ↓reduceDIte]
    rw [← stratumChainsToPointCompl_add,
      he ⟨z, hσy⟩ ha hb hab (by omega) (by omega) hda hdb, neg_add_cancel,
      stratumChainsToPointCompl_zero]
  · have htIoi : t.val ∉ Ioi s.val := by
      rw [hIoi]
      rintro (h' | h')
      · exact ht.1 (Subtype.ext h')
      · exact ht.2 (Subtype.ext h')
    simp only [show ¬s.val < t.val from htIoi, ↓reduceDIte]

variable (p) in
/-- **The map from the stratified chains to the relative chains at an interior point**: the
local form, at a point of a manifold, of the map in Pardon's proof of Proposition 6.2.3. Let `M`
be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification by a
finite poset, let `p ∉ B`, and let `e t : L.line t ⟶ R`, for the strata `t` of dimension `d`,
satisfy the sign condition of
`stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl`. The chain map from the
stratified chains at `p` to the relative chains of `(M, M \ {p})` with coefficients in `R` is
`stratumChainsToPointCompl` for `e t` on the chains of a stratum `t` of codimension `0`, and zero
on the chains of the strata of codimension at least one. Pardon's proof also shows that it is
a quasi-isomorphism; that is not proved here. -/
def stratifiedChainsToPointCompl (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (he : ∀ ⦃s t t' : S⦄ (_ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (hst' : s < t') (_ : t ≠ t')
      (ht : dim t = dim s + 1) (ht' : dim t' = dim s + 1) (htd : dim t = d) (ht'd : dim t' = d),
      (L.coboundary hst ht).hom ≫ e t htd = -((L.coboundary hst' ht').hom ≫ e t' ht'd)) :
    stratifiedChains p L d h ⟶ pointComplChains C p R :=
  (stratifiedChainsDoubleComplex p L d h).totalAugmentation
    ((stratifiedChainsDoubleComplexXIso p L d h 0).hom ≫
      stratifiedChainsColumnZeroToPointCompl p L d e) (by
    rw [stratifiedChainsDoubleComplex_d, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl L d h hM hpB e he,
      comp_zero])

variable (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
  (hpB : p ∉ B) (e : ∀ t, dim t = d → (L.line t ⟶ R))
  (he : ∀ ⦃s t t' : S⦄ (_ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (hst' : s < t') (_ : t ≠ t')
    (ht : dim t = dim s + 1) (ht' : dim t' = dim s + 1) (htd : dim t = d) (ht'd : dim t' = d),
    (L.coboundary hst ht).hom ≫ e t htd = -((L.coboundary hst' ht').hom ≫ e t' ht'd))

/-- On the degree-`n` chains of a stratum `t` of codimension `0`, the map from the stratified
chains to the relative chains of `(M, M \ {p})` is `stratumChainsToPointCompl` for `e t`. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsToPointCompl_f_zero (t : S) (n : ℕ)
    (ht : dim t = d - ↑(0 : ℕ)) (hn : 0 + n = n) :
    stratifiedChainsι p L d h t 0 n n ht hn ≫
        (stratifiedChainsToPointCompl p L d h hM hpB e he).f n =
      (stratumChainsToPointCompl σ p t (e t (by simpa using ht))).f n := by
  rw [stratifiedChainsι, stratifiedChainsToPointCompl, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_zero]
  simp only [← HomologicalComplex.comp_f, Iso.inv_hom_id_assoc,
    ι_stratifiedChainsColumnZeroToPointCompl]

/-- On the chains of a stratum of codimension at least one, the map from the stratified chains to
the relative chains of `(M, M \ {p})` vanishes. -/
@[reassoc]
theorem stratifiedChainsι_stratifiedChainsToPointCompl_f_succ (s : S) (i j n : ℕ)
    (hs : dim s = d - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsι p L d h s (i + 1) j n hs hn ≫
        (stratifiedChainsToPointCompl p L d h hM hpB e he).f n = 0 := by
  rw [stratifiedChainsι, stratifiedChainsToPointCompl, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_succ, comp_zero, comp_zero]

end Abelian

end Interior

end SymplecticGeometry

end
