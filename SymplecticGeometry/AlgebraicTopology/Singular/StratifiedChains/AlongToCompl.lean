/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopPair
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Along
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap

/-!
# The map from the stratified chains along a family of sets to the chains of `(M, M \ A)`

Let `M` be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification
`σ : M → S` by a finite poset, let `p ∉ B`, and let `e t : L.line t ⟶ R`, for the strata `t` of
dimension `d`, satisfy the sign condition at `p` (`StratumLines.IsTopSignCompatible`). This file
builds the chain map from the stratified chains along a family of sets `K`
(`SymplecticGeometry.stratifiedChainsAlong`) to the relative chains of `(M, M \ A)`, for a family
`K` in the open star of `p` and a set `A` that every closed stratum `M^{≤s}` of dimension `d`
meets only inside `K s`. The map at an interior point,
`SymplecticGeometry.stratifiedChainsToPointCompl`, from the stratified chains at `p` to the
relative chains of `(M, M \ {p})`, is its case `K = {p}`, `A = {p}`. The case of the family of a
collar segment (`SymplecticGeometry.CollarChartData.segmentFamily`) is a step of Pardon's proof
of Proposition 6.2.3 at a point `p` of a stratum below a top stratum.

* `SymplecticGeometry.StratumLines.IsTopSignCompatible`: the sign condition at `p`, for a nonempty
  stratum `s` of dimension `d - 1` whose closed stratum contains `p`, on the coboundaries of `s`
  followed by `e t` and `e t'` for distinct strata `t ≠ t'` above it.
* The inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M, M \ A)` when `M^{≤s} ∩ A ⊆ K s` is the
  case `B = M^{≤s}` of `TopPair.inclusionToCompl`; it commutes with the inclusions of pairs of
  closed strata along `K` (`SymplecticGeometry.stratumPairAlongMap_comp_inclusionToCompl`), and
  the chains along it vanish when `M^{≤s}` misses `A`
  (`SymplecticGeometry.stratumChainsAlongToPair_inclusionToCompl_eq_zero`).
* `SymplecticGeometry.stratifiedChainsAlongColumnZeroToCompl`: the map from the column of
  codimension `0` of the double complex along `K` to the relative chains of `(M, M \ A)`, given by
  `e s` and `TopPair.inclusionToCompl` on the summand of `s`. On the chains of a stratum `s` of
  codimension `1` whose closed stratum contains `p` and a point off `B`, the first differential
  followed by it vanishes
  (`SymplecticGeometry.ι_stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl`):
  exactly two strata lie above `s` (`TauCeti.IsCellLike.ncard_Ioi_eq_two_of_le`), both of
  dimension `d` (`TauCeti.IsCellLike.dim_eq_of_le_of_lt`), and their terms cancel by the sign
  condition. When every point of `K s` lies in the open star of `p` (`σ p ≤ σ x`), the chains
  of the other strata of codimension `1` vanish, so the composite with the first differential
  vanishes
  (`SymplecticGeometry.stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl`).
* `SymplecticGeometry.stratifiedChainsAlongToCompl`: the chain map from the stratified chains
  along `K` to the relative chains of `(M, M \ A)`, Tau Ceti's
  `HomologicalComplex₂.totalAugmentation` of the map from the column `0`, with its values on the
  pieces (`SymplecticGeometry.stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero` and
  `SymplecticGeometry.stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ`). It is natural
  in `A` (`SymplecticGeometry.stratifiedChainsAlongToCompl_comp_map_ofSubsetMap`), and in the
  pair `(K, A)`: for `M^{≤s} ∩ K' s ⊆ K s` and `A' ⊆ A`, it commutes with
  `SymplecticGeometry.stratifiedChainsAlongHom` from `K` to `K'` and the map of
  `(M, M \ A) ⟶ (M, M \ A')`
  (`SymplecticGeometry.stratifiedChainsAlongHom_comp_stratifiedChainsAlongToCompl`). For
  `K' = {p}` and `A' = {p}`, this compares the map along `K` with the map at `p`. It is
  natural in the coefficients too: following every `e t` by `φ : R ⟶ R'`, which keeps the sign
  condition (`SymplecticGeometry.StratumLines.IsTopSignCompatible.comp`), gives the map
  followed by the change of coefficients along `φ`
  (`SymplecticGeometry.stratifiedChainsAlongToCompl_comp`). Read in Tau Ceti's relative singular
  chains `TopPair.singularChainComplex`, it is
  `SymplecticGeometry.stratifiedChainsAlongToComplSingularChains`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} [TopologicalSpace M] {σ : M → S}

section SignCondition

variable [Preadditive C] (L : StratumLines σ dim C)

omit [TopologicalSpace M] in
/-- The sign condition at `p` on morphisms `e t : L.line t ⟶ R` from the lines of the strata of
dimension `d`, the analogue of `StratumLines.coboundary_comp_coboundary`: for a nonempty stratum
`s` whose closed stratum contains `p` and two distinct strata `t ≠ t'` of dimension `d` one
dimension above `s`, the coboundary of `s` followed by `e t` is minus the one followed by
`e t'`. Nothing is asked of the strata whose closed stratum misses `p`. -/
def StratumLines.IsTopSignCompatible (p : M) (d : ℤ) {R : C}
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) : Prop :=
  ∀ ⦃s t t' : S⦄ (_ : σ p ≤ s) (_ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (hst' : s < t')
    (_ : t ≠ t') (ht : dim t = dim s + 1) (ht' : dim t' = dim s + 1) (htd : dim t = d)
    (ht'd : dim t' = d),
    (L.coboundary hst ht).hom ≫ e t htd = -((L.coboundary hst' ht').hom ≫ e t' ht'd)

omit [TopologicalSpace M] in
theorem StratumLines.isTopSignCompatible_iff (p : M) (d : ℤ) {R : C}
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) :
    L.IsTopSignCompatible p d e ↔
      ∀ ⦃s t t' : S⦄ (_ : σ p ≤ s) (_ : (σ ⁻¹' {s}).Nonempty) (hst : s < t) (hst' : s < t')
        (_ : t ≠ t') (ht : dim t = dim s + 1) (ht' : dim t' = dim s + 1) (htd : dim t = d)
        (ht'd : dim t' = d),
        (L.coboundary hst ht).hom ≫ e t htd = -((L.coboundary hst' ht').hom ≫ e t' ht'd) :=
  Iff.rfl

omit [TopologicalSpace M] in
variable {L} in
/-- The sign condition at `p` is kept when every `e t` is followed by the same morphism
`φ : R ⟶ R'`. -/
theorem StratumLines.IsTopSignCompatible.comp {p : M} {d : ℤ} {R R' : C}
    {e : ∀ t, dim t = d → (L.line t ⟶ R)} (he : L.IsTopSignCompatible p d e) (φ : R ⟶ R') :
    L.IsTopSignCompatible p d fun t ht ↦ e t ht ≫ φ := by
  intro s t t' hps hs hst hst' htt' ht ht' htd ht'd
  rw [← Category.assoc, he hps hs hst hst' htt' ht ht' htd ht'd, Preadditive.neg_comp,
    Category.assoc]

end SignCondition

/-- The inclusions of pairs of closed strata along `K`, followed by the inclusion into
`(M, M \ A)`, are the inclusions into `(M, M \ A)`. -/
@[reassoc]
theorem stratumPairAlongMap_comp_inclusionToCompl {K K' : S → Set M} (A : Set M)
    {s t : S} (hst : s ≤ t) (hK : σ ⁻¹' Iic s ∩ K' t ⊆ K s) (ht : σ ⁻¹' Iic t ∩ A ⊆ K' t)
    (hs : σ ⁻¹' Iic s ∩ A ⊆ K s) :
    stratumPairAlongMap K K' hst hK ≫ TopPair.inclusionToCompl ht =
      TopPair.inclusionToCompl hs :=
  TopPair.eq_inclusionToCompl hs _ (by
    rw [TopPair.Hom.fst_comp, stratumPairAlongMap_fst, TopPair.inclusionToCompl_fst]
    exact TopCat.ext fun _ ↦ rfl)

section Preadditive

variable [HasCoproducts.{w} C] [Preadditive C]

/-- When the closed stratum `M^{≤s}` misses `A`, the map from the chains of `s` along `K` to the
relative chains of `(M, M \ A)` along the inclusion of pairs `TopPair.inclusionToCompl`
vanishes. -/
theorem stratumChainsAlongToPair_inclusionToCompl_eq_zero (K : S → Set M) {A : Set M}
    {s : S} (hA : σ ⁻¹' Iic s ∩ A ⊆ K s) (hsA : σ ⁻¹' Iic s ∩ A = ∅) {X R : C} (f : X ⟶ R) :
    stratumChainsAlongToPair K (TopPair.inclusionToCompl hA) f = 0 := by
  rw [stratumChainsAlongToPair_def, TopPair.map_inclusionToCompl_eq_zero hA hsA, comp_zero]

end Preadditive

section Abelian

variable [HasCoproducts.{w} C] [Abelian C] {K : S → Set M} (L : StratumLines σ dim C) (d : ℤ)
  [Finite S] {R : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The map from the column of codimension `0` of the double complex along `K` to the relative
chains of `(M, M \ A)` with coefficients in `R`, for a set `A` that every closed stratum of
dimension `d` meets only inside `K s`: on the chains along `K` of a stratum `s` with `dim s = d`,
the morphism `e s` on the coefficients followed by the inclusion of pairs
`TopPair.inclusionToCompl`. -/
def stratifiedChainsAlongColumnZeroToCompl (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (e : ∀ t, dim t = d → (L.line t ⟶ R)) :
    stratifiedChainsAlongColumn K L d 0 ⟶
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset (Aᶜ : Set (TopCat.of M))) :=
  biproduct.desc fun s ↦ stratumChainsAlongToPair K
    (TopPair.inclusionToCompl (hA s.val (by simpa using s.property)))
    (e s.val (by simpa using s.property))

theorem stratifiedChainsAlongColumnZeroToCompl_def (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (e : ∀ t, dim t = d → (L.line t ⟶ R)) :
    stratifiedChainsAlongColumnZeroToCompl L d A hA e =
      biproduct.desc fun (s : {s : S // dim s = d - ↑(0 : ℕ)}) ↦ stratumChainsAlongToPair K
        (TopPair.inclusionToCompl (hA s.val (by simpa using s.property)))
        (e s.val (by simpa using s.property)) :=
  (rfl)

/-- On the chains along `K` of a stratum `s` of codimension `0`,
`stratifiedChainsAlongColumnZeroToCompl` is `stratumChainsAlongToPair` along the inclusion of
pairs into `(M, M \ A)`, for `e s`. -/
@[reassoc]
theorem ι_stratifiedChainsAlongColumnZeroToCompl (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (s : {s : S // dim s = d - ↑(0 : ℕ)}) :
    biproduct.ι _ s ≫ stratifiedChainsAlongColumnZeroToCompl L d A hA e =
      stratumChainsAlongToPair K
        (TopPair.inclusionToCompl (hA s.val (by simpa using s.property)))
        (e s.val (by simpa using s.property)) :=
  biproduct.ι_desc _ _

variable (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s) {p : M}

/-- **A codimension-one stratum with a point off the boundary in its closure contributes
nothing.** Let `M` be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like
stratification by a finite poset, and let the morphisms `e t`, for `dim t = d`, satisfy the sign
condition at `p`. If the closed stratum of a stratum `s` of codimension `1` contains `p` and a
point `x ∉ B`, then the first differential of the double complex along `K` on the chains of `s`,
followed by `stratifiedChainsAlongColumnZeroToCompl`, vanishes: exactly two strata lie above `s`
(`TauCeti.IsCellLike.ncard_Ioi_eq_two_of_le`), both of dimension `d`
(`TauCeti.IsCellLike.dim_eq_of_le_of_lt`), and their terms cancel by the sign condition. -/
theorem ι_stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl
    (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (A : Set M) (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e)
    (s : {s : S // dim s = d - ↑(0 + 1 : ℕ)}) (hps : σ p ≤ s.val) {x : M} (hxB : x ∉ B)
    (hxs : σ x ≤ s.val) :
    biproduct.ι _ s ≫ stratifiedChainsAlongColumnD L d hK 0 ≫
      stratifiedChainsAlongColumnZeroToCompl L d A hA e = 0 := by
  classical
  have := Fintype.ofFinite S
  have hsd : dim s.val + 1 = d := by have := s.property; push_cast at this; omega
  -- Each stratum above `s` gives the map along the inclusion of pairs into `(M, M \ A)`.
  have hAs {t : S} (hst : s.val < t) (htd : dim t = d) : σ ⁻¹' Iic s.val ∩ A ⊆ K s.val :=
    fun x hx ↦ hK hst ⟨hx.1, hA t htd ⟨(Iic_subset_Iic.2 hst.le) hx.1, hx.2⟩⟩
  rw [stratifiedChainsAlongColumnZeroToCompl_def, biproduct.desc_eq, Preadditive.comp_sum,
    Preadditive.comp_sum]
  have hterm (t : {t : S // dim t = d - ↑(0 : ℕ)}) :
      biproduct.ι _ s ≫ stratifiedChainsAlongColumnD L d hK 0 ≫ biproduct.π _ t ≫
          stratumChainsAlongToPair K
            (TopPair.inclusionToCompl (hA t.val (by simpa using t.property)))
            (e t.val (by simpa using t.property)) =
        if hst : s.val < t.val then
          stratumChainsAlongToPair K
            (TopPair.inclusionToCompl (hAs hst (by simpa using t.property)))
            ((L.coboundary hst (by have := t.property; push_cast at *; omega)).hom ≫
              e t.val (by simpa using t.property))
        else 0 := by
    split_ifs with hst
    · rw [ι_stratifiedChainsAlongColumnD_π_of_lt_assoc L d hK 0 s t hst,
        stratumChainsAlongMap_comp_stratumChainsAlongToPair,
        stratumPairAlongMap_comp_inclusionToCompl]
    · rw [ι_stratifiedChainsAlongColumnD_π_of_not_lt_assoc L d hK 0 s t hst, zero_comp]
  simp only [hterm]
  obtain ⟨z, hσz, -⟩ := h.exists_preimage_singleton_notMem hM hxB hxs
  obtain ⟨a, b, hab, hIoi⟩ := ncard_eq_two.1 (h.ncard_Ioi_eq_two_of_le hM hxB hxs hsd)
  have ha : s.val < a := mem_Ioi.1 (hIoi ▸ mem_insert a {b})
  have hb : s.val < b := mem_Ioi.1 (hIoi ▸ mem_insert_of_mem a rfl)
  have hda : dim a = d := h.dim_eq_of_le_of_lt hM hps hsd ha
  have hdb : dim b = d := h.dim_eq_of_le_of_lt hM hps hsd hb
  let a' : {t : S // dim t = d - ↑(0 : ℕ)} := ⟨a, by simpa using hda⟩
  let b' : {t : S // dim t = d - ↑(0 : ℕ)} := ⟨b, by simpa using hdb⟩
  rw [Fintype.sum_eq_add a' b' (fun h' ↦ hab (congrArg Subtype.val h')) fun t ht ↦ ?_]
  · simp only [a', b', ha, hb, ↓reduceDIte]
    rw [← stratumChainsAlongToPair_add,
      (L.isTopSignCompatible_iff p d e).1 he hps ⟨z, hσz⟩ ha hb hab (by omega) (by omega) hda hdb,
      neg_add_cancel,
      stratumChainsAlongToPair_zero]
  · have htIoi : t.val ∉ Ioi s.val := by
      rw [hIoi]
      rintro (h' | h')
      · exact ht.1 (Subtype.ext h')
      · exact ht.2 (Subtype.ext h')
    simp only [show ¬s.val < t.val from htIoi, ↓reduceDIte]

/-- **The codimension-one strata cancel along a family of sets.** Let `M` be a manifold with
boundary `(univ, B)` of dimension `d` with a cell-like stratification by a finite poset, let
`p ∉ B`, and let the morphisms `e t`, for `dim t = d`, satisfy the sign condition at `p`. If every
point of every `K s` lies in the open star of `p` (`σ p ≤ σ x`), then the first differential of
the double complex along `K`, followed by `stratifiedChainsAlongColumnZeroToCompl`, vanishes. -/
theorem stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl
    (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (hpB : p ∉ B) (hKp : ∀ s, K s ⊆ σ ⁻¹' Ici (σ p)) (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (he : L.IsTopSignCompatible p d e) :
    stratifiedChainsAlongColumnD L d hK 0 ≫ stratifiedChainsAlongColumnZeroToCompl L d A hA e =
      0 := by
  refine biproduct.hom_ext' _ _ fun s ↦ ?_
  rw [comp_zero]
  -- The chains of `s` along `K` vanish unless its closed stratum contains `p`.
  by_cases hps : σ p ≤ s.val
  · exact ι_stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl L d hK h hM
      A hA e he s hps hpB hps
  · refine (isZero_stratumChainsAlong (eq_empty_of_forall_notMem fun x hx ↦ hps ?_) _).eq_of_src
      _ _
    exact (hKp s.val hx.2).trans hx.1

/-- **The augmentation condition for `stratifiedChainsAlongToCompl`.** Under the hypotheses of
`stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl`, the horizontal
differential of the double complex along `K` from column `1` to column `0`, followed by the
identification `stratifiedChainsAlongDoubleComplexXIso` of column `0` and by
`stratifiedChainsAlongColumnZeroToCompl`, vanishes. -/
theorem stratifiedChainsAlongDoubleComplex_d_comp_XIso_hom_comp_columnZeroToCompl
    (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (hpB : p ∉ B) (hKp : ∀ s, K s ⊆ σ ⁻¹' Ici (σ p)) (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (he : L.IsTopSignCompatible p d e) :
    (stratifiedChainsAlongDoubleComplex L d hK h).d 1 0 ≫
        (stratifiedChainsAlongDoubleComplexXIso L d hK h 0).hom ≫
          stratifiedChainsAlongColumnZeroToCompl L d A hA e =
      0 := by
  rw [stratifiedChainsAlongDoubleComplex_d, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl L d hK h hM hpB hKp
      A hA e he, comp_zero]

variable (p) in
/-- **The map from the stratified chains along a family of sets to the relative chains of
`(M, M \ A)`.** Let `M` be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like
stratification by a finite poset, let `p ∉ B`, and let `e t : L.line t ⟶ R`, for the strata `t`
of dimension `d`, satisfy the sign condition at `p`. Let `K` be a family of sets in the open star
of `p` along which the stratum maps are defined, and `A` a set that every closed stratum `M^{≤s}`
of dimension `d` meets only inside `K s`. The chain map from the stratified chains along `K` to
the relative chains of `(M, M \ A)` with coefficients in `R` is `e s` followed by the inclusion of
pairs `TopPair.inclusionToCompl` on the chains along `K` of a stratum `s` of codimension `0`, and
zero on the chains of the strata of codimension at least one. -/
def stratifiedChainsAlongToCompl (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (hKp : ∀ s, K s ⊆ σ ⁻¹' Ici (σ p)) (A : Set M) (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) :
    stratifiedChainsAlong L d hK h ⟶
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset (Aᶜ : Set (TopCat.of M))) :=
  (stratifiedChainsAlongDoubleComplex L d hK h).totalAugmentation
    ((stratifiedChainsAlongDoubleComplexXIso L d hK h 0).hom ≫
      stratifiedChainsAlongColumnZeroToCompl L d A hA e)
    (stratifiedChainsAlongDoubleComplex_d_comp_XIso_hom_comp_columnZeroToCompl L d hK h hM hpB hKp A
      hA e he)

variable (p) in
theorem stratifiedChainsAlongToCompl_def (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (hKp : ∀ s, K s ⊆ σ ⁻¹' Ici (σ p)) (A : Set M) (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) :
    stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he =
      (stratifiedChainsAlongDoubleComplex L d hK h).totalAugmentation
        ((stratifiedChainsAlongDoubleComplexXIso L d hK h 0).hom ≫
          stratifiedChainsAlongColumnZeroToCompl L d A hA e)
        (stratifiedChainsAlongDoubleComplex_d_comp_XIso_hom_comp_columnZeroToCompl L d hK h hM hpB
          hKp A hA e he) :=
  (rfl)

variable (p) in
/-- The chain map `stratifiedChainsAlongToCompl`, read in Tau Ceti's relative singular chains
`TopPair.singularChainComplex` of `(M, M \ A)` with coefficients in `R`, which agree with the
values of `TopPair.singularChainComplexFunctor` only up to
`TopPair.singularChainComplexFunctor_obj_obj`. -/
def stratifiedChainsAlongToComplSingularChains (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (hKp : ∀ s, K s ⊆ σ ⁻¹' Ici (σ p)) (A : Set M) (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) :
    stratifiedChainsAlong L d hK h ⟶
      (TopPair.ofSubset (Aᶜ : Set (TopCat.of M))).singularChainComplex R :=
  stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he ≫
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)

variable (p) in
theorem stratifiedChainsAlongToComplSingularChains_def (h : TauCeti.IsCellLike σ dim)
    {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (hKp : ∀ s, K s ⊆ σ ⁻¹' Ici (σ p)) (A : Set M) (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) :
    stratifiedChainsAlongToComplSingularChains L d hK p h hM hpB hKp A hA e he =
      stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) :=
  (rfl)

variable (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
  (hpB : p ∉ B) (hKp : ∀ s, K s ⊆ σ ⁻¹' Ici (σ p)) (e : ∀ t, dim t = d → (L.line t ⟶ R))
  (he : L.IsTopSignCompatible p d e)

/-- On the degree-`n` chains along `K` of a stratum `s` of codimension `0`, the map to the
relative chains of `(M, M \ A)` is `stratumChainsAlongToPair` for `e s`, along the inclusion of
pairs. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (s : S) (n : ℕ)
    (hs : dim s = d - ↑(0 : ℕ)) (hn : 0 + n = n) :
    stratifiedChainsAlongι L d hK h s 0 n n hs hn ≫
        (stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he).f n =
      (stratumChainsAlongToPair K (TopPair.inclusionToCompl (hA s (by simpa using hs)))
        (e s (by simpa using hs))).f n := by
  rw [stratifiedChainsAlongι_def, stratifiedChainsAlongToCompl, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_zero]
  simp only [← HomologicalComplex.comp_f, Iso.inv_hom_id_assoc,
    ι_stratifiedChainsAlongColumnZeroToCompl]

/-- On the chains along `K` of a stratum of codimension at least one, the map to the relative
chains of `(M, M \ A)` vanishes. -/
@[reassoc]
theorem stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (s : S) (i j n : ℕ)
    (hs : dim s = d - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsAlongι L d hK h s (i + 1) j n hs hn ≫
        (stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he).f n = 0 := by
  rw [stratifiedChainsAlongι_def, stratifiedChainsAlongToCompl, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalAugmentation_f_succ, comp_zero, comp_zero]

/-- **Naturality in the set.** For `A' ⊆ A`, the map to the relative chains of `(M, M \ A)`
followed by the map of the inclusion `(M, M \ A) ⟶ (M, M \ A')` is the map to the relative chains
of `(M, M \ A')`. -/
@[reassoc]
theorem stratifiedChainsAlongToCompl_comp_map_ofSubsetMap {A A' : Set M} (hA'A : A' ⊆ A)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) :
    stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 hA'A)) =
      stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A'
        (fun s hs ↦ (inter_subset_inter_right _ hA'A).trans (hA s hs)) e he := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rcases i with _ | i
  · obtain rfl : n = j := by omega
    rw [HomologicalComplex.comp_f, stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero_assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero, ← HomologicalComplex.comp_f,
      stratumChainsAlongToPair_comp_map, TopPair.inclusionToCompl_comp_ofSubsetMap]
  · rw [HomologicalComplex.comp_f, stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ_assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ, zero_comp]

/-- **Naturality in the coefficients.** For a morphism `φ : R ⟶ R'`, the map to the relative
chains of `(M, M \ A)` with coefficients in `R'` for the morphisms `e t ≫ φ` is the map for the
morphisms `e t`, followed by the change of coefficients along `φ`. -/
theorem stratifiedChainsAlongToCompl_comp {R' : C} (φ : R ⟶ R') (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) :
    stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA (fun t ht ↦ e t ht ≫ φ)
        (he.comp φ) =
      stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he ≫
        ((TopPair.singularChainComplexFunctor C).map φ).app _ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rcases i with _ | i
  · obtain rfl : n = j := by omega
    rw [HomologicalComplex.comp_f, stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero_assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero, stratumChainsAlongToPair_comp,
      HomologicalComplex.comp_f]
  · rw [HomologicalComplex.comp_f, stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ_assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ, zero_comp]

/-- **Naturality in the family and the set.** For families `K`, `K'` with `M^{≤s} ∩ K' s ⊆ K s`
and sets `A' ⊆ A`, the chain map from the stratified chains along `K` to those along `K'`, followed
by the map to the relative chains of `(M, M \ A')`, is the map to the relative chains of
`(M, M \ A)` followed by the map of the inclusion `(M, M \ A) ⟶ (M, M \ A')`. -/
theorem stratifiedChainsAlongHom_comp_stratifiedChainsAlongToCompl {K' : S → Set M}
    (hK' : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K' t ⊆ K' s)
    (hKK' : ∀ s, σ ⁻¹' Iic s ∩ K' s ⊆ K s) (hK'p : ∀ s, K' s ⊆ σ ⁻¹' Ici (σ p)) {A A' : Set M}
    (hA'A : A' ⊆ A) (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s)
    (hA' : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A' ⊆ K' s) :
    stratifiedChainsAlongHom L d hK K' hK' hKK' h ≫
        stratifiedChainsAlongToCompl L d hK' p h hM hpB hK'p A' hA' e he =
      stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 hA'A)) := by
  rw [stratifiedChainsAlongToCompl_comp_map_ofSubsetMap (hA'A := hA'A)]
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rcases i with _ | i
  · obtain rfl : n = j := by omega
    rw [HomologicalComplex.comp_f, stratifiedChainsAlongι_stratifiedChainsAlongHom_f_assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero, ← HomologicalComplex.comp_f,
      stratumChainsAlongHom_def, map_comp_stratumChainsAlongToPair,
      stratumPairAlongMap_comp_inclusionToCompl]
  · rw [HomologicalComplex.comp_f, stratifiedChainsAlongι_stratifiedChainsAlongHom_f_assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ, comp_zero,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ]

/-- **Naturality in the family and the set, in Tau Ceti's relative chains.** The equation
`stratifiedChainsAlongHom_comp_stratifiedChainsAlongToCompl` for
`stratifiedChainsAlongToComplSingularChains`, with the map of the inclusion
`(M, M \ A) ⟶ (M, M \ A')` given by `TopPair.singularChainComplexMap`. -/
theorem stratifiedChainsAlongHom_comp_stratifiedChainsAlongToComplSingularChains
    {K' : S → Set M} (hK' : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K' t ⊆ K' s)
    (hKK' : ∀ s, σ ⁻¹' Iic s ∩ K' s ⊆ K s) (hK'p : ∀ s, K' s ⊆ σ ⁻¹' Ici (σ p)) {A A' : Set M}
    (hA'A : A' ⊆ A) (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s)
    (hA' : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A' ⊆ K' s) :
    stratifiedChainsAlongHom L d hK K' hK' hKK' h ≫
        stratifiedChainsAlongToComplSingularChains L d hK' p h hM hpB hK'p A' hA' e he =
      stratifiedChainsAlongToComplSingularChains L d hK p h hM hpB hKp A hA e he ≫
        TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 hA'A)) R := by
  rw [stratifiedChainsAlongToComplSingularChains_def,
    stratifiedChainsAlongToComplSingularChains_def, reassoc_of%
      (stratifiedChainsAlongHom_comp_stratifiedChainsAlongToCompl L d hK h hM hpB hKp e he hK' hKK'
        hK'p hA'A hA hA'),
    TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom, Category.assoc]

end Abelian

end SymplecticGeometry

end
