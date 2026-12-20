/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Along
import SymplecticGeometry.AlgebraicTopology.Singular.StratumCollarSuspension
import TauCeti.Topology.Stratification.Dimension

/-!
# The map from the stratified chains along a family of sets to the chains of `(M, M \ A)`

Let `M` be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification
`σ : M → S` by a finite poset, let `p ∉ B`, and let `e t : L.line t ⟶ R`, for the strata `t` of
dimension `d`, satisfy the sign condition at `p` (`StratumLines.IsTopSignCompatible`). The map
`SymplecticGeometry.stratifiedChainsToPointCompl` sends the stratified chains at `p` to the
relative chains of `(M, M \ {p})`. This file lifts it to the stratified chains along a family of
sets `K` (`SymplecticGeometry.stratifiedChainsAlong`) and the relative chains of `(M, M \ A)`, for
a set `A` that every closed stratum `M^{≤s}` of dimension `d` meets only inside `K s`. It is a step
of Pardon's proof of Proposition 6.2.3 at a point `p` of a stratum below a top stratum `t`: for
the family of the collar segment `c.segment` of `M^{<t}` in `M^{≤t}`, read at the point `q` of
the segment at depth `1 / 2`, the map sees only the summand of `t`.

* `SymplecticGeometry.stratumPairAlongToCompl`: the inclusion of pairs
  `(M^{≤s}, M^{≤s} \ K s) ⟶ (M, M \ A)` when `M^{≤s} ∩ A ⊆ K s`. The chains along it vanish when
  `M^{≤s}` misses `A`
  (`SymplecticGeometry.stratumChainsAlongToPair_stratumPairAlongToCompl_eq_zero`).
* `SymplecticGeometry.stratifiedChainsAlongColumnZeroToCompl`: the map from the column of
  codimension `0` of the double complex along `K` to the relative chains of `(M, M \ A)`, given by
  `e s` and `stratumPairAlongToCompl` on the summand of `s`. Its composite with the first
  differential vanishes
  (`SymplecticGeometry.stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl`)
  when every point of `K s` lies in the open star of `p` (`σ p ≤ σ x`): this follows the proof of
  `SymplecticGeometry.stratifiedChainsColumnD_comp_stratifiedChainsColumnZeroToPointCompl`, with
  the same steps.
* `SymplecticGeometry.stratifiedChainsAlongToCompl`: the chain map from the stratified chains
  along `K` to the relative chains of `(M, M \ A)`, Tau Ceti's
  `HomologicalComplex₂.totalAugmentation` of the map from the column `0`, with its values on the
  pieces (`SymplecticGeometry.stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero` and
  `SymplecticGeometry.stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ`). It is natural
  in `A` (`SymplecticGeometry.stratifiedChainsAlongToCompl_comp_map_ofSubsetMap`). For `p ∈ A`
  and `p ∈ K s` for all `s`, its composite with the map of `(M, M \ A) ⟶ (M, M \ {p})` is
  `SymplecticGeometry.stratifiedChainsAlongToStratifiedChains` followed by
  `SymplecticGeometry.stratifiedChainsToPointCompl`
  (`SymplecticGeometry.stratifiedChainsAlongToStratifiedChains_comp_stratifiedChainsToPointCompl`).
* For collar data `c` of `M^{<t}` in `Y = M^{≤t}` at `p`, with `dim t = d`, the family
  `c.segmentFamily` and the set `c.segment` satisfy these hypotheses
  (`CollarChartData.segmentFamily_subset_preimage_Ici` and
  `CollarChartData.preimage_Iic_inter_segment_subset_segmentFamily`), which gives the chain map to
  the chains of `(M, M \ c.segment)`. Followed by the map to the chains of `(M, M \ {q})`, for `q`
  the point of the segment at depth `1 / 2`, it is `e t` and the inclusion
  `(Y, Y \ c.segment) ⟶ (M, M \ {q})` on the summand of `t` in the column `0`
  (`CollarChartData.stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_self`),
  and zero on every other piece
  (`CollarChartData.stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_of_ne`
  and `CollarChartData.stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_succ`):
  the closed stratum of another top stratum misses `q`, since `σ q = t`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set TauCeti

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} [TopologicalSpace M] {σ : M → S}

/-- The inclusion of pairs `(M^{≤s}, M^{≤s} \ K s) ⟶ (M, M \ A)` when `M^{≤s} ∩ A ⊆ K s`. -/
def stratumPairAlongToCompl (K : S → Set M) (A : Set M) {s : S} (hA : σ ⁻¹' Iic s ∩ A ⊆ K s) :
    stratumPairAlong σ K s ⟶ TopPair.ofSubset (Aᶜ : Set (TopCat.of M)) :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.id _)
      (fun _ hx ↦ by exact ⟨hx.1, fun hxA ↦ hx.2 (hA ⟨hx.1, hxA⟩)⟩) ≫
    TopCat.restrictPreimagePairMap (X := TopCat.of M) σ (Aᶜ : Set M) (Iic s)

theorem stratumPairAlongToCompl_def (K : S → Set M) (A : Set M) {s : S}
    (hA : σ ⁻¹' Iic s ∩ A ⊆ K s) :
    stratumPairAlongToCompl K A hA =
      TopPair.ofInclusionMap _ _ (ContinuousMap.id _)
          (fun _ hx ↦ by exact ⟨hx.1, fun hxA ↦ hx.2 (hA ⟨hx.1, hxA⟩)⟩) ≫
        TopCat.restrictPreimagePairMap (X := TopCat.of M) σ (Aᶜ : Set M) (Iic s) :=
  (rfl)

/-- The map of ambient spaces of `stratumPairAlongToCompl` is the inclusion `M^{≤s} ⊆ M`. -/
theorem stratumPairAlongToCompl_fst (K : S → Set M) (A : Set M) {s : S}
    (hA : σ ⁻¹' Iic s ∩ A ⊆ K s) :
    TopPair.Hom.fst (stratumPairAlongToCompl K A hA) =
      TopCat.ofHom (ContinuousMap.subtypeVal (σ ⁻¹' Iic s)) := by
  rw [stratumPairAlongToCompl_def, TopPair.Hom.fst_comp, TopPair.ofInclusionMap_fst,
    TopCat.restrictPreimagePairMap_fst]
  exact TopCat.ext fun _ ↦ rfl

/-- Maps of pairs out of `(M^{≤s}, M^{≤s} \ K s)` into `(M, M \ A)` whose maps of ambient spaces
are the inclusion `M^{≤s} ⊆ M` are `stratumPairAlongToCompl`. -/
theorem eq_stratumPairAlongToCompl {K : S → Set M} {A : Set M} {s : S}
    (hA : σ ⁻¹' Iic s ∩ A ⊆ K s)
    (g : stratumPairAlong σ K s ⟶ TopPair.ofSubset (Aᶜ : Set (TopCat.of M)))
    (hg : TopPair.Hom.fst g = TopCat.ofHom (ContinuousMap.subtypeVal (σ ⁻¹' Iic s))) :
    g = stratumPairAlongToCompl K A hA :=
  TopPair.hom_ext_of_fst _ (hg.trans (stratumPairAlongToCompl_fst K A hA).symm)

/-- The inclusions of pairs of closed strata along `K`, followed by the inclusion into
`(M, M \ A)`, are the inclusions into `(M, M \ A)`. -/
@[reassoc]
theorem stratumPairAlongMap_comp_stratumPairAlongToCompl {K K' : S → Set M} (A : Set M)
    {s t : S} (hst : s ≤ t) (hK : σ ⁻¹' Iic s ∩ K' t ⊆ K s) (ht : σ ⁻¹' Iic t ∩ A ⊆ K' t)
    (hs : σ ⁻¹' Iic s ∩ A ⊆ K s) :
    stratumPairAlongMap K K' hst hK ≫ stratumPairAlongToCompl K' A ht =
      stratumPairAlongToCompl K A hs :=
  eq_stratumPairAlongToCompl hs _ (by
    rw [TopPair.Hom.fst_comp, stratumPairAlongMap_fst, stratumPairAlongToCompl_fst]
    exact TopCat.ext fun _ ↦ rfl)

/-- For `A' ⊆ A`, the inclusion of pairs into `(M, M \ A)` followed by the inclusion
`(M, M \ A) ⟶ (M, M \ A')` is the inclusion into `(M, M \ A')`. -/
@[reassoc]
theorem stratumPairAlongToCompl_comp_ofSubsetMap {K : S → Set M} {A A' : Set M} (hA'A : A' ⊆ A)
    {s : S} (hA : σ ⁻¹' Iic s ∩ A ⊆ K s) :
    stratumPairAlongToCompl K A hA ≫
        TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 hA'A) =
      stratumPairAlongToCompl K A' ((inter_subset_inter_right _ hA'A).trans hA) :=
  eq_stratumPairAlongToCompl _ _ (by
    rw [TopPair.Hom.fst_comp, stratumPairAlongToCompl_fst]
    exact (congrArg (_ ≫ ·) (TopPair.ofSubsetMap_fst _ _)).trans (Category.comp_id _))

/-- For `p ∈ K s`, the inclusion `(M^{≤s}, M^{≤s} \ K s) ⟶ (M^{≤s}, M^{≤s} \ {p})` followed by
the inclusion into `(M, M \ {p})` is the inclusion into `(M, M \ {p})`. -/
@[reassoc]
theorem stratumPairAlongToStratumPair_comp_restrictPreimagePairMap (K : S → Set M) (p : M)
    {s : S} (hp : p ∈ K s) :
    stratumPairAlongToStratumPair K p hp ≫
        TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic s) =
      stratumPairAlongToCompl K {p} (fun _ hx ↦ (mem_singleton_iff.1 hx.2) ▸ hp) :=
  eq_stratumPairAlongToCompl _ _ (by
    rw [TopPair.Hom.fst_comp, stratumPairAlongToStratumPair_fst,
      TopCat.restrictPreimagePairMap_fst]
    exact TopCat.ext fun _ ↦ rfl)

section Preadditive

variable [HasCoproducts.{w} C] [Preadditive C]

/-- When the closed stratum `M^{≤s}` misses `A`, the map from the chains of `s` along `K` to the
relative chains of `(M, M \ A)` along `stratumPairAlongToCompl` vanishes: it factors through the
chains of `(M^{≤s}, M^{≤s})`. -/
theorem stratumChainsAlongToPair_stratumPairAlongToCompl_eq_zero (K : S → Set M) {A : Set M}
    {s : S} (hA : σ ⁻¹' Iic s ∩ A ⊆ K s) (hsA : σ ⁻¹' Iic s ∩ A = ∅) {X R : C} (f : X ⟶ R) :
    stratumChainsAlongToPair K (stratumPairAlongToCompl K A hA) f = 0 := by
  have hZ : IsZero (((TopPair.singularChainComplexFunctor C).obj R).obj
      (TopPair.ofInclusion (X := TopCat.of M)
        (inter_subset_left : σ ⁻¹' Iic s ∩ (Aᶜ : Set M) ⊆ σ ⁻¹' Iic s))) := by
    rw [TopPair.singularChainComplexFunctor_obj_obj]
    refine TopPair.isZero_singularChainComplex_of_surjective_map _ _ fun x ↦ ⟨⟨x.val, ?_⟩, rfl⟩
    exact ⟨x.property, fun hx ↦ (hsA.subset ⟨x.property, hx⟩ : x.val ∈ (∅ : Set M))⟩
  rw [stratumPairAlongToCompl_def, ← stratumChainsAlongToPair_comp_map]
  rw [hZ.eq_of_tgt (stratumChainsAlongToPair K _ f) 0, zero_comp]

end Preadditive

section Abelian

variable [HasCoproducts.{w} C] [Abelian C] {K : S → Set M} (L : StratumLines σ dim C) (d : ℤ)
  [Finite S] {R : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The map from the column of codimension `0` of the double complex along `K` to the relative
chains of `(M, M \ A)` with coefficients in `R`, for a set `A` that every closed stratum of
dimension `d` meets only inside `K s`: on the chains along `K` of a stratum `s` with `dim s = d`,
the morphism `e s` on the coefficients followed by the inclusion of pairs
`stratumPairAlongToCompl`. -/
def stratifiedChainsAlongColumnZeroToCompl (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (e : ∀ t, dim t = d → (L.line t ⟶ R)) :
    stratifiedChainsAlongColumn K L d 0 ⟶
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset (Aᶜ : Set (TopCat.of M))) :=
  biproduct.desc fun s ↦ stratumChainsAlongToPair K
    (stratumPairAlongToCompl K A (hA s.val (by simpa using s.property)))
    (e s.val (by simpa using s.property))

/-- On the chains along `K` of a stratum `s` of codimension `0`,
`stratifiedChainsAlongColumnZeroToCompl` is `stratumChainsAlongToPair` along the inclusion of
pairs into `(M, M \ A)`, for `e s`. -/
@[reassoc]
theorem ι_stratifiedChainsAlongColumnZeroToCompl (A : Set M)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) (e : ∀ t, dim t = d → (L.line t ⟶ R))
    (s : {s : S // dim s = d - ↑(0 : ℕ)}) :
    biproduct.ι _ s ≫ stratifiedChainsAlongColumnZeroToCompl L d A hA e =
      stratumChainsAlongToPair K
        (stratumPairAlongToCompl K A (hA s.val (by simpa using s.property)))
        (e s.val (by simpa using s.property)) :=
  biproduct.ι_desc _ _

variable (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s) {p : M}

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
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun s ↦ ?_
  rw [comp_zero]
  -- The chains of `s` along `K` vanish unless its closed stratum contains `p`.
  by_cases hps : σ p ≤ s.val
  swap
  · refine (isZero_stratumChainsAlong (eq_empty_of_forall_notMem fun x hx ↦ hps ?_) _).eq_of_src
      _ _
    exact (hKp s.val hx.2).trans hx.1
  have hsd : dim s.val + 1 = d := by have := s.property; push_cast at this; omega
  -- Each stratum above `s` gives the map along the inclusion of pairs into `(M, M \ A)`.
  have hAs {t : S} (hst : s.val < t) (htd : dim t = d) : σ ⁻¹' Iic s.val ∩ A ⊆ K s.val :=
    fun x hx ↦ hK hst ⟨hx.1, hA t htd ⟨(Iic_subset_Iic.2 hst.le) hx.1, hx.2⟩⟩
  rw [stratifiedChainsAlongColumnZeroToCompl, biproduct.desc_eq, Preadditive.comp_sum,
    Preadditive.comp_sum]
  have hterm (t : {t : S // dim t = d - ↑(0 : ℕ)}) :
      biproduct.ι _ s ≫ stratifiedChainsAlongColumnD L d hK 0 ≫ biproduct.π _ t ≫
          stratumChainsAlongToPair K
            (stratumPairAlongToCompl K A (hA t.val (by simpa using t.property)))
            (e t.val (by simpa using t.property)) =
        if hst : s.val < t.val then
          stratumChainsAlongToPair K
            (stratumPairAlongToCompl K A (hAs hst (by simpa using t.property)))
            ((L.coboundary hst (by have := t.property; push_cast at *; omega)).hom ≫
              e t.val (by simpa using t.property))
        else 0 := by
    split_ifs with hst
    · rw [ι_stratifiedChainsAlongColumnD_π_of_lt_assoc L d hK 0 s t hst, stratumChainsAlongMap_def]
      simp only [stratumChainsAlongToPair_def, Category.assoc, Functor.map_comp,
        NatTrans.comp_app]
      rw [((TopPair.singularChainComplexFunctor C).map _).naturality_assoc, ← Functor.map_comp,
        stratumPairAlongMap_comp_stratumPairAlongToCompl]
    · rw [ι_stratifiedChainsAlongColumnD_π_of_not_lt_assoc L d hK 0 s t hst, zero_comp]
  simp only [hterm]
  -- Exactly two strata lie above `s`, both of dimension `d`, and their terms cancel.
  obtain ⟨z, hσz, -⟩ := h.exists_preimage_singleton_notMem hM hpB hps
  obtain ⟨a, b, hab, hIoi⟩ := ncard_eq_two.1 (h.ncard_Ioi_eq_two_of_le hM hpB hps hsd)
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

variable (p) in
/-- **The map from the stratified chains along a family of sets to the relative chains of
`(M, M \ A)`.** Let `M` be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like
stratification by a finite poset, let `p ∉ B`, and let `e t : L.line t ⟶ R`, for the strata `t`
of dimension `d`, satisfy the sign condition at `p`. Let `K` be a family of sets in the open star
of `p` along which the stratum maps are defined, and `A` a set that every closed stratum `M^{≤s}`
of dimension `d` meets only inside `K s`. The chain map from the stratified chains along `K` to
the relative chains of `(M, M \ A)` with coefficients in `R` is `e s` followed by the inclusion of
pairs `stratumPairAlongToCompl` on the chains along `K` of a stratum `s` of codimension `0`, and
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
      stratifiedChainsAlongColumnZeroToCompl L d A hA e) (by
    rw [stratifiedChainsAlongDoubleComplex_d, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc,
      stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl L d hK h hM hpB
        hKp A hA e he, comp_zero])

variable (p) in
theorem stratifiedChainsAlongToCompl_def (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (hKp : ∀ s, K s ⊆ σ ⁻¹' Ici (σ p)) (A : Set M) (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) :
    stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he =
      (stratifiedChainsAlongDoubleComplex L d hK h).totalAugmentation
        ((stratifiedChainsAlongDoubleComplexXIso L d hK h 0).hom ≫
          stratifiedChainsAlongColumnZeroToCompl L d A hA e) (by
        rw [stratifiedChainsAlongDoubleComplex_d, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc,
          stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnZeroToCompl L d hK h hM
            hpB hKp A hA e he, comp_zero]) :=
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
      (stratumChainsAlongToPair K (stratumPairAlongToCompl K A (hA s (by simpa using hs)))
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
      stratumChainsAlongToPair_comp_map, stratumPairAlongToCompl_comp_ofSubsetMap hA'A]
  · rw [HomologicalComplex.comp_f, stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ_assoc,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ, zero_comp]

/-- **The lift of the map at an interior point.** For `p ∈ A` and `p ∈ K s` for every `s`, the
chain map from the stratified chains along `K` to those at `p`, followed by
`stratifiedChainsToPointCompl`, is the map to the relative chains of `(M, M \ A)` followed by the
map of the inclusion `(M, M \ A) ⟶ (M, M \ {p})`. -/
theorem stratifiedChainsAlongToStratifiedChains_comp_stratifiedChainsToPointCompl
    (hp : ∀ s, p ∈ K s) {A : Set M} (hpA : p ∈ A)
    (hA : ∀ s, dim s = d → σ ⁻¹' Iic s ∩ A ⊆ K s) :
    stratifiedChainsAlongToStratifiedChains L d hK p hp h ≫
        stratifiedChainsToPointCompl p L d h hM hpB e he =
      stratifiedChainsAlongToCompl L d hK p h hM hpB hKp A hA e he ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
           
            (compl_subset_compl.2 (singleton_subset_iff.2 hpA))) := by
  rw [stratifiedChainsAlongToCompl_comp_map_ofSubsetMap (hA'A := singleton_subset_iff.2 hpA)]
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    stratifiedChainsAlong_hom_ext L d hK h fun s i j hs hn ↦ ?_
  rcases i with _ | i
  · obtain rfl : n = j := by omega
    rw [HomologicalComplex.comp_f,
      stratifiedChainsAlongι_stratifiedChainsAlongToStratifiedChains_f_assoc,
      stratifiedChainsι_stratifiedChainsToPointCompl_f_zero,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero, ← HomologicalComplex.comp_f,
      stratumChainsAlongToStratumChains_def, map_comp_stratumChainsToPair,
      stratumPairAlongToStratumPair_comp_restrictPreimagePairMap]
  · rw [HomologicalComplex.comp_f,
      stratifiedChainsAlongι_stratifiedChainsAlongToStratifiedChains_f_assoc,
      stratifiedChainsι_stratifiedChainsToPointCompl_f_succ, comp_zero,
      stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ]

end Abelian

/-! ### The family of the collar segment -/

namespace CollarChartData

variable {p : M} {t : S} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) p E)

/-- Every point of every set of the family of the collar segment lies in the open star of `p`:
it is `p`, or a point of the stratum of `t > σ p`. -/
theorem segmentFamily_subset_preimage_Ici (s : S) : c.segmentFamily s ⊆ σ ⁻¹' Ici (σ p) := by
  intro x hx
  by_cases hs : s = t
  · subst hs
    rw [segmentFamily_self] at hx
    by_cases hxp : x = p
    · exact hxp ▸ le_rfl
    · exact (c.apply_eq_of_mem_segment hx hxp ▸ (mem_Iio.1 c.mem).le : σ p ≤ σ x)
  · rw [c.segmentFamily_of_ne hs, mem_singleton_iff] at hx
    exact hx ▸ le_rfl

include c in
/-- A stratum of the dimension of `t` other than `t` is not above `t`, since the stratum of `t`
is nonempty: it contains the point of the collar segment at depth `1 / 2`. -/
theorem not_le_of_dim_eq (h : TauCeti.IsCellLike σ dim) {s : S} (hs : s ≠ t)
    (hst : dim s = dim t) : ¬t ≤ s := fun hts ↦
  (h.dim_lt_of_lt (c.apply_collar_half_eq ▸ lt_of_le_of_ne hts (Ne.symm hs))).ne
    (by rw [c.apply_collar_half_eq, hst])

/-- Every closed stratum of the dimension of `t` meets the collar segment only inside the set of
its stratum in the family of the collar segment. -/
theorem preimage_Iic_inter_segment_subset_segmentFamily (h : TauCeti.IsCellLike σ dim) {s : S}
    (hst : dim s = dim t) : σ ⁻¹' Iic s ∩ c.segment ⊆ c.segmentFamily s := by
  by_cases hs : s = t
  · subst hs
    rw [segmentFamily_self]
    exact inter_subset_right
  · rw [c.segmentFamily_of_ne hs]
    exact c.preimage_Iic_inter_segment_subset (c.not_le_of_dim_eq h hs hst)

section Abelian

variable [HasCoproducts.{w} C] [Abelian C] (L : StratumLines σ dim C) (d : ℤ) [Finite S] {R : C}
  (h : IsCellLike σ dim) {B : Set M} (hM : IsManifoldBoundaryPair univ B d)
  (hpB : p ∉ B) (htd : dim t = d) (e : ∀ t, dim t = d → (L.line t ⟶ R))
  (he : L.IsTopSignCompatible p d e)

/-- On the chains along the collar segment of the stratum `t`, in the column `0`, the map to the
relative chains of `(M, M \ c.segment)` followed by the map to those of `(M, M \ {q})`, for the
point `q` of the segment at depth `1 / 2`, is `e t` followed by the inclusion of pairs
`(Y, Y \ c.segment) ⟶ (M, M \ {q})`. -/
theorem stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_self (n : ℕ)
    (ht : dim t = d - ↑(0 : ℕ)) (hn : 0 + n = n) :
    stratifiedChainsAlongι L d c.inter_segmentFamily_subset h t 0 n n ht hn ≫
        (stratifiedChainsAlongToCompl L d c.inter_segmentFamily_subset p h hM hpB
            c.segmentFamily_subset_preimage_Ici c.segment
            (fun _ hs ↦ c.preimage_Iic_inter_segment_subset_segmentFamily h (hs.trans htd.symm))
            e he ≫
          ((TopPair.singularChainComplexFunctor C).obj R).map
            (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
              (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment)))).f n =
      (stratumChainsAlongToPair c.segmentFamily
        (stratumPairAlongToCompl c.segmentFamily {(c.collar (c.base, CollarModel.half) : M)}
          (fun _ hx ↦ by
            rw [segmentFamily_self, mem_singleton_iff.1 hx.2]
            exact c.collar_half_mem_segment))
        (e t htd)).f n := by
  rw [stratifiedChainsAlongToCompl_comp_map_ofSubsetMap L d _ h hM hpB _ e he
      (singleton_subset_iff.2 c.collar_half_mem_segment),
    stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero]

/-- On the chains along the collar segment of a stratum `s ≠ t` of codimension `0`, the map to
the relative chains of `(M, M \ c.segment)` followed by the map to those of `(M, M \ {q})`, for
the point `q` of the segment at depth `1 / 2`, vanishes: the closed stratum of `s` misses `q`. -/
theorem stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_of_ne {s : S}
    (hs : s ≠ t) (n : ℕ) (hsd : dim s = d - ↑(0 : ℕ)) (hn : 0 + n = n) :
    stratifiedChainsAlongι L d c.inter_segmentFamily_subset h s 0 n n hsd hn ≫
        (stratifiedChainsAlongToCompl L d c.inter_segmentFamily_subset p h hM hpB
            c.segmentFamily_subset_preimage_Ici c.segment
            (fun _ hs ↦ c.preimage_Iic_inter_segment_subset_segmentFamily h (hs.trans htd.symm))
            e he ≫
          ((TopPair.singularChainComplexFunctor C).obj R).map
            (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
              (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment)))).f n =
      0 := by
  rw [stratifiedChainsAlongToCompl_comp_map_ofSubsetMap L d _ h hM hpB _ e he
      (singleton_subset_iff.2 c.collar_half_mem_segment),
    stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_zero,
    stratumChainsAlongToPair_stratumPairAlongToCompl_eq_zero, HomologicalComplex.zero_f]
  refine eq_empty_of_forall_notMem fun x hx ↦
    c.not_le_of_dim_eq h hs (by rw [htd]; simpa using hsd) ?_
  have hxs := hx.1
  rw [mem_preimage, mem_singleton_iff.1 hx.2, c.apply_collar_half_eq] at hxs
  exact hxs

/-- On the chains along the collar segment of a stratum of codimension at least one, the map to
the relative chains of `(M, M \ c.segment)` followed by the map to those of `(M, M \ {q})`
vanishes. -/
theorem stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_succ (s : S)
    (i j n : ℕ) (hs : dim s = d - ↑(i + 1)) (hn : i + 1 + j = n) :
    stratifiedChainsAlongι L d c.inter_segmentFamily_subset h s (i + 1) j n hs hn ≫
        (stratifiedChainsAlongToCompl L d c.inter_segmentFamily_subset p h hM hpB
            c.segmentFamily_subset_preimage_Ici c.segment
            (fun _ hs ↦ c.preimage_Iic_inter_segment_subset_segmentFamily h (hs.trans htd.symm))
            e he ≫
          ((TopPair.singularChainComplexFunctor C).obj R).map
            (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
              (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment)))).f n =
      0 := by
  rw [HomologicalComplex.comp_f,
    stratifiedChainsAlongι_stratifiedChainsAlongToCompl_f_succ_assoc, zero_comp]

end Abelian

end CollarChartData

end SymplecticGeometry

end
