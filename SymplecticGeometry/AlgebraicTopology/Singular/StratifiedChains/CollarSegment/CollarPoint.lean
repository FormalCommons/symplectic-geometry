/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.Triple
import SymplecticGeometry.Algebra.Homology.Embedding.DownNatAdd

/-!
# The map to the collar point, read through the closed stratum of the collar segment

Let `σ : M → S` be a cell-like stratification by a finite poset of a manifold `M` of dimension
`d` with boundary `B`, `t` a stratum with `dim t = d`, `p ∉ B` a point of the boundary `M^{<t}` of
`Y = M^{≤t}`, `c` collar data of `M^{<t}` in `Y` at `p` with collar segment `seg`, and `q` the
point of the segment at depth `1 / 2`. This file compares two maps from the stratified chains of
`M` along the family of the collar segment (`SymplecticGeometry.CollarChartData.segmentFamily`) to
the relative chains of `(M, M \ {q})`:

* the map `SymplecticGeometry.stratifiedChainsAlongToCompl` to the chains of `(M, M \ seg)`
  (read in Tau Ceti's relative chains,
  `SymplecticGeometry.stratifiedChainsAlongToComplSingularChains`),
  followed by the inclusion `(M, M \ seg) ⟶ (M, M \ {q})`;
* the restriction `SymplecticGeometry.stratifiedChainsAlongRestrict` to the stratified chains
  of `Y` along the preimage of the family, with `k = 0`, then
  `SymplecticGeometry.CollarChartData.segmentChainsIsoHomotopyCofiber` and
  `SymplecticGeometry.CollarChartData.segmentCofiberDesc`, to the chains of `(Y, Y \ {q})` (read in
  Tau Ceti's relative chains,
  `SymplecticGeometry.CollarChartData.segmentCofiberDescSingularChains`), then
  the change of coefficients along `e t`, then the inclusion `(Y, Y \ {q}) ⟶ (M, M \ {q})`
  (`TopPair.ofSubsetComplSingletonSubtypeValMap`).

* `SymplecticGeometry.CollarChartData.stratifiedChainsAlongToCompl_segment_comp_map_f`: the two
  agree in every degree `n`, the second read through the identification
  `HomologicalComplex.extendXIso` of degree `n` of the extension along
  `ComplexShape.embeddingDownNatAdd 0` with degree `n` of the stratified chains of `Y`. This is
  checked on the summands of the total complex: on the summand of `t` in the column `0` both are
  `e t` followed by the inclusion of `(Y, Y \ seg)` into `(M, M \ {q})`, and both vanish on every
  other summand. The restriction carries the sign `(-1) ^ (k * j)`, which is `1` for `k = 0`, so no
  sign appears.
* In `SymplecticGeometry.CollarChartData`, the theorem
  `homologyMap_stratifiedChainsAlongToComplSingularChains_segment_comp_map`:
  the same equation in homology, with the restriction read through
  `HomologicalComplex.extendHomologyIso`, the change of coefficients as
  `TopPair.singularHomologyCoefficientMap` and the inclusion of pairs as
  `TopPair.singularHomologyMap`. The extension along `embeddingDownNatAdd 0` is dealt with by
  `ChainComplex.homologyMap_eq_homologyMap_comp_extendHomologyIso_hom_comp_homologyMap`, which
  checks on cycles, through `HomologicalComplex.homologyπ_extendHomologyIso_hom` and
  `HomologicalComplex.extendCyclesIso_hom_iCycles`, that the chain-level equation in degree `n`
  is enough.

These are steps of Pardon's proof of Proposition 6.2.3, which reads the map at an interior point
in the local homology at the collar point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex

universe w v u

namespace SymplecticGeometry

namespace CollarChartData

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] [Finite S] {M : Type w} [TopologicalSpace M] {σ : M → S}
  {t : S} (p : σ ⁻¹' Iio t) (L : StratumLines σ dim C) (h : TauCeti.IsCellLike σ dim)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) (p : M) E)
  {d : ℤ} {R : C} {B : Set M} (hMd : TauCeti.IsManifoldBoundaryPair univ B d)
  (hpB : (p : M) ∉ B) (htd : dim t = d) (e : ∀ t, dim t = d → (L.line t ⟶ R))
  (he : L.IsTopSignCompatible (p : M) d e)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **The map to the collar point, on chains.** Let `q` be the point of the collar segment at
depth `1 / 2`, and `t` a stratum of the dimension `d` of `M`. In each degree `n`, the map
`stratifiedChainsAlongToCompl` along the family of the collar segment followed by the map of
relative chains of `(M, M \ c.segment) ⟶ (M, M \ {q})` is the restriction
`stratifiedChainsAlongRestrict` to `M^{≤t}` (for `k = 0`), read in degree `n` of the
stratified chains of `M^{≤t}`, followed by `segmentChainsIsoHomotopyCofiber`, `segmentCofiberDesc`,
the change of coefficients along `e t` and the map of relative chains of the inclusion
`(M^{≤t}, M^{≤t} \ {q}) ⟶ (M, M \ {q})`. -/
theorem stratifiedChainsAlongToCompl_segment_comp_map_f (n : ℕ) :
    (stratifiedChainsAlongToCompl L d c.inter_segmentFamily_subset (p : M) h hMd hpB
        c.segmentFamily_subset_preimage_Ici c.segment
        (fun _ hs ↦ c.preimage_Iic_inter_segment_subset_segmentFamily h (hs.trans htd.symm))
        e he ≫
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
          (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment)))).f n =
    (stratifiedChainsAlongRestrict L d c.inter_segmentFamily_subset h (IsLowerSet.Iic t)
          (d' := dim t) (k := 0)
          (by simp [htd]) c.preimage_Iic_inter_preimage_val_segmentFamily_subset
          (fun _ ↦ inter_subset_right) (fun _ ↦ inter_subset_right)).f n ≫
      ((stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t)
          c.preimage_Iic_inter_preimage_val_segmentFamily_subset
          (h.restrictPreimage (IsLowerSet.Iic t))).extendXIso
        (ComplexShape.embeddingDownNatAdd 0) (ComplexShape.embeddingDownNatAdd_f 0 n)).hom ≫
      ((c.segmentChainsIsoHomotopyCofiber p L h).hom ≫ c.segmentCofiberDesc p L h ≫
        ((TopPair.singularChainComplexFunctor C).map (e t htd)).app _ ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map
          (TopPair.ofSubsetComplSingletonSubtypeValMap
            (c.collar (c.base, TauCeti.CollarModel.half)))).f n := by
  refine stratifiedChainsAlong_hom_ext L d c.inter_segmentFamily_subset h fun s i j hs hn ↦ ?_
  obtain _ | i := i
  · obtain rfl : j = n := by omega
    by_cases hst : s = t
    · subst hst
      rw [stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_self (htd := htd)]
      rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_le_assoc L d
        c.inter_segmentFamily_subset h (IsLowerSet.Iic s) (d' := dim s) (k := 0) _ _ _ _ s 0 j j j
          rfl hs hn 0 rfl self_mem_Iic]
      have key :=
        stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_comp_segmentCofiberDesc_f_self
          p L h c j
      simp only [zero_mul, pow_zero, one_smul, Category.assoc, Iso.inv_hom_id_assoc, comp_f,
        reassoc_of% key, stratumChainsAlongRestrictPreimageIso_inv]
      simp only [← comp_f]
      refine HomologicalComplex.congr_hom ?_ j
      rw [← Functor.map_comp_assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
        stratumChainsAlongToPair_def]
      refine congrArg (_ ≫ ((TopPair.singularChainComplexFunctor C).obj R).map ·)
        (TopPair.hom_ext_of_fst _ ?_)
      ext x
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, TopPair.ofSubsetComplSingletonSubtypeValMap_fst_apply,
        TopPair.inclusionToCompl_fst_apply]
      exact (TopPair.inclusionToCompl_fst_apply _ x).trans
        (stratumPairAlongRestrictPreimageIso_inv_fst_apply (s := ⟨s, le_rfl⟩) _ _ _ _ _ _ x).symm
    · rw [stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_of_ne _ _ _ _ _ _
        htd _ _ hst]
      by_cases hle : s ≤ t
      · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_le_assoc L d
          c.inter_segmentFamily_subset h (IsLowerSet.Iic t) (d' := dim t) (k := 0) _ _ _ _ s 0 j j j
            rfl hs hn 0 rfl (mem_Iic.2 hle)]
        have key :=
          stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_comp_segmentCofiberDesc_f_of_ne
            p L h c hle hst j (by simpa [htd] using hs)
        simp only [zero_mul, pow_zero, one_smul, Category.assoc, Iso.inv_hom_id_assoc, comp_f,
          reassoc_of% key, zero_comp, comp_zero]
      · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_not_assoc L d
          c.inter_segmentFamily_subset h (IsLowerSet.Iic t) (d' := dim t) (k := 0) _ _ _ _ s 0 j j j
            rfl hs hn (fun h' ↦ hle (mem_Iic.1 h'.1)),
          zero_comp]
  · rw [stratifiedChainsAlongι_stratifiedChainsAlongToCompl_segment_comp_f_succ (htd := htd)]
    by_cases hle : s ≤ t
    · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_le_assoc L d
        c.inter_segmentFamily_subset h (IsLowerSet.Iic t) (d' := dim t) (k := 0) _ _ _ _ s (i + 1) j
          n n rfl hs hn (i + 1) rfl (mem_Iic.2 hle)]
      have key :=
        stratifiedChainsAlongι_segmentChainsIsoHomotopyCofiber_hom_comp_segmentCofiberDesc_f_succ
          p L h c ⟨s, hle⟩ i j n (by push_cast at hs ⊢; omega) (by omega)
      simp only [Preadditive.zsmul_comp, Category.assoc, Iso.inv_hom_id_assoc, comp_f,
        reassoc_of% key, zero_comp, comp_zero, smul_zero]
    · rw [stratifiedChainsAlongι_stratifiedChainsAlongRestrict_f_of_not_assoc L d
        c.inter_segmentFamily_subset h (IsLowerSet.Iic t) (d' := dim t) (k := 0) _ _ _ _ s (i + 1) j
          n n rfl hs hn (fun h' ↦ hle (mem_Iic.1 h'.1)), zero_comp]

/-- **The map to the collar point, in homology.** Let `q` be the point of the collar segment at
depth `1 / 2`, and `t` a stratum of the dimension `d` of `M`. In each degree `n`, the map induced
by `stratifiedChainsAlongToComplSingularChains` along the family of the collar segment, to
`Hₙ(M, M \ c.segment; R)`, followed by the map of the inclusion `(M, M \ c.segment) ⟶ (M, M \ {q})`,
is the map induced by the restriction `stratifiedChainsAlongRestrict` to `M^{≤t}` (for `k = 0`),
read through `HomologicalComplex.extendHomologyIso`, followed by the map induced by
`segmentChainsIsoHomotopyCofiber` and `segmentCofiberDescSingularChains` to
`Hₙ(M^{≤t}, M^{≤t} \ {q})`, the
change of coefficients along `e t`, and the map of the inclusion
`(M^{≤t}, M^{≤t} \ {q}) ⟶ (M, M \ {q})`. No sign appears.

This is a step of Pardon's proof of Proposition 6.2.3. -/
@[reassoc]
theorem homologyMap_stratifiedChainsAlongToComplSingularChains_segment_comp_map (n : ℕ) :
    homologyMap (stratifiedChainsAlongToComplSingularChains L d c.inter_segmentFamily_subset
          (p : M) h hMd hpB c.segmentFamily_subset_preimage_Ici c.segment
          (fun _ hs ↦ c.preimage_Iic_inter_segment_subset_segmentFamily h (hs.trans htd.symm))
          e he) n ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
          (compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment))) R n =
    homologyMap (stratifiedChainsAlongRestrict L d c.inter_segmentFamily_subset h
          (IsLowerSet.Iic t) (d' := dim t) (k := 0)
          (by simp [htd]) c.preimage_Iic_inter_preimage_val_segmentFamily_subset
          (fun _ ↦ inter_subset_right) (fun _ ↦ inter_subset_right)) n ≫
      ((stratifiedChainsAlong (L.restrictPreimage (Iic t)) (dim t)
          c.preimage_Iic_inter_preimage_val_segmentFamily_subset
          (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
        (ComplexShape.embeddingDownNatAdd 0) (ComplexShape.embeddingDownNatAdd_f 0 n)).hom ≫
      homologyMap ((c.segmentChainsIsoHomotopyCofiber p L h).hom ≫
          c.segmentCofiberDescSingularChains p L h) n ≫
      TopPair.singularHomologyCoefficientMap (e t htd) _ n ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetComplSingletonSubtypeValMap
          (c.collar (c.base, TauCeti.CollarModel.half))) R n := by
  rw [stratifiedChainsAlongToComplSingularChains_def, segmentCofiberDescSingularChains_def,
    TopPair.singularHomologyCoefficientMap_def, ← homologyMap_comp, ← homologyMap_comp,
    ← homologyMap_comp]
  refine ChainComplex.homologyMap_eq_homologyMap_comp_extendHomologyIso_hom_comp_homologyMap
    _ _ _ n ?_
  have H := c.stratifiedChainsAlongToCompl_segment_comp_map_f p L h hMd hpB htd e he n =≫
    (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := C)
      (TopPair.ofSubset ({(c.collar (c.base, TauCeti.CollarModel.half) : M)}ᶜ :
        Set (TopCat.of M))) R)).f n
  simpa only [TopPair.singularChainComplexFunctor_obj_map,
    TopPair.singularChainComplexFunctor_map_app, comp_f, Category.assoc, eqToHom_f,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp] using H

end CollarChartData

end SymplecticGeometry

end
