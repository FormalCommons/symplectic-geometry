/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.BoundaryPointChains
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.AlongRestrict
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldBoundaryPair

/-!
# The map to the homotopy cofiber at a boundary point, on the chains of the boundary

Let `M` be a manifold with boundary `(univ, B)` of dimension `d`, with a cell-like stratification
`σ : M → S` by a finite poset, and let `p ∈ B`. The chain map
`SymplecticGeometry.stratifiedChainsToHomotopyCofiber` goes from the stratified chains of `M` at
`p` to the homotopy cofiber of `C(B, B \ {p}) ⟶ C(M, M \ {p})`. This file computes its component
into the summand `C(B, B \ {p})`, whose degree `n` sits in degree `n + 1` of the cone, in terms of
the boundary seen as a stratified space of its own.

Let `T` be a lower set of strata whose preimage is `B`, such as the lower closure of the strata of
dimension `d - 1` that meet `B` (`TauCeti.IsCellLike.preimage_lowerClosure_eq`); then `σ ⁻¹' T`,
stratified by `T.restrictPreimage σ`, is the boundary, and it has dimension `d - 1`. The main
result, `SymplecticGeometry.stratifiedChainsToHomotopyCofiber_f_comp_fstX`, says that in degree
`n + 1` that component is `(-1) ^ n` times the composite of

* the restriction of the stratified chains of `M` to those of `σ ⁻¹' T`, one degree down
  (`SymplecticGeometry.stratifiedChainsRestrict` with `k = 1`),
* the map `SymplecticGeometry.stratifiedChainsToPointCompl` of `σ ⁻¹' T` at `p`, an interior point
  of the boundary, for the morphisms `f s` on the boundary faces, and
* the identification of the relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` with those of
  `(B, B \ {p})` (`SymplecticGeometry.boundaryPointChainsIsoOfPreimageEq`).

The sign is that of the restriction, `(-1) ^ (k * j)` with `k = 1` on the degree-`j` chains of a
boundary face: the map to the cone has no sign on those chains. Both sides vanish on the chains of
the other strata: of codimension `0`, as these go to the other summand of the cone and the
restriction with `k = 1` vanishes on them; of codimension `1` with no point in `B`, as such a
stratum in `T` is empty; and of codimension at least `2`, as the map to the cone vanishes there,
while the restriction sends such a stratum in `T` to codimension at least `1` in `σ ⁻¹' T`, where
the map at a point of the boundary vanishes.

This is the chain-level step of Pardon's reduction of the boundary case of Proposition 6.2.3 to
the interior case for the boundary. In homology,
`homologyMap_stratifiedChainsToHomotopyCofiber_comp_homologyIsoOfAcyclic_hom` reads it through
Mathlib's `HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic`. Then
`stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToHomotopyCofiber` reads the
map induced by `SymplecticGeometry.stratifiedChainsToHomotopyCofiber` on the chains of the stratum
of `p` (`SymplecticGeometry.stratifiedChainsHomologyIso`, column `d - dim (σ p)` of `M`) and on
the homology of `(B, B \ {p})`
(`SymplecticGeometry.homotopyCofiberBoundaryPointChainsMapHomologyIso`): it is `(-1) ^ (i' + j)`
times the map induced by `SymplecticGeometry.stratifiedChainsToPointCompl` of `σ ⁻¹' T`, read on
the chains of the stratum of `p` in `σ ⁻¹' T` (column `i' = (d - 1) - dim (σ p)`), in degree
`i' + j`.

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
  [HasCoproducts.{w} C] [Abelian C] [Finite S] {M : Type w} [TopologicalSpace M] {σ : M → S}
  (L : StratumLines σ dim C) (d : ℤ) {R : C} {B : Set M}
  (h : TauCeti.IsCellLike σ dim) (hM : TauCeti.IsManifoldBoundaryPair univ B d)
  (e : ∀ t, dim t = d → (L.line t ⟶ R)) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R))
  {T : Set S} (hT : IsLowerSet T) (hTB : σ ⁻¹' T = B) (p : σ ⁻¹' T)
  (he : L.IsTopSignCompatible p.val d e) (hef : L.IsBoundaryFaceCompatible p.val B d e f)
  (hf : L.IsBoundarySignCompatible p.val B d f)
  {B' : Set (σ ⁻¹' T)} (hM' : TauCeti.IsManifoldBoundaryPair univ B' (d - 1)) (hpB' : p ∉ B')

attribute [local instance] Abelian.hasFiniteBiproducts

open ComplexShape (embeddingDownNatAdd embeddingDownNatAdd_f)

/-- **The component on the chains of the boundary of the map to the homotopy cofiber**
(Pardon, proof of Proposition 6.2.3). Let `T` be a lower set of strata whose preimage is the
boundary `B`, let `p` be a point of `σ ⁻¹' T`, and give `σ ⁻¹' T` the dimension `d - 1`, as a
manifold with boundary `(univ, B')` with `p ∉ B'` (for `T` the lower closure of the boundary
faces, `B' = ∅` by `TauCeti.IsCellLike.isManifoldBoundaryPair_univ_preimage_lowerClosure`). In
degree `n + 1`, the map `stratifiedChainsToHomotopyCofiber` followed by the projection
`HomologicalComplex.homotopyCofiber.fstX` onto the summand `C(B, B \ {p})` in degree `n` is
`(-1) ^ n` times the restriction `stratifiedChainsRestrict` to the stratified chains of
`σ ⁻¹' T` with `k = 1`, read in degree `n` through `extendXIso`, followed by the map
`stratifiedChainsToPointCompl` of `σ ⁻¹' T` at `p` for the morphisms `f s` on the strata of
dimension `d - 1` in `T`, and by the identification `boundaryPointChainsIsoOfPreimageEq` of the
relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` with those of `(B, B \ {p})`. -/
theorem stratifiedChainsToHomotopyCofiber_f_comp_fstX (n : ℕ) :
    (stratifiedChainsToHomotopyCofiber p.val B L d h hM e f he hef hf).f (n + 1) ≫
        HomologicalComplex.homotopyCofiber.fstX (boundaryPointChainsMap p.val B R) (n + 1) n rfl =
      ((-1 : ℤ) ^ n) •
        ((stratifiedChainsRestrict L d h hT p (k := 1) (d' := d - 1) (by simp)).f (n + 1) ≫
          ((stratifiedChains p (L.restrictPreimage T) (d - 1) (h.restrictPreimage hT)).extendXIso
            (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 n)).hom ≫
          (stratifiedChainsToPointCompl p (L.restrictPreimage T) (d - 1) (h.restrictPreimage hT)
            hM' hpB' (fun t _ ↦ f t (by omega))
            (hf.isTopSignCompatible_restrictPreimage h hTB.le)).f n ≫
          (boundaryPointChainsIsoOfPreimageEq p hTB R).hom.f n) := by
  refine stratifiedChains_hom_ext p.val L d h fun s i j hs hn ↦ ?_
  rw [Preadditive.comp_zsmul]
  rcases i with _ | _ | i
  · -- Codimension `0`: the chains go to the summand `C(M, M \ {p})`, and the restriction
    -- with `k = 1` vanishes on them.
    obtain rfl : j = n + 1 := by omega
    rw [stratifiedChainsι_stratifiedChainsToHomotopyCofiber_f_zero_assoc,
      HomologicalComplex.homotopyCofiber.inrX_fstX, comp_zero,
      stratifiedChainsι_stratifiedChainsRestrict_f_of_not_assoc L d h hT p _ s 0 (n + 1) n (n + 1)
        rfl hs hn (by omega), zero_comp, smul_zero]
  · obtain rfl : n = j := by omega
    by_cases hsB : ∃ z ∈ B, σ z = s
    · -- A boundary face: both sides are `stratumChainsToPair` along the inclusion into
      -- `(B, B \ {p})`, up to the sign `(-1) ^ n` of the restriction.
      have hsT : s ∈ T := by
        obtain ⟨z, hz, rfl⟩ := hsB
        rw [← mem_preimage, hTB]
        exact hz
      rw [stratifiedChainsι_stratifiedChainsToHomotopyCofiber_f_one_of_exists_assoc _ _ _ _ _ _ _
          _ _ _ _ _ _ hsB, HomologicalComplex.homotopyCofiber.inlX_fstX, Category.comp_id,
        stratifiedChainsι_stratifiedChainsRestrict_f_of_le_assoc L d h hT p _ s 1 n n (n + 1) rfl
          hs hn 0 rfl hsT, Preadditive.zsmul_comp, smul_smul, one_mul, ← mul_pow, neg_one_mul,
        neg_neg, one_pow, one_smul, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        stratifiedChainsι_stratifiedChainsToPointCompl_f_zero_assoc,
        ← HomologicalComplex.comp_f,
        stratumChainsToPair_comp_boundaryPointChainsIsoOfPreimageEq_hom hT,
        HomologicalComplex.comp_f, ← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id,
        HomologicalComplex.id_f, Category.id_comp]
    · rw [stratifiedChainsι_stratifiedChainsToHomotopyCofiber_f_one_of_not_exists_assoc _ _ _ _ _
          _ _ _ _ _ _ _ _ hsB, zero_comp]
      by_cases hsT : s ∈ T
      · -- A stratum of `T` with no point in `B` is empty, so its chains vanish.
        refine ((HomologicalComplex.eval _ _ n).map_isZero
          (isZero_stratumChains h (s := s) ?_ (L.line s))).eq_of_src _ _
        refine eq_empty_of_forall_notMem fun z hz ↦ hsB ⟨z, ?_, hz⟩
        rw [← hTB, mem_preimage, mem_singleton_iff.1 hz]
        exact hsT
      · rw [stratifiedChainsι_stratifiedChainsRestrict_f_of_not_assoc L d h hT p _ s 1 n n (n + 1)
          rfl hs hn (by tauto), zero_comp, smul_zero]
  · -- Codimension at least `2`: the map to the cone vanishes, and the map at an interior point
    -- of the boundary vanishes off its column `0`.
    rw [stratifiedChainsι_stratifiedChainsToHomotopyCofiber_f_add_two_assoc, zero_comp]
    by_cases hsT : s ∈ T
    · rw [stratifiedChainsι_stratifiedChainsRestrict_f_of_le_assoc L d h hT p _ s (i + 2) j n
          (n + 1) rfl hs hn (i + 1) rfl hsT, Preadditive.zsmul_comp, Category.assoc,
        Category.assoc, Iso.inv_hom_id_assoc,
        stratifiedChainsι_stratifiedChainsToPointCompl_f_succ_assoc, zero_comp, comp_zero,
        smul_zero, smul_zero]
    · rw [stratifiedChainsι_stratifiedChainsRestrict_f_of_not_assoc L d h hT p _ s (i + 2) j n
        (n + 1) rfl hs hn (by tauto), zero_comp, smul_zero]

open HomologicalComplex in
/-- **The map to the homotopy cofiber at a boundary point in homology, on the chains of the
boundary.** In the setting of `stratifiedChainsToHomotopyCofiber_f_comp_fstX`, the map that
`stratifiedChainsToHomotopyCofiber` induces in homology in degree `m = n + 1`, followed by the
isomorphism `HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic` with the homology of
`C(B, B \ {p})` in degree `n` (the chains of `(M, M \ {p})` being acyclic), is `(-1) ^ n` times
the composite of the maps induced in homology by the restriction `stratifiedChainsRestrict` to the
stratified chains of `σ ⁻¹' T` with `k = 1` (read in degree `n` through
`HomologicalComplex.extendHomologyIso`), by the map `stratifiedChainsToPointCompl` of `σ ⁻¹' T` at
`p`, and by the identification `boundaryPointChainsIsoOfPreimageEq`. -/
@[reassoc]
theorem homologyMap_stratifiedChainsToHomotopyCofiber_comp_homologyIsoOfAcyclic_hom
    (m n : ℕ) (hnm : n + 1 = m) :
    homologyMap (stratifiedChainsToHomotopyCofiber p.val B L d h hM e f he hef hf) m ≫
        (homotopyCofiber.homologyIsoOfAcyclic (boundaryPointChainsMap p.val B R)
          (fun j ↦ ⟨j + 1, rfl⟩)
          (by
            rw [TopPair.singularChainComplexFunctor_obj_obj]
            exact hM.acyclic_singularChainComplex_ofSubset_compl_singleton_of_mem R
              (hTB ▸ p.property)) m n hnm).hom =
      ((-1 : ℤ) ^ n) •
        (homologyMap (stratifiedChainsRestrict L d h hT p (k := 1) (d' := d - 1) (by simp)) m ≫
          ((stratifiedChains p (L.restrictPreimage T) (d - 1)
            (h.restrictPreimage hT)).extendHomologyIso (embeddingDownNatAdd 1)
              (by rw [embeddingDownNatAdd_f]; omega)).hom ≫
          homologyMap (stratifiedChainsToPointCompl p (L.restrictPreimage T) (d - 1)
            (h.restrictPreimage hT) hM' hpB' (fun t _ ↦ f t (by omega))
            (hf.isTopSignCompatible_restrictPreimage h hTB.le)) n ≫
          homologyMap (boundaryPointChainsIsoOfPreimageEq p hTB R).hom n) := by
  subst hnm
  refine (cancel_epi (homologyπ _ _)).1 ?_
  rw [homologyπ_naturality_assoc, homotopyCofiber.homologyπ_homologyIsoOfAcyclic_hom _ _ _ _ _ rfl,
    Preadditive.comp_zsmul, homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom_assoc,
    homologyπ_naturality_assoc, homologyπ_naturality]
  simp only [← Category.assoc, ← Preadditive.zsmul_comp]
  congr 1
  rw [← cancel_mono (iCycles _ _)]
  simp [stratifiedChainsToHomotopyCofiber_f_comp_fstX L d h hM e f hT hTB p he hef hf hM' hpB']

open HomologicalComplex in
/-- **The map to the homotopy cofiber at a boundary point, read on the stratified chains of the
boundary** (Pardon, proof of Proposition 6.2.3). In the setting of
`stratifiedChainsToHomotopyCofiber_f_comp_fstX`, let `i' = (d - 1) - dim (σ p)`, so that the
stratum of `p` has codimension `i' + 1` in `M` and `i'` in `σ ⁻¹' T`, and let `j` be a degree.
The identification `stratifiedChainsHomologyIso` of the homology of the chains of the stratum of
`p` in degree `j` with that of the stratified chains of `M` in degree `i' + j + 1`, followed by the
map that `stratifiedChainsToHomotopyCofiber` induces in homology and by the isomorphism
`homotopyCofiberBoundaryPointChainsMapHomologyIso` with the homology of `(B, B \ {p})` in degree
`i' + j`, is `(-1) ^ (i' + j)` times the composite of

* the map induced in homology by the passage from the chains of the stratum of `p` in `M` to those
  of its stratum in `σ ⁻¹' T` (the inverse of `pointStratumChainsRestrictPreimageIso`),
* `stratifiedChainsHomologyIso` for `σ ⁻¹' T` in degree `i' + j`,
* the map that `stratifiedChainsToPointCompl` of `σ ⁻¹' T` at `p`, for the morphisms `f s` on the
  strata of dimension `d - 1` in `T`, induces in homology, and
* the identification of the homology of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` with that of `(B, B \ {p})`
  induced by `boundaryPointChainsIsoOfPreimageEq`, read in singular homology.

The sign is the `(-1) ^ n` of the chain-level identity
`stratifiedChainsToHomotopyCofiber_f_comp_fstX` in degree `n + 1`, for `n = i' + j`: neither the
comparison of the restriction with the two `stratifiedChainsHomologyIso`
(`homologyMap_stratifiedChainsRestrict_comp_stratifiedChainsHomologyIso_inv`) nor the reading of
the cone through `HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic` adds one. -/
theorem stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToHomotopyCofiber
    {i' : ℕ} (hi' : (i' : ℤ) = d - 1 - dim (σ p.val)) (j : ℕ) :
    (stratifiedChainsHomologyIso p.val L d h (i' + 1) j (i' + j + 1) (by push_cast; omega)
          (by omega)).hom ≫
        homologyMap (stratifiedChainsToHomotopyCofiber p.val B L d h hM e f he hef hf)
          (i' + j + 1) ≫
        (homotopyCofiberBoundaryPointChainsMapHomologyIso R p.val B hM (hTB ▸ p.property)
          (i' + j)).hom =
      ((-1 : ℤ) ^ (i' + j)) •
        (homologyMap (pointStratumChainsRestrictPreimageIso hT p L).inv j ≫
          (stratifiedChainsHomologyIso p (L.restrictPreimage T) (d - 1) (h.restrictPreimage hT)
            i' j (i' + j) (by rwa [Set.restrictPreimage_coe]) rfl).hom ≫
          homologyMap (stratifiedChainsToPointCompl p (L.restrictPreimage T) (d - 1)
            (h.restrictPreimage hT) hM' hpB' (fun t _ ↦ f t (by omega))
            (hf.isTopSignCompatible_restrictPreimage h hTB.le)) (i' + j) ≫
          homologyMap (boundaryPointChainsIsoOfPreimageEq p hTB R).hom (i' + j) ≫
          (TopPair.singularChainComplexFunctorHomologyIso _ R (i' + j)).hom) := by
  -- The comparison of the restriction with the two `stratifiedChainsHomologyIso`, in the
  -- degree `i' + j + 1` of the cone rather than `i' + 1 + j`.
  have hres : ∀ m (hm : i' + 1 + j = m),
      homologyMap (stratifiedChainsRestrict L d h hT p (k := 1) (d' := d - 1) (by simp)) m ≫
        ((stratifiedChains p (L.restrictPreimage T) (d - 1)
          (h.restrictPreimage hT)).extendHomologyIso (embeddingDownNatAdd 1)
            (by rw [embeddingDownNatAdd_f]; omega)).hom ≫
        (stratifiedChainsHomologyIso p (L.restrictPreimage T) (d - 1) (h.restrictPreimage hT)
          i' j (i' + j) (by rwa [Set.restrictPreimage_coe]) rfl).inv =
      (stratifiedChainsHomologyIso p.val L d h (i' + 1) j m (by push_cast; omega) hm).inv ≫
        homologyMap (pointStratumChainsRestrictPreimageIso hT p L).inv j := by
    rintro m rfl
    exact homologyMap_stratifiedChainsRestrict_comp_stratifiedChainsHomologyIso_inv L d h hT p
      (by simp) hi' j
  have hres' :
      (stratifiedChainsHomologyIso p.val L d h (i' + 1) j (i' + j + 1) (by push_cast; omega)
          (by omega)).hom ≫
        homologyMap (stratifiedChainsRestrict L d h hT p (k := 1) (d' := d - 1) (by simp))
          (i' + j + 1) ≫
        ((stratifiedChains p (L.restrictPreimage T) (d - 1)
          (h.restrictPreimage hT)).extendHomologyIso (embeddingDownNatAdd 1)
            (by rw [embeddingDownNatAdd_f])).hom =
      homologyMap (pointStratumChainsRestrictPreimageIso hT p L).inv j ≫
        (stratifiedChainsHomologyIso p (L.restrictPreimage T) (d - 1) (h.restrictPreimage hT)
          i' j (i' + j) (by rwa [Set.restrictPreimage_coe]) rfl).hom := by
    rw [← cancel_mono (stratifiedChainsHomologyIso p (L.restrictPreimage T) (d - 1)
      (h.restrictPreimage hT) i' j (i' + j) (by rwa [Set.restrictPreimage_coe]) rfl).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hres _ (by omega), Iso.hom_inv_id_assoc]
  rw [homotopyCofiberBoundaryPointChainsMapHomologyIso_hom,
    homologyMap_stratifiedChainsToHomotopyCofiber_comp_homologyIsoOfAcyclic_hom_assoc L d h hM e f
      hT hTB p he hef hf hM' hpB' (i' + j + 1) (i' + j) rfl]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
  rw [reassoc_of% hres']

end SymplecticGeometry

end
