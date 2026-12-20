/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.AlongRestrict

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
the interior case for the boundary.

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

end SymplecticGeometry

end
