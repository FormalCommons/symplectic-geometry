/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.AbsoluteSliceConeHomologyZero
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceHomologyZero
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.ConeSliceBoundary
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.BoundarySliceShift
import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.BoundarySliceConnecting
import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.BoundarySliceTwist

/-!
# The boundary square of the `H⁰` isomorphisms of the slice complexes

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space
`(X, ∂X)`, `k` a commutative ring where the isotropy groups have invertible order, and
`I ⊆ J ⊆ B`. Write `Y_IJ` for the slice `regLocusSlice hIJ`, `∂Y_IJ` for its boundary,
`L_K ⊆ Y_IJ` for the points over a compact set `K`, `F = E_(B ∖ I)` and `o_I^∨` for the dual
orientation line of `E_I`, and take natural numbers `q + 1 = d + dim E_I` and
`n + 1 = d + dim E_B`.

The absolute slice complex is the mapping cone of the inclusion of the boundary slice complex.
Its projection onto the shifted boundary term, followed by `boundaryPartialSliceComplexShiftIso`,
goes to the pushforward along `∂X ⊆ X` of the slice complex of `𝒜.boundaryAtlas`. This file
computes that map on `H⁰` under the two slice isomorphisms: the absolute one,
`absolutePartialVirtualSliceComplexHomologyZeroIso`, for `𝒜`, and the relative one,
`partialVirtualSliceComplexHomologyZeroIso`, for the boundary atlas. There it is
`(-1)^(dim F + 1)` times the map of `Γ_J`-invariants induced by the connecting morphism
`regLocusSliceTwistedRelativeConeHomologyδ` of the relative cone of `∂Y_IJ ⊆ Y_IJ` along `L_K`,
twisted by `o_I^∨`.

## Main results

* `absolutePartialVirtualSliceComplexHomologyZeroIso_boundary_app_π`:
  the square at a compact set `K`, after the projection of the `Γ_J`-invariants.
* `absolutePartialVirtualSliceComplexHomologyZeroIso_boundary`:
  the square of morphisms of K-presheaves on `X`.

The sign has two factors. The factor `-1` is that of `boundaryPartialSliceComplexShiftIso` in
degree `0`, found before invariants in
`homologyMap_map_comp_relativeConeHomologyZeroδ_app_comp_localHomologyMap`. The factor
`(-1)^(dim F)` comes from the cross product with the orientation line of `F`
(`deformationSliceRelativeConeHomologyIso_hom_app_comp_relativeConeHomologyZeroδ`). The slice
isomorphism of the boundary slice is compared with that of the boundary atlas by
`deformationSliceBoundaryLocalHomologyIso_hom_app_comp_localHomologyMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes) and the proof of Proposition 4.4.2 (the
  boundary square).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory Module TopologicalSpace TauCeti

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- **The boundary square of the slice complexes at a compact set.** Let `F = E_(B ∖ I)` and take
natural numbers `q + 1 = d + dim E_I` and `n + 1 = d + dim E_B`. At a compact set `K ⊆ X`, the
map on `H⁰` of the projection of the absolute slice cone onto its shifted boundary term, followed
by `boundaryPartialSliceComplexShiftIso`, the boundary atlas's slice isomorphism
`partialVirtualSliceComplexHomologyZeroIso` at `K ∩ ∂X` and the projection of the
`Γ_J`-invariants, is `(-1)^(dim F + 1)` times the slice isomorphism
`absolutePartialVirtualSliceComplexHomologyZeroIso` at `K`, followed by the projection of the
`Γ_J`-invariants and the connecting morphism `regLocusSliceRelativeConeHomologyδ` of the relative
cone of `∂Y_IJ ⊆ Y_IJ`, tensored with `o_I^∨`. -/
theorem absolutePartialVirtualSliceComplexHomologyZeroIso_boundary_app_π [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {q n : ℕ} (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    HomologicalComplex.homologyMap
          ((NatTrans.mappingConeInrShortComplex
            (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB)).g.app K) 0 ≫
        HomologicalComplex.homologyMap
          ((𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom.app K) 0 ≫
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.partialVirtualSliceComplexHomologyZeroIso k
          hΓ hIJ hJB (a := q) (n := n) (by push_cast at ha; omega)
          (by push_cast at hn; omega)).hom.app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        limit.π _ (SingleObj.star _) =
      ((-1 : ℤ) ^ (finrank ℝ ((α : ↥(B \ I)) → E α) + 1)) •
        ((𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K ≫
          limit.π ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB (q + 1)).obj K)
            (SingleObj.star _) ≫
          (𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K ▷
            (partialVirtualCoefficients ρ k I).obj (SingleObj.star _))) := by
  have hL := (Iso.inv_comp_eq _).mp
    (extendHomologyIso_inv_comp_partialVirtualSliceComplexHomologyZeroIso_hom_app_comp_π
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary
      k hΓ hIJ hJB (a := q) (n := n) (by push_cast at ha; omega) (by push_cast at hn; omega)
      (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)))
  have hδ := 𝒜.homologyMap_map_comp_relativeConeHomologyZeroδ_app_comp_localHomologyMap k hIJ hJB
    hn K
  have hC := 𝒜.deformationSliceRelativeConeHomologyIso_hom_app_comp_relativeConeHomologyZeroδ k
    hIJ hJB ha hn K
  have hT := 𝒜.deformationSliceBoundaryLocalHomologyIso_hom_app_comp_localHomologyMap k hIJ hJB
    ha hn K.unop
  have hs : ∀ {M : Type w} [AddCommGroup M] (x : M),
      ((-1 : ℤ) ^ (finrank ℝ ((α : ↥(B \ I)) → E α) + 1)) •
        ((-1 : ℤ) ^ finrank ℝ ((α : ↥(B \ I)) → E α)) • -x = x := fun x ↦ by
    rw [smul_smul, ← pow_add, Odd.neg_one_pow ⟨_, by ring⟩, neg_one_smul, neg_neg]
  refine (congrArg (_ ≫ _ ≫ ·) hL).trans ?_
  refine Eq.trans ?_ (congrArg (_ • ·)
    (𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app_π_assoc k hΓ hIJ hJB ha hn K
      (𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K ▷
        (partialVirtualCoefficients ρ k I).obj (SingleObj.star _))).symm)
  rw [deformationSliceRelativeConeHomologyActionIso_hom_app_app,
    regLocusSliceRelativeConeHomologyδ_def]
  -- `rw` does not find the pattern `(f ≫ g) ▷ Z` in this composite, whose objects are written in
  -- several ways (as in the lemmas it is made of); `erw` matches it up to unfolding them.
  erw [MonoidalCategory.comp_whiskerRight]
  refine Eq.trans ?_ (congrArg (fun t ↦ _ • (_ ≫ t)) (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun t ↦ _ • (_ ≫ _ ≫ t)) ((reassoc_of% hC) _).symm)
  refine Eq.trans ?_ (congrArg (fun t ↦ _ • (_ ≫ _ ≫ t)) (Preadditive.zsmul_comp _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun t ↦ _ • (_ ≫ _ ≫ t))
    (congrArg (_ • ·) (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (fun t ↦ _ • (_ ≫ _ ≫ t))
    (congrArg (fun t ↦ _ • (_ ≫ t)) hT.symm))
  refine Eq.trans ?_ (congrArg (fun t ↦ _ • (_ ≫ t)) (Preadditive.comp_zsmul _ _ _).symm)
  refine Eq.trans ?_ (congrArg (_ • ·) (Preadditive.comp_zsmul _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun t ↦ _ • _ • t) ((reassoc_of% hδ) _).symm)
  refine Eq.trans ?_ (congrArg (fun t ↦ _ • _ • t) (Preadditive.neg_comp _ _).symm)
  refine Eq.trans ?_ (hs _).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (deformationSliceLocalHomologyActionIso_hom_app_app ..)

/-- **The boundary square of the slice complexes.** Let `F = E_(B ∖ I)` and take natural numbers
`q + 1 = d + dim E_I` and `n + 1 = d + dim E_B`. As morphisms of K-presheaves on `X`, `H⁰` of the
projection of the absolute slice cone onto its shifted boundary term, followed by
`boundaryPartialSliceComplexShiftIso` and the pushforward along `∂X ⊆ X` of the boundary atlas's
slice isomorphism `partialVirtualSliceComplexHomologyZeroIso`, is `(-1)^(dim F + 1)` times the
slice isomorphism `absolutePartialVirtualSliceComplexHomologyZeroIso` followed by the map of
`Γ_J`-invariants induced by the twisted connecting morphism
`regLocusSliceTwistedRelativeConeHomologyδ` of the relative cone of `∂Y_IJ ⊆ Y_IJ`. -/
theorem absolutePartialVirtualSliceComplexHomologyZeroIso_boundary [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {q n : ℕ} (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    Functor.whiskerRight ((NatTrans.mappingConeInrShortComplex
          (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB)).g ≫
          (𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom)
        (HomologicalComplex.homologyFunctor _ _ 0) ≫
      (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.partialVirtualSliceComplexHomologyZeroIso k
          hΓ hIJ hJB (a := q) (n := n) (by push_cast at ha; omega)
          (by push_cast at hn; omega)).hom =
      ((-1 : ℤ) ^ (finrank ℝ ((α : ↥(B \ I)) → E α) + 1)) •
        ((𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom ≫
          Functor.whiskerRight (𝒜.regLocusSliceTwistedRelativeConeHomologyδ k hIJ hJB q) lim) := by
  ext K : 2
  refine limit.hom_ext fun j ↦ ?_
  obtain rfl : j = SingleObj.star _ := rfl
  rw [NatTrans.comp_app, NatTrans.app_zsmul, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerRight_app, HomologicalComplex.homologyFunctor_map]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_
    ((𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso_boundary_app_π k hΓ hIJ hJB ha hn
      K).trans ?_))
  · exact (congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp _ _ 0)).trans
      (Category.assoc _ _ _)
  refine Eq.trans ?_ (Preadditive.zsmul_comp _ _ _).symm
  refine congrArg (_ • ·) ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact (congrArg (_ ≫ ·) (regLocusSliceTwistedRelativeConeHomologyδ_app_app ..)).symm.trans
    (limMap_π _ _).symm

end TauCeti.ImplicitAtlasWithBoundary

end
