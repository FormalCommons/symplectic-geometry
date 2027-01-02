/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.ConeSliceTwist
import TauCeti.Topology.Homeomorph.IsEmbedding

/-!
# The connecting map of the relative cone of the slice, into the boundary atlas

Let `𝒜` be an implicit atlas with boundary on `X`,
`𝒜' = 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` its boundary atlas on `∂X`, `k` a commutative
ring and `I ⊆ J ⊆ B`. Write `Y_IJ` for the slice
`regLocusSlice hIJ` of `𝒜`, `Y'_IJ` for that of `𝒜'`, `ι : Y'_IJ → Y_IJ` for the embedding
`regLocusSliceBoundaryAtlasInclusion hIJ`, `∂Y_IJ` for its range, `L_K ⊆ Y_IJ` and
`L'_K' ⊆ Y'_IJ` for the supports `deformationSliceZeroSupportHom` of the two atlases, and
`o_I^∨` for the dual orientation line. This file reads the connecting morphism of the relative
cone of `∂Y_IJ ⊆ Y_IJ` along `L_K` as a morphism of representations of `Γ_J`, with values in the
twisted local homology of the slice of the boundary atlas.

## Main definitions and results

* `preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset`:
  the inverse `ι⁻¹ : ∂Y_IJ → Y'_IJ` of the homeomorphism onto the range of `ι` maps the points of
  `∂Y_IJ` outside `L_K` outside `L'_(K ∩ ∂X)`, since `ι⁻¹(L_K) = L'_(K ∩ ∂X)`
  (`preimage_regLocusSliceBoundaryAtlasInclusion_deformationSliceZeroSupportHom`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K`: the
  morphism `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⟶ H_q(Y'_IJ, Y'_IJ ∖ L'_(K ∩ ∂X); k)`, the
  connecting morphism `SymplecticGeometry.relativeConeHomologyZeroδ` of the cone in degree
  `q + 1` followed by the map of local homology along `ι⁻¹`.
* `regLocusSliceRelativeConeHomologyδ_equivariant`: it intertwines the actions of `h ∈ Γ_J` on
  the two slices, from the naturality of the connecting morphism
  (`homologyMap_relativeConeKPresheafOfMap_app_comp_relativeConeHomologyZeroδ_app`)
  and the equivariance of `ι` (`regLocusSliceBoundaryAtlasInclusion_regLocusAct`).
* `regLocusSliceRelativeConeHomologyδ_naturality`: it commutes with the restrictions along
  `L ⊆ K`, from the naturality of the connecting morphism in `K`.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceRelativeConeHomologyδNatTrans k hIJ hJB q`:
  these morphisms together, as a morphism of functors
  `(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_J ⥤ ModuleCat k)` from
  `regLocusSliceRelativeConeHomology k hIJ hJB (q + 1)` to the pushforward along `∂X → X` of the
  boundary atlas's `regLocusSliceLocalHomology k hIJ hJB q`.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeHomologyδ k hIJ hJB q`: its
  whiskering by the tensor product with `o_I^∨`, from
  `regLocusSliceTwistedRelativeConeHomology k hIJ hJB (q + 1)` to the pushforward along
  `∂X → X` of the boundary atlas's `regLocusSliceTwistedLocalHomology k hIJ hJB q`, whose
  component at `K` is `regLocusSliceRelativeConeHomologyδ` tensored with `o_I^∨`
  (`regLocusSliceTwistedRelativeConeHomologyδ_app_app`).

The slice `Y_IJ` has dimension `d + dim E_I`, so the construction is used for
`q + 1 = d + dim E_I`; it needs no relation between `q` and `d`, and holds for every `q`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes) and Lemma A.6.4 (the relative cone).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (naturality of the connecting
  morphism of a pair).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite Set TopologicalSpace Topology

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### The inverse of the inclusion of the boundary slice -/

/-- The inverse `ι⁻¹ : ∂Y_IJ → Y'_IJ` of the inclusion of the slice of the boundary atlas keeps
the supports: the preimage under `ι⁻¹` of the support `L'_(K ∩ ∂X)` of the boundary atlas lies in
the points of `∂Y_IJ` in `L_K`. -/
theorem preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap ⁻¹'
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceZeroSupportHom hIJ hJB
          (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K) ⊆
      relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
        (𝒜.deformationSliceZeroSupportHom hIJ hJB) K := by
  intro y hy
  rw [mem_preimage, ← preimage_regLocusSliceBoundaryAtlasInclusion_deformationSliceZeroSupportHom,
    mem_preimage, Homeomorph.coe_toContinuousMap,
    (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).apply_toHomeomorph_symm] at hy
  rwa [relativeConeSupportOf_apply, mem_preimage]

/-- The inverse `ι⁻¹ : ∂Y_IJ → Y'_IJ` intertwines the actions of `h ∈ Γ_J`: on `∂Y_IJ` the
restriction of the action on `Y_IJ`, on `Y'_IJ` the action of the boundary atlas. -/
theorem regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_comp_regLocusAct {I J : Finset A}
    (hIJ : I ⊆ J) (h : (α : J) → Γ α) :
    (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap.comp
        (((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          h).toContinuousMap.restrictMapsTo
          (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ h)) =
      ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct J).restrictHomeomorph _
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regLocusAct_regLocusSlice hIJ)
          h).toContinuousMap.comp
        (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap
    := by
  ext1 y
  apply (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).injective
  simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).apply_toHomeomorph_symm,
    ContinuousMap.coe_restrictMapsTo_apply, regLocusSliceBoundaryAtlasInclusion_regLocusAct]

/-! ### The connecting morphism at a compact set -/

variable (k : Type w) [CommRing k]

/-- **The connecting morphism of the relative cone of the slice, into the boundary slice.** For a
compact `K ⊆ X`, the morphism `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⟶ H_q(Y'_IJ, Y'_IJ ∖ L'; k)`,
for `L'` the support of the boundary atlas at `K ∩ ∂X`: the connecting morphism
`relativeConeHomologyZeroδ` of the cone in degree `q + 1`, with values in
`H_q(∂Y_IJ, ∂Y_IJ ∖ L_K; k)`, followed by the map of local homology induced by the inverse of
the homeomorphism `Y'_IJ ≃ₜ ∂Y_IJ` given by the inclusion `ι`. -/
def regLocusSliceRelativeConeHomologyδ {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (q : ℕ)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj
        ((relativeConeKPresheafOf (ModuleCat.of k k)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB) ((q : ℤ) + 1)).obj K) ⟶
      localHomology (𝟙_ (ModuleCat.{w} k))
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceZeroSupportHom hIJ hJB
          (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) q :=
  (relativeConeHomologyZeroδ (ModuleCat.of k k)
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
      (𝒜.deformationSliceZeroSupportHom hIJ hJB) q).app K ≫
    localHomologyMap (ModuleCat.of k k)
      (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap
      (𝒜.preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset hIJ hJB K.unop) q

theorem regLocusSliceRelativeConeHomologyδ_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (q : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K =
      (relativeConeHomologyZeroδ (ModuleCat.of k k)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB) q).app K ≫
        localHomologyMap (ModuleCat.of k k)
          (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ).toHomeomorph.symm.toContinuousMap
          (𝒜.preimage_regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_subset hIJ hJB
            K.unop) q :=
  (rfl)

/-- **Equivariance.** For `h ∈ Γ_J`, the map that the action of `h` on `Y_IJ` induces on `H⁰` of
the relative cone, followed by `regLocusSliceRelativeConeHomologyδ`, is
`regLocusSliceRelativeConeHomologyδ` followed by the map of local homology induced by the action
of `h` on the slice `Y'_IJ` of the boundary atlas. -/
@[reassoc]
theorem regLocusSliceRelativeConeHomologyδ_equivariant {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (q : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (h : (α : J) → Γ α) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map
        ((relativeConeKPresheafOfMap
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            h).toContinuousMap
          (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ h)
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h) ((q : ℤ) + 1)
          (ModuleCat.of k k)).app K) ≫
        𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K =
      𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K ≫
        localHomologyMap (𝟙_ (ModuleCat.{w} k))
          ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct J).restrictHomeomorph _
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.mapsTo_regLocusAct_regLocusSlice hIJ)
            h).toContinuousMap
          (preimage_regLocusAct_deformationSliceZeroSupportHom_subset _ hIJ hJB h _) q := by
  rw [regLocusSliceRelativeConeHomologyδ_def, HomologicalComplex.homologyFunctor_map]
  -- the terms are well typed only up to the coercions of the homeomorphisms to continuous maps,
  -- which `rw` does not see through, so the steps are composed by `Eq.trans`
  refine (homologyMap_relativeConeKPresheafOfMap_app_comp_relativeConeHomologyZeroδ_app_assoc
    _ _ _ _ q K _).trans ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ((localHomologyMap_comp _ _ _ _ _ _).trans ?_)
  refine Eq.trans ?_ (localHomologyMap_comp _ _ _ _ _ _).symm
  exact localHomologyMap_congr _
    (𝒜.regLocusSliceBoundaryAtlasInclusion_toHomeomorph_symm_comp_regLocusAct hIJ h) _ _

/-- **Naturality in `K`.** For compact sets `L ⊆ K`, the restriction of `H⁰` of the relative
cone from `K` to `L`, followed by `regLocusSliceRelativeConeHomologyδ` at `L`, is
`regLocusSliceRelativeConeHomologyδ` at `K` followed by the restriction of local homology of the
boundary slice along `L'_(L ∩ ∂X) ⊆ L'_(K ∩ ∂X)`. -/
@[reassoc]
theorem regLocusSliceRelativeConeHomologyδ_naturality {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (q : ℕ) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map
        ((relativeConeKPresheafOf (ModuleCat.of k k)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB) ((q : ℤ) + 1)).map f) ≫
        𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q L =
      𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K ≫
        localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
          ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceZeroSupportHom hIJ
            hJB).monotone (Compacts.properPreimage_mono _ (leOfHom f.unop))) q := by
  rw [regLocusSliceRelativeConeHomologyδ_def, regLocusSliceRelativeConeHomologyδ_def]
  -- as in `regLocusSliceRelativeConeHomologyδ_equivariant`, the steps are composed by `Eq.trans`
  refine ((relativeConeHomologyZeroδ _ _ _ q).naturality_assoc f _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ((localHomologyRestriction_comp_localHomologyMap _ _ _ _ _).trans ?_)
  exact (localHomologyMap_comp_localHomologyRestriction _ _ _ _ _).symm

/-! ### The morphisms of representations -/

/-- **The connecting map of the relative cone of the slice, as a morphism of representations of
`Γ_J` into the boundary atlas.** The morphism of functors
`(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_J ⥤ ModuleCat k)` from `H⁰` of the relative cone
`regLocusSliceRelativeConeHomology k hIJ hJB (q + 1)`, `K ↦ H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k)`,
to the pushforward along `∂X → X` of the local homology
`regLocusSliceLocalHomology k hIJ hJB q` of the slice of the boundary atlas,
`K ↦ H_q(Y'_IJ, Y'_IJ ∖ L'_(K ∩ ∂X); k)`. Its component at `K` is
`regLocusSliceRelativeConeHomologyδ` (`regLocusSliceRelativeConeHomologyδNatTrans_app_app`). -/
def regLocusSliceRelativeConeHomologyδNatTrans {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (q : ℕ) :
    𝒜.regLocusSliceRelativeConeHomology k hIJ hJB (q + 1) ⟶
      (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceLocalHomology k hIJ hJB q) where
  app K :=
    { app _ := 𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K
      naturality := by
        rintro ⟨⟩ ⟨⟩ h
        exact 𝒜.regLocusSliceRelativeConeHomologyδ_equivariant k hIJ hJB q K h }
  naturality K L f := by
    ext : 2
    exact 𝒜.regLocusSliceRelativeConeHomologyδ_naturality k hIJ hJB q f

/-- The component of `regLocusSliceRelativeConeHomologyδNatTrans` at a compact set `K` and at
the object of `SingleObj Γ_J` is `regLocusSliceRelativeConeHomologyδ` at `K`. -/
theorem regLocusSliceRelativeConeHomologyδNatTrans_app_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (q : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceRelativeConeHomologyδNatTrans k hIJ hJB q).app K).app Y =
      𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K :=
  (rfl)

/-- **The twisted connecting map of the relative cone of the slice, into the boundary atlas.**
The morphism of functors `(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_J ⥤ ModuleCat k)` from the twisted `H⁰`
of the relative cone `regLocusSliceTwistedRelativeConeHomology k hIJ hJB (q + 1)`,
`K ↦ H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨`, to the pushforward along `∂X → X` of the
twisted local homology `regLocusSliceTwistedLocalHomology k hIJ hJB q` of the slice of the
boundary atlas, `K ↦ H_q(Y'_IJ, Y'_IJ ∖ L'_(K ∩ ∂X); k) ⊗ o_I^∨`: the whiskering of
`regLocusSliceRelativeConeHomologyδNatTrans` by the tensor product with `o_I^∨`. Its component at
`K` is `regLocusSliceRelativeConeHomologyδ` tensored with the identity of `o_I^∨`
(`regLocusSliceTwistedRelativeConeHomologyδ_app_app`). -/
def regLocusSliceTwistedRelativeConeHomologyδ {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (q : ℕ) :
    𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB (q + 1) ⟶
      (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).obj
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomology k hIJ hJB
          q) :=
  Functor.whiskerRight (𝒜.regLocusSliceRelativeConeHomologyδNatTrans k hIJ hJB q)
    (tensorRight (SingleObj.mapHom _ _
      (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I))

theorem regLocusSliceTwistedRelativeConeHomologyδ_def {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (q : ℕ) :
    𝒜.regLocusSliceTwistedRelativeConeHomologyδ k hIJ hJB q =
      Functor.whiskerRight (𝒜.regLocusSliceRelativeConeHomologyδNatTrans k hIJ hJB q)
        (tensorRight (SingleObj.mapHom _ _
          (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I)) :=
  (rfl)

/-- The component of `regLocusSliceTwistedRelativeConeHomologyδ` at a compact set `K` and at the
object of `SingleObj Γ_J` is `regLocusSliceRelativeConeHomologyδ` at `K`, the connecting morphism
of the relative cone followed by the map of local homology along `ι⁻¹`, tensored with the
identity of `o_I^∨`. -/
theorem regLocusSliceTwistedRelativeConeHomologyδ_app_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (q : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceTwistedRelativeConeHomologyδ k hIJ hJB q).app K).app Y =
      𝒜.regLocusSliceRelativeConeHomologyδ k hIJ hJB q K ▷
        (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) := by
  rw [regLocusSliceTwistedRelativeConeHomologyδ_def, Functor.whiskerRight_app,
    ← regLocusSliceRelativeConeHomologyδNatTrans_app_app]
  -- `tensorRight` is an abbreviation through `curriedTensor`, and the component of the whiskering
  -- of a morphism of functors is the whiskering of its component by definition
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end

end
