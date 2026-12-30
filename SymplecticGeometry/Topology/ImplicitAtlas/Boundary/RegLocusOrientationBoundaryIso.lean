/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientationBoundaryMap
public import SymplecticGeometry.Topology.Sheaves.Equivariant.HomEquiv

/-!
# The orientation sheaf of the regular locus of the boundary atlas as an inverse image

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1), `I` a finite set of indices, `X_I^reg` the regular locus of `𝒜` at `I`,
`X'_I^reg` that of the boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`, Pardon,
Definition 3.2.3), and `j_I : X'_I^reg → X_I^reg` the inclusion
`regLocusBoundaryAtlasInclusion I`. The boundary map of the orientation sheaf of `X_I^reg`
(Pardon, Definition A.6.2), `regLocusOrientationSheafBoundaryMap k I : o_(X_I^reg) ⟶ (j_I)_*
o_(X'_I^reg)`, has as adjoint transpose under the adjunction `j_I^* ⊣ (j_I)_*` a morphism
`j_I^* o_(X_I^reg) ⟶ o_(X'_I^reg)`. Since `j_I` is an embedding and the boundary map is an
isomorphism on the stalks at the points of the range of `j_I`, this transpose is an isomorphism of
sheaves of `k`-modules on `X'_I^reg`: the orientation sheaf of the regular locus of the boundary
atlas is the inverse image of that of `X_I^reg`. It is `Γ_I`-equivariant, from the pullback along
`j_I` of the equivariant structure of `o_(X_I^reg)` to that of `o_(X'_I^reg)`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryIso k I`: the isomorphism
  `j_I^* o_(X_I^reg) ≅ o_(X'_I^reg)`, whose morphism is the adjoint transpose of the boundary map
  (`regLocusOrientationSheafBoundaryIso_hom`).
* `germ_stalkPullbackIso_hom_stalkFunctor_map_regLocusOrientationSheafBoundaryIso_hom` and
  `stalkFunctor_map_regLocusOrientationSheafBoundaryIso_hom`: on germs and on stalks it is the
  boundary map, through `stalkPullbackIso` and `TopCat.Presheaf.stalkPushforwardIso`.
* `TauCeti.ImplicitAtlasWithBoundary.isHom_regLocusOrientationSheafBoundaryIso_hom`: its
  `Γ_I`-equivariance, from `isHom_regLocusOrientationSheafBoundaryMap` through the adjunction
  (`SymplecticGeometry.EquivariantStructure.IsHom.homEquiv_symm`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2, and Section 6.1.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite

open scoped Manifold

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [Ring k]

/-- The boundary map of the orientation sheaf of `X_I^reg` induces isomorphisms on the stalks at
the points of the range of `j_I`, so its adjoint transpose `j_I^* o_(X_I^reg) ⟶ o_(X'_I^reg)` is
an isomorphism. -/
instance isIso_homEquiv_symm_regLocusOrientationSheafBoundaryMap (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).homEquiv _ _).symm
      (𝒜.regLocusOrientationSheafBoundaryMap k I)) :=
  TopCat.Sheaf.isIso_homEquiv_symm_of_isIso_stalkFunctor_map
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing _
    (𝒜.isIso_stalkFunctor_map_regLocusOrientationSheafBoundaryMap k I)

/-- **The orientation sheaf of the regular locus of the boundary atlas as an inverse image.** The
isomorphism `j_I^* o_(X_I^reg) ≅ o_(X'_I^reg)` of sheaves of `k`-modules on `X'_I^reg`, for the
charts `regLocusChartedSpace I` of both regular loci, whose morphism is the adjoint transpose
under `j_I^* ⊣ (j_I)_*` of the boundary map `regLocusOrientationSheafBoundaryMap k I`. -/
def regLocusOrientationSheafBoundaryIso (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
      orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
        (modelWithCornersHalfSpaceOrSelf
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  asIso (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
    (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).homEquiv _ _).symm
      (𝒜.regLocusOrientationSheafBoundaryMap k I))

/-- The morphism of `regLocusOrientationSheafBoundaryIso` is the adjoint transpose of the
boundary map `regLocusOrientationSheafBoundaryMap`. -/
theorem regLocusOrientationSheafBoundaryIso_hom (I : Finset A) :
    (𝒜.regLocusOrientationSheafBoundaryIso k I).hom =
      letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).homEquiv _ _).symm
          (𝒜.regLocusOrientationSheafBoundaryMap k I) :=
  (rfl)

/-- **`regLocusOrientationSheafBoundaryIso` on germs.** Through `stalkPullbackIso`, the germ at
`j_I y` of a section `s` of `o_(X_I^reg)` over `U` is sent to the germ at `y` of the image of `s`
under the boundary map, a section of `o_(X'_I^reg)` over `j_I⁻¹ U`. -/
@[reassoc]
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_regLocusOrientationSheafBoundaryIso_hom
    (I : Finset A) (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
    (U : Opens (𝒜.regLocus I)) (hy : 𝒜.regLocusBoundaryAtlasInclusion I y ∈ U) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.germ U
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) y) hy ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
          _ y).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
          (𝒜.regLocusOrientationSheafBoundaryIso k I).hom.hom =
      (𝒜.regLocusOrientationSheafBoundaryMap k I).hom.app (op U) ≫
        (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
          (modelWithCornersHalfSpaceOrSelf
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf.germ
          ((Opens.map (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj U) y
          (Opens.mem_map.2 hy) := by
  rw [regLocusOrientationSheafBoundaryIso_hom]
  exact TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm
    (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I)) _ y U hy

/-- **`regLocusOrientationSheafBoundaryIso` on stalks.** Its map on the stalks at `y` is the map
of the boundary map on the stalks at `j_I y`, read through the inverse of `stalkPullbackIso` on
the source and `TopCat.Presheaf.stalkPushforwardIso` of the embedding `j_I` on the target. -/
theorem stalkFunctor_map_regLocusOrientationSheafBoundaryIso_hom (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (𝒜.regLocusOrientationSheafBoundaryIso k I).hom.hom =
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
          _ y).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) y)).map
          (𝒜.regLocusOrientationSheafBoundaryMap k I).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso
          (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))).presheaf y).hom := by
  rw [regLocusOrientationSheafBoundaryIso_hom]
  exact TopCat.Sheaf.stalkFunctor_map_homEquiv_symm
    (f := TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
    (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).isInducing _ y

/-- **`regLocusOrientationSheafBoundaryIso` is `Γ_I`-equivariant**, from the pullback along the
equivariant inclusion `j_I` (`regLocusBoundaryAtlasInclusion_act`) of the equivariant structure
`regLocusOrientationSheafEquivariantStructure` of `o_(X_I^reg)` to that of `o_(X'_I^reg)`. -/
theorem isHom_regLocusOrientationSheafBoundaryIso_hom (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    EquivariantStructure.IsHom
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).pullback
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))
        (𝒜.regLocusBoundaryAtlasInclusion_act I))
      (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure k I)
      (𝒜.regLocusOrientationSheafBoundaryIso k I).hom := by
  rw [regLocusOrientationSheafBoundaryIso_hom]
  exact (𝒜.isHom_regLocusOrientationSheafBoundaryMap k I).homEquiv_symm _

end TauCeti.ImplicitAtlasWithBoundary

end
