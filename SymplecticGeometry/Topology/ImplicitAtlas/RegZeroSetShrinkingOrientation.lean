/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback

/-!
# The orientation sheaves of the regular zero sets of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases with boundary
(`TauCeti.ImplicitAtlasWithBoundary.Shrinking`), with the open embeddings `X'_I^reg → X_I^reg` of
the regular loci and `j_I : Z'_I → Z_I` of the regular zero sets of
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking`. The two regular loci are charted
on the same model `modelWithCornersHalfSpaceOrSelf (regLocusDim I)`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusDim_eq_regLocusDim`), and an open embedding is a
local homeomorphism, so the orientation sheaves compare by
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`. This file makes that
comparison, its restriction to the regular zero sets and its twisted form, each with its
equivariance, as `SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabelOrientation` does for
a relabelled atlas:

* `TauCeti.ImplicitAtlasWithBoundary.Shrinking.regLocusOrientationIso`: the pullback along
  `X'_I^reg → X_I^reg` of the orientation sheaf of `X_I^reg` is the orientation sheaf of
  `X'_I^reg`; it is equivariant for `regLocusOrientationSheafEquivariantStructure`
  (`isHom_regLocusOrientationIso_hom`);
* `TauCeti.ImplicitAtlasWithBoundary.Shrinking.regZeroSetOrientationIso`: the sheaf
  `regZeroSetOrientationSheaf` of `𝒜'` at `I` is the pullback along `j_I` of that of `𝒜`: the
  restriction of the inverse of the isomorphism above, followed by
  `TopCat.Sheaf.pullbackCompIsoOfComm` for the square
  `TauCeti.ImplicitAtlas.Core.Shrinking.ofHom_subtypeVal_comp_regLocusMap`; it is equivariant
  (`isHom_regZeroSetOrientationIso_hom`);
* `TauCeti.ImplicitAtlasWithBoundary.Shrinking.regZeroSetTwistedOrientationIso`: the same for the
  twisted sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure`. The
  twisting line `k ⊗ o_(E_I)` is the same for both atlases, so this is the isomorphism above
  inside the twist, followed by the move of the twist past the pullback along `j_I`
  (`TopCat.Sheaf.pullbackSheafComposeIso`); it is equivariant
  (`isHom_regZeroSetTwistedOrientationIso_hom`).

The proofs follow those of `regZeroSetRelabelOrientationIso`,
`isHom_regZeroSetRelabelOrientationIso_hom`, `regZeroSetRelabelTwistedOrientationIso` and
`isHom_regZeroSetRelabelTwistedOrientationIso_hom`, with the open embeddings of the shrinking in
place of the homeomorphisms of the relabelling, and without the relabelling of the orientation
lines.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zeros of `s_I`), §5.2
  (shrinkings) and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

universe w

namespace SymplecticGeometry

/-! ### Local homeomorphisms between spaces charted on `HalfSpaceOrSelf` of equal dimensions

The dimensions `regLocusDim I` of the two atlases are equal, but not by unfolding outside the
file that defines them, so the comparison is stated for two dimensions `m = n`. -/

section HalfSpaceOrSelf

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {m n : ℕ} [ChartedSpace (HalfSpaceOrSelf.{w} m) M]

/-- For `m = n`, spaces `M` and `N` charted on `HalfSpaceOrSelf m` and `HalfSpaceOrSelf n`, and a
local homeomorphism `f : M → N`, the pullback along `f` of the orientation sheaf of `N` is
isomorphic to the orientation sheaf of `M`: `orientationSheafPullbackIsoOfIsLocalHomeomorph` once
`n` is replaced by `m` (`orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl`). -/
def orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq [ChartedSpace (HalfSpaceOrSelf.{w} n) N]
    (h : m = n) (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom f)).obj
        (orientationSheaf k N (modelWithCornersHalfSpaceOrSelf n)) ≅
      orientationSheaf k M (modelWithCornersHalfSpaceOrSelf m) := by
  subst h
  exact orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ f hf

/-- For `m = m`, `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` is
`orientationSheafPullbackIsoOfIsLocalHomeomorph`. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl
    [ChartedSpace (HalfSpaceOrSelf.{w} m) N] (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq (n := m) k rfl f hf =
      orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ f hf :=
  (rfl)

/-- `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` is equivariant, as
`isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom` says of
`orientationSheafPullbackIsoOfIsLocalHomeomorph`. -/
theorem isHom_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_hom
    [ChartedSpace (HalfSpaceOrSelf.{w} n) N] {G G' : Type*} [Group G] [Group G'] (h : m = n)
    (σ : G →* (M ≃ₜ M)) (ρ : G' →* (N ≃ₜ N)) (π : G →* G') (f : C(M, N))
    (hf : IsLocalHomeomorph f) (hfσ : ∀ g x, f (σ g x) = ρ (π g) (f x)) :
    EquivariantStructure.IsHom
      (((orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf n) ρ).comap
        π).pullback (ofHom f) hfσ)
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf m) σ)
      (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h f hf).hom := by
  subst h
  exact isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k _ _ σ ρ π f hf hfσ

end HalfSpaceOrSelf

end SymplecticGeometry

namespace TauCeti.ImplicitAtlasWithBoundary.Shrinking

variable {A : Type w} [DecidableEq A]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (S : 𝒜'.Shrinking 𝒜)
  (k : Type w)

section Ring

variable [Ring k]

/-- **The orientation sheaves of the regular loci of a shrinking.** The pullback, along the open
embedding `X'_I^reg → X_I^reg` of `regLocusMap`, of the orientation sheaf of the regular locus of
`𝒜` at `I` is isomorphic to the orientation sheaf of the regular locus of `𝒜'` at `I`, each for
its charts `regLocusChartedSpace`. -/
def regLocusOrientationIso (I : Finset A) :
    letI := 𝒜'.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regLocusMap I))).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
      orientationSheaf k (𝒜'.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I)) :=
  letI := 𝒜'.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace I
  orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
    (S.regLocusMap I) (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph

theorem regLocusOrientationIso_def (I : Finset A) :
    S.regLocusOrientationIso k I =
      letI := 𝒜'.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace I
      orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
        (S.regLocusMap I) (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular loci is equivariant**: from the
pullback along `X'_I^reg → X_I^reg` of the equivariant structure
`regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I` to that of `𝒜'` at `I`. -/
theorem isHom_regLocusOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).pullback
        (ofHom (S.regLocusMap I)) (S.regLocusMap_regLocusAct I))
      (𝒜'.regLocusOrientationSheafEquivariantStructure k I)
      (S.regLocusOrientationIso k I).hom := by
  let := 𝒜'.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  have h := isHom_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_hom k
    (𝒜.regLocusDim_eq_regLocusDim 𝒜' I) (𝒜'.regLocusAct I) (𝒜.regLocusAct I) (MonoidHom.id _)
    (S.regLocusMap I) (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph
    (S.regLocusMap_regLocusAct I)
  rw [EquivariantStructure.comap_id] at h
  rw [regLocusOrientationSheafEquivariantStructure_def,
    regLocusOrientationSheafEquivariantStructure_def, regLocusOrientationIso_def]
  exact h

end Ring

section CommRing

variable [CommRing k]

/-- **The orientation sheaves of the regular zero sets of a shrinking.** The restriction
`regZeroSetOrientationSheaf` to `Z'_I` of the orientation sheaf of the regular locus of `𝒜'` at
`I` is isomorphic to the pullback, along the open embedding `j_I : Z'_I → Z_I` of
`regZeroSetMap`, of the restriction to `Z_I` of that of `𝒜`: the restriction to `Z'_I` of the
inverse of `regLocusOrientationIso`, followed by the identification
`TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square
`ofHom_subtypeVal_comp_regLocusMap`. -/
def regZeroSetOrientationIso (I : Finset A) :
    𝒜'.regZeroSetOrientationSheaf k I ≅
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regZeroSetMap I))).obj
        (𝒜.regZeroSetOrientationSheaf k I) :=
  letI := 𝒜.regLocusChartedSpace I
  (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)))).mapIso
      (S.regLocusOrientationIso k I).symm ≪≫
    (Sheaf.pullbackCompIsoOfComm _ (S.ofHom_subtypeVal_comp_regLocusMap I)).app
      (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))

theorem regZeroSetOrientationIso_def (I : Finset A) :
    S.regZeroSetOrientationIso k I =
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)))).mapIso
          (S.regLocusOrientationIso k I).symm ≪≫
        (Sheaf.pullbackCompIsoOfComm _ (S.ofHom_subtypeVal_comp_regLocusMap I)).app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets is equivariant**: from
the restriction to `Z'_I` of `regLocusOrientationSheafEquivariantStructure` of `𝒜'` at `I` to
the pullback along `j_I : Z'_I → Z_I` of the restriction to `Z_I` of that of `𝒜` at `I`. -/
theorem isHom_regZeroSetOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      ((𝒜'.regLocusOrientationSheafEquivariantStructure k I).restrict
        (𝒜'.regZeroSet I) (𝒜'.mapsTo_regLocusAct_regZeroSet I))
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict
          (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I)).pullback
        (ofHom (S.regZeroSetMap I)) (S.regZeroSetMap_restrictAction I))
      (S.regZeroSetOrientationIso k I).hom := by
  have h1 := (EquivariantStructure.IsHom.inv (S.isHom_regLocusOrientationIso_hom k I)).restrict
    (𝒜'.regZeroSet I) (𝒜'.mapsTo_regLocusAct_regZeroSet I)
  have h2 := EquivariantStructure.IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm
    (π := MonoidHom.id _) (S.regLocusMap_regLocusAct I)
    (𝒜.regLocusOrientationSheafEquivariantStructure k I)
    (𝒜'.mapsTo_regLocusAct_regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I)
    (S.regZeroSetMap_restrictAction I) (S.ofHom_subtypeVal_comp_regLocusMap I)
  rw [EquivariantStructure.comap_id, EquivariantStructure.comap_id] at h2
  rw [regZeroSetOrientationIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom]
  exact h1.comp h2

/-- **The twisted orientation sheaves of the regular zero sets of a shrinking.** The sheaf
`o_(X'_I^reg) ⊗ o_(E_I)^∨` of `𝒜'` on `Z'_I`, the twist of `regZeroSetOrientationSheaf` by
`k ⊗ o(E_I)`, is isomorphic to the pullback along the open embedding `j_I : Z'_I → Z_I` of
`regZeroSetMap` of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of `𝒜` on `Z_I`. It is the composite
(`regZeroSetTwistedOrientationIso_def`) of the comparison `regZeroSetOrientationIso` of the
untwisted sheaves inside the twist and of the twist moved past the pullback along `j_I`
(`TopCat.Sheaf.pullbackSheafComposeIso`). -/
def regZeroSetTwistedOrientationIso (I : Finset A) :
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜'.regZeroSetOrientationSheaf k I) ≅
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regZeroSetMap I))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)) :=
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
      (S.regZeroSetOrientationIso k I) ≪≫
    (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
      (ofHom (S.regZeroSetMap I))).symm.app
      (𝒜.regZeroSetOrientationSheaf k I)

theorem regZeroSetTwistedOrientationIso_def (I : Finset A) :
    S.regZeroSetTwistedOrientationIso k I =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          (S.regZeroSetOrientationIso k I) ≪≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (S.regZeroSetMap I))).symm.app
          (𝒜.regZeroSetOrientationSheaf k I) :=
  (rfl)

/-- The forward map of `regZeroSetTwistedOrientationIso`, as the composite of the forward maps of
the steps of `regZeroSetTwistedOrientationIso_def`. -/
theorem regZeroSetTwistedOrientationIso_hom (I : Finset A) :
    (S.regZeroSetTwistedOrientationIso k I).hom =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).map
          (S.regZeroSetOrientationIso k I).hom ≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (S.regZeroSetMap I))).inv.app
          (𝒜.regZeroSetOrientationSheaf k I) := by
  rw [regZeroSetTwistedOrientationIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom]

/-- **The comparison of the twisted orientation sheaves of the regular zero sets is
equivariant**: `regZeroSetTwistedOrientationIso` intertwines the action of `Γ_I` on the sheaf
`o_(X'_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure` of `𝒜'` with its action
on the pullback along `j_I : Z'_I → Z_I` of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of `𝒜`. -/
theorem isHom_regZeroSetTwistedOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      (𝒜'.regZeroSetOrientationEquivariantStructure k I)
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).pullback
        (ofHom (S.regZeroSetMap I)) (S.regZeroSetMap_restrictAction I))
      (S.regZeroSetTwistedOrientationIso k I).hom := by
  have hR := (S.isHom_regZeroSetOrientationIso_hom k I).twist
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)
  have hT := EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist
    (f := ofHom (S.regZeroSetMap I))
    ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict
      (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I))
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)
    (S.regZeroSetMap_restrictAction I)
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    regZeroSetTwistedOrientationIso_hom]
  exact hR.comp hT

end CommRing

end TauCeti.ImplicitAtlasWithBoundary.Shrinking
