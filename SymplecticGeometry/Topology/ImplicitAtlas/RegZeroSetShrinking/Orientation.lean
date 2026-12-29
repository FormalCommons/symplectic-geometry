/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Basic

/-!
# The orientation sheaves of the regular zero sets of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases with boundary
(`TauCeti.ImplicitAtlasWithBoundary.Shrinking`), with the open embeddings `X'_I^reg → X_I^reg` of
the regular loci and `j_I : Z'_I → Z_I` of the regular zero sets of
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Basic`. The two regular loci are
charted on models `modelWithCornersHalfSpaceOrSelf (regLocusDim I)` of equal dimensions
(`TauCeti.ImplicitAtlasWithBoundary.regLocusDim_eq_regLocusDim`), and an open embedding is a
local homeomorphism, so the general comparisons of
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback` apply. This file gives
their cases for the shrinking, each with its equivariance, the case of the lemma that comes with
the general comparison:

* `TauCeti.ImplicitAtlasWithBoundary.Shrinking.regLocusOrientationIso`: the pullback along
  `X'_I^reg → X_I^reg` of the orientation sheaf of `X_I^reg` is the orientation sheaf of
  `X'_I^reg` (`regLocusOrientationPullbackIso`); it is equivariant for
  `regLocusOrientationSheafEquivariantStructure` (`isHom_regLocusOrientationIso_hom`);
* `TauCeti.ImplicitAtlasWithBoundary.Shrinking.regZeroSetOrientationIso`: the pullback along `j_I`
  of the sheaf `regZeroSetOrientationSheaf` of `𝒜` at `I` is that of `𝒜'`
  (`regZeroSetOrientationPullbackIso`, for the square
  `TauCeti.ImplicitAtlas.Core.Shrinking.ofHom_subtypeVal_comp_regLocusMap`); it is equivariant
  (`isHom_regZeroSetOrientationIso_hom`);
* `TauCeti.ImplicitAtlasWithBoundary.Shrinking.regZeroSetTwistedOrientationIso`: the same for the
  twisted sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure`
  (`regZeroSetTwistedOrientationPullbackIso`); it is equivariant
  (`isHom_regZeroSetTwistedOrientationIso_hom`).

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
its charts `regLocusChartedSpace`: the case of `regLocusOrientationPullbackIso` for
`regLocusMap`. -/
def regLocusOrientationIso (I : Finset A) :
    letI := 𝒜'.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regLocusMap I))).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
      orientationSheaf k (𝒜'.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I)) :=
  𝒜'.regLocusOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
    (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph

theorem regLocusOrientationIso_def (I : Finset A) :
    S.regLocusOrientationIso k I =
      𝒜'.regLocusOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
        (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph :=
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
  rw [regLocusOrientationIso_def]
  exact 𝒜'.isHom_regLocusOrientationPullbackIso_hom 𝒜 k _ _ (S.regLocusMap_regLocusAct I)

end Ring

section CommRing

variable [CommRing k]

/-- **The orientation sheaves of the regular zero sets of a shrinking.** The pullback, along the
open embedding `j_I : Z'_I → Z_I` of `regZeroSetMap`, of the restriction
`regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of the regular locus of `𝒜` at `I`
is isomorphic to the restriction to `Z'_I` of that of `𝒜'`: the case of
`regZeroSetOrientationPullbackIso` for `regLocusMap`, `regZeroSetMap` and the square
`ofHom_subtypeVal_comp_regLocusMap`. -/
def regZeroSetOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regZeroSetMap I))).obj
        (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I :=
  𝒜'.regZeroSetOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
    (S.ofHom_subtypeVal_comp_regLocusMap I) (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph

theorem regZeroSetOrientationIso_def (I : Finset A) :
    S.regZeroSetOrientationIso k I =
      𝒜'.regZeroSetOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
        (S.ofHom_subtypeVal_comp_regLocusMap I)
        (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets is equivariant**: from
the pullback along `j_I : Z'_I → Z_I` of the restriction to `Z_I` of
`regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I` to the restriction to `Z'_I` of that
of `𝒜'` at `I`. -/
theorem isHom_regZeroSetOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict
          (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I)).pullback
        (ofHom (S.regZeroSetMap I)) (S.regZeroSetMap_restrictAction I))
      ((𝒜'.regLocusOrientationSheafEquivariantStructure k I).restrict
        (𝒜'.regZeroSet I) (𝒜'.mapsTo_regLocusAct_regZeroSet I))
      (S.regZeroSetOrientationIso k I).hom := by
  rw [regZeroSetOrientationIso_def]
  exact 𝒜'.isHom_regZeroSetOrientationPullbackIso_hom 𝒜 k _ _ _ (S.regLocusMap_regLocusAct I)
    (S.regZeroSetMap_restrictAction I)

/-- **The twisted orientation sheaves of the regular zero sets of a shrinking.** The pullback
along the open embedding `j_I : Z'_I → Z_I` of `regZeroSetMap` of the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` of `𝒜` on `Z_I`, the twist of `regZeroSetOrientationSheaf` by
`k ⊗ o(E_I)`, is isomorphic to the sheaf `o_(X'_I^reg) ⊗ o_(E_I)^∨` of `𝒜'` on `Z'_I`: the case
of `regZeroSetTwistedOrientationPullbackIso` for `regLocusMap` and `regZeroSetMap`. -/
def regZeroSetTwistedOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (S.regZeroSetMap I))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜'.regZeroSetOrientationSheaf k I) :=
  𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
    (S.ofHom_subtypeVal_comp_regLocusMap I) (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph

theorem regZeroSetTwistedOrientationIso_def (I : Finset A) :
    S.regZeroSetTwistedOrientationIso k I =
      𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k (𝒜.regLocusDim_eq_regLocusDim 𝒜' I)
        (S.ofHom_subtypeVal_comp_regLocusMap I)
        (S.isOpenEmbedding_regLocusMap I).isLocalHomeomorph :=
  (rfl)

/-- **The comparison of the twisted orientation sheaves of the regular zero sets is
equivariant**: from the pullback along `j_I : Z'_I → Z_I` of
`regZeroSetOrientationEquivariantStructure` of `𝒜` at `I` to that of `𝒜'` at `I`. -/
theorem isHom_regZeroSetTwistedOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).pullback
        (ofHom (S.regZeroSetMap I)) (S.regZeroSetMap_restrictAction I))
      (𝒜'.regZeroSetOrientationEquivariantStructure k I)
      (S.regZeroSetTwistedOrientationIso k I).hom := by
  rw [regZeroSetTwistedOrientationIso_def]
  exact 𝒜'.isHom_regZeroSetTwistedOrientationPullbackIso_hom 𝒜 k _ _ _
    (S.regLocusMap_regLocusAct I) (S.regZeroSetMap_restrictAction I)

end CommRing

end TauCeti.ImplicitAtlasWithBoundary.Shrinking
