/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback

/-!
# The orientation sheaves of the regular zero sets along an equivariant local homeomorphism

Let `𝒜'` and `𝒜` be implicit atlases with boundary that share the index set `A`, the groups
`Γ_α`, the obstruction spaces `E_α` and their representations `ρ_α`, and let `I ⊆ A` be finite.
Suppose given

* a local homeomorphism `φ : X'_I^reg → X_I^reg` of the regular loci, compatible with the actions
  of `Γ_I`, where the two regular loci are charted on models
  `modelWithCornersHalfSpaceOrSelf (regLocusDim I)` of equal dimensions;
* a map `ψ : Z'_I → Z_I` of the regular zero sets that lies over `φ`.

This file compares the orientation sheaves of the regular loci, their restrictions to the regular
zero sets, and the twisted sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure`, each with its
equivariance for `Γ_I`. In each case the pullback of the sheaf of `𝒜` is identified with the sheaf
of `𝒜'`:

* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationPullbackIso`: the pullback along `φ` of
  the orientation sheaf of `X_I^reg` is that of `X'_I^reg`, by
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`; its equivariance is
  `isHom_regLocusOrientationPullbackIso_hom`;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationPullbackIso`: the same for the
  restrictions `regZeroSetOrientationSheaf` to the regular zero sets, along `ψ`: the
  identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square of `φ`,
  `ψ` and the inclusions, followed by the restriction of the isomorphism above; its equivariance is
  `isHom_regZeroSetOrientationPullbackIso_hom`;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetTwistedOrientationPullbackIso`: the same for the
  twisted sheaves, along `ψ`: the twist by `k ⊗ o(E_I)`, which is the same for both atlases, moved
  past the pullback (`TopCat.Sheaf.pullbackSheafComposeIso`), followed by the isomorphism above
  inside the twist; its equivariance is `isHom_regZeroSetTwistedOrientationPullbackIso_hom`.

The open embeddings of the regular loci of a summand into those of a union of atlases
(`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnionOrientation`) and of a shrinking into
the atlas it shrinks (`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Orientation`)
are the cases that the library uses. The steps are those of
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetRelabelOrientationIso` and
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetRelabelTwistedOrientationIso`, with a local
homeomorphism in place of the identity of the regular loci and without the relabelling of the
groups and of the orientation lines.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zeros of `s_I`) and
  Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T' T : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X' X : Type w} [TopologicalSpace X'] [TopologicalSpace X] {bd' : Set X'} {bd : Set X}
  {d' d : ℤ} (𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X' bd' d')
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) {I : Finset A}
  (h : 𝒜'.regLocusDim I = 𝒜.regLocusDim I) {φ : C(𝒜'.regLocus I, 𝒜.regLocus I)}

section Ring

variable [Ring k]

/-! ### The regular loci -/

/-- **The orientation sheaves of the regular loci along a local homeomorphism.** For a local
homeomorphism `φ : X'_I^reg → X_I^reg` of the regular loci of two implicit atlases with boundary,
whose models have the same dimension (`h`), the pullback along `φ` of the orientation sheaf of
`X_I^reg` is isomorphic to the orientation sheaf of `X'_I^reg`, each for its charts
`regLocusChartedSpace`. -/
def regLocusOrientationPullbackIso (hφ : IsLocalHomeomorph φ) :
    letI := 𝒜'.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ)).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
      orientationSheaf k (𝒜'.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I)) :=
  letI := 𝒜'.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace I
  orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h φ hφ

theorem regLocusOrientationPullbackIso_def (hφ : IsLocalHomeomorph φ) :
    𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ =
      letI := 𝒜'.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace I
      orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h φ hφ :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular loci is equivariant**: if `φ`
commutes with the actions of `Γ_I`, then `regLocusOrientationPullbackIso` is a morphism from the
pullback along `φ` of `regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I` to that of
`𝒜'` at `I`. -/
theorem isHom_regLocusOrientationPullbackIso_hom (hφ : IsLocalHomeomorph φ)
    (hφact : ∀ g x, φ (𝒜'.regLocusAct I g x) = 𝒜.regLocusAct I g (φ x)) :
    EquivariantStructure.IsHom
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).pullback (ofHom φ) hφact)
      (𝒜'.regLocusOrientationSheafEquivariantStructure k I)
      (𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ).hom := by
  let := 𝒜'.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  have h' := isHom_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_hom k h
    (𝒜'.regLocusAct I) (𝒜.regLocusAct I) (MonoidHom.id _) φ hφ hφact
  rw [EquivariantStructure.comap_id] at h'
  rw [regLocusOrientationSheafEquivariantStructure_def,
    regLocusOrientationSheafEquivariantStructure_def, regLocusOrientationPullbackIso_def]
  exact h'

end Ring

section CommRing

variable [CommRing k] {ψ : C(𝒜'.regZeroSet I, 𝒜.regZeroSet I)}
  (hψ : ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)) ≫ ofHom φ =
    ofHom ψ ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))

/-! ### The regular zero sets -/

/-- **The orientation sheaves of the regular zero sets along a local homeomorphism.** For a local
homeomorphism `φ : X'_I^reg → X_I^reg` as in `regLocusOrientationPullbackIso`, and a map
`ψ : Z'_I → Z_I` of the regular zero sets over it (`hψ`), the pullback along `ψ` of the
restriction `regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of `X_I^reg` is
isomorphic to the restriction to `Z'_I` of that of `X'_I^reg`: the identification
`TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square `hψ`, followed by the
restriction to `Z'_I` of `regLocusOrientationPullbackIso`. -/
def regZeroSetOrientationPullbackIso (hφ : IsLocalHomeomorph φ) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I :=
  letI := 𝒜.regLocusChartedSpace I
  (Sheaf.pullbackCompIsoOfComm _ hψ).symm.app
      (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≪≫
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)))).mapIso
      (𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ)

theorem regZeroSetOrientationPullbackIso_def (hφ : IsLocalHomeomorph φ) :
    𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ =
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullbackCompIsoOfComm _ hψ).symm.app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≪≫
        (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)))).mapIso
          (𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets is equivariant**: if `φ`
and `ψ` commute with the actions of `Γ_I`, then `regZeroSetOrientationPullbackIso` is a morphism
from the pullback along `ψ` of the restriction to `Z_I` of
`regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I` to the restriction to `Z'_I` of that
of `𝒜'` at `I`. -/
theorem isHom_regZeroSetOrientationPullbackIso_hom (hφ : IsLocalHomeomorph φ)
    (hφact : ∀ g x, φ (𝒜'.regLocusAct I g x) = 𝒜.regLocusAct I g (φ x))
    (hψact : ∀ g x, ψ (restrictAction (Y := TopCat.of (𝒜'.regLocus I)) (𝒜'.regLocusAct I)
        (𝒜'.regZeroSet I) (𝒜'.mapsTo_regLocusAct_regZeroSet I) g x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g (ψ x)) :
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I)).pullback (ofHom ψ) hψact)
      ((𝒜'.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜'.regZeroSet I)
        (𝒜'.mapsTo_regLocusAct_regZeroSet I))
      (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ).hom := by
  have h1 := (𝒜'.isHom_regLocusOrientationPullbackIso_hom 𝒜 k h hφ hφact).restrict
    (𝒜'.regZeroSet I) (𝒜'.mapsTo_regLocusAct_regZeroSet I)
  have h2 := EquivariantStructure.IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm
    (π := MonoidHom.id _) hφact (𝒜.regLocusOrientationSheafEquivariantStructure k I)
    (𝒜'.mapsTo_regLocusAct_regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) hψact hψ
  rw [EquivariantStructure.comap_id, EquivariantStructure.comap_id] at h2
  rw [regZeroSetOrientationPullbackIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom]
  exact (EquivariantStructure.IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm _ hψ).app _) h2).comp h1

/-! ### The twisted sheaves on the regular zero sets -/

/-- **The twisted orientation sheaves of the regular zero sets along a local homeomorphism.** For
`φ` and `ψ` as in `regZeroSetOrientationPullbackIso`, the pullback along `ψ : Z'_I → Z_I` of the
sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of `𝒜`, the twist of `regZeroSetOrientationSheaf` by
`k ⊗ o(E_I)`, is isomorphic to the sheaf `o_(X'_I^reg) ⊗ o_(E_I)^∨` of `𝒜'`: the twist moved past
the pullback along `ψ` (`TopCat.Sheaf.pullbackSheafComposeIso`), followed by
`regZeroSetOrientationPullbackIso` inside the twist. The twisting line is the same for both
atlases. -/
def regZeroSetTwistedOrientationPullbackIso (hφ : IsLocalHomeomorph φ) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k I)) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜'.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) (ofHom ψ)).app
      (𝒜.regZeroSetOrientationSheaf k I) ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
      (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ)

theorem regZeroSetTwistedOrientationPullbackIso_def (hφ : IsLocalHomeomorph φ) :
    𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k h hψ hφ =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) (ofHom ψ)).app
          (𝒜.regZeroSetOrientationSheaf k I) ≪≫
        (sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ) :=
  (rfl)

/-- **The comparison of the twisted orientation sheaves of the regular zero sets is
equivariant**: if `φ` and `ψ` commute with the actions of `Γ_I`, then
`regZeroSetTwistedOrientationPullbackIso` is a morphism from the pullback along `ψ` of
`regZeroSetOrientationEquivariantStructure` of `𝒜` at `I` to that of `𝒜'` at `I`. -/
theorem isHom_regZeroSetTwistedOrientationPullbackIso_hom (hφ : IsLocalHomeomorph φ)
    (hφact : ∀ g x, φ (𝒜'.regLocusAct I g x) = 𝒜.regLocusAct I g (φ x))
    (hψact : ∀ g x, ψ (restrictAction (Y := TopCat.of (𝒜'.regLocus I)) (𝒜'.regLocusAct I)
        (𝒜'.regZeroSet I) (𝒜'.mapsTo_regLocusAct_regZeroSet I) g x) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g (ψ x)) :
    EquivariantStructure.IsHom
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).pullback (ofHom ψ) hψact)
      (𝒜'.regZeroSetOrientationEquivariantStructure k I)
      (𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k h hψ hφ).hom := by
  have hT := EquivariantStructure.IsHom.pullbackSheafComposeIso_hom_app_twist
    ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
      (𝒜.mapsTo_regLocusAct_regZeroSet I))
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k) hψact
  have hR := (𝒜'.isHom_regZeroSetOrientationPullbackIso_hom 𝒜 k h hψ hφ hφact hψact).twist
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    regZeroSetTwistedOrientationPullbackIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  exact hT.comp hR

end CommRing

end TauCeti.ImplicitAtlasWithBoundary
