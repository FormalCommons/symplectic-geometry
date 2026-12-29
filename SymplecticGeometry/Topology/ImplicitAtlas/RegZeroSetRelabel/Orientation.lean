/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineRelabel
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Basic
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The orientation sheaves of the regular zero sets of a relabelled atlas with boundary

Let `𝒜` be an implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an embedding of index
types, and `𝒜.relabel f hf` the relabelled atlas. For a finite `I ⊆ A'`, the regular locus of
the relabelling at `I` is the regular locus `X_(f I)^reg` of `𝒜`, as a space
(`TauCeti.ImplicitAtlasWithBoundary.regLocus_relabel`), but its charts
`regLocusChartedSpace` are chosen anew, on a model of dimension `regLocusDim I`, which is
`regLocusDim (f I)` only up to `Finset.sum_map`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusDim_relabel`). This file compares the orientation
sheaves of the two regular loci and of the two regular zero sets, equivariantly:

* `TauCeti.ImplicitAtlasWithBoundary.finrank_ulift_euclideanSpace_regLocusDim_relabel`: the
  vector spaces `ULift (EuclideanSpace ℝ (Fin n))` of the models with corners
  `modelWithCornersHalfSpaceOrSelf` of the two regular loci have the same `finrank`;
* `TauCeti.ImplicitAtlasWithBoundary.regLocusRelabelOrientationIso`: the pullback, along the
  identity `X_I^reg → X_(f I)^reg`, of the orientation sheaf of `X_(f I)^reg` is the orientation
  sheaf of `X_I^reg`, by `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq`; it is
  equivariant for the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` on the left and of
  `MulEquiv.piFinsetMap Γ f I g` on the right (`isHom_regLocusRelabelOrientationIso_hom`);
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetRelabelOrientationIso`: the pullback, along the
  homeomorphism `e_I : Z_I → Z_(f I)` of `regZeroSetRelabelHomeomorph`, of the restriction
  `regZeroSetOrientationSheaf` to `Z_(f I)` of the orientation sheaf of `𝒜` at `f I` is the
  restriction of that of the relabelling to its regular zero set `Z_I`: the identification
  `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square of `e_I` and the
  inclusions, followed by the restriction of the isomorphism above;
* `isHom_regZeroSetRelabelOrientationIso_hom`: it is equivariant, from the pullback along `e_I` of
  the restriction to `Z_(f I)` of `regLocusOrientationSheafEquivariantStructure` of `𝒜`,
  restricted along `MulEquiv.piFinsetMap Γ f I`, to the restriction to `Z_I` of that of the
  relabelling;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetRelabelTwistedOrientationIso`: the same comparison
  for the twisted sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure`:
  the move of the twist past the pullback along `e_I`, the relabelling
  `Representation.orientationPiFinsetMap` of the orientation lines on the twisting line, and the
  isomorphism above inside the twist;
* `isHom_regZeroSetRelabelTwistedOrientationIso_hom`: it is equivariant, from the pullback along
  `e_I` of `regZeroSetOrientationEquivariantStructure` of `𝒜` at `f I`, restricted along
  `MulEquiv.piFinsetMap Γ f I`, to that of the relabelling at `I`. As in
  `isHom_regZeroSetSliceOrientationIso_hom`, it composes the equivariance of the steps.

All these comparisons go from the pullback of the sheaf of `𝒜` to the sheaf of the relabelling,
as those of `SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback` do, and the
steps on the regular zero sets are those of
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationPullbackIso` and
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetTwistedOrientationPullbackIso`, with the change of
the twisting line in addition.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zeros of `s_I`), §5.2
  (subatlases) and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set Module
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A A' : Type w} [DecidableEq A] [DecidableEq A'] (f : A' ↪ A)
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- The vector spaces `ULift (EuclideanSpace ℝ (Fin n))` of the models with corners
`modelWithCornersHalfSpaceOrSelf` of the regular locus of the relabelled atlas at `I` and of the
regular locus of `𝒜` at `f I` have the same `finrank`. -/
theorem finrank_ulift_euclideanSpace_regLocusDim_relabel (I : Finset A') :
    finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin ((𝒜.relabel f hf).regLocusDim I)))) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim (I.map f))))) := by
  rw [regLocusDim_relabel]

variable (k : Type w)

section Ring

variable [Ring k]

/-- **The orientation sheaves of the regular loci of a relabelled atlas.** The pullback, along
the identity `X_I^reg → X_(f I)^reg` (`Homeomorph.setCongr` of `regLocus_relabel`), of the
orientation sheaf of the regular locus of `𝒜` at `f I`, for its charts `regLocusChartedSpace`, is
isomorphic to the orientation sheaf of the regular locus of the relabelled atlas at `I`, for its
own charts. -/
def regLocusRelabelOrientationIso (I : Finset A') :
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace (I.map f)
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)).toContinuousMap)).obj
        (orientationSheaf k (𝒜.regLocus (I.map f))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) ≅
      orientationSheaf k ((𝒜.relabel f hf).regLocus I)
        (modelWithCornersHalfSpaceOrSelf ((𝒜.relabel f hf).regLocusDim I)) :=
  letI := (𝒜.relabel f hf).regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace (I.map f)
  orientationSheafPullbackIsoOfFinrankEq k _ _
    (𝒜.finrank_ulift_euclideanSpace_regLocusDim_relabel f hf I) _

theorem regLocusRelabelOrientationIso_def (I : Finset A') :
    𝒜.regLocusRelabelOrientationIso f hf k I =
      letI := (𝒜.relabel f hf).regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace (I.map f)
      orientationSheafPullbackIsoOfFinrankEq k _ _
        (𝒜.finrank_ulift_euclideanSpace_regLocusDim_relabel f hf I) _ :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular loci is equivariant**: from the
pullback along the identity `X_I^reg → X_(f I)^reg` of the equivariant structure
`regLocusOrientationSheafEquivariantStructure` of `𝒜` at `f I`, restricted along
`MulEquiv.piFinsetMap Γ f I`, to that of the relabelled atlas at `I`. -/
theorem isHom_regLocusRelabelOrientationIso_hom (I : Finset A') :
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).comap
          (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
        (ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)).toContinuousMap)
        (𝒜.setCongr_regLocus_relabel_regLocusAct f hf I))
      ((𝒜.relabel f hf).regLocusOrientationSheafEquivariantStructure k I)
      (𝒜.regLocusRelabelOrientationIso f hf k I).hom := by
  let := (𝒜.relabel f hf).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace (I.map f)
  rw [regLocusOrientationSheafEquivariantStructure_def,
    regLocusOrientationSheafEquivariantStructure_def, regLocusRelabelOrientationIso_def]
  exact isHom_orientationSheafPullbackIsoOfFinrankEq_hom k _ _ _ _ _ _ _ _

end Ring

section CommRing

variable [CommRing k]

/-- **The orientation sheaves of the regular zero sets of a relabelled atlas.** The pullback,
along the homeomorphism `e_I : Z_I → Z_(f I)` of `regZeroSetRelabelHomeomorph`, of the restriction
`regZeroSetOrientationSheaf` to `Z_(f I)` of the orientation sheaf of the regular locus of `𝒜` at
`f I` is isomorphic to the restriction to the regular zero set `Z_I` of that of the relabelled
atlas at `I`: the identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the
square `ofHom_subtypeVal_comp_setCongr_regLocus_relabel`, followed by the restriction to `Z_I` of
`regLocusRelabelOrientationIso`. -/
def regZeroSetRelabelOrientationIso (I : Finset A') :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).obj
        (𝒜.regZeroSetOrientationSheaf k (I.map f)) ≅
      (𝒜.relabel f hf).regZeroSetOrientationSheaf k I :=
  letI := 𝒜.regLocusChartedSpace (I.map f)
  (Sheaf.pullbackCompIsoOfComm _
      (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf I)).symm.app
      (orientationSheaf k (𝒜.regLocus (I.map f))
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) ≪≫
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSet I)))).mapIso
      (𝒜.regLocusRelabelOrientationIso f hf k I)

theorem regZeroSetRelabelOrientationIso_def (I : Finset A') :
    𝒜.regZeroSetRelabelOrientationIso f hf k I =
      letI := 𝒜.regLocusChartedSpace (I.map f)
      (Sheaf.pullbackCompIsoOfComm _
          (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf I)).symm.app
          (orientationSheaf k (𝒜.regLocus (I.map f))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) ≪≫
        (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSet I)))).mapIso
          (𝒜.regLocusRelabelOrientationIso f hf k I) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets is equivariant**: from
the pullback along `e_I : Z_I → Z_(f I)` of the restriction to `Z_(f I)` of
`regLocusOrientationSheafEquivariantStructure` of `𝒜` at `f I`, restricted along
`MulEquiv.piFinsetMap Γ f I`, so that `g ∈ ∏_(α ∈ I) Γ_(f α)` acts on it as
`MulEquiv.piFinsetMap Γ f I g`, to the restriction to `Z_I` of that of the relabelled atlas at
`I`. -/
theorem isHom_regZeroSetRelabelOrientationIso_hom (I : Finset A') :
    EquivariantStructure.IsHom
      ((((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).restrict
          (𝒜.regZeroSet (I.map f)) (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f))).comap
          (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
        (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I))
      (((𝒜.relabel f hf).regLocusOrientationSheafEquivariantStructure k I).restrict
        ((𝒜.relabel f hf).regZeroSet I) ((𝒜.relabel f hf).mapsTo_regLocusAct_regZeroSet I))
      (𝒜.regZeroSetRelabelOrientationIso f hf k I).hom := by
  have h1 := (𝒜.isHom_regLocusRelabelOrientationIso_hom f hf k I).restrict
    ((𝒜.relabel f hf).regZeroSet I) ((𝒜.relabel f hf).mapsTo_regLocusAct_regZeroSet I)
  have h2 := EquivariantStructure.IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm
    (π := (MulEquiv.piFinsetMap Γ f I).toMonoidHom)
    (𝒜.setCongr_regLocus_relabel_regLocusAct f hf I)
    (𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f))
    ((𝒜.relabel f hf).mapsTo_regLocusAct_regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f))
    (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I)
    (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf I)
  rw [regZeroSetRelabelOrientationIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom]
  exact (EquivariantStructure.IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm _
    (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf I)).app _) h2).comp h1

/-- **The twisted orientation sheaves of the regular zero sets of a relabelled atlas.** The
pullback along the homeomorphism `e_I : Z_I → Z_(f I)` of `regZeroSetRelabelHomeomorph` of the
sheaf `o_(X_(f I)^reg) ⊗ o_(E_(f I))^∨` of `𝒜` on `Z_(f I)` is isomorphic to the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` of the relabelled atlas on its regular zero set `Z_I`, the twist of
`regZeroSetOrientationSheaf` by `k ⊗ o(∏_(α ∈ I) E_(f α))`. It is the composite
(`regZeroSetRelabelTwistedOrientationIso_def`) of

* the twist moved past the pullback along `e_I` (`TopCat.Sheaf.pullbackSheafComposeIso`);
* the change of the twisting line along the relabelling of orientation lines
  `Representation.orientationPiFinsetMap`, as the precomposition with it,
  `k ⊗ o(∏_(α ∈ I) E_(f α)) ≃ k ⊗ o(E_(f I))`;
* inside the twist, the comparison `regZeroSetRelabelOrientationIso` of the untwisted sheaves. -/
def regZeroSetRelabelTwistedOrientationIso (I : Finset A') :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).obj
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k (I.map f))) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).obj
        ((𝒜.relabel f hf).regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
      (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).app
      (𝒜.regZeroSetOrientationSheaf k (I.map f)) ≪≫
    (sheafComposeMapIso _
      (G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
      (G' := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))
      (MonoidalClosed.internalHom.mapIso
        (Representation.orientationPiFinsetMap ρ k f I).toLinearEquiv.toModuleIso.op)).app
      _ ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).mapIso
      (𝒜.regZeroSetRelabelOrientationIso f hf k I)

theorem regZeroSetRelabelTwistedOrientationIso_def (I : Finset A') :
    𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
          (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).app
          (𝒜.regZeroSetOrientationSheaf k (I.map f)) ≪≫
        (sheafComposeMapIso _
          (G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
          (G' := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))
          (MonoidalClosed.internalHom.mapIso
            (Representation.orientationPiFinsetMap ρ k f I).toLinearEquiv.toModuleIso.op)).app
          _ ≪≫
        (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).mapIso
          (𝒜.regZeroSetRelabelOrientationIso f hf k I) :=
  (rfl)

/-- The forward map of `regZeroSetRelabelTwistedOrientationIso`, as the composite of the forward
maps of the steps of `regZeroSetRelabelTwistedOrientationIso_def`; the change of the twisting line
is the precomposition `CategoryTheory.MonoidalClosed.pre` with
`Representation.orientationPiFinsetMap`. -/
theorem regZeroSetRelabelTwistedOrientationIso_hom (I : Finset A') :
    (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).hom =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
          (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).hom.app
          (𝒜.regZeroSetOrientationSheaf k (I.map f)) ≫
        (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (Representation.orientationPiFinsetMap ρ k f I).toIntertwiningMap.toLinearMap))).app
          _ ≫
        (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).map
          (𝒜.regZeroSetRelabelOrientationIso f hf k I).hom := by
  rw [regZeroSetRelabelTwistedOrientationIso_def, Iso.trans_hom, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom, LinearEquiv.toModuleIso_hom,
    Representation.Equiv.toLinearEquiv_toLinearMap]

/-- The inverse map of `regZeroSetRelabelTwistedOrientationIso`, as the composite of the inverse
maps of the steps of `regZeroSetRelabelTwistedOrientationIso_def`; the change of the twisting line
is the precomposition `CategoryTheory.MonoidalClosed.pre` with the inverse of
`Representation.orientationPiFinsetMap`. -/
theorem regZeroSetRelabelTwistedOrientationIso_inv (I : Finset A') :
    (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).inv =
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).map
          (𝒜.regZeroSetRelabelOrientationIso f hf k I).inv ≫
        (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (Representation.orientationPiFinsetMap ρ k f I).symm.toIntertwiningMap.toLinearMap))).app
          _ ≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
          (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).inv.app
          (𝒜.regZeroSetOrientationSheaf k (I.map f)) := by
  rw [regZeroSetRelabelTwistedOrientationIso_def, Iso.trans_inv, Iso.trans_inv,
    Functor.mapIso_inv, Iso.app_inv, Iso.app_inv,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_inv, LinearEquiv.toModuleIso_inv,
    Representation.Equiv.toLinearMap_symm, Category.assoc]

/-- **The comparison of the twisted orientation sheaves of the regular zero sets is
equivariant**: `regZeroSetRelabelTwistedOrientationIso` intertwines the action of
`g ∈ ∏_(α ∈ I) Γ_(f α)` on the pullback along `e_I : Z_I → Z_(f I)` of the sheaf
`o_(X_(f I)^reg) ⊗ o_(E_(f I))^∨` of `regZeroSetOrientationEquivariantStructure` of `𝒜`, on which
`g` acts as `MulEquiv.piFinsetMap Γ f I g`, with its action on the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨`
of the relabelled atlas. -/
theorem isHom_regZeroSetRelabelTwistedOrientationIso_hom (I : Finset A') :
    EquivariantStructure.IsHom
      (((𝒜.regZeroSetOrientationEquivariantStructure k (I.map f)).comap
          (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
        (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I))
      ((𝒜.relabel f hf).regZeroSetOrientationEquivariantStructure k I)
      (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).hom := by
  have hT := EquivariantStructure.IsHom.pullbackSheafComposeIso_hom_app_twist
    (f := ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
    (((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).restrict
      (𝒜.regZeroSet (I.map f)) (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f))).comap
      (MulEquiv.piFinsetMap Γ f I).toMonoidHom)
    (((Representation.externalPi fun α : I.map f ↦ ρ α).orientation.baseChange k).comp
      (MulEquiv.piFinsetMap Γ f I).toMonoidHom)
    (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I)
  rw [← EquivariantStructure.comap_twist] at hT
  have hU := EquivariantStructure.isHom_twist_sheafCompose_map_pre_app
    ((((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).restrict
        (𝒜.regZeroSet (I.map f)) (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f))).comap
        (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
      (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
      (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I))
    (Representation.orientationPiFinsetMap ρ k f I).toIntertwiningMap
  have hR := (𝒜.isHom_regZeroSetRelabelOrientationIso_hom f hf k I).twist
    ((Representation.externalPi fun α : I ↦ ρ (f α)).orientation.baseChange k)
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    regZeroSetRelabelTwistedOrientationIso_hom]
  exact hT.comp (hU.comp hR)

end CommRing

end TauCeti.ImplicitAtlasWithBoundary
