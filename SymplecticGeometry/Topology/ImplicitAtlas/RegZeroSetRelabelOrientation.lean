/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineRelabel
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel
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

* `TauCeti.ImplicitAtlasWithBoundary.regLocusRelabelOrientationIso`: the pullback, along the
  identity `X_I^reg → X_(f I)^reg`, of the orientation sheaf of `X_(f I)^reg` is the orientation
  sheaf of `X_I^reg`, by `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq`; it is
  equivariant for the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` on the left and of
  `MulEquiv.piFinsetMap Γ f I g` on the right (`isHom_regLocusRelabelOrientationIso_hom`);
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetRelabelOrientationIso`: the restriction
  `regZeroSetOrientationSheaf` of the orientation sheaf of the relabelling to its regular zero
  set `Z_I` is the pullback, along the homeomorphism `e_I : Z_I → Z_(f I)` of
  `regZeroSetRelabelHomeomorph`, of that of `𝒜` at `f I`: the restriction of the isomorphism
  above, followed by the identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks
  around the square of `e_I` and the inclusions;
* `isHom_regZeroSetRelabelOrientationIso_hom`: it is equivariant, from the restriction to `Z_I` of
  `regLocusOrientationSheafEquivariantStructure` of the relabelling to the pullback along `e_I` of
  the restriction to `Z_(f I)` of that of `𝒜`, restricted along `MulEquiv.piFinsetMap Γ f I`;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetRelabelTwistedOrientationIso`: the same comparison
  for the twisted sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure`:
  the isomorphism above inside the twist, the relabelling
  `Representation.orientationPiFinsetMap` of the orientation lines on the twisting line, and the
  move of the twist past the pullback along `e_I`;
* `isHom_regZeroSetRelabelTwistedOrientationIso_hom`: it is equivariant, from
  `regZeroSetOrientationEquivariantStructure` of the relabelling at `I` to the pullback along
  `e_I` of that of `𝒜` at `f I`, restricted along `MulEquiv.piFinsetMap Γ f I`. As in
  `isHom_regZeroSetSliceOrientationIso_hom`, it composes the equivariance of the steps.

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
    (by rw [finrank_ulift, finrank_ulift, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      regLocusDim_relabel]) _

theorem regLocusRelabelOrientationIso_def (I : Finset A') :
    𝒜.regLocusRelabelOrientationIso f hf k I =
      letI := (𝒜.relabel f hf).regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace (I.map f)
      orientationSheafPullbackIsoOfFinrankEq k _ _
        (by rw [finrank_ulift, finrank_ulift, finrank_euclideanSpace_fin,
          finrank_euclideanSpace_fin, regLocusDim_relabel]) _ :=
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

/-- **The orientation sheaves of the regular zero sets of a relabelled atlas.** The restriction
`regZeroSetOrientationSheaf` to the regular zero set `Z_I` of the orientation sheaf of the regular
locus of the relabelled atlas at `I` is isomorphic to the pullback, along the homeomorphism
`e_I : Z_I → Z_(f I)` of `regZeroSetRelabelHomeomorph`, of the restriction to `Z_(f I)` of that of
`𝒜` at `f I`: the restriction to `Z_I` of the inverse of `regLocusRelabelOrientationIso`, followed
by the identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square
`ofHom_subtypeVal_comp_setCongr_regLocus_relabel`. -/
def regZeroSetRelabelOrientationIso (I : Finset A') :
    (𝒜.relabel f hf).regZeroSetOrientationSheaf k I ≅
      (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).obj
        (𝒜.regZeroSetOrientationSheaf k (I.map f)) :=
  letI := 𝒜.regLocusChartedSpace (I.map f)
  (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSet I)))).mapIso
      (𝒜.regLocusRelabelOrientationIso f hf k I).symm ≪≫
    (Sheaf.pullbackCompIsoOfComm _ (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf I)).app
      (orientationSheaf k (𝒜.regLocus (I.map f))
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f))))

theorem regZeroSetRelabelOrientationIso_def (I : Finset A') :
    𝒜.regZeroSetRelabelOrientationIso f hf k I =
      letI := 𝒜.regLocusChartedSpace (I.map f)
      (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSet I)))).mapIso
          (𝒜.regLocusRelabelOrientationIso f hf k I).symm ≪≫
        (Sheaf.pullbackCompIsoOfComm _
            (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf I)).app
          (orientationSheaf k (𝒜.regLocus (I.map f))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets is equivariant**: from
the restriction to `Z_I` of `regLocusOrientationSheafEquivariantStructure` of the relabelled atlas
at `I`, with `g ∈ ∏_(α ∈ I) Γ_(f α)` acting, to the pullback along `e_I : Z_I → Z_(f I)` of the
restriction to `Z_(f I)` of that of `𝒜` at `f I`, restricted along `MulEquiv.piFinsetMap Γ f I`,
so that `g` acts on it as `MulEquiv.piFinsetMap Γ f I g`. -/
theorem isHom_regZeroSetRelabelOrientationIso_hom (I : Finset A') :
    EquivariantStructure.IsHom
      (((𝒜.relabel f hf).regLocusOrientationSheafEquivariantStructure k I).restrict
        ((𝒜.relabel f hf).regZeroSet I) ((𝒜.relabel f hf).mapsTo_regLocusAct_regZeroSet I))
      ((((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).restrict
          (𝒜.regZeroSet (I.map f)) (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f))).comap
          (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
        (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I))
      (𝒜.regZeroSetRelabelOrientationIso f hf k I).hom := by
  have h1 :=
    (EquivariantStructure.IsHom.inv (𝒜.isHom_regLocusRelabelOrientationIso_hom f hf k I)).restrict
    ((𝒜.relabel f hf).regZeroSet I) ((𝒜.relabel f hf).mapsTo_regLocusAct_regZeroSet I)
  let := 𝒜.regLocusChartedSpace (I.map f)
  have h2 : EquivariantStructure.IsHom
      ((((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).comap
          (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
        (ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)).toContinuousMap)
        (𝒜.setCongr_regLocus_relabel_regLocusAct f hf I)).comap (MonoidHom.id _) |>.pullback
          (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSet I)))
          (fun g x ↦ by
            exact ofHom_subtypeVal_restrictAction (Y := TopCat.of ((𝒜.relabel f hf).regLocus I))
              ((𝒜.relabel f hf).regLocusAct I) _
              ((𝒜.relabel f hf).mapsTo_regLocusAct_regZeroSet I) g x))
      ((((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).comap
          (MonoidHom.id _)).pullback (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet (I.map f))))
          (fun g x ↦ by
            exact ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus (I.map f)))
              (𝒜.regLocusAct (I.map f)) _ (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f)) g x)).comap
          (MulEquiv.piFinsetMap Γ f I).toMonoidHom |>.pullback
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
        (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I))
      ((Sheaf.pullbackCompIsoOfComm _
        (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf I)).hom.app
          (orientationSheaf k (𝒜.regLocus (I.map f))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f))))) :=
    EquivariantStructure.IsHom.pullbackCompIsoOfComm_hom_app _ _ _ _ _ rfl
  rw [EquivariantStructure.comap_id, EquivariantStructure.comap_id] at h2
  rw [regZeroSetRelabelOrientationIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom]
  simp only [EquivariantStructure.restrict_def] at h1 ⊢
  exact h1.comp h2

/-- **The twisted orientation sheaves of the regular zero sets of a relabelled atlas.** The sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` of the relabelled atlas on its regular zero set `Z_I`, the twist of
`regZeroSetOrientationSheaf` by `k ⊗ o(∏_(α ∈ I) E_(f α))`, is isomorphic to the pullback along
the homeomorphism `e_I : Z_I → Z_(f I)` of `regZeroSetRelabelHomeomorph` of the sheaf
`o_(X_(f I)^reg) ⊗ o_(E_(f I))^∨` of `𝒜` on `Z_(f I)`. It is the composite
(`regZeroSetRelabelTwistedOrientationIso_def`) of

* inside the twist, the comparison `regZeroSetRelabelOrientationIso` of the untwisted sheaves;
* the change of the twisting line along the relabelling of orientation lines
  `Representation.orientationPiFinsetMap`, as the precomposition with its inverse
  `k ⊗ o(E_(f I)) ≃ k ⊗ o(∏_(α ∈ I) E_(f α))`;
* the twist moved past the pullback along `e_I` (`TopCat.Sheaf.pullbackSheafComposeIso`). -/
def regZeroSetRelabelTwistedOrientationIso (I : Finset A') :
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).obj
        ((𝒜.relabel f hf).regZeroSetOrientationSheaf k I) ≅
      (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).obj
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k (I.map f))) :=
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).mapIso
      (𝒜.regZeroSetRelabelOrientationIso f hf k I) ≪≫
    (sheafComposeMapIso _
      (G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))
      (G' := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
      (MonoidalClosed.internalHom.mapIso
        (Representation.orientationPiFinsetMap ρ k f I).toLinearEquiv.symm.toModuleIso.op)).app
      _ ≪≫
    (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
      (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).symm.app
      (𝒜.regZeroSetOrientationSheaf k (I.map f))

theorem regZeroSetRelabelTwistedOrientationIso_def (I : Finset A') :
    𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I =
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).mapIso
          (𝒜.regZeroSetRelabelOrientationIso f hf k I) ≪≫
        (sheafComposeMapIso _
          (G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))
          (G' := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
          (MonoidalClosed.internalHom.mapIso
            (Representation.orientationPiFinsetMap ρ k f I).toLinearEquiv.symm.toModuleIso.op)).app
          _ ≪≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
          (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).symm.app
          (𝒜.regZeroSetOrientationSheaf k (I.map f)) :=
  (rfl)

/-- The forward map of `regZeroSetRelabelTwistedOrientationIso`, as the composite of the forward
maps of the steps of `regZeroSetRelabelTwistedOrientationIso_def`; the change of the twisting line
is the precomposition `CategoryTheory.MonoidalClosed.pre` with the inverse of
`Representation.orientationPiFinsetMap`. -/
theorem regZeroSetRelabelTwistedOrientationIso_hom (I : Finset A') :
    (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).hom =
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E (f α)))))).map
          (𝒜.regZeroSetRelabelOrientationIso f hf k I).hom ≫
        (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          (Representation.orientationPiFinsetMap ρ k f I).symm.toIntertwiningMap.toLinearMap))).app
          _ ≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))
          (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)).inv.app
          (𝒜.regZeroSetOrientationSheaf k (I.map f)) := by
  rw [regZeroSetRelabelTwistedOrientationIso_def, Iso.trans_hom, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_hom, Iso.symm_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom, LinearEquiv.toModuleIso_hom,
    Representation.Equiv.toLinearMap_symm]

/-- **The comparison of the twisted orientation sheaves of the regular zero sets is
equivariant**: `regZeroSetRelabelTwistedOrientationIso` intertwines the action of
`g ∈ ∏_(α ∈ I) Γ_(f α)` on the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of
`regZeroSetOrientationEquivariantStructure` of the relabelled atlas with its action on the
pullback along `e_I : Z_I → Z_(f I)` of the sheaf `o_(X_(f I)^reg) ⊗ o_(E_(f I))^∨` of `𝒜`, on
which `g` acts as `MulEquiv.piFinsetMap Γ f I g`. -/
theorem isHom_regZeroSetRelabelTwistedOrientationIso_hom (I : Finset A') :
    EquivariantStructure.IsHom
      ((𝒜.relabel f hf).regZeroSetOrientationEquivariantStructure k I)
      (((𝒜.regZeroSetOrientationEquivariantStructure k (I.map f)).comap
          (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
        (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
        (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I))
      (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).hom := by
  have hR := (𝒜.isHom_regZeroSetRelabelOrientationIso_hom f hf k I).twist
    ((Representation.externalPi fun α : I ↦ ρ (f α)).orientation.baseChange k)
  have hU := EquivariantStructure.isHom_twist_sheafCompose_map_pre_app
    ((((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).restrict
        (𝒜.regZeroSet (I.map f)) (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f))).comap
        (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
      (ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
      (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I))
    (Representation.orientationPiFinsetMap ρ k f I).symm.toIntertwiningMap
  have hT := EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist
    (f := ofHom (𝒜.regZeroSetRelabelHomeomorph f hf I).toContinuousMap)
    (((𝒜.regLocusOrientationSheafEquivariantStructure k (I.map f)).restrict
      (𝒜.regZeroSet (I.map f)) (𝒜.mapsTo_regLocusAct_regZeroSet (I.map f))).comap
      (MulEquiv.piFinsetMap Γ f I).toMonoidHom)
    (((Representation.externalPi fun α : I.map f ↦ ρ α).orientation.baseChange k).comp
      (MulEquiv.piFinsetMap Γ f I).toMonoidHom)
    (𝒜.regZeroSetRelabelHomeomorph_restrictAction f hf I)
  rw [← EquivariantStructure.comap_twist] at hT
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    regZeroSetRelabelTwistedOrientationIso_hom]
  exact hR.comp (hU.comp hT)

end CommRing

end TauCeti.ImplicitAtlasWithBoundary
