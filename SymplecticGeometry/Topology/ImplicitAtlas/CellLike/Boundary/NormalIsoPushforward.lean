/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso
import SymplecticGeometry.Topology.Sheaves.Pullback.HomEquiv
import SymplecticGeometry.Topology.Sheaves.Pullback.InvIsoPushforward

/-!
# The normal isomorphisms of the boundary orientation data, pushed forward

Keep the notation of `Boundary/NormalIso.lean`: `Y'` is the closed stratum of the boundary face
`s` of the regular locus `X'_I^reg` of the boundary atlas, `Y = Y_I^s` that of `X_I^reg`,
`φ : Y' ≃ₜ Y` is `boundaryRegStratumIicHomeomorph I s`, `ι' : Y' → X'_I^reg`, `ι : Y → X_I^reg`
are the inclusions, `j : X'_I^reg → X_I^reg` is `regLocusBoundaryAtlasInclusion I`, and
`L = k ⊗ o_s`. The isomorphism `Orientation.boundaryNormalIso o I s` is built through inverse
images along `φ`. This file gives its pushforward along `φ` in a form built on `Y` without
inverse images along `φ`, the form in which the boundary maps of the boundary stratification are
compared with those of `σ` (`pushforward_map_regStratumBoundaryMap_boundaryStratification`).

* `Orientation.boundaryNormalPushforwardIso o I s :
  φ_* Hom(L, ι'^* o_(X'_I^reg)) ≅ φ_* o_(Y')`: `φ_*` of the sign `boundarySignIso` and of
  `ι'^*` of the inverse of `regLocusOrientationSheafBoundaryIso k I`, inside the twist; the twist
  moved past `φ_*`; inside the twist, the identification
  `φ_* ι'^* j^* o_(X_I^reg) ≅ ι^* o_(X_I^reg)`, through
  `TopCat.Sheaf.pullbackInvIsoPushforwardHom` and the square `ι' ≫ j = φ ≫ ι`;
  `o.normalIso I s`; and the inverse of the pushforward transport
  `boundaryRegStratumIicOrientationSheafIso I k s`.
* `Orientation.pushforward_mapIso_boundaryNormalIso`: `φ_*` of `boundaryNormalIso` is
  `boundaryNormalPushforwardIso`.
* `pullback_map_boundaryNormalIso_hom_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app`: the
  pullback of `boundaryNormalIso` along a map `f'` to `Y'`, pushed forward along an isomorphism,
  moves past the inverse base change isomorphism of a square over `φ`, where it
  becomes the pullback of `boundaryNormalPushforwardIso`.

The definition and the last lemma follow `Orientation.restrictNormalPushforwardIso` and
`Orientation.pullback_map_restrictNormalIso_hom_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app`
of `CellLike/Orientation.lean`, and the proof of the lemma is that of the latter. Unlike
`restrictNormalIso`, `boundaryNormalIso` is not defined as a preimage under the pushforward, so
`pushforward_mapIso_boundaryNormalIso` is proved through the adjunction `φ^* ⊣ φ_*`. Its steps
are adjoint transposes of each other: the transports of orientation sheaves
(`homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom` in the namespace
`TauCeti.IsManifoldBoundaryPair`),
the identifications of the square
(`TopCat.Sheaf.homEquiv_symm_pullbackCompIsoOfEq_inv_app_comp_pullbackInvIsoPushforwardHom_hom_app`)
and the moves of the twist past `φ^*` and `φ_*`
(`TopCat.Sheaf.homEquiv_symm_sheafCompose_map_comp_pushforwardSheafComposeIso_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]

namespace Orientation

variable (o : σ.Orientation k) (I : Finset A) (s : bdS)

/-- The isomorphism `boundaryNormalIso` pushed forward to the closed stratum `Y_I^s` of `σ` along
`φ = boundaryRegStratumIicHomeomorph I s`, built without inverse images along `φ`
(`pushforward_mapIso_boundaryNormalIso`). With `ι' : Y' → X'_I^reg`, `ι : Y_I^s → X_I^reg` and
`j = regLocusBoundaryAtlasInclusion I`, it is the composite of

* `φ_*` of the sign `boundarySignIso` and of `ι'^*` of the inverse of
  `regLocusOrientationSheafBoundaryIso k I : j^* o_(X_I^reg) ≅ o_(X'_I^reg)`, inside the twist by
  `k ⊗ o_s`;
* the twist moved past `φ_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`);
* inside the twist: `φ_*` of `ι'^* j^* ≅ (ι' ≫ j)^*`, the inverse of
  `TopCat.Sheaf.pullbackInvIsoPushforwardHom : (φ⁻¹)^* ≅ φ_*`, and
  `(φ⁻¹)^* (ι' ≫ j)^* ≅ ι^*`, for `φ⁻¹ ≫ ι' ≫ j = ι`;
* `o.normalIso I s`;
* the inverse of the transport `boundaryRegStratumIicOrientationSheafIso I k s`. -/
def boundaryNormalPushforwardIso :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (Sheaf.pushforward (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).obj
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).obj
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))))) ≅
      (Sheaf.pushforward (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).obj
        ((σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) :=
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace I
  (Sheaf.pushforward (ModuleCat.{u} k)
      (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).mapIso
    ((sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (internalHom.mapIso (o.boundarySignIso I s).op)).app _ ≪≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
        ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).mapIso
          (𝒜.regLocusOrientationSheafBoundaryIso k I).symm)) ≪≫
    (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
      (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom _).symm ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
      ((Sheaf.pushforward (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).mapIso
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))
            (g := ofHom (𝒜.regLocusBoundaryAtlasInclusion I)) rfl).app _) ≪≫
        (Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s))).symm.app
          _ ≪≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          ((Iso.inv_comp_eq _).2 (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s))).app
          _) ≪≫
    o.normalIso I s ≪≫ (σ.boundaryRegStratumIicOrientationSheafIso I k s).symm

theorem boundaryNormalPushforwardIso_def :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    o.boundaryNormalPushforwardIso I s =
      (Sheaf.pushforward (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).mapIso
        ((sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (internalHom.mapIso (o.boundarySignIso I s).op)).app _ ≪≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
                (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).mapIso
              (𝒜.regLocusOrientationSheafBoundaryIso k I).symm)) ≪≫
        (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom
          _).symm ≪≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
          ((Sheaf.pushforward (ModuleCat.{u} k)
              (isoOfHomeo (X := of _) (Y := of _)
                (σ.boundaryRegStratumIicHomeomorph I s)).hom).mapIso
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom (ContinuousMap.subtypeVal
                  (σ.boundaryStratification.regStratumIic I s)))
                (g := ofHom (𝒜.regLocusBoundaryAtlasInclusion I)) rfl).app _) ≪≫
            (Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{u} k)
              (isoOfHomeo (X := of _) (Y := of _)
                (σ.boundaryRegStratumIicHomeomorph I s))).symm.app _ ≪≫
            (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) ((Iso.inv_comp_eq _).2
              (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s))).app _) ≪≫
        o.normalIso I s ≪≫ (σ.boundaryRegStratumIicOrientationSheafIso I k s).symm :=
  (rfl)

/-- The morphism of `boundaryNormalPushforwardIso`, as the composite of the morphisms of its
steps. -/
theorem boundaryNormalPushforwardIso_hom :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (o.boundaryNormalPushforwardIso I s).hom =
      (Sheaf.pushforward (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).map
        ((sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (internalHom.mapIso (o.boundarySignIso I s).op)).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
                (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).map
              (𝒜.regLocusOrientationSheafBoundaryIso k I).inv)) ≫
        (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom
          _).inv ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pushforward (ModuleCat.{u} k)
              (isoOfHomeo (X := of _) (Y := of _)
                (σ.boundaryRegStratumIicHomeomorph I s)).hom).map
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom (ContinuousMap.subtypeVal
                  (σ.boundaryStratification.regStratumIic I s)))
                (g := ofHom (𝒜.regLocusBoundaryAtlasInclusion I)) rfl).hom.app _) ≫
            (Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{u} k)
              (isoOfHomeo (X := of _) (Y := of _)
                (σ.boundaryRegStratumIicHomeomorph I s))).inv.app _ ≫
            (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) ((Iso.inv_comp_eq _).2
              (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s))).hom.app _) ≫
        (o.normalIso I s).hom ≫ (σ.boundaryRegStratumIicOrientationSheafIso I k s).inv := by
  rw [boundaryNormalPushforwardIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom]

open IsManifoldBoundaryPair in
/-- **The pushforward of the normal isomorphisms of the boundary orientation data.** The
pushforward of `boundaryNormalIso` along `boundaryRegStratumIicHomeomorph I s` is
`boundaryNormalPushforwardIso`. -/
theorem pushforward_mapIso_boundaryNormalIso :
    (Sheaf.pushforward (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).mapIso
        (o.boundaryNormalIso I s) =
      o.boundaryNormalPushforwardIso I s := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  -- the transports of orientation sheaves are adjoint transposes
  have hT := homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
      k (σ.isManifoldBoundaryPair_regStratumIic I s)
      (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s)
      (σ.boundaryRegStratumIicHomeomorph I s)
  ext : 1
  rw [Functor.mapIso_hom, boundaryNormalPushforwardIso_hom, boundaryNormalIso_hom,
    boundaryRegStratumIicOrientationSheafIso_def, ← hT, Adjunction.homEquiv_unit,
    ← Adjunction.unit_naturality_assoc]
  simp only [Functor.map_comp, Category.assoc]
  congr 2
  simp only [← Category.assoc]
  congr 2
  simp only [Category.assoc]
  apply ((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).homEquiv
      _ _).symm.injective
  rw [← Functor.map_comp, Adjunction.homEquiv_counit, Adjunction.counit_naturality]
  simp only [Adjunction.homEquiv_counit]
  -- the identifications of the square `ι' ≫ j = φ ≫ ι` and the moves of the twist past `φ^*`
  -- and `φ_*` are adjoint transposes
  have hc :=
    Sheaf.homEquiv_symm_pullbackCompIsoOfEq_inv_app_comp_pullbackInvIsoPushforwardHom_hom_app
    (A := ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
      (σ.boundaryRegStratumIicHomeomorph I s))
    (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s).symm
    (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
  have hM := Sheaf.homEquiv_symm_sheafCompose_map_comp_pushforwardSheafComposeIso_hom
    (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
    (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom
    ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) ((Iso.inv_comp_eq _).2
        (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s))).inv.app
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
      (Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s))).hom.app _ ≫
      (Sheaf.pushforward (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))
          (g := ofHom (𝒜.regLocusBoundaryAtlasInclusion I)) rfl).inv.app
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))))
  simp only [← Category.assoc, Adjunction.homEquiv_naturality_right_symm] at hM
  rw [hc, ← Sheaf.pullbackCompIsoOfComm_hom_app, Adjunction.homEquiv_counit] at hM
  have hw := congrArg Iso.hom (Sheaf.pullbackCompIsoOfComm_symm_app (A := ModuleCat.{u} k)
    (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s)
    (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))
  simp only [Iso.app_hom, Iso.symm_hom] at hw
  rw [← hw] at hM
  rw [← cancel_epi ((Sheaf.pullback (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).map
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) ((Iso.inv_comp_eq _).2
            (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s))).inv.app
            (orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
          (Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s))).hom.app
            _) ≫
          (Sheaf.pushforward (ModuleCat.{u} k)
              (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))
              (g := ofHom (𝒜.regLocusBoundaryAtlasInclusion I)) rfl).inv.app
              (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))) ≫
        (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom
          _).hom))]
  simp only [Category.assoc] at hM ⊢
  erw [reassoc_of% hM, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id_app]
  rw [← Functor.map_comp_assoc]
  simp only [Functor.comp_obj, Functor.map_comp, Category.assoc, NatTrans.naturality_map_assoc,
    Iso.hom_inv_id_assoc, cancelIso, Iso.hom_inv_id_app_map_assoc, Iso.inv_hom_id_app_map_assoc,
    Adjunction.left_triangle_components]

/-- The pullback of `boundaryNormalIso` along any map `f'` to the closed stratum `Y'` of `s` of the
boundary stratification, pushed forward along an isomorphism `H' : Z' ≅ Z`, moves past the inverse
base change isomorphism `H'_* f'^* ≅ f^* φ_*` of a square `f' ≫ φ = H' ≫ f` with
`φ = boundaryRegStratumIicHomeomorph I s`, where it becomes the pullback along `f` of
`boundaryNormalPushforwardIso`. -/
@[reassoc]
theorem pullback_map_boundaryNormalIso_hom_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
    {Z' Z : TopCat.{u}} (H' : Z' ≅ Z) {f' : Z' ⟶ of (σ.boundaryStratification.regStratumIic I s)}
    {f : Z ⟶ of (σ.regStratumIic I s)}
    (hf : f' ≫ (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom =
      H'.hom ≫ f) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (Sheaf.pushforward (ModuleCat.{u} k) H'.hom).map
        ((Sheaf.pullback (ModuleCat.{u} k) f').map (o.boundaryNormalIso I s).hom) ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)) H'
        hf).inv.app _ =
    (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)) H'
        hf).inv.app
        ((sheafCompose
            (Opens.grothendieckTopology (of (σ.boundaryStratification.regStratumIic I s)))
            (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).obj
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).obj
            (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
              (modelWithCornersHalfSpaceOrSelf
                (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) f).map (o.boundaryNormalPushforwardIso I s).hom := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  have hBC := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)) H'
    hf).inv.naturality (o.boundaryNormalIso I s).hom
  simp only [Functor.comp_map] at hBC
  rw [hBC, ← o.pushforward_mapIso_boundaryNormalIso I s, Functor.mapIso_hom]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
