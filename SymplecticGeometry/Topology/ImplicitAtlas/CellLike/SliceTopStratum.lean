/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank

/-!
# The slice comparisons and the orientation sheaves of closed strata of full dimension

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), let `I ⊆ J`, and let `t` be a
stratum with `dim t = d`. Write `Y_I^t = σ.regStratumIic I t` for the closed stratum of `t` in the
regular locus `X_I^reg`, `C_IJ = regLocusSlice h` for the slice of `X_J^reg` over `X_I^reg`, and
`D = Y_J^t ↓∩ C_IJ` for its part in `Y_J^t`.

* `regLocusSliceFootprint_comp_regStratumIicSliceInclusion`: the footprint map
  `ψ_IJ : C_IJ → X_I^reg` after the inclusion `ι : D → C_IJ` is the footprint map `ψ : D → Y_I^t`
  after the inclusion `Y_I^t → X_I^reg`.
* `sliceNormalOrientationIso_regStratumIicOrientationIso`: the slice comparison
  `regStratumSliceNormalOrientationIso` of `D` and the slice comparison
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso` of `C_IJ` commute with the
  identifications `regStratumIicOrientationIso` of the orientation sheaves of `Y_J^t` and `Y_I^t`
  with the inverse images of those of `X_J^reg` and `X_I^reg`, with no sign. This is the analogue,
  with `X^reg` in place of the boundary of a closed stratum one dimension up, of
  `sliceNormalOrientationIso_restrictMap` (`CellLike/SliceRestrictMap.lean`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, conditions 2 and 3).
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation Manifold
  Module

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- The footprint map `ψ_IJ : C_IJ → X_I^reg` after the inclusion `D = Y_J^t ↓∩ C_IJ → C_IJ` is
the footprint map `D → Y_I^t` after the inclusion `Y_I^t → X_I^reg`, as a commutative square of
`TopCat`. -/
theorem regLocusSliceFootprint_comp_regStratumIicSliceInclusion {I J : Finset A} (h : I ⊆ J)
    (t : S) :
    ofHom (σ.regStratumIicSliceInclusion h t) ≫ ofHom (𝒜.regLocusSliceFootprint h) =
      ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)) ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)) := by
  ext x
  exact (congrArg Subtype.val
    (𝒜.coe_regLocusSliceInterFootprint_apply h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t) x)).symm

variable (k : Type u) [CommRing k]

/-! The proof of `sliceNormalOrientationIso_regStratumIicOrientationIso` names the same dimensions
and twist many times; these local notations abbreviate them. -/

/-- The dimension `dim t + ∑ α ∈ I, dim E_α` of the closed stratum `Y_I^t`. -/
local notation "𝔡 " t:max I:max => dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)
/-- The twist by `k ⊗ o(E_(J∖I))`. -/
local notation3:max "𝕆 " I:max J:max =>
  ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))

/-- Proves `finrank ℝ ℝ^m = finrank ℝ ℝ^n` for two of the dimensions of the proof below, using
`dim t = d`. -/
local macro "finrank_tac" : tactic =>
  `(tactic| (
    simp only [finrank_ulift, finrank_euclideanSpace_fin, regLocusDim_def]; congr 1; omega))

/-- Proves `I.interior M = I'.interior M` for two models of a manifold without boundary: both
interiors are all of `M`. -/
local macro "interior_tac" : tactic =>
  `(tactic| exact ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)

open IsManifoldBoundaryPair IsNormalCoordinate in
/-- **The slice comparisons commute with the orientation sheaves of closed strata of full
dimension.** For `I ⊆ J` and a stratum `t` with `dim t = d`, write `D = Y_J^t ↓∩ C_IJ`,
`i : D → Y_J^t` and `ι : D → C_IJ` (`regStratumIicSliceInclusion`) for its inclusions,
`ψ : D → Y_I^t` for its footprint map and `ψ_IJ : C_IJ → X_I^reg` for that of the slice, and
`j_I : Y_I^t → X_I^reg`, `j_J : Y_J^t → X_J^reg` for the inclusions. Two morphisms of sheaves of
`k`-modules on `D`, from `Hom(k ⊗ o(E_(J∖I)), i^* j_J^* o_(X_J^reg))` to `ψ^* o_(Y_I^t)`, agree:

* the twist of the inverse image along `i` of the identification `regStratumIicOrientationIso` of
  `j_J^* o_(X_J^reg)` with `o_(Y_J^t)`, followed by the slice comparison
  `regStratumSliceNormalOrientationIso` of `D`;
* the inverse image along `ι` of the slice comparison
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso` of `C_IJ`, followed by the
  inverse image along `ψ` of the identification `regStratumIicOrientationIso` of
  `j_I^* o_(X_I^reg)` with `o_(Y_I^t)`, with the identifications of inverse images along equal
  composites (`TopCat.Sheaf.pullbackCompIsoOfEq`) and of the twist moved past `ι^*`
  (`TopCat.Sheaf.pullbackSheafComposeIso`) that make the composites typecheck.

There is no sign. -/
theorem sliceNormalOrientationIso_regStratumIicOrientationIso {I J : Finset A} (h : I ⊆ J)
    {t : S} (hdim : dim t = d) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (𝕆 I J)).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
          (regStratumIicOrientationIso (σ := σ) J k hdim).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h t).hom =
    (sheafCompose _ (𝕆 I J)).map
        (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (σ.regStratumIicSliceInclusion h t))
            (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
            (TopCat.ofHom_preimageValInclusion_comp_subtypeVal _ _)).app _).inv) ≫
      (Sheaf.pullbackSheafComposeIso (𝕆 I J)
        (ofHom (σ.regStratumIicSliceInclusion h t))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIicSliceInclusion h t))).map
        (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
        (σ.regLocusSliceFootprint_comp_regStratumIicSliceInclusion h t)).app _).hom ≫
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).inv ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        (regStratumIicOrientationIso (σ := σ) I k hdim).hom := by
  have hM := σ.isManifoldBoundaryPair_regStratumIic
  have hN := σ.isNormalCoordinate_regStratumSlice h t
  have hN' := 𝒜.isNormalCoordinate_regLocusSlice h
  have hfp := σ.regLocusSliceFootprint_mem_regStratumIic_iff h t
  have hdI : finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) = (𝔡 t I).toNat := by
    rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def, hdim]
  have hdJ : finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J)))) = (𝔡 t J).toNat := by
    rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def, hdim]
  -- each move of the twist past an inverse image needs this instance on another space; stated once
  -- for all spaces, it is not searched for again (it is a `Prop`, so the terms do not change)
  have : ∀ (Z : TopCat.{u}) (z : Z), Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds z)ᵒᵖ
      (𝕆 I J) := fun _ _ ↦ inferInstance
  let D := σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h
  let EsI := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (𝔡 t I).toNat)))
  let EsJ := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (𝔡 t J).toNat)))
  let EtI := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))
  let EtJ := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))
  let HsI := modelWithCornersHalfSpaceOrSelf.{u} (𝔡 t I).toNat
  let HsJ := modelWithCornersHalfSpaceOrSelf.{u} (𝔡 t J).toNat
  let HtI := modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I)
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  let := (hM J t).chartedSpace
  let := (hM I t).chartedSpace
  let := hN.chartedSpace
  let ι := σ.regStratumIicSliceInclusion h t
  let ψ := 𝒜.regLocusSliceInterFootprint h hfp
  let jD := ContinuousMap.subtypeVal (HsI.interior D)
  let jY := ContinuousMap.subtypeVal (HsJ.interior (σ.regStratumIic J t))
  let jY' := (ContinuousMap.subtypeVal (σ.regStratumIic J t)).comp jY
  let jI := ContinuousMap.subtypeVal (HsI.interior (σ.regStratumIic I t))
  -- read the common target `ψ^* o_(Y_I^t)` as the orientation sheaf of the slice `D`, and pass to
  -- its manifold interior `D°`
  have hψ := 𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h hfp
  let ψo := hψ.restrictModelWithCornersInterior HsI HsI rfl
  rw [← Iso.cancel_iso_hom_right _ _ ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ψ)).mapIso
      (eqToIso ((hM I t).orientationSheaf_def k)) ≪≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k HsI HsI ψ hψ)),
    Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  refine orientationSheaf_hom_ext_of_pullback_map k _ _ (ofHom jD) (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) ?_
  -- on the left, the slice comparison of `D` ends with the inverse of the comparison along `ψ`
  rw [regStratumSliceNormalOrientationIso_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (Sheaf.pullback (ModuleCat.{u} k) _), eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  have hj : IsLocalHomeomorph jD := (HsI.isOpenEmbedding_subtypeVal_interior D).isLocalHomeomorph
  -- follow both sides by the comparison of orientation sheaves along `j : D° → D`
  rw [← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorph k EsI _ _ hj).hom]
  -- on the right, the comparison along `ψ ∘ j` factors through the interior of `Y_I^t`
  simp only [Functor.map_comp, Category.assoc]
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k _ _ EsI EsI (ContinuousMap.subtypeVal _)
    _ ψo jI hj hψ (hψ.isLocalHomeomorph_restrictModelWithCornersInterior _ _ rfl)
    (HsI.isOpenEmbedding_subtypeVal_interior _).isLocalHomeomorph (fun _ ↦ rfl)]
  -- move the identification of inverse images along `ψ ∘ j = χ ∘ ψ°` before the isomorphism of
  -- `Y_I^t`
  have hnat := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) (f := ofHom jD) (g := ofHom ψ)
    (f' := ofHom ψo) (g' := ofHom jI) (by ext; rfl)).hom.naturality
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat, reassoc_of% hnat]
  -- on the interior of `Y_I^t`, its isomorphism with `X_I^reg` is the comparison along
  -- `Y_I^t° → X_I^reg`
  have hres := congrArg (Sheaf.pullback (ModuleCat.{u} k) (ofHom ψo)).map
    (pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I)) (hM I t)
      (isOpen_regStratumIic_diff_regStratumIio_of_dim_eq I hdim) hdI)
  simp only [Functor.map_comp, Category.assoc] at hres
  rw [regStratumIicOrientationIso_def I, reassoc_of% hres]
  -- on the left, read the slice comparison of `D` on `D°` through the interior `Y_J^t°` of `Y_J^t`
  have hfJ : IsLocalHomeomorph jY := (HsJ.isOpenEmbedding_subtypeVal_interior _).isLocalHomeomorph
  have hνJ := hN.comp_of_finrank_eq (I₀ := EsJ) hfJ rfl
  -- `φJ : D° → j⁻¹ D` is the homeomorphism `interiorSliceHomeomorph`, written out pointwise so
  -- that the equations between the maps below, which keep every point, hold by `ext; rfl`
  let φJ : C(HsI.interior D, jY ⁻¹' D) :=
    ⟨fun y ↦ ⟨hN.interiorInclusion y, y.val.property⟩, by fun_prop⟩
  have hφJ : IsLocalHomeomorph φJ := (ContinuousMap.ext hN.interiorSliceHomeomorph_apply :
    hN.interiorSliceHomeomorph.toContinuousMap = φJ) ▸ hN.interiorSliceHomeomorph.isLocalHomeomorph
  rw [pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
    hN k hfJ hνJ _ hφJ hj rfl rfl]
  -- move the isomorphism of `Y_J^t` on the left past the twist and the identifications of inverse
  -- images, next to the comparison along `Y_J^t° → Y_J^t`, where both become the comparison along
  -- `Y_J^t° → X_J^reg`
  rw [regStratumIicOrientationIso_def J,
    ← Functor.map_comp_assoc (Sheaf.pullback (ModuleCat.{u} k) (ofHom jD)),
    ← Functor.map_comp (sheafCompose _ (𝕆 I J)),
    ← Functor.map_comp (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal D))),
    Sheaf.pullbackSheafComposeIso_hom_naturality_assoc,
    ← Functor.map_comp_assoc (sheafCompose _ (𝕆 I J)),
    Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
    Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc, ← Functor.map_comp_assoc,
    pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim J)) (hM J t)
      (isOpen_regStratumIic_diff_regStratumIio_of_dim_eq J hdim) hdJ]
  -- on the right, unfold the slice comparison of `C_IJ` and read `j^* ι^*` of it as its inverse
  -- image along `ι ∘ j`
  rw [regLocusSliceNormalOrientationIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  conv_rhs => simp only [Sheaf.pullback_map_pullback_map_eq_hom_app_comp (A := ModuleCat.{u} k)
    (f := ofHom jD) (g := ofHom ι) (h := ofHom (ι.comp jD)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  -- move the twist past `j^*` and `ι^*` at once, as a twist moved past `(ι ∘ j)^*`
  rw [← cancel_epi ((Sheaf.pullbackSheafComposeIso (𝕆 I J) (ofHom jD)).inv.app _),
    Iso.inv_hom_id_app_assoc]
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  simp only [Functor.comp_obj]
  rw [Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc]
  -- on the right, read the slice comparison of `C_IJ` on `D°` through `Y_J^t°`, charted on the
  -- model space of `X_J^reg`; `Y_J^t°` is open in `X_J^reg`
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))
      (HsJ.interior (σ.regStratumIic J t)) := (hM J t).interiorChartedSpace hdJ
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) (HsI.interior D) :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := ULift.{u} (EuclideanSpace ℝ (Fin (𝔡 t I).toNat))) _
      (by rw [hdI, Module.finrank_ulift_euclideanSpace_fin])
  have hf' : IsLocalHomeomorph jY' := (isOpenEmbedding_subtypeVal_comp_subtypeVal_interior (hM J t)
    (isOpen_regStratumIic_diff_regStratumIio_of_dim_eq J hdim)).isLocalHomeomorph
  have hν' := hN'.comp_of_finrank_eq (I₀ := EtJ) hf' rfl
  -- the preimages of `C_IJ` in `Y_J^t°` along `jY'` and of `D` along `jY` are the same set; `φ'`
  -- is `φJ` followed by the identification `φC` of the two
  let φC : jY' ⁻¹' 𝒜.regLocusSlice h ≃ₜ jY ⁻¹' D := .setCongr rfl
  let φ' : C(HsI.interior D, jY' ⁻¹' 𝒜.regLocusSlice h) := φC.symm.toContinuousMap.comp φJ
  have hφ' : IsLocalHomeomorph φ' := φC.symm.isLocalHomeomorph.comp hφJ
  have hg' : IsLocalHomeomorph (ι.comp jD) := (hf'.restrictPreimage _).comp hφ'
  let := hN'.chartedSpace
  have hs := (Iso.eq_comp_inv (orientationSheafPullbackIsoOfIsLocalHomeomorph k EtI HtI _ hg')).2
    (pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
      hN' k hf' hν' EtI hφ' hg' (by ext; rfl) rfl)
  conv_rhs => rw [hs]; simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  -- compare the slice isomorphisms of `Y_J^t°` for its two charted structures, along `φC`: the
  -- normal coordinates agree on the common preimage
  have hslice :=
    hνJ.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq k hν'
      (by finrank_tac) (by finrank_tac) (Homeomorph.refl _) φC (fun _ ↦ rfl)
      (ContinuousLinearEquiv.refl ℝ _) rfl
  rw [ContinuousLinearEquiv.toLinearEquiv_refl] at hslice
  -- on the left, split `φJ^*` as `φ'^* φC^*` and rewrite `φC^*` of the slice isomorphism of
  -- `Y_J^t°` by `hslice`
  rw [Sheaf.pullback_map_eq_inv_app_comp_pullback_map_pullback_map (A := ModuleCat.{u} k)
    (Z := TopCat.of (jY ⁻¹' D)) (f := ofHom φ') (g := ofHom φC.toContinuousMap) (h := ofHom φJ)
    (by ext; rfl), (Iso.eq_comp_inv _).2 hslice]
  -- the twist by the identity of `E_(J∖I)` is the identity
  have hbc : ((LinearEquiv.refl ℤ (orientationModule ((α : (J \ I : Finset A)) → E α))).baseChange
      ℤ k _ _).symm.toLinearMap = LinearMap.id := by ext x; simp
  simp only [LinearEquiv.orientationModuleEquiv_refl, hbc, ModuleCat.ofHom_id,
    MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp]
  -- on the left, merge the twist moved past `φJ` with the one moved past `φ'` and `φC`
  simp only [Functor.map_comp, Category.assoc]
  rw [Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc]
  -- the comparisons along `φJ` and along `φ'`, for the two charted structures of `D°` and of the
  -- preimage of `C_IJ` in `Y_J^t°`
  let := hνJ.chartedSpace
  let := hν'.chartedSpace
  rw [pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph k
    EtI EsI HtI HsI (by finrank_tac) (by interior_tac) φC φJ φ' hφJ hφ' (by ext; rfl)]
  -- on the left, the comparison of the two charted structures of `Y_J^t°` is the identity, up to
  -- the equality of their orientation sheaves
  rw [orientationSheafPullbackIsoOfFinrankEq_refl_hom k _ _ _ (by interior_tac)]
  -- on the left, move the equality of the two orientation sheaves of `Y_J^t°` forward, past the
  -- identifications of iterated pullbacks, where it meets its inverse and cancels
  have hn := fun {X₁ Y₁ Z₁ : TopCat.{u}} {f₁ : X₁ ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {h₁} (e : f₁ ≫ g₁ = h₁)
      {F₁ F₂} (φ : F₁ ⟶ F₂) ↦ ((CommSq.mk (Sheaf.pullbackCompIsoOfEq_inv_naturality
        (A := ModuleCat.{u} k) e φ)).map (sheafCompose (Opens.grothendieckTopology X₁) (𝕆 I J))).w
  rw [reassoc_of% hn (φ := eqToHom _), reassoc_of% hn (φ := (Sheaf.pullback _ _).map (eqToHom _)),
    ← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (𝕆 I J) (f := ofHom φ')
    ((Sheaf.pullback _ _).map ((Sheaf.pullback _ _).map (eqToHom _))),
    Sheaf.map_map_pullback_map_eqToHom_comp_pullbackCompIsoOfEq_assoc (sheafCompose _ (𝕆 I J))
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ')) (ofHom φC.toContinuousMap)
    (ofHom (ContinuousMap.subtypeVal (jY ⁻¹' D)))
    (ofHom (ContinuousMap.subtypeVal (jY' ⁻¹' 𝒜.regLocusSlice h)))]
  case hr => rw [Homeomorph.toContinuousMap_refl, TopCat.ofHom_id]
  -- on the right, move the last equality of orientation sheaves, between the two charted
  -- structures of `Y_I^t°`, past the comparison along `ψ°`
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))
      (HsI.interior (σ.regStratumIic I t)) := (hM I t).interiorChartedSpace hdI
  rw [pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq k
    EtI EsI EtI EsI (by finrank_tac) (by interior_tac) (by interior_tac)]
  -- on the right, the identifications of iterated pullbacks between the comparison along `ψ_IJ`
  -- and the one along `Y_I^t° → X_I^reg` are the identification around the square
  -- `ψ_IJ ∘ ι ∘ j = (Y_I^t° → X_I^reg) ∘ ψ°`
  have hpt : ∀ x, 𝒜.regLocusSliceFootprint h ((ι.comp jD) x) =
      ((ContinuousMap.subtypeVal (σ.regStratumIic I t)).comp jI) (ψo x) := fun x ↦ by
    apply Subtype.ext
    simp only [ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply, jI, ψo,
      hψ.coe_restrictModelWithCornersInterior_apply]
    exact congrArg Subtype.val (𝒜.coe_regLocusSliceInterFootprint_apply h hfp _).symm
  have hsq : ofHom (ι.comp jD) ≫ ofHom (𝒜.regLocusSliceFootprint h) =
      ofHom ψo ≫ ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic I t)).comp jI) := by
    ext x
    exact congrArg Subtype.val (hpt x)
  simp only [Iso.app_hom, Iso.app_inv]
  rw [TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_of_comm_assoc _ _ _ _ _ hsq]
  -- around that square, the comparisons along `ψ°` and `Y_I^t° → X_I^reg` are those along `ι ∘ j`
  -- and `ψ_IJ`, whose inverses precede them and cancel
  rw [← reassoc_of% (orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k HtI HtI _ _ _
    (𝒜.regLocusSliceFootprint h) ψo ((ContinuousMap.subtypeVal _).comp jI) hg'
    (𝒜.isLocalHomeomorph_regLocusSliceFootprint h) _ _ hpt),
    Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc]
  -- move the twist past `φ'^*` on both sides and cancel the common factors
  iterate 3 rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (𝕆 I J) (f := ofHom φ')]
  simp only [← Functor.map_comp_assoc (sheafCompose _ (𝕆 I J))]
  congr 2
  simp only [ofHom_comp, NatTrans.naturality_assoc, Functor.comp_map, NatTrans.naturality]
  -- what is left is a coherence of identifications of iterated pullbacks, followed by the
  -- comparison along `Y_J^t° → X_J^reg`, the last factor of both sides
  exact Sheaf.pullbackCompIsoOfEq_hom_app_chain_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ (by ext; rfl)
    (by ext; rfl) rfl rfl (by ext; rfl) _ _

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
