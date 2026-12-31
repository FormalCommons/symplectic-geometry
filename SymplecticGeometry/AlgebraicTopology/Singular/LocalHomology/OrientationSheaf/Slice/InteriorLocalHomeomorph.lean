/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# Slice comparisons along a map that is a local homeomorphism on the manifold interior

Let `Y` and `Y'` be Hausdorff spaces charted with corners on models `I_Y`, `I_Y'`, and `Z`, `Z'`
Hausdorff spaces charted with corners on models `I_Z`, `I_Z'` of the same dimensions. Let
`f : Y → Z` and `f' : Y' → Z'` be continuous maps whose restrictions to the manifold interiors
`Y°`, `Y'°` are local homeomorphisms, and let `θ : f^* o_Z ⟶ o_Y`, `θ' : f'^* o_(Z') ⟶ o_(Y')` be
morphisms of orientation sheaves that agree on `Y°`, `Y'°` with the comparisons along `f ∘ j`,
`f' ∘ j'` (`orientationSheafPullbackIsoOfIsLocalHomeomorph`), for some charts of `Y°` and `Y'°` on
the model spaces of `Z` and `Z'`. Let `ν : Z → F` be a normal coordinate of a slice `C ⊆ Z` with
a footprint map `ψ_C : C → Z'`, let `ν ∘ f` be a normal coordinate of `D = f⁻¹(C)` with a
footprint map `ψ : D → Y'`, and let `f' ∘ ψ = ψ_C ∘ ι` for the restriction `ι : D → C` of `f`.

* `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph`:
  the slice comparison of `D`, after the twist of `θ`, is the slice comparison of `C` pulled back
  along `ι`, followed by `θ'` pulled back along `ψ`, with the identifications of iterated inverse
  images that make the composites typecheck. There is no sign.
* `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_comm_of_homeomorph`: the
  same for homeomorphisms `f`, `f'`, with the orientation sheaves, the maps `f`, `f'`, the slice
  `D = f⁻¹(C)` and its normal coordinate `ν ∘ f` given only up to equality, and the restriction
  of `f` to `D` given as any map `a : D → C` that makes the two squares commute.

For example, among the implicit atlases of `SymplecticGeometry/Topology/ImplicitAtlas/CellLike/`,
`sliceNormalOrientationIso_regStratumIicOrientationIso` (`CellLike/SliceTopStratum.lean`) is this
lemma for the inclusion `f` of a closed stratum of full dimension in the regular locus, and
`sliceNormalOrientationIso_restrictMap` (`CellLike/SliceRestrictMap.lean`) is this lemma for the
inclusion of a closed stratum in the boundary of a closed stratum one dimension up.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, conditions 2 and 3).
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat TensorProduct Manifold Module TauCeti

universe u

namespace SymplecticGeometry.IsNormalCoordinate

variable (k : Type u) [CommRing k]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {EY : Type u} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace HY Y]
  {EY' : Type u} [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] [FiniteDimensional ℝ EY']
  {HY' : Type*} [TopologicalSpace HY'] {IY' : ModelWithCorners ℝ EY' HY'}
  {Y' : Type u} [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace HY' Y']
  {EZ : Type u} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ChartedSpace HZ Z]
  {EZ' : Type u} [NormedAddCommGroup EZ'] [NormedSpace ℝ EZ'] [FiniteDimensional ℝ EZ']
  {HZ' : Type*} [TopologicalSpace HZ'] {IZ' : ModelWithCorners ℝ EZ' HZ'}
  {Z' : Type u} [TopologicalSpace Z'] [T2Space Z'] [ChartedSpace HZ' Z']

/-- The twist by `k ⊗ o_F`. -/
local notation "𝕆" => ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))

/-- Proves `I.interior M = I'.interior M` for two models of a manifold without boundary: both
interiors are all of `M`. -/
local macro "interior_tac" : tactic =>
  `(tactic| exact ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)

/-- **The slice comparisons commute with comparison maps of orientation sheaves that are local
homeomorphisms on the manifold interiors.** Let `f : Y → Z`, `f' : Y' → Z'` be continuous maps
whose restrictions to the manifold interiors are local homeomorphisms, with
`dim Z = dim Y` and `dim Z' = dim Y'`, and let `θ : f^* o_Z ⟶ o_Y`, `θ' : f'^* o_(Z') ⟶ o_(Y')`
agree on the manifold interiors with the comparisons along the local homeomorphisms
`f ∘ j : Y° → Z` and `f' ∘ j' : Y'° → Z'`, for charts `cY`, `cY'` of `Y°` and `Y'°` on the model
spaces of `Z` and `Z'`, up to the equality of the orientation sheaves of `Y°` and `Y'°` for these
charts and the charts of `Y` and `Y'`. Let `ν` be a normal coordinate of `C ⊆ Z` and `ν ∘ f`
one of `D = f⁻¹(C)`, with footprint maps `ψ_C : C → Z'` and `ψ : D → Y'` that are local
homeomorphisms and satisfy `f' ∘ ψ = ψ_C ∘ ι` for the restriction `ι : D → C` of `f`. Write
`L = k ⊗ o_F`. Two morphisms of sheaves of `k`-modules on `D`, from
`Hom(L, i_D^* f^* o_Z)` to `ψ^* o_(Y')`, agree:

* the twist of the inverse image of `θ` along the inclusion `i_D : D → Y`, followed by the slice
  isomorphism of `D` and the inverse of the comparison along `ψ`;
* the inverse image along `ι` of the slice isomorphism of `C` followed by the inverse of the
  comparison along `ψ_C`, then the inverse image of `θ'` along `ψ`, with the identifications of
  inverse images along equal composites (`TopCat.Sheaf.pullbackCompIsoOfEq`) and of the twist
  moved past `ι^*` (`TopCat.Sheaf.pullbackSheafComposeIso`) that make the composites typecheck.

There is no sign. -/
theorem sliceOrientationSheafIso_comm_of_isLocalHomeomorph
    (hEY : finrank ℝ EZ = finrank ℝ EY) (hEY' : finrank ℝ EZ' = finrank ℝ EY')
    (f : C(Y, Z)) (hf : IsLocalHomeomorph (f.comp (ContinuousMap.subtypeVal (IY.interior Y))))
    (f' : C(Y', Z'))
    (hf' : IsLocalHomeomorph (f'.comp (ContinuousMap.subtypeVal (IY'.interior Y'))))
    (θ : (Sheaf.pullback (ModuleCat.{u} k) (ofHom f)).obj (orientationSheaf k Z IZ) ⟶
      orientationSheaf k Y IY)
    (θ' : (Sheaf.pullback (ModuleCat.{u} k) (ofHom f')).obj (orientationSheaf k Z' IZ') ⟶
      orientationSheaf k Y' IY')
    (cY : ChartedSpace EZ (IY.interior Y)) (cY' : ChartedSpace EZ' (IY'.interior Y'))
    (hθ : letI := cY
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal (IY.interior Y)))).map
          θ ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EY) IY (ContinuousMap.subtypeVal _)
          (IY.isOpenEmbedding_subtypeVal_interior Y).isLocalHomeomorph).hom =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.subtypeVal (IY.interior Y))) (g := ofHom f)
          (h := ofHom (f.comp (ContinuousMap.subtypeVal (IY.interior Y)))) rfl).hom.app
          (orientationSheaf k Z IZ) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EZ) IZ _ hf).hom ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, EZ) 𝓘(ℝ, EY) hEY
          (by interior_tac)))
    (hθ' : letI := cY'
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal (IY'.interior Y')))).map
          θ' ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EY') IY'
          (ContinuousMap.subtypeVal _)
          (IY'.isOpenEmbedding_subtypeVal_interior Y').isLocalHomeomorph).hom =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.subtypeVal (IY'.interior Y'))) (g := ofHom f')
          (h := ofHom (f'.comp (ContinuousMap.subtypeVal (IY'.interior Y')))) rfl).hom.app
          (orientationSheaf k Z' IZ') ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EZ') IZ' _ hf').hom ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, EZ') 𝓘(ℝ, EY') hEY'
          (by interior_tac)))
    {ν : Z → F} {C : Set Z} (hN' : IsNormalCoordinate IZ IZ' ν C)
    (hN : IsNormalCoordinate IY IY' (ν ∘ f) (f ⁻¹' C))
    (ψC : C(C, Z')) (hψC : IsLocalHomeomorph ψC) (ψ : C(f ⁻¹' C, Y')) (hψ : IsLocalHomeomorph ψ)
    (hsq : ∀ x, f' (ψ x) = ψC (f.restrictPreimage C x)) :
    letI := hN'.chartedSpace
    letI := hN.chartedSpace
    (sheafCompose _ 𝕆).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)))).map θ) ≫
      (hN.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k IY' IY' ψ hψ).inv =
    (sheafCompose _ 𝕆).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.subtypeVal (f ⁻¹' C))) (g := ofHom f) rfl).hom.app _ ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom (f.restrictPreimage C))
          (g := ofHom (ContinuousMap.subtypeVal C)) (by ext; rfl)).inv.app _) ≫
      (Sheaf.pullbackSheafComposeIso 𝕆 (ofHom (f.restrictPreimage C))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (f.restrictPreimage C))).map
        ((hN'.sliceOrientationSheafIso k).hom ≫
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k IZ' IZ' ψC hψC).inv) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom (f.restrictPreimage C))
        (g := ofHom ψC) (h := ofHom ψ ≫ ofHom f') (by ext x; exact (hsq x).symm)).hom.app _ ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom ψ) (g := ofHom f') rfl).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ψ)).map θ' := by
  let := hN'.chartedSpace
  let := hN.chartedSpace
  -- each move of the twist past an inverse image needs this instance on another space; stated once
  -- for all spaces, it is not searched for again (it is a `Prop`, so the terms do not change)
  have : ∀ (W : TopCat.{u}) (z : W), Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds z)ᵒᵖ
      𝕆 := fun _ _ ↦ inferInstance
  let D := f ⁻¹' C
  let ι := f.restrictPreimage C
  let jD := ContinuousMap.subtypeVal (IY'.interior D)
  let jY := ContinuousMap.subtypeVal (IY.interior Y)
  let jY' := f.comp jY
  let jI := ContinuousMap.subtypeVal (IY'.interior Y')
  -- pass to the manifold interior `D°` of `D`, after the comparison along `ψ`
  let ψo := hψ.restrictModelWithCornersInterior IY' IY' rfl
  rw [← Iso.cancel_iso_hom_right _ _
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k IY' IY' ψ hψ)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine orientationSheaf_hom_ext_of_pullback_map k _ _ (ofHom jD) (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) ?_
  have hj : IsLocalHomeomorph jD := (IY'.isOpenEmbedding_subtypeVal_interior D).isLocalHomeomorph
  -- follow both sides by the comparison of orientation sheaves along `j : D° → D`
  rw [← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EY') _ _ hj).hom]
  -- on the right, the comparison along `ψ ∘ j` factors through the interior of `Y'`
  simp only [Functor.map_comp, Category.assoc]
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k _ _ 𝓘(ℝ, EY') 𝓘(ℝ, EY')
    (ContinuousMap.subtypeVal _) _ ψo jI hj hψ
    (hψ.isLocalHomeomorph_restrictModelWithCornersInterior _ _ rfl)
    (IY'.isOpenEmbedding_subtypeVal_interior _).isLocalHomeomorph (fun _ ↦ rfl)]
  -- move the identification of inverse images along `ψ ∘ j = j' ∘ ψ°` before `θ'`
  have hnat := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) (f := ofHom jD) (g := ofHom ψ)
    (f' := ofHom ψo) (g' := ofHom jI) (by ext; rfl)).hom.naturality
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat]
  -- on the interior of `Y'`, `θ'` is the comparison along `f' ∘ j'`
  have hres := congrArg (Sheaf.pullback (ModuleCat.{u} k) (ofHom ψo)).map hθ'
  simp only [Functor.map_comp] at hres
  rw [reassoc_of% hres]
  -- on the left, read the slice comparison of `D` on `D°` through the interior `Y°` of `Y`
  have hfJ : IsLocalHomeomorph jY := (IY.isOpenEmbedding_subtypeVal_interior _).isLocalHomeomorph
  have hνJ := hN.comp_of_finrank_eq (I₀ := 𝓘(ℝ, EY)) hfJ rfl
  -- `φJ : D° → j⁻¹ D` is the homeomorphism `interiorSliceHomeomorph`, written out pointwise so
  -- that the equations between the maps below, which keep every point, hold by `ext; rfl`
  let φJ : C(IY'.interior D, jY ⁻¹' D) :=
    ⟨fun y ↦ ⟨hN.interiorInclusion y, y.val.property⟩, by fun_prop⟩
  have hφJ : IsLocalHomeomorph φJ := (ContinuousMap.ext hN.interiorSliceHomeomorph_apply :
    hN.interiorSliceHomeomorph.toContinuousMap = φJ) ▸ hN.interiorSliceHomeomorph.isLocalHomeomorph
  rw [pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
    hN k hfJ hνJ _ hφJ hj rfl rfl]
  -- move `θ` on the left past the twist and the identifications of inverse images, next to the
  -- comparison along `j_Y : Y° → Y`, where both become the comparison along `f ∘ j_Y`
  rw [Sheaf.pullbackSheafComposeIso_hom_naturality_assoc,
    ← Functor.map_comp_assoc (sheafCompose _ 𝕆),
    Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
    Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc, ← Functor.map_comp_assoc, hθ]
  -- on the right, read `j^* ι^*` of the slice comparison of `C` as its inverse image along `ι ∘ j`
  conv_rhs => simp only [Sheaf.pullback_map_pullback_map_eq_hom_app_comp (A := ModuleCat.{u} k)
    (f := ofHom jD) (g := ofHom ι) (h := ofHom (ι.comp jD)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  -- move the twist past `j^*` and `ι^*` at once, as a twist moved past `(ι ∘ j)^*`
  rw [← cancel_epi ((Sheaf.pullbackSheafComposeIso 𝕆 (ofHom jD)).inv.app _),
    Iso.inv_hom_id_app_assoc]
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  simp only [Functor.comp_obj]
  rw [Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc]
  -- on the right, read the slice comparison of `C` on `D°` through `Y°`, charted on the model
  -- space of `Z`
  let := cY
  let : ChartedSpace EZ' (IY'.interior D) :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EY') _ hEY'.symm
  have hν' := hN'.comp_of_finrank_eq (I₀ := 𝓘(ℝ, EZ)) hf rfl
  -- the preimages of `C` in `Y°` along `f ∘ j_Y` and of `D` along `j_Y` are the same set; `φ'`
  -- is `φJ` followed by the identification `φC` of the two
  let φC : jY' ⁻¹' C ≃ₜ jY ⁻¹' D := .setCongr rfl
  let φ' : C(IY'.interior D, jY' ⁻¹' C) := φC.symm.toContinuousMap.comp φJ
  have hφ' : IsLocalHomeomorph φ' := φC.symm.isLocalHomeomorph.comp hφJ
  have hg' : IsLocalHomeomorph (ι.comp jD) := (hf.restrictPreimage _).comp hφ'
  have hs := (Iso.eq_comp_inv
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EZ') IZ' _ hg')).2
    (pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
      hN' k hf hν' 𝓘(ℝ, EZ') hφ' hg' (by ext; rfl) rfl)
  conv_rhs => rw [hs]; simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  -- compare the slice isomorphisms of `Y°` for its two charted structures, along `φC`: the
  -- normal coordinates agree on the common preimage
  have hslice :=
    hνJ.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq k hν'
      hEY hEY' (Homeomorph.refl _) φC (fun _ ↦ rfl) (ContinuousLinearEquiv.refl ℝ _) rfl
  rw [ContinuousLinearEquiv.toLinearEquiv_refl] at hslice
  -- on the left, split `φJ^*` as `φ'^* φC^*` and rewrite `φC^*` of the slice isomorphism of `Y°`
  -- by `hslice`
  rw [Sheaf.pullback_map_eq_inv_app_comp_pullback_map_pullback_map (A := ModuleCat.{u} k)
    (Z := TopCat.of (jY ⁻¹' D)) (f := ofHom φ') (g := ofHom φC.toContinuousMap) (h := ofHom φJ)
    (by ext; rfl), (Iso.eq_comp_inv _).2 hslice]
  -- the twist by the identity of `F` is the identity
  simp only [LinearEquiv.orientationModuleEquiv_refl, LinearEquiv.baseChange_refl,
    LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, ModuleCat.ofHom_id, MonoidalClosed.pre_id,
    sheafCompose_id, NatTrans.id_app, Category.id_comp]
  -- on the left, merge the twist moved past `φJ` with the one moved past `φ'` and `φC`
  simp only [Functor.map_comp, Category.assoc]
  rw [Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc]
  -- the comparisons along `φJ` and along `φ'`, for the two charted structures of `D°` and of the
  -- preimage of `C` in `Y°`
  let := hνJ.chartedSpace
  let := hν'.chartedSpace
  rw [pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph k
    𝓘(ℝ, EZ') 𝓘(ℝ, EY') IZ' IY' hEY' (by interior_tac) φC φJ φ' hφJ hφ' (by ext; rfl)]
  -- on the left, the comparison of the two charted structures of `Y°` is the identity, up to the
  -- equality of their orientation sheaves
  rw [orientationSheafPullbackIsoOfFinrankEq_refl_hom k _ _ _ (by interior_tac)]
  -- on the left, move the equality of the two orientation sheaves of `Y°` forward, past the
  -- identifications of iterated pullbacks, where it meets its inverse and cancels
  rw [Sheaf.map_pullbackCompIsoOfEq_inv_naturality_assoc (sheafCompose _ 𝕆) _ (eqToHom _),
    Sheaf.map_pullbackCompIsoOfEq_inv_naturality_assoc (sheafCompose _ 𝕆) _
      ((Sheaf.pullback _ _).map (eqToHom _)),
    ← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc 𝕆 (f := ofHom φ')
    ((Sheaf.pullback _ _).map ((Sheaf.pullback _ _).map (eqToHom _))),
    Sheaf.map_map_pullback_map_eqToHom_comp_pullbackCompIsoOfEq_assoc (sheafCompose _ 𝕆)
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ')) (ofHom φC.toContinuousMap)
    (ofHom (ContinuousMap.subtypeVal (jY ⁻¹' D)))
    (ofHom (ContinuousMap.subtypeVal (jY' ⁻¹' C)))]
  case hr => rw [Homeomorph.toContinuousMap_refl, TopCat.ofHom_id]
  -- on the right, move the last equality of orientation sheaves, between the two charted
  -- structures of `Y'°`, past the comparison along `ψ°`
  let := cY'
  rw [pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq k
    𝓘(ℝ, EZ') 𝓘(ℝ, EY') 𝓘(ℝ, EZ') 𝓘(ℝ, EY') hEY' (by interior_tac) (by interior_tac)]
  -- on the right, the identifications of iterated pullbacks between the comparison along `ψ_C`
  -- and the one along `f' ∘ j'` are the identification around the square
  -- `ψ_C ∘ ι ∘ j = f' ∘ j' ∘ ψ°`
  have hpt : ∀ x, ψC ((ι.comp jD) x) = (f'.comp jI) (ψo x) := fun x ↦ (hsq (jD x)).symm
  have hsq' : ofHom (ι.comp jD) ≫ ofHom ψC = ofHom ψo ≫ ofHom (f'.comp jI) := by
    ext x
    exact congrArg id (hpt x)
  rw [TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_of_comm_assoc _ _ _ _ _ hsq']
  -- around that square, the comparisons along `ψ°` and `f' ∘ j'` are those along `ι ∘ j` and
  -- `ψ_C`, whose inverses precede them and cancel
  rw [← reassoc_of% (orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k IZ' IZ' _ _ _
    ψC ψo (f'.comp jI) hg' hψC _ _ hpt), Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc]
  -- move the twist past `φ'^*` on both sides and cancel the common factors
  iterate 3 rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc 𝕆 (f := ofHom φ')]
  simp only [← Functor.map_comp_assoc (sheafCompose _ 𝕆)]
  congr 2
  simp only [ofHom_comp, NatTrans.naturality_assoc, Functor.comp_map, NatTrans.naturality]
  -- what is left is a coherence of identifications of iterated pullbacks, followed by the
  -- comparison along `f ∘ j_Y`, the last factor of both sides
  exact Sheaf.pullbackCompIsoOfEq_hom_app_chain_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ (by ext; rfl)
    (by ext; rfl) rfl rfl (by ext; rfl) _ _

/-- **The slice comparisons commute with transports of orientation sheaves along
homeomorphisms.** Let `f : Y ≃ₜ Z`, `f' : Y' ≃ₜ Z'` be homeomorphisms, with `dim Z = dim Y` and
`dim Z' = dim Y'`, and let `θ : f^* o_Z ⟶ o_Y`, `θ' : f'^* o_(Z') ⟶ o_(Y')` agree on the manifold
interiors with the comparisons along `f ∘ j` and `f' ∘ j'`, as in
`sliceOrientationSheafIso_comm_of_isLocalHomeomorph`. Let `ν` be a normal coordinate of `C ⊆ Z`,
and `ν'` one of `D ⊆ Y`, where `D = f⁻¹(C)` and `ν' = ν ∘ f`, with footprint maps `ψ_C : C → Z'`
and `ψ : D → Y'` that are local homeomorphisms, and let `a : D → C` satisfy
`i_D ≫ f = a ≫ i_C` and `ψ ≫ f' = a ≫ ψ_C`. Then the twist of `i_D^* θ` followed by the slice
comparison of `D` agrees with the identification `i_D^* f^* ≅ a^* i_C^*` of the first square,
`a^*` of the slice comparison of `C`, the identification `a^* ψ_C^* ≅ ψ^* f'^*` of the second
square, and `ψ^* θ'`. There is no sign.

The orientation sheaves `O`, the maps `p`, `p'` of `TopCat` equal to `f` and `f'`, the slice `D`
and the normal coordinate `ν'` are given only up to the equalities `hOZ`, …, `hD`, which appear in
the statement as `eqToHom`; so the lemma applies where these objects are only propositionally
equal to the preimage, the composite and the orientation sheaves, as for the slices of a
stratification and of its boundary stratification. -/
theorem sliceOrientationSheafIso_comm_of_homeomorph
    (hEY : finrank ℝ EZ = finrank ℝ EY) (hEY' : finrank ℝ EZ' = finrank ℝ EY')
    (f : Y ≃ₜ Z) (f' : Y' ≃ₜ Z')
    (p : of Y ⟶ of Z) (hp : p = ofHom f.toContinuousMap)
    (p' : of Y' ⟶ of Z') (hp' : p' = ofHom f'.toContinuousMap)
    (OZ : (of Z).Sheaf (ModuleCat.{u} k)) (hOZ : OZ = orientationSheaf k Z IZ)
    (OY : (of Y).Sheaf (ModuleCat.{u} k)) (hOY : OY = orientationSheaf k Y IY)
    (OZ' : (of Z').Sheaf (ModuleCat.{u} k)) (hOZ' : OZ' = orientationSheaf k Z' IZ')
    (OY' : (of Y').Sheaf (ModuleCat.{u} k)) (hOY' : OY' = orientationSheaf k Y' IY')
    (θ : (Sheaf.pullback (ModuleCat.{u} k) p).obj OZ ⟶ OY)
    (θ' : (Sheaf.pullback (ModuleCat.{u} k) p').obj OZ' ⟶ OY')
    (cY : ChartedSpace EZ (IY.interior Y)) (cY' : ChartedSpace EZ' (IY'.interior Y'))
    (hθ : letI := cY
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal (IY.interior Y)))).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom f.toContinuousMap)).map (eqToHom hOZ.symm) ≫
            eqToHom (congrArg (fun g ↦ (Sheaf.pullback (ModuleCat.{u} k) g).obj OZ) hp.symm) ≫
            θ ≫ eqToHom hOY) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EY) IY (ContinuousMap.subtypeVal _)
          (IY.isOpenEmbedding_subtypeVal_interior Y).isLocalHomeomorph).hom =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.subtypeVal (IY.interior Y))) (g := ofHom f.toContinuousMap)
          (h := ofHom (f.toContinuousMap.comp (ContinuousMap.subtypeVal (IY.interior Y))))
          rfl).hom.app (orientationSheaf k Z IZ) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EZ) IZ _
          (f.isLocalHomeomorph.comp
            (IY.isOpenEmbedding_subtypeVal_interior Y).isLocalHomeomorph)).hom ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, EZ) 𝓘(ℝ, EY) hEY
          (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)))
    (hθ' : letI := cY'
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal (IY'.interior Y')))).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom f'.toContinuousMap)).map
              (eqToHom hOZ'.symm) ≫
            eqToHom (congrArg (fun g ↦ (Sheaf.pullback (ModuleCat.{u} k) g).obj OZ') hp'.symm) ≫
            θ' ≫ eqToHom hOY') ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EY') IY'
          (ContinuousMap.subtypeVal _)
          (IY'.isOpenEmbedding_subtypeVal_interior Y').isLocalHomeomorph).hom =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.subtypeVal (IY'.interior Y')))
          (g := ofHom f'.toContinuousMap)
          (h := ofHom (f'.toContinuousMap.comp (ContinuousMap.subtypeVal (IY'.interior Y'))))
          rfl).hom.app (orientationSheaf k Z' IZ') ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, EZ') IZ' _
          (f'.isLocalHomeomorph.comp
            (IY'.isOpenEmbedding_subtypeVal_interior Y').isLocalHomeomorph)).hom ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, EZ') 𝓘(ℝ, EY') hEY'
          (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)))
    {ν : Z → F} {C : Set Z} (hN' : IsNormalCoordinate IZ IZ' ν C)
    {ν' : Y → F} (hν' : ν' = ν ∘ f) {D : Set Y} (hD : D = f.toContinuousMap ⁻¹' C)
    (hN : IsNormalCoordinate IY IY' ν' D)
    (ψC : C(C, Z')) (hψC : IsLocalHomeomorph ψC) (ψ : C(D, Y')) (hψ : IsLocalHomeomorph ψ)
    (a : of D ⟶ of C)
    (hsqJ : ofHom (ContinuousMap.subtypeVal D) ≫ p = a ≫ ofHom (ContinuousMap.subtypeVal C))
    (hsqI : ofHom ψ ≫ p' = a ≫ ofHom ψC) :
    letI := hN'.chartedSpace
    letI := hN.chartedSpace
    (sheafCompose _ 𝕆).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal D))).map θ) ≫
      ((sheafCompose _ 𝕆).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal D))).map
          (eqToHom hOY)) ≫
      (hN.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k IY' IY' ψ hψ).inv ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ψ)).map (eqToHom hOY'.symm)) =
    (sheafCompose _ 𝕆).map ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) hsqJ).hom.app OZ) ≫
      (Sheaf.pullbackSheafComposeIso 𝕆 a).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) a).map
        ((sheafCompose _ 𝕆).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal C))).map
            (eqToHom hOZ)) ≫
        (hN'.sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k IZ' IZ' ψC hψC).inv ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom ψC)).map (eqToHom hOZ'.symm)) ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) hsqI).inv.app OZ' ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ψ)).map θ' := by
  subst hOZ hOY hOZ' hOY' hp hp' hν' hD
  obtain rfl : a = ofHom (f.toContinuousMap.restrictPreimage C) := by
    ext y
    exact (ConcreteCategory.congr_hom hsqJ y).symm
  have key := sliceOrientationSheafIso_comm_of_isLocalHomeomorph k hEY hEY'
    f.toContinuousMap _ f'.toContinuousMap _ _ _ cY cY' hθ hθ' hN' hN ψC hψC ψ hψ
    (fun x ↦ ConcreteCategory.congr_hom hsqI x)
  -- write both squares the other way round, as `key` has them
  have eJ := congrArg Iso.hom
    (Sheaf.pullbackCompIsoOfComm_symm_app hsqJ.symm (orientationSheaf k Z IZ))
  have eI := congrArg Iso.hom
    (Sheaf.pullbackCompIsoOfComm_symm_app hsqI (orientationSheaf k Z' IZ'))
  rw [Iso.app_hom, Iso.symm_hom, Iso.app_hom] at eJ eI
  rw [← eJ, eI, Sheaf.pullbackCompIsoOfComm_hom_app, Sheaf.pullbackCompIsoOfComm_inv_app]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Functor.map_comp, Category.assoc] at key ⊢
  exact key

end SymplecticGeometry.IsNormalCoordinate

end
