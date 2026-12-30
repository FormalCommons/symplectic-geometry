/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSetSliceTrans
import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineCurrying
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.ZeroSetTrans

/-!
# The composition law of the twisted orientation sheaves on `W_IK`, for `I ⊆ J ⊆ K`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. Write `Z_X` for the regular zeros of
`X_X^reg`, `W_IK ⊆ Z_K`, `W_JK ⊆ Z_K` and `W_IJ ⊆ Z_J` for the regular zeros of the slices,
`ψ_IJ : W_IJ → Z_I` for the footprint maps, and `𝓖_X` for the twist
`Hom(k ⊗ o(E_X), 𝓕_X)` of `𝓕_X = regZeroSetOrientationSheaf k X` on `Z_X`. For `I ⊆ J`,
`regZeroSetSliceOrientationIso` is an isomorphism `𝓖_J|_(W_IJ) ≅ ψ_IJ^* 𝓖_I`.

This file proves that these isomorphisms compose:
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceOrientationIso_trans_hom_eq`. With the
inclusion `j : W_IK → W_JK` and the restriction `q : W_IK → W_IJ` of `ψ_JK`
(`regZeroSetSliceFootprintRestrict`), the isomorphism for `I ⊆ K` is `j^*` of the one for
`J ⊆ K` followed by `q^*` of the one for `I ⊆ J`, once the iterated pullbacks are identified by
`TopCat.Sheaf.pullbackCompIsoOfEq`.

The proof unfolds the three isomorphisms (`regZeroSetSliceOrientationIso_def`), writes the slice
comparison on `W_IK` by its composition law
`regZeroSetSliceNormalOrientationIso_trans_hom_eq`, and matches the splittings of orientation
lines and the curryings by
`Representation.orientationSplittingKoszul_sheafCompose_comp_sheafComposeIhomTensorIso_hom_eq`.
What remains is moving the twists past the pullbacks along `j` and `q`, which is
`TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_trans` from
`SymplecticGeometry.Topology.Sheaves.Compose.ModuleCat`.

On stalks, the same law is
`TauCeti.ImplicitAtlasWithBoundary.stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom`:
the map of the isomorphism for `I ⊆ K` at a point `z` of `W_IK` is the map for `J ⊆ K` at `z`
followed by the map for `I ⊆ J` at `q z`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 4.1.1 (the orientation line of a real vector space) and 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`; this file serves its consistency with `ψ_IJ ψ_JK = ψ_IK` for `I ⊆ J ⊆ K`), and Definition
  A.6.2 (the orientation sheaf of a manifold).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed TopCat SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)

variable (k : Type w) [CommRing k]

/-- **The composition law of the twisted orientation sheaves on `W_IK`.** Let `I ⊆ J ⊆ K`,
`j : W_IK → W_JK` the inclusion, `q : W_IK → W_IJ` the restriction
`regZeroSetSliceFootprintRestrict` of the footprint map `ψ_JK`, and `𝓖_X` the twist by
`k ⊗ o(E_X)` of `regZeroSetOrientationSheaf k X`. The forward map of
`regZeroSetSliceOrientationIso` for `I ⊆ K` is the composite of

* the identification of the pullbacks of `𝓖_K` to `W_IK` along the inclusion and along `j`
  followed by the inclusion of `W_JK`;
* `j^*` of `regZeroSetSliceOrientationIso` for `J ⊆ K`;
* the identification `j^* ψ_JK^* 𝓖_J ≅ q^* 𝓖_J|_(W_IJ)`, through the pullback along `j ≫ ψ_JK`;
* `q^*` of `regZeroSetSliceOrientationIso` for `I ⊆ J`;
* the identification `q^* ψ_IJ^* 𝓖_I ≅ ψ_IK^* 𝓖_I` given by the cocycle `ψ_IJ ∘ q = ψ_IK`. -/
theorem regZeroSetSliceOrientationIso_trans_hom_eq :
    (𝒜.regZeroSetSliceOrientationIso k (hIJ.trans hJK)).hom =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))
          (g := ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))
          (h := ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK)))) rfl).inv.app
          (𝒜.regZeroSetTwistedOrientationSheaf k K) ≫
        (Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))).map
          (𝒜.regZeroSetSliceOrientationIso k hJK).hom ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))
          (g := ofHom (𝒜.regZeroSetSliceFootprint hJK)) rfl).hom.app
          (𝒜.regZeroSetTwistedOrientationSheaf k J) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))
          (g := ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
          (h := ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) ≫
            ofHom (𝒜.regZeroSetSliceFootprint hJK))
          (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm).inv.app
          (𝒜.regZeroSetTwistedOrientationSheaf k J) ≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))).map
          (𝒜.regZeroSetSliceOrientationIso k hIJ).hom ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK)).hom.app
          (𝒜.regZeroSetTwistedOrientationSheaf k I) := by
  have hN := 𝒜.regZeroSetSliceNormalOrientationIso_trans_hom_eq hIJ hJK k
  have hC :=
    Representation.orientationSplittingKoszul_sheafCompose_comp_sheafComposeIhomTensorIso_hom_eq
    ρ k (Opens.grothendieckTopology (TopCat.of (𝒜.regZeroSetSlice (hIJ.trans hJK)))) hIJ hJK
    ((Sheaf.pullback (ModuleCat.{w} k)
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))).obj
        (𝒜.regZeroSetOrientationSheaf k K))
  dsimp only at hN hC
  rw [regZeroSetSliceOrientationIso_hom, regZeroSetSliceOrientationIso_hom,
    regZeroSetSliceOrientationIso_hom, Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom]
  refine Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_trans
    (LK := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : K) → E α)))
    (LJ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α)))
    (LI := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))
    (Λ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ I)) → E α)))
    (Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α)))
    (Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α)))
    (ιK := ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
    (ιK' := ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))
    (ιJ := ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
    (ψ' := ofHom (𝒜.regZeroSetSliceFootprint hJK)) (ψ'' := ofHom (𝒜.regZeroSetSliceFootprint hIJ))
    (ψ := ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
    (j := ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))
    (q := ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))
    (TopCat.ofHom_inclusion_comp_ofHom_subtypeVal _)
    (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm
    (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK) _ _ _ _ _ _
    (MonoidalClosed.pre (ModuleCat.ofHom
        ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _
          _).symm.toLinearMap) ≫
      MonoidalClosed.pre (baseChangeOrientationModuleCrossIso k ((α : ↥(K \ J)) → E α)
        ((α : ↥(J \ I)) → E α)).hom) _ _ _ (hN.trans ?_) hC
  -- the composite law gives the precomposition and the twist by the cross identification as two
  -- steps, `hΦ` as one twist by their composite
  rw [sheafCompose_comp, NatTrans.comp_app, Category.assoc]

/-- **The composition law of the twisted orientation sheaves on `W_IK`, on stalks.** Let
`I ⊆ J ⊆ K`, `z` a point of `W_IK`, `j z` the same point of `W_JK` and `q z` its image in `W_IJ`
under the restriction of `ψ_JK`. Read through Tau Ceti's `TopCat.Sheaf.stalkPullbackIso` for the
inclusions of the slices and for the footprint maps, the map of `regZeroSetSliceOrientationIso` for
`I ⊆ K` on the stalks at `z` is the map for `J ⊆ K` on the stalks at `j z` followed by the map for
`I ⊆ J` on the stalks at `q z`, between the identifications of the stalks of `𝓖_J` at the equal
points `ψ_JK (j z)` and `q z` of `Z_J`, and of `𝓖_I` at the equal points `ψ_IJ (q z)` and
`ψ_IK z` of `Z_I`. This is `regZeroSetSliceOrientationIso_trans_hom_eq` on stalks. -/
-- The equations of points under `eqToHom` are pointwise lemmas, so that no map of a composite
-- appears in the statement or in its `_apply` form below.
theorem stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (z : TopCat.of (𝒜.regZeroSetSlice (hIJ.trans hJK))) :
    (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
        (𝒜.regZeroSetTwistedOrientationSheaf k K) z).hom ≫
      (Presheaf.stalkFunctor _ z).map (𝒜.regZeroSetSliceOrientationIso k (hIJ.trans hJK)).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
        (𝒜.regZeroSetTwistedOrientationSheaf k I) z).inv =
    (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))
        (𝒜.regZeroSetTwistedOrientationSheaf k K)
        (ofHom (ContinuousMap.inclusion
          (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z)).hom ≫
      (Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetSliceOrientationIso k hJK).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint hJK))
        (𝒜.regZeroSetTwistedOrientationSheaf k J)
        (ofHom (ContinuousMap.inclusion
          (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z)).inv ≫
      eqToHom (congrArg (Presheaf.stalk (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k J)))
        (Eq.symm (𝒜.coe_regZeroSetSliceFootprintRestrict_apply hIJ hJK z) :
          ofHom (𝒜.regZeroSetSliceFootprint hJK) (ofHom (ContinuousMap.inclusion
              (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z) =
            ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ))
              (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z))) ≫
      (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
        (𝒜.regZeroSetTwistedOrientationSheaf k J)
        (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)).hom ≫
      (Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetSliceOrientationIso k hIJ).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint hIJ))
        (𝒜.regZeroSetTwistedOrientationSheaf k I)
        (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)).inv ≫
      eqToHom (congrArg (Presheaf.stalk (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k I)))
        (𝒜.regZeroSetSliceFootprint_regZeroSetSliceFootprintRestrict hIJ hJK z)) := by
  rw [𝒜.regZeroSetSliceOrientationIso_trans_hom_eq hIJ hJK k]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  -- the pullback of `𝓖_K` along the inclusion of `W_IK` and along `j` followed by the inclusion
  -- of `W_JK` agree only up to unfolding, which `rw` does not see
  open Sheaf in
  erw [stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc]
  rw [← Sheaf.stalkPullbackIso_hom_naturality_assoc]
  have L :=
    Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
    (ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))
    (ofHom (𝒜.regZeroSetSliceFootprint hJK)) (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ))) rfl
    (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm
    (𝒜.regZeroSetTwistedOrientationSheaf k J) z
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at L
  simp only [← Category.assoc] at L
  rw [Iso.comp_inv_eq] at L
  simp only [Category.assoc] at L
  rw [Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_stalkPullbackIso_inv_of_comp_eq,
    Sheaf.stalkPullbackIso_inv_naturality_assoc, reassoc_of% L]
  simp only [Iso.hom_inv_id_assoc]
  exact (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans (Category.id_comp _)

/-- `stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom` followed by a further morphism
`h`. -/
-- Written out, not generated by `@[reassoc]`: the objects of the right side are spelled differently
-- from those of the left side, so the generated form keeps the right side as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom_assoc {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (z : TopCat.of (𝒜.regZeroSetSlice (hIJ.trans hJK)))
    {M : ModuleCat.{w} k} (h : _ ⟶ M) :
    (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
        (𝒜.regZeroSetTwistedOrientationSheaf k K) z).hom ≫
      (Presheaf.stalkFunctor _ z).map (𝒜.regZeroSetSliceOrientationIso k (hIJ.trans hJK)).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
        (𝒜.regZeroSetTwistedOrientationSheaf k I) z).inv ≫ h =
    (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))
        (𝒜.regZeroSetTwistedOrientationSheaf k K)
        (ofHom (ContinuousMap.inclusion
          (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z)).hom ≫
      (Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetSliceOrientationIso k hJK).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint hJK))
        (𝒜.regZeroSetTwistedOrientationSheaf k J)
        (ofHom (ContinuousMap.inclusion
          (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z)).inv ≫
      eqToHom (congrArg (Presheaf.stalk (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k J)))
        (Eq.symm (𝒜.coe_regZeroSetSliceFootprintRestrict_apply hIJ hJK z) :
          ofHom (𝒜.regZeroSetSliceFootprint hJK) (ofHom (ContinuousMap.inclusion
              (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z) =
            ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ))
              (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z))) ≫
      (Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
        (𝒜.regZeroSetTwistedOrientationSheaf k J)
        (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)).hom ≫
      (Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetSliceOrientationIso k hIJ).hom.hom ≫
      (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint hIJ))
        (𝒜.regZeroSetTwistedOrientationSheaf k I)
        (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)).inv ≫
      eqToHom (congrArg (Presheaf.stalk (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k I)))
        (𝒜.regZeroSetSliceFootprint_regZeroSetSliceFootprintRestrict hIJ hJK z)) ≫ h := by
  have e := eq_whisker (𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom k hIJ hJK z) h
  simp only [Category.assoc] at e
  exact e

/-- `stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom` applied to an element `x` of the
stalk of `𝓖_K` at `z`. -/
-- Written out, not generated by `@[elementwise]`: for the reason given for the `_assoc` form, the
-- generated form keeps the right side as a composite applied to `x`.
theorem stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom_apply {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (z : TopCat.of (𝒜.regZeroSetSlice (hIJ.trans hJK)))
    (x : (𝒜.regZeroSetTwistedOrientationSheaf k K).presheaf.stalk
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))) z)) :
    (Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
        (𝒜.regZeroSetTwistedOrientationSheaf k I) z).inv
      ((Presheaf.stalkFunctor _ z).map (𝒜.regZeroSetSliceOrientationIso k (hIJ.trans hJK)).hom.hom
        ((Sheaf.stalkPullbackIso _
          (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
          (𝒜.regZeroSetTwistedOrientationSheaf k K) z).hom x)) =
    eqToHom (congrArg (Presheaf.stalk (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k I)))
            (𝒜.regZeroSetSliceFootprint_regZeroSetSliceFootprintRestrict hIJ hJK z))
      ((Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint hIJ))
          (𝒜.regZeroSetTwistedOrientationSheaf k I)
          (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)).inv
        ((Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetSliceOrientationIso k hIJ).hom.hom
          ((Sheaf.stalkPullbackIso _ (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
              (𝒜.regZeroSetTwistedOrientationSheaf k J)
              (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)).hom
            (eqToHom (congrArg
                  (Presheaf.stalk (Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k J)))
                  (Eq.symm (𝒜.coe_regZeroSetSliceFootprintRestrict_apply hIJ hJK z) :
                    ofHom (𝒜.regZeroSetSliceFootprint hJK) (ofHom (ContinuousMap.inclusion
                        (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z) =
                      ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ))
                        (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z)))
              ((Sheaf.stalkPullbackIso _ (ofHom (𝒜.regZeroSetSliceFootprint hJK))
                  (𝒜.regZeroSetTwistedOrientationSheaf k J)
                  (ofHom (ContinuousMap.inclusion
                    (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z)).inv
                ((Presheaf.stalkFunctor _ _).map (𝒜.regZeroSetSliceOrientationIso k hJK).hom.hom
                  ((Sheaf.stalkPullbackIso _
                      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hJK)))
                      (𝒜.regZeroSetTwistedOrientationSheaf k K)
                      (ofHom (ContinuousMap.inclusion
                        (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z)).hom x))))))) := by
  have e := ConcreteCategory.congr_hom
    (𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom k hIJ hJK z) x
  simp only [ConcreteCategory.comp_apply] at e
  exact e

end TauCeti.ImplicitAtlasWithBoundary

end
