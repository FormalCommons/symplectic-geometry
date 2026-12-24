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
What remains is moving the twists past the pullbacks along `j` and `q`, by the coherence lemmas
of `TopCat.Sheaf.pullbackSheafComposeIso` in `SymplecticGeometry.Topology.Sheaves.Compose`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034,
  Definitions 4.1.1–4.1.3 (the implicit atlas, its slices and the orientation sheaf) and
  Definition A.6.2 (the orientation sheaf).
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

/-- The coherence behind `regZeroSetSliceOrientationIso_trans_hom_eq`, with the spaces, maps,
sheaves, lines and natural transformations made variables, so that every composite is well typed
without unfolding. For maps `ιK : W ⟶ ZK`, `ιK' : W' ⟶ ZK`, `ιJ : W'' ⟶ ZJ`, `ψ' : W' ⟶ ZJ`,
`ψ'' : W'' ⟶ ZI`, `ψ : W ⟶ ZI`, `j : W ⟶ W'` and `q : W ⟶ W''` with `j ≫ ιK' = ιK`,
`q ≫ ιJ = j ≫ ψ'` and `q ≫ ψ'' = ψ`, the composite
`ιK^* Hom(LK, FK) ≅ Hom(LI, ψ^* FI)` of the twist moved past `ιK^*`, the transformation `σIK`,
the currying, `Hom(LI, ΦIK)` and the twist moved back past `ψ^*` is the composite of the same
shape along `ιK'`, `ψ'`, pulled back by `j`, followed by the one along `ιJ`, `ψ''`, pulled back
by `q`, provided that `ΦIK` is assembled from `ΦJK` and `ΦIJ` through `κ` (`hΦ`), and that `σIK`
and `κ` followed by the curryings agree with `σJK` and `σIJ` followed by the curryings (`hσ`). -/
private theorem pullbackSheafComposeIso_sheafComposeIhomTensorIso_trans_aux
    {LK LJ LI Λ Λ₁ Λ₂ : ModuleCat.{w} k} [Limits.PreservesFilteredColimits (ihom LK)]
    [Limits.PreservesFilteredColimits (ihom LJ)] [Limits.PreservesFilteredColimits (ihom LI)]
    [Limits.PreservesFilteredColimits (ihom Λ₁)] [Limits.PreservesFilteredColimits (ihom Λ₂)]
    {W W' W'' ZK ZJ ZI : TopCat.{w}} {ιK : W ⟶ ZK} {ιK' : W' ⟶ ZK} {ιJ : W'' ⟶ ZJ}
    {ψ' : W' ⟶ ZJ} {ψ'' : W'' ⟶ ZI} {ψ : W ⟶ ZI} {j : W ⟶ W'} {q : W ⟶ W''}
    (ej : j ≫ ιK' = ιK) (eq : q ≫ ιJ = j ≫ ψ') (eψ : q ≫ ψ'' = ψ)
    (FK : ZK.Sheaf (ModuleCat.{w} k)) (FJ : ZJ.Sheaf (ModuleCat.{w} k))
    (FI : ZI.Sheaf (ModuleCat.{w} k))
    (σIK : ihom LK ⟶ ihom (Λ ⊗ LI)) (σJK : ihom LK ⟶ ihom (Λ₁ ⊗ LJ))
    (σIJ : ihom LJ ⟶ ihom (Λ₂ ⊗ LI)) (κ : ihom Λ ⟶ ihom (Λ₁ ⊗ Λ₂))
    (ΦIK : (sheafCompose _ (ihom Λ)).obj ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK) ⟶
      (Sheaf.pullback (ModuleCat.{w} k) ψ).obj FI)
    (ΦJK : (sheafCompose _ (ihom Λ₁)).obj ((Sheaf.pullback (ModuleCat.{w} k) ιK').obj FK) ⟶
      (Sheaf.pullback (ModuleCat.{w} k) ψ').obj FJ)
    (ΦIJ : (sheafCompose _ (ihom Λ₂)).obj ((Sheaf.pullback (ModuleCat.{w} k) ιJ).obj FJ) ⟶
      (Sheaf.pullback (ModuleCat.{w} k) ψ'').obj FI)
    (hΦ : ΦIK = (sheafCompose_map _ κ).app _ ≫
      (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app _ ≫
      (sheafCompose _ (ihom Λ₂)).map
        ((sheafCompose _ (ihom Λ₁)).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) ej).inv.app FK) ≫
          (Sheaf.pullbackSheafComposeIso (ihom Λ₁) j).inv.app
            ((Sheaf.pullback (ModuleCat.{w} k) ιK').obj FK) ≫
          (Sheaf.pullback (ModuleCat.{w} k) j).map ΦJK ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := j) (g := ψ') rfl).hom.app FJ ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) eq).inv.app FJ) ≫
      (Sheaf.pullbackSheafComposeIso (ihom Λ₂) q).inv.app
        ((Sheaf.pullback (ModuleCat.{w} k) ιJ).obj FJ) ≫
      (Sheaf.pullback (ModuleCat.{w} k) q).map ΦIJ ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) eψ).hom.app FI)
    (hσ : (sheafCompose_map _ σIK).app ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ LI).hom.app
          ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK) ≫
        (sheafCompose _ (ihom LI)).map
          ((sheafCompose_map _ κ).app ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK) ≫
            (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app
              ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK)) =
      (sheafCompose_map _ σJK).app ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₁ LJ).hom.app
          ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK) ≫
        (sheafCompose_map _ σIJ).app
          ((sheafCompose _ (ihom Λ₁)).obj ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK)) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₂ LI).hom.app
          ((sheafCompose _ (ihom Λ₁)).obj ((Sheaf.pullback (ModuleCat.{w} k) ιK).obj FK))) :
    (Sheaf.pullbackSheafComposeIso (ihom LK) ιK).hom.app FK ≫
        (sheafCompose_map _ σIK).app _ ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ LI).hom.app _ ≫
        (sheafCompose _ (ihom LI)).map ΦIK ≫
        (Sheaf.pullbackSheafComposeIso (ihom LI) ψ).inv.app FI =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) ej).inv.app
          ((sheafCompose _ (ihom LK)).obj FK) ≫
        (Sheaf.pullback (ModuleCat.{w} k) j).map
          ((Sheaf.pullbackSheafComposeIso (ihom LK) ιK').hom.app FK ≫
            (sheafCompose_map _ σJK).app _ ≫
            (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₁ LJ).hom.app _ ≫
            (sheafCompose _ (ihom LJ)).map ΦJK ≫
            (Sheaf.pullbackSheafComposeIso (ihom LJ) ψ').inv.app FJ) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := j) (g := ψ') rfl).hom.app
          ((sheafCompose _ (ihom LJ)).obj FJ) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) eq).inv.app
          ((sheafCompose _ (ihom LJ)).obj FJ) ≫
        (Sheaf.pullback (ModuleCat.{w} k) q).map
          ((Sheaf.pullbackSheafComposeIso (ihom LJ) ιJ).hom.app FJ ≫
            (sheafCompose_map _ σIJ).app _ ≫
            (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ₂ LI).hom.app _ ≫
            (sheafCompose _ (ihom LI)).map ΦIJ ≫
            (Sheaf.pullbackSheafComposeIso (ihom LI) ψ'').inv.app FI) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) eψ).hom.app
          ((sheafCompose _ (ihom LI)).obj FI) := by
  subst hΦ
  simp only [Functor.map_comp] at hσ
  rw [← cancel_epi ((Sheaf.pullbackSheafComposeIso (ihom LK) ιK).inv.app FK),
    Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hσ,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app_assoc]
  conv_rhs => rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  simp only [Functor.comp_map]
  refine whisker_eq _ (whisker_eq _ ?_)
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app_assoc]
  simp only [← Functor.map_comp_assoc]
  conv_rhs => rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app]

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
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : K) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k K)) ≫
        (Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))).map
          (𝒜.regZeroSetSliceOrientationIso k hJK).hom ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)))
          (g := ofHom (𝒜.regZeroSetSliceFootprint hJK)) rfl).hom.app
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k J)) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))
          (g := ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)))
          (h := ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) ≫
            ofHom (𝒜.regZeroSetSliceFootprint hJK))
          (𝒜.ofHom_inclusion_comp_regZeroSetSliceFootprint hIJ hJK).symm).inv.app
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k J)) ≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK))).map
          (𝒜.regZeroSetSliceOrientationIso k hIJ).hom ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK)).hom.app
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I)) := by
  have hN := 𝒜.regZeroSetSliceNormalOrientationIso_trans_hom_eq hIJ hJK k
  have hC :=
    Representation.orientationSplittingKoszul_sheafCompose_comp_sheafComposeIhomTensorIso_hom_eq
    ρ k (Opens.grothendieckTopology (TopCat.of (𝒜.regZeroSetSlice (hIJ.trans hJK)))) hIJ hJK
    ((Sheaf.pullback (ModuleCat.{w} k)
      (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))).obj
        (𝒜.regZeroSetOrientationSheaf k K))
  dsimp only at hN hC
  simp only [sheafComposeMapIso_hom] at hN hC
  simp only [regZeroSetSliceOrientationIso_hom, sheafComposeMapIso_hom]
  refine pullbackSheafComposeIso_sheafComposeIhomTensorIso_trans_aux k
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
      (internalHom.mapIso (baseChangeOrientationModuleCrossEquiv k ((α : ↥(K \ J)) → E α)
        ((α : ↥(J \ I)) → E α)).toModuleIso.op).hom) _ _ _ (hN.trans ?_) hC
  -- the composite law gives the precomposition and the twist by the cross identification as two
  -- steps, `hΦ` as one twist by their composite: `sheafCompose_comp` does not apply, since the
  -- target of `pre` and the source of the twist agree only by unfolding `ihom`
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end
