/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.StratumBoundarySlice
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank

/-!
# The slice comparisons of the closed strata and the restriction maps of orientation sheaves

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `I ⊆ J` and `s < t` with `dim t = dim s + 1`. Write `Y_I^s = σ.regStratumIic I s` for the closed
stratum of `s` in the regular locus `X_I^reg` and `∂Y_I^t = σ.regStratumIio I t` for the boundary of
the closed stratum of `t`, so that `Y_I^s ⊆ ∂Y_I^t`. Write `C_IJ = regLocusSlice h` for the slice of
`X_J^reg` over `X_I^reg`.

* `regStratumSliceToRegStratumIioSlice h hst`: the inclusion of the slice `C_IJ ∩ Y_J^s` in the
  slice `C_IJ ∩ ∂Y_J^t`.
* `regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice`: the footprint maps of the
  two slices commute with these inclusions and the inclusion `Y_I^s → ∂Y_I^t`.
* `preimage_inclusion_comp_regStratumIio_inter_regLocusSlice`: under a map to `Y_J^s`, the
  preimages of `C_IJ ∩ ∂Y_J^t` and of `C_IJ ∩ Y_J^s` agree.
* `sliceNormalOrientationIso_restrictMap`: the slice comparisons
  `regStratumSliceNormalOrientationIso` of `C_IJ ∩ Y_J^s` and
  `regStratumIioSliceNormalOrientationIso` of `C_IJ ∩ ∂Y_J^t` commute with the restriction maps
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of `Y_J^s` and `Y_I^s` from
  `∂Y_J^t` and `∂Y_I^t`, the last factors of `regStratumBoundaryMap`, with no sign.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, conditions 2 and 3).
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation Manifold

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

section Inclusion

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- For `s < t`, the inclusion of the slice `C_IJ ∩ Y_J^s` in the closed stratum of `s` into the
slice `C_IJ ∩ ∂Y_J^t` in the boundary of the closed stratum of `t`: the restriction of the
inclusion `Y_J^s → ∂Y_J^t` to the preimage of `C_IJ ∩ ∂Y_J^t`. That preimage equals
`C_IJ ∩ Y_J^s` only by unfolding, and the source is stated as the slice `C_IJ ∩ Y_J^s` because
`regStratumSliceNormalOrientationIso` lives on that set. -/
abbrev regStratumSliceToRegStratumIioSlice {I J : Finset A} (h : I ⊆ J) {s t : S} (hst : s < t) :
    C(σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h, σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) :=
  (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).restrictPreimage
    (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)

@[simp]
theorem coe_coe_regStratumSliceToRegStratumIioSlice_apply {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (y : σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :
    ((σ.regStratumSliceToRegStratumIioSlice h hst y : σ.regStratumIio J t) : 𝒜.regLocus J) =
      (y : σ.regStratumIic J s) :=
  (rfl)

/-- The footprint maps of the slices `C_IJ ∩ Y_J^s` and `C_IJ ∩ ∂Y_J^t` agree along the inclusion
of the first slice in the second and the inclusion `Y_I^s → ∂Y_I^t`. -/
theorem regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice {I J : Finset A}
    (h : I ⊆ J) {s t : S} (hst : s < t) :
    (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)).comp
        (σ.regStratumSliceToRegStratumIioSlice h hst) =
      (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
        (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) := by
  ext y
  simp only [ContinuousMap.comp_apply, coe_regLocusSliceInterFootprint_apply,
    ContinuousMap.coe_inclusion, coe_inclusion]
  congr 1

/-- For `s < t` and a map `f` to `Y_J^s`, the preimage of the slice `C_IJ ∩ ∂Y_J^t` under `f`
followed by the inclusion `Y_J^s → ∂Y_J^t` is the preimage of the slice `C_IJ ∩ Y_J^s` under
`f`. -/
theorem preimage_inclusion_comp_regStratumIio_inter_regLocusSlice {I J : Finset A} (h : I ⊆ J)
    {s t : S} (hst : s < t) {Z : Type*} [TopologicalSpace Z] (f : C(Z, σ.regStratumIic J s)) :
    ⇑((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp f) ⁻¹'
        (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) =
      ⇑f ⁻¹' (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :=
  rfl

end Inclusion

section RestrictMap

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

/-! The proof of `sliceNormalOrientationIso_restrictMap` names the same dimensions and twist many
times; these local notations abbreviate them. -/

/-- The dimension `dim s + ∑ α ∈ I, dim E_α` of the closed stratum `Y_I^s`. -/
local notation "𝔡 " s:max I:max => dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)
/-- The dimension `dim t + ∑ α ∈ I, dim E_α - 1` of the boundary `∂Y_I^t`. -/
local notation "𝔡' " t:max I:max => dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1
/-- The twist by `k ⊗ o(E_(J∖I))`. -/
local notation3:max "𝕆 " I:max J:max =>
  ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))

/-- Proves `finrank ℝ ℝ^m = finrank ℝ ℝ^n` for two of the dimensions above, using `hdim`. -/
local macro "finrank_tac" : tactic =>
  `(tactic| (simp only [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega))

/-- A step of the proof of `sliceNormalOrientationIso_restrictMap`, under two functors `G₁` and
`G₂`: for `a ≫ b = h₀`, `c ≫ r = h₀` and `r = 𝟙 Z`, an equality `e : F = G` of sheaves on `Z`
meets its inverse around the identifications of iterated pullbacks and cancels. -/
@[reassoc]
private theorem map_map_pullback_map_eqToHom_comp_pullbackCompIsoOfEq {C D : Type*} [Category C]
    [Category D] {V B Z : TopCat.{u}} (G₁ : V.Sheaf (ModuleCat.{u} k) ⥤ C) (G₂ : C ⥤ D)
    (a : V ⟶ B) (b : B ⟶ Z) (c : V ⟶ Z) {r : Z ⟶ Z} {h₀ : V ⟶ Z} (hab : a ≫ b = h₀)
    (hcr : c ≫ r = h₀) (hr : r = 𝟙 Z) {F G : Z.Sheaf (ModuleCat.{u} k)} (e : F = G) :
    G₂.map (G₁.map ((Sheaf.pullback _ a).map ((Sheaf.pullback _ b).map (eqToHom e)))) ≫
      G₂.map (G₁.map ((Sheaf.pullbackCompIsoOfEq _ hab).hom.app G)) ≫
      G₂.map (G₁.map ((Sheaf.pullbackCompIsoOfEq _ hcr).inv.app G)) ≫
      G₂.map (G₁.map ((Sheaf.pullback _ c).map
        (eqToHom (congrArg (fun g ↦ (Sheaf.pullback _ g).obj G) hr) ≫
          (Sheaf.pullbackIdIso _ Z).hom.app G ≫ eqToHom e.symm))) =
    G₂.map (G₁.map ((Sheaf.pullbackCompIsoOfEq _ hab).hom.app F)) ≫
      G₂.map (G₁.map ((Sheaf.pullbackCompIsoOfEq _ (hr ▸ hcr : c ≫ 𝟙 Z = h₀)).inv.app F)) ≫
      G₂.map (G₁.map ((Sheaf.pullback _ c).map ((Sheaf.pullbackIdIso _ Z).hom.app F))) := by
  subst e
  simp only [← Functor.map_comp]
  congr 2
  simp [Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_eqToHom_assoc hcr hr]

open IsManifoldBoundaryPair IsNormalCoordinate in
/-- **The slice comparisons of the closed strata commute with the restriction maps.** For
`I ⊆ J` and `s < t` with `dim t = dim s + 1`, write `D = C_IJ ∩ Y_J^s`, `D' = C_IJ ∩ ∂Y_J^t`,
`ι : D → D'` for the inclusion (`regStratumSliceToRegStratumIioSlice`), and `ψ : D → Y_I^s`,
`ψ' : D' → ∂Y_I^t` for the footprint maps, and `i : D → Y_J^s`, `r : Y_J^s → ∂Y_J^t` for the
inclusions. Two morphisms of sheaves of `k`-modules on `D`, from
`Hom(k ⊗ o(E_(J∖I)), i^* r^* o_(∂Y_J^t))` to `ψ^* o_(Y_I^s)`, agree:

* the twist of the inverse image of the restriction map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of `Y_J^s` from `∂Y_J^t`,
  followed by the slice comparison `regStratumSliceNormalOrientationIso` of `D`;
* the inverse image along `ι` of the slice comparison `regStratumIioSliceNormalOrientationIso`
  of `D'`, followed by the inverse image along `ψ` of the restriction map of `Y_I^s` from
  `∂Y_I^t`, with the identifications of inverse images along equal composites
  (`TopCat.Sheaf.pullbackCompIsoOfEq`) and of the twist moved past `ι^*`
  (`TopCat.Sheaf.pullbackSheafComposeIso`) that make the composites typecheck.

There is no sign. -/
theorem sliceNormalOrientationIso_restrictMap {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (hdim : dim t = dim s + 1) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    (sheafCompose _ (𝕆 I J)).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
          ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheafRestrictMap k
            (modelWithCornersHalfSpaceOrSelf.{u} (𝔡' t J).toNat)
            (regStratumIic_subset_regStratumIio hst)
            (isOpen_regStratumIic_diff_regStratumIio hst hdim) (by finrank_tac))) ≫
      (σ.regStratumSliceNormalOrientationIso k h s).hom =
    (sheafCompose _ (𝕆 I J)).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)))).map
            (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def
              k).symm)) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).hom.app _ ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))
          (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))
          (by ext; rfl)).inv.app
          ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k)) ≫
      (Sheaf.pullbackSheafComposeIso (𝕆 I J)
        (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))).inv.app
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k)) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))).map
        (σ.regStratumIioSliceNormalOrientationIso k h t).hom ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
        (f := ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))
        (g := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))
        (h := ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) ≫
          ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)))
        (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
          regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice])).hom.app
        ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).inv.app
        ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)))).map
          (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
            k)) ≫
        (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafRestrictMap k
          (modelWithCornersHalfSpaceOrSelf.{u} (𝔡' t I).toNat)
          (regStratumIic_subset_regStratumIio hst)
          (isOpen_regStratumIic_diff_regStratumIio hst hdim) (by finrank_tac)) := by
  have hM := σ.isManifoldBoundaryPair_regStratumIic
  have hsub : ∀ I, σ.regStratumIic I s ⊆ σ.regStratumIio I t :=
    fun _ ↦ regStratumIic_subset_regStratumIio hst
  have hopen := fun I ↦ σ.isOpen_regStratumIic_diff_regStratumIio (I := I) hst hdim
  have hN := σ.isNormalCoordinate_regStratumSlice h s
  have hN' := σ.isNormalCoordinate_regStratumIioSlice h t
  have hfp := σ.regLocusSliceFootprint_mem_regStratumIic_iff h s
  have hfp' := σ.regLocusSliceFootprint_mem_regStratumIio_iff h t
  -- each move of the twist past an inverse image needs this instance on another space; stated once
  -- for all spaces, it is not searched for again (it is a `Prop`, so the terms do not change)
  have : ∀ (Z : TopCat.{u}) (z : Z), Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds z)ᵒᵖ
      (𝕆 I J) := fun _ _ ↦ inferInstance
  let D := σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h
  let D' := σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h
  let EsI := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (𝔡 s I).toNat)))
  let EtI := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (𝔡' t I).toNat)))
  let HsI := modelWithCornersHalfSpaceOrSelf.{u} (𝔡 s I).toNat
  let HsJ := modelWithCornersHalfSpaceOrSelf.{u} (𝔡 s J).toNat
  let HtI := modelWithCornersHalfSpaceOrSelf.{u} (𝔡' t I).toNat
  let := (hM J s).chartedSpace
  let := (hM I s).chartedSpace
  let := hN.chartedSpace
  let := (hM J t).boundary.chartedSpace
  let := (hM I t).boundary.chartedSpace
  let ι := σ.regStratumSliceToRegStratumIioSlice h hst
  let ψ := 𝒜.regLocusSliceInterFootprint h hfp
  let ψ' := 𝒜.regLocusSliceInterFootprint h hfp'
  let jD := ContinuousMap.subtypeVal (HsI.interior D)
  let jY := ContinuousMap.subtypeVal (HsJ.interior (σ.regStratumIic J s))
  let jY' := (ContinuousMap.inclusion (hsub J)).comp jY
  let jI := ContinuousMap.subtypeVal (HsI.interior (σ.regStratumIic I s))
  -- read the common target `ψ^* o_(Y_I^s)` as the orientation sheaf of the slice `D`, and pass to
  -- its manifold interior `D°`, the part of `D` off `∂Y_J^s`
  have hψ := 𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h hfp
  let ψo := hψ.restrictModelWithCornersInterior HsI HsI rfl
  rw [← Iso.cancel_iso_hom_right _ _ ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ψ)).mapIso
      (eqToIso ((hM I s).orientationSheaf_def k)) ≪≫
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
  -- on the right, the comparison along `ψ ∘ j` factors through the interior of `Y_I^s`
  simp only [Functor.map_comp, Category.assoc]
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k _ _ EsI EsI
    (ContinuousMap.subtypeVal _) _ ψo jI hj hψ
        (hψ.isLocalHomeomorph_restrictModelWithCornersInterior
      _ _ rfl) (HsI.isOpenEmbedding_subtypeVal_interior _).isLocalHomeomorph (fun _ ↦ rfl)]
  -- move the identification of inverse images along `ψ ∘ j = χ ∘ ψ°` before the restriction map
  have hnat := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) (f := ofHom jD) (g := ofHom ψ)
    (f' := ofHom ψo) (g' := ofHom jI) (by ext; rfl)).hom.naturality
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat, reassoc_of% hnat, reassoc_of% hnat]
  -- on the interior of `Y_I^s`, the restriction map is the comparison along `Y_I^s° → ∂Y_I^t`
  have hres := congrArg (Sheaf.pullback (ModuleCat.{u} k) (ofHom ψo)).map
    (pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k HtI (hM I s) (hsub _) (hopen _) (by finrank_tac))
  simp only [Functor.map_comp, Category.assoc] at hres
  rw [reassoc_of% hres]
  -- on the left, read the slice comparison of `D` on `D°` through the interior `Y_J^s°` of `Y_J^s`
  have hfJ : IsLocalHomeomorph jY :=
    (HsJ.isOpenEmbedding_subtypeVal_interior (σ.regStratumIic J s)).isLocalHomeomorph
  have hνJ :=
    hN.comp_of_finrank_eq (I₀ := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (𝔡 s J).toNat)))) hfJ rfl
  -- `φJ : D° → j⁻¹ D` is the homeomorphism `interiorSliceHomeomorph`, written out pointwise so
  -- that the equations between the maps below, which keep every point, hold by `ext; rfl`
  let φJ : C(HsI.interior D, jY ⁻¹' D) :=
    ⟨fun y ↦ ⟨hN.interiorInclusion y, y.val.property⟩, by fun_prop⟩
  have hφJ : IsLocalHomeomorph φJ := (ContinuousMap.ext hN.interiorSliceHomeomorph_apply :
    hN.interiorSliceHomeomorph.toContinuousMap = φJ) ▸ hN.interiorSliceHomeomorph.isLocalHomeomorph
  rw [pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
    hN k hfJ hνJ _ hφJ hj rfl rfl]
  -- move the restriction map of `Y_J^s` on the left past the twist and the identifications of
  -- inverse images, next to the comparison along `Y_J^s° → Y_J^s`
  conv_lhs => rw [← Functor.map_comp_assoc, ← Functor.map_comp,
    Sheaf.pullbackSheafComposeIso_hom_naturality_assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
    Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc, ← Functor.map_comp_assoc,
    pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph]
  -- on the right, unfold the slice comparison of `D'` and move the reading of `o_(∂Y_J^t)` in its
  -- charts past the twist and the identifications of inverse images, where it cancels
  rw [regStratumIioSliceNormalOrientationIso_hom]
  have hn := fun {F₁ F₂} (φ : F₁ ⟶ F₂) ↦ ((CommSq.mk (Sheaf.pullbackSheafComposeIso_inv_naturality
    (𝕆 I J) (f := ofHom ι) φ)).map (Sheaf.pullback (ModuleCat.{u} k) (ofHom jD))).w
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn]
  have hn₂ := fun {Y₁ Z₁} {f₁ : TopCat.of D ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {h₁} (e : f₁ ≫ g₁ = h₁) {F₁ F₂}
      (φ : F₁ ⟶ F₂) ↦ (((CommSq.mk (Sheaf.pullbackCompIsoOfEq_inv_naturality (A := ModuleCat.{u} k)
        e φ)).map (sheafCompose _ (𝕆 I J))).map (Sheaf.pullback (ModuleCat.{u} k) (ofHom jD))).w
  have hn₃ := fun {Y₁ Z₁} {f₁ : TopCat.of D ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {h₁} (e : f₁ ≫ g₁ = h₁) {F₁ F₂}
      (φ : F₁ ⟶ F₂) ↦ (((CommSq.mk (Sheaf.pullbackCompIsoOfEq_hom_naturality (A := ModuleCat.{u} k)
        e φ)).map (sheafCompose _ (𝕆 I J))).map (Sheaf.pullback (ModuleCat.{u} k) (ofHom jD))).w
  rw [← reassoc_of% hn₂, ← reassoc_of% hn₃]
  conv_rhs => rw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  -- on the right, read `j^* ι^*` of the slice comparison of `D'` as its inverse image along `ι ∘ j`
  have hι := fun {F₁ F₂} (φ : F₁ ⟶ F₂) ↦ ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
    (f := ofHom jD) (g := ofHom ι) (h := ofHom (ι.comp jD)) rfl).app F₂).eq_comp_inv.2
    (Sheaf.pullbackCompIsoOfEq_hom_naturality (A := ModuleCat.{u} k) _ φ)
  simp only [Iso.app_inv] at hι
  conv_rhs => rw [hι, hι, hι]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  -- move the twist past `j^*` and `ι^*` at once, as a twist moved past `(ι ∘ j)^*`
  rw [← cancel_epi ((Sheaf.pullbackSheafComposeIso (𝕆 I J)
    (ofHom jD)).inv.app _), Iso.inv_hom_id_app_assoc]
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc]
  -- on the right, read the slice comparison of `D'` on `D°` through `Y_J^s°`, charted on the model
  -- space of `∂Y_J^t` as in the reading of the restriction map of `Y_J^s` on the left
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ (Fin (𝔡' t J).toNat))) (HsJ.interior
      (σ.regStratumIic J s)) :=
    (hM J s).interiorChartedSpace (by finrank_tac)
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ (Fin (𝔡' t I).toNat))) (HsI.interior D) :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) _ (by finrank_tac :
      Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin (𝔡 s I).toNat))) =
        Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin (𝔡' t I).toNat))))
  have hf' : IsLocalHomeomorph jY' := (isOpenEmbedding_inclusion_comp_subtypeVal (hM J s) (hsub _)
      (hopen _)).isLocalHomeomorph
  have hν' :=
    hN'.comp_of_finrank_eq (I₀ := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (𝔡' t J).toNat)))) hf' rfl
  -- the preimages of `D'` and of `D` in `Y_J^s°` are the same set; `φ'` is `φJ` followed by the
  -- identification `φC` of the two
  let φC : jY' ⁻¹' D' ≃ₜ jY ⁻¹' D :=
    .setCongr (σ.preimage_inclusion_comp_regStratumIio_inter_regLocusSlice h hst jY)
  let φ' : C(HsI.interior D, jY' ⁻¹' D') := φC.symm.toContinuousMap.comp φJ
  have hφ' : IsLocalHomeomorph φ' := φC.symm.isLocalHomeomorph.comp hφJ
  have hg' : IsLocalHomeomorph (ι.comp jD) := (hf'.restrictPreimage _).comp hφ'
  let := hN'.chartedSpace
  have hs := (Iso.eq_comp_inv (orientationSheafPullbackIsoOfIsLocalHomeomorph k EtI HtI _ hg')).2
    (pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
      hN' k hf' hν' EtI hφ' hg' (by ext; rfl) rfl)
  conv_rhs => rw [hs]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  -- compare the slice isomorphisms of `Y_J^s°` for its two charted structures, along `φC`: the
  -- normal coordinates agree on the common preimage
  have hslice :=
    hνJ.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq k hν'
      (by finrank_tac) (by finrank_tac)
      (Homeomorph.refl _) φC (fun _ ↦ rfl) (ContinuousLinearEquiv.refl ℝ _) rfl
  -- on the left, split `φJ^*` as `φ'^* φC^*`, `φC` the identification of the two preimages,
  -- and rewrite `φC^*` of the slice isomorphism of `Y°` by `hslice`
  have hsplit := fun {F₁ F₂} (φ : F₁ ⟶ F₂) ↦ (Iso.inv_comp_eq ((Sheaf.pullbackCompIsoOfEq
    (ModuleCat.{u} k) (Z := TopCat.of (jY ⁻¹' D))
    (f := ofHom φ') (g := ofHom φC.toContinuousMap) (h := ofHom φJ) (by ext; rfl)).app F₁)).2
    (Sheaf.pullbackCompIsoOfEq_hom_naturality (A := ModuleCat.{u} k) _ φ)
  simp only [Iso.app_inv] at hsplit
  rw [← hsplit]
  rw [ContinuousLinearEquiv.toLinearEquiv_refl] at hslice
  rw [(Iso.eq_comp_inv _).2 hslice]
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
  -- preimage of `D'` in `Y_J^s°`
  let := hνJ.chartedSpace
  let := hν'.chartedSpace
  rw [pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph k
      EtI EsI HtI HsI (by finrank_tac) (ModelWithCorners.interior_eq_univ.trans
          ModelWithCorners.interior_eq_univ.symm)
      φC φJ φ' hφJ hφ' (by ext; rfl)]
  -- on the left, the comparison of the two charted structures of `Y_J^s°` is the identity, up to
  -- the equality of their orientation sheaves
  rw [orientationSheafPullbackIsoOfFinrankEq_refl_hom k _ _ _
      (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)]
  -- on the left, move the equality of the two orientation sheaves of `Y_J^s°` forward, past the
  -- identifications of iterated pullbacks
  have hn₄ := fun {X₁ Y₁ Z₁ : TopCat.{u}} {f₁ : X₁ ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {h₁} (e : f₁ ≫ g₁ = h₁)
      {F₁ F₂} (φ : F₁ ⟶ F₂) ↦ ((CommSq.mk (Sheaf.pullbackCompIsoOfEq_inv_naturality
        (A := ModuleCat.{u} k) e φ)).map (sheafCompose (Opens.grothendieckTopology X₁) (𝕆 I J))).w
  rw [reassoc_of% hn₄ (φ := eqToHom _), reassoc_of% hn₄ (φ := (Sheaf.pullback _ _).map (eqToHom _))]
  rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (𝕆 I J) (f := ofHom φ')
    ((Sheaf.pullback _ _).map ((Sheaf.pullback _ _).map (eqToHom _)))]
  -- on the left, the equality of the two orientation sheaves of `Y_J^s°` meets its inverse past
  -- the identifications of iterated pullbacks along `φC ≫ val` and `val' ≫ refl`, and cancels
  rw [map_map_pullback_map_eqToHom_comp_pullbackCompIsoOfEq_assoc k (sheafCompose _ (𝕆 I J))
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ')) (ofHom φC.toContinuousMap) (ofHom
        (ContinuousMap.subtypeVal (jY ⁻¹' D)))
    (ofHom (ContinuousMap.subtypeVal (jY' ⁻¹' D')))]
  case hr => rw [Homeomorph.toContinuousMap_refl, TopCat.ofHom_id]
  -- on the right, move the last equality of orientation sheaves, between the two charted
  -- structures of `Y_I^s°`, past the comparison along `ψ°`, where it becomes the equality of the
  -- two orientation sheaves of `D°`
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ (Fin (𝔡' t I).toNat))) (HsI.interior
      (σ.regStratumIic I s)) :=
    (hM I s).interiorChartedSpace (by finrank_tac)
  rw [pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq k
    EtI EsI EtI EsI (by finrank_tac) (ModelWithCorners.interior_eq_univ.trans
        ModelWithCorners.interior_eq_univ.symm) (ModelWithCorners.interior_eq_univ.trans
        ModelWithCorners.interior_eq_univ.symm)]
  -- on the right, the identifications of iterated pullbacks between the comparison along `ψ'` and
  -- the one along `Y_I^s° → ∂Y_I^t`, with the equalities of orientation sheaves inside, are the
  -- identification around the square `ψ' ∘ ι ∘ j = (Y_I^s° → ∂Y_I^t) ∘ ψ°`
  rw [TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_of_comm_of_eq_assoc _ _ _ _ _ (by
    rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp]; congr 1
    exact ContinuousMap.ext fun x ↦ DFunLike.congr_fun
      (σ.regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice h hst) x.val)]
  -- around that square, the comparisons along `ψ°` and `Y_I^s° → ∂Y_I^t` are those along `ι ∘ j`
  -- and `ψ'`, whose inverses precede them and cancel
  rw [← reassoc_of% (orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k HtI HtI
    _ _ _ ψ' ψo ((ContinuousMap.inclusion (hsub _)).comp
      jI) hg' (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
      hfp') _ _ (fun x ↦ DFunLike.congr_fun
      (σ.regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice h hst) x.val))]
  rw [Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc]
  -- move the twist past `φ'^*` on both sides and cancel the common factors
  rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (𝕆 I J) (f := ofHom φ'),
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (𝕆 I J) (f := ofHom φ'),
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (𝕆 I J) (f := ofHom φ')]
  simp only [← Functor.map_comp_assoc (sheafCompose _ (𝕆 I J))]
  congr 2
  simp only [ofHom_comp, NatTrans.naturality_assoc, Functor.comp_map, NatTrans.naturality]
  -- what is left is a coherence of identifications of iterated pullbacks, followed by the
  -- comparison along `Y_J^s° → ∂Y_J^t`, the last factor of both sides
  exact Sheaf.pullbackCompIsoOfEq_hom_app_chain_comp_eq (ofHom jD)
    (ofHom (ContinuousMap.subtypeVal D)) (ofHom (ContinuousMap.inclusion (hsub _))) (ofHom φJ)
    (ofHom (ContinuousMap.subtypeVal (jY ⁻¹' D))) (ofHom jY) (ofHom φ') (ofHom φC.toContinuousMap)
    (ofHom (ContinuousMap.subtypeVal (jY' ⁻¹' D'))) (ofHom ι) (ofHom (ContinuousMap.subtypeVal D'))
    (ofHom jY') (by ext; rfl) (by ext; rfl) rfl rfl (by ext; rfl) _ _

end RestrictMap

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
