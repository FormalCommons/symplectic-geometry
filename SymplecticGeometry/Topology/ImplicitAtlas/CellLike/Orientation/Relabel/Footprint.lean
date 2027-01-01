/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.NormalIso
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Relabel
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.InterRelabel
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Swap
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

/-!
# The relabelled isomorphisms of condition 3 are compatible with the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`, `o`
orientation data of `σ` over `k`, `f : A' ↪ A` an embedding whose footprints cover `X`, and
`σ.relabel f hf` the relabelled stratification of `𝒜.relabel f hf`. This file proves
`normalIso_footprintMap_relabelNormalIso`: for `I ⊆ J` in `A'` and a stratum `s`, the
isomorphisms `o.relabelNormalIso f hf I s` and `o.relabelNormalIso f hf J s` satisfy the equation
of the field `normalIso_footprintMap` of orientation data of `σ.relabel f hf`, with the line
`o.line s`.

Write `e : W' ≃ₜ W` for `regLocusSliceInterRelabelHomeomorph`, from the part `W'` of the slice of
the relabelled atlas at `I ⊆ J` in the closed stratum of `s` to the part `W` of the slice of `𝒜`
at `f I ⊆ f J` in `Y_(f J)^s`. The proof composes both sides of the equation on the left with an
isomorphism of their sources: the moves of the twists past `e^*`, the squares of `e` with the
inclusions of the closed strata and of `relabelRegStratumIicHomeomorph` with the identity of the
regular loci, the comparison `regLocusRelabelOrientationIso` at `J`, and the precomposition with
the identification of the normal factors along `LinearEquiv.piFinsetMap` and
`LinearEquiv.piFinsetCongr`. The two composites are then the pullbacks along `e` of the two sides
of the field `o.normalIso_footprintMap` at `f I ⊆ f J`, followed by the square of the footprint
maps and `relabelRegStratumIicOrientationSheafIso` at `I`.

For the left sides, this is the comparison of the slice isomorphisms of the closed strata under
relabelling,
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso`.
For the right sides, it is that of the regular loci, restricted to the closed strata,
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`, with
the naturality of the swap of the twists in the precomposition
(`CategoryTheory.Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app`) and its
pullback along `e`
(`TopCat.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app`).

Both use `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app` for the
moves of the twist by `k ⊗ o_s` around the squares of `e`. The proof of the same field for the
restriction to a closed stratum, `Orientation.restrictNormalIso_footprintMap`
(`CellLike/Restrict/NormalIsoFootprint.lean`), is of the same kind.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (Definition 6.1.6).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct Set.Notation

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
  {k : Type u} [CommRing k] {A' : Type u} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

namespace Orientation

variable (o : σ.Orientation k) {I J : Finset A'} (h : I ⊆ J) (s : S)

/-- The square of the inclusions of the closed strata of `s` at `K` and `K.map f`, the identity
of the regular loci and `relabelRegStratumIicHomeomorph`, written through `TopCat.isoOfHomeo`, as
the pullbacks along it in `relabelNormalIso` are. -/
private theorem sq_regStratumIic_relabel (K : Finset A') :
    ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic K s)) ≫
        ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf K)).toContinuousMap =
      (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf K s)).hom ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic (K.map f) s)) := by
  rw [isoOfHomeo_hom]
  exact σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf K s

/-- `relabelNormalIso_hom` with the square `sq_regStratumIic_relabel`: the two forms agree only
up to unfolding `TopCat.isoOfHomeo`, and the goals of the proof below must stay well typed at
reducible transparency. -/
private theorem relabelNormalIso_hom_eq (K : Finset A') :
    letI := (𝒜.relabel f hf).regLocusChartedSpace K
    letI := 𝒜.regLocusChartedSpace (K.map f)
    (o.relabelNormalIso f hf K s).hom =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic K s)))).map
              (𝒜.regLocusRelabelOrientationIso f hf k K).inv ≫
            (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (sq_regStratumIic_relabel f hf s K)).hom.app
              (orientationSheaf k (𝒜.regLocus (K.map f))
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (K.map f))))) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.relabelRegStratumIicHomeomorph f hf K s)).hom).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.relabelRegStratumIicHomeomorph f hf K s)).hom).map
            (o.normalIso (K.map f) s).hom ≫
        (σ.relabelRegStratumIicOrientationSheafIso k f hf K s).hom :=
  o.relabelNormalIso_hom f hf K s

/-- `pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`
for the closed strata of `s`, with the squares of the homeomorphisms written as the proof below
uses them. `relabelRegStratumIicHomeomorph` does not unfold outside its file, so the squares are
hypotheses here, in which the proof rewrites it by `relabelRegStratumIicHomeomorph_def`. -/
private theorem relabel_regLocusSliceInter_comparison
    (sqRI :
      ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I s)) ≫
        ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)).toContinuousMap =
      (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf I s)).hom ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic (I.map f) s)))
    (sqRJ :
      ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic J s)) ≫
        ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf J)).toContinuousMap =
      (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf J s)).hom ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic (J.map f) s)))
    (sqi : ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
        (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap ≫
      ofHom (ContinuousMap.subtypeVal
        (σ.regStratumIic (J.map f) s ↓∩ 𝒜.regLocusSlice (Finset.map_subset_map.2 h))) =
      ofHom (ContinuousMap.subtypeVal
        ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)) ≫
        (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf J s)).hom)
    (sqψ : ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
        (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap ≫
      ofHom (𝒜.regLocusSliceInterFootprint (Finset.map_subset_map.2 h)
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff (Finset.map_subset_map.2 h) s)) =
      ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
        ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)) ≫
        (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf I s)).hom) :
    letI := (𝒜.relabel f hf).regLocusChartedSpace J
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace (J.map f)
    letI := 𝒜.regLocusChartedSpace (I.map f)
    (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap)).map
        (𝒜.regLocusSliceInterNormalOrientationIso k (Finset.map_subset_map.2 h)
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff (Finset.map_subset_map.2 h) s)).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqψ).hom.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
            ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqRI).inv.app
            (orientationSheaf k (𝒜.regLocus (I.map f))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I s)))).map
            (𝒜.regLocusRelabelOrientationIso f hf k I).hom) =
    (Sheaf.pullbackSheafComposeIso 𝕆[k, E] (I.map f) (J.map f)
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap)).hom.app
        _ ≫
      (sheafCompose _ 𝕆[k, E] (I.map f) (J.map f)).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqi).hom.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
            ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqRJ).inv.app
                (orientationSheaf k (𝒜.regLocus (J.map f))
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f)))) ≫
              (Sheaf.pullback (ModuleCat.{u} k)
                (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic J s)))).map
                (𝒜.regLocusRelabelOrientationIso f hf k J).hom)) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
            LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
            ℤ k _ _).toLinearMap))).app _ ≫
      ((𝒜.relabel f hf).regLocusSliceInterNormalOrientationIso k h
        ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom := by
  revert sqRI sqRJ sqi sqψ
  rw [σ.relabelRegStratumIicHomeomorph_def f hf I s, σ.relabelRegStratumIicHomeomorph_def f hf J s]
  intro _ _ _ _
  exact 𝒜.pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso
    f hf k h _ (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)
    (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf I s)

/-- **The relabelled isomorphisms of condition 3 are compatible with the footprint maps.** For
`I ⊆ J` in `A'` and a stratum `s`, the isomorphisms `o.relabelNormalIso f hf J s` and
`o.relabelNormalIso f hf I s` satisfy the equation of the field `normalIso_footprintMap` of
orientation data of `σ.relabel f hf`, with the line `o.line s` of `s`. -/
theorem normalIso_footprintMap_relabelNormalIso :
    letI := (𝒜.relabel f hf).regLocusChartedSpace J
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    (sheafCompose _ 𝕆[k, fun α ↦ E (f α)] I J).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).inv.app
            _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
            (o.relabelNormalIso f hf J s).hom) ≫
      ((σ.relabel f hf).regStratumSliceNormalOrientationIso k h s).hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A')) → E (f α))))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        ((𝒜.relabel f hf).regLocusSliceInterNormalOrientationIso k h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
              ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (o.relabelNormalIso f hf I s).hom := by
  let := (𝒜.relabel f hf).regLocusChartedSpace J
  let := (𝒜.relabel f hf).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace (J.map f)
  let := 𝒜.regLocusChartedSpace (I.map f)
  have h' : I.map f ⊆ J.map f := Finset.map_subset_map.2 h
  have hYZ := σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s
  have hYZ' := σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf I s
  have hY := (σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s
  have sqR := sq_regStratumIic_relabel (σ := σ) f hf s
  have hN := o.relabelNormalIso_hom_eq f hf s
  -- the square of `e : W' ≃ₜ W` and the inclusions into the closed strata at `J` and `f J`
  have sqi : ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap ≫
      ofHom (ContinuousMap.subtypeVal (σ.regStratumIic (J.map f) s ↓∩ 𝒜.regLocusSlice h')) =
      ofHom (ContinuousMap.subtypeVal
        ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)) ≫
        (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf J s)).hom := by
    rw [isoOfHomeo_hom, σ.relabelRegStratumIicHomeomorph_def f hf J s]
    exact 𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_subtypeVal f hf h hYZ
  -- the square of `e` and the footprint maps into the closed strata at `I` and `f I`
  have sqψ : ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap ≫
      ofHom (𝒜.regLocusSliceInterFootprint h'
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h' s)) =
      ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h hY) ≫
        (isoOfHomeo (X := of _) (Y := of _) (σ.relabelRegStratumIicHomeomorph f hf I s)).hom := by
    rw [isoOfHomeo_hom, σ.relabelRegStratumIicHomeomorph_def f hf I s]
    exact 𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint f hf h hY
      hYZ hYZ'
  -- the precomposition with the identification of the normal factors is an isomorphism
  have hM : ∀ {Z : TopCat.{u}} (G : Z.Sheaf (ModuleCat.{u} k)),
      IsIso ((sheafCompose_map (Opens.grothendieckTopology Z) (MonoidalClosed.pre
        (ModuleCat.ofHom ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _).toLinearMap))).app G) := fun G ↦ by
    have : IsIso (MonoidalClosed.pre (ModuleCat.ofHom
        ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _).toLinearMap)) :=
      Functor.map_isIso MonoidalClosed.internalHom (LinearEquiv.toModuleIso
        ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _)).hom.op
    have := ((sheafComposeMapIso _ (asIso (MonoidalClosed.pre
      (ModuleCat.ofHom ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
        LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
        ℤ k _ _).toLinearMap)))).app G).isIso_hom
    rwa [Iso.app_hom, sheafComposeMapIso_hom, asIso_hom] at this
  -- the slice comparison of the regular loci under relabelling, restricted to the closed strata
  have hIR := relabel_regLocusSliceInter_comparison (k := k) f hf h s (sqR I) (sqR J) sqi sqψ
  -- the field of `o` at `f I ⊆ f J`, pulled back along `e` and followed by the comparison of the
  -- closed strata at `I`
  have key := congrArg (fun φ ↦ (Sheaf.pullback (ModuleCat.{u} k)
      (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)).map φ ≫
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqψ).hom.app _ ≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
      hY))).map (σ.relabelRegStratumIicOrientationSheafIso k f hf I s).hom)
    (o.normalIso_footprintMap h' s)
  simp only at key
  -- the slice comparison of the closed strata under relabelling
  have hSR :=
   pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso
    σ k f hf h s
  refine (@cancel_epi _ _ _ _ _ ((Sheaf.pullbackSheafComposeIso 𝕆[k, E] (I.map f) (J.map f)
      (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)).hom.app _ ≫
    (sheafCompose _ 𝕆[k, E] (I.map f) (J.map f)).map
      ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) sqi).hom.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
              ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) (sqR J)).inv.app
                  (orientationSheaf k (𝒜.regLocus (J.map f))
                    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f)))) ≫
                (Sheaf.pullback (ModuleCat.{u} k)
                  (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic J s)))).map
                  (𝒜.regLocusRelabelOrientationIso f hf k J).hom))) ≫
    (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
        ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
          ℤ k _ _).toLinearMap))).app _) ?_ _ _).1 ?_
  · refine epi_comp' inferInstance (epi_comp' ?_ (@IsIso.epi_of_iso _ _ _ _ _ (hM _)))
    refine @IsIso.epi_of_iso _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ ?_)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@Functor.map_isIso _ _ _ _ _ _ _ _
      (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@Functor.map_isIso _ _ _ _ _ _ _ _
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv (Iso.app _ _)) inferInstance))))
  refine Eq.trans ?_ (key.trans ?_)
  · -- the left sides: the slice comparison of the closed strata under relabelling
    conv_rhs => rw [Functor.map_comp, Category.assoc, hSR]
    rw [Sheaf.pullbackSheafComposeIso_hom_naturality_assoc]
    simp only [Category.assoc]
    refine whisker_eq _ ?_
    -- the precomposition with the identification of the normal factors moved to the end
    rw [← NatTrans.naturality_assoc]
    simp only [← Functor.map_comp_assoc]
    refine eq_whisker (congrArg _ ?_) _
    -- what is left is an equation of sheaves on `W'`
    rw [hN]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
      ← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
    -- the comparisons of the regular loci cancel
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
    -- the pullback of `normalIso (J.map f) s` moved past the square of `e`
    conv_rhs => rw [Functor.map_comp, Category.assoc,
      ← Sheaf.pullbackCompIsoOfComm_hom_app_assoc sqi,
      Sheaf.pullbackCompIsoOfComm_hom_naturality_assoc]
    simp only [Functor.map_comp, Category.assoc]
    -- the moves of the twist past the pullbacks around the square of `e`
    rw [← Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app _ sqi]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]
  · -- the right sides: the slice comparison of the regular loci under relabelling
    rw [hN I]
    conv_lhs => simp only [Functor.map_comp, Category.assoc]
    rw [Sheaf.pullbackCompIsoOfComm_hom_naturality_assoc]
    -- on the right, the precomposition with the identification of the normal factors moved past
    -- the swap of the twists, and then the rest of the identification of the sources
    simp only [Category.assoc]
    rw [Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomCompIhomIso_hom_app_assoc,
      Functor.map_comp (sheafCompose _ 𝕆[k, E] (I.map f) (J.map f)), Category.assoc]
    have nat := (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
      (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α)))
      (J := Opens.grothendieckTopology
        ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h))).hom.naturality
    simp only [Functor.comp_map] at nat
    rw [reassoc_of% nat]
    -- the slice comparison of the regular loci of the relabelling, by that of `𝒜`
    have hIR' := (Iso.eq_inv_comp (Iso.app
      (Sheaf.pullbackSheafComposeIso 𝕆[k, E] (I.map f) (J.map f)
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h hYZ).toContinuousMap)) _)).mpr
      hIR.symm
    rw [Iso.app_inv] at hIR'
    conv_rhs => rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hIR']
    -- the comparisons of the regular loci at `I` cancel
    conv_rhs => simp only [Functor.map_comp, Category.assoc]
    rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
      ← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Functor.map_comp, Category.assoc]
    -- the moves of the twist past the pullbacks around the square of the footprint maps
    rw [← Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app _ sqψ]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]
    simp only [Functor.map_comp, Category.assoc]
    -- the swap of the twists pulled back along `e`
    conv_rhs => rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
      Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app_assoc]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_app_assoc]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
