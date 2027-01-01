/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.NormalIso
import SymplecticGeometry.Algebra.Category.ModuleCat.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Relabel
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.InterRelabel
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Footprint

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
at `f I ⊆ f J` in `Y_(f J)^s`. The theorem is the case of
`Orientation.normalIso_footprintMap_of_homeomorph` (`CellLike/Orientation/Footprint.lean`) for
`e`, the homeomorphisms `relabelRegStratumIicHomeomorph` of the closed strata at `J` and `I`, the
comparisons of the regular loci made of `regLocusRelabelOrientationIso` and the squares of
`relabelRegStratumIicHomeomorph` with the identity of the regular loci, the comparisons
`relabelRegStratumIicOrientationSheafIso` of the closed strata, and the identification of the
normal factors along `LinearEquiv.piFinsetMap` and `LinearEquiv.piFinsetCongr`.

The slice comparison of the closed strata that this needs is
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso`.
That of the regular loci is
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`,
restricted to the closed strata, with the squares written through
`relabelRegStratumIicHomeomorph`.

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

/-- `pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`
for the closed strata of `s`, with the squares of the homeomorphisms written through
`relabelRegStratumIicHomeomorph`, as the proof below uses them. -/
private theorem relabel_regLocusSliceInter_comparison :
    letI := (𝒜.relabel f hf).regLocusChartedSpace J
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace (J.map f)
    letI := 𝒜.regLocusChartedSpace (I.map f)
    (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap)).map
        (𝒜.regLocusSliceInterNormalOrientationIso k (Finset.map_subset_map.2 h)
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff (Finset.map_subset_map.2 h) s)).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint_regStratumIic
          f hf h s)).hom.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
            ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I s)).inv.app
            (orientationSheaf k (𝒜.regLocus (I.map f))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I s)))).map
            (𝒜.regLocusRelabelOrientationIso f hf k I).hom) =
    (Sheaf.pullbackSheafComposeIso 𝕆[k, E](I.map f, J.map f)
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap)).hom.app
        _ ≫
      (sheafCompose _ 𝕆[k, E](I.map f, J.map f)).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (σ.ofHom_regLocusSliceInterRelabelHomeomorph_comp_subtypeVal_regStratumIic
              f hf h s)).hom.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
            ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
                (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf J s)).inv.app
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
  -- `relabelRegStratumIicHomeomorph` is `regLocusSubtypeRelabelHomeomorph` for the closed strata;
  -- the squares are generalized first, so that it can be rewritten in their types
  generalize σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I s = sqRI
  generalize σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf J s = sqRJ
  generalize
    σ.ofHom_regLocusSliceInterRelabelHomeomorph_comp_subtypeVal_regStratumIic f hf h s = sqi
  generalize
    σ.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint_regStratumIic
      f hf h s = sqψ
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
    (sheafCompose _ 𝕆[k, fun α ↦ E (f α)](I, J)).map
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
  let := 𝒜.regLocusChartedSpace (J.map f)
  let := 𝒜.regLocusChartedSpace (I.map f)
  -- the slice comparison of the closed strata under relabelling
  have hSR :=
   pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso
    σ k f hf h s
  exact normalIso_footprintMap_of_homeomorph (σ.relabel f hf) o (Finset.map_subset_map.2 h) s h s
    (σ.relabelRegStratumIicHomeomorph f hf J s) (σ.relabelRegStratumIicHomeomorph f hf I s)
    (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
      (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s))
    (σ.ofHom_regLocusSliceInterRelabelHomeomorph_comp_subtypeVal_regStratumIic f hf h s)
    (σ.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint_regStratumIic
      f hf h s)
    ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic J s)))).mapIso
        (𝒜.regLocusRelabelOrientationIso f hf k J).symm ≪≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf J s)).app
        (orientationSheaf k (𝒜.regLocus (J.map f))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (J.map f)))))
    ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I s)))).mapIso
        (𝒜.regLocusRelabelOrientationIso f hf k I).symm ≪≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I s)).app
        (orientationSheaf k (𝒜.regLocus (I.map f))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))))
    (σ.relabelRegStratumIicOrientationSheafIso k f hf J s)
    (σ.relabelRegStratumIicOrientationSheafIso k f hf I s)
    (o.relabelNormalIso f hf J s) (o.relabelNormalIso f hf I s)
    (o.relabelNormalIso_hom f hf J s) (o.relabelNormalIso_hom f hf I s)
    (ModuleCat.ofHom ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
      LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
      ℤ k _ _).toLinearMap)
    hSR
    (relabel_regLocusSliceInter_comparison f hf h s)

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
