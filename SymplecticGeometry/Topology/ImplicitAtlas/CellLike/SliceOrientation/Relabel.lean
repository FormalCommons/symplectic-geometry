/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.RegStratumRelabel
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank

/-!
# The slice comparison of the closed strata under relabelling

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`,
`f : A' ↪ A` an embedding whose footprints cover `X`, and `σ.relabel f hf` the relabelled
stratification of `𝒜.relabel f hf` (`CellLike/Relabel.lean`). For `I ⊆ J` in `A'` and a stratum
`s`, write `Y'_J`, `Y'_I` for the closed strata of `s` of the relabelling and `Y_(f J)`, `Y_(f I)`
for those of `σ`, `C'` and `C` for the slices of the regular loci, and `W' = Y'_J ↓∩ C'`,
`W = Y_(f J) ↓∩ C`.

The main theorem,
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso`,
says that the slice comparison `regStratumSliceNormalOrientationIso` of `σ.relabel f hf` at
`I ⊆ J` and that of `σ` at `f I ⊆ f J` agree under the homeomorphism `W' ≃ₜ W`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInterRelabelHomeomorph`), the comparisons
`relabelRegStratumIicOrientationSheafIso` of the orientation sheaves of the closed strata at `J`
and `I`, and the identification of the normal factors along `LinearEquiv.piFinsetMap` and
`LinearEquiv.piFinsetCongr`.

The statement and its proof follow
`TauCeti.ImplicitAtlasWithBoundary`
`.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`
(`SliceNormalOrientation/Relabel.lean`), for the closed strata in place of the regular loci:
once the orientation sheaves of the closed strata are read in their charts
(`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`), it combines
`SymplecticGeometry.IsNormalCoordinate`
`.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq`
for the normal coordinates `isNormalCoordinate_regStratumSlice`, along
`relabelRegStratumIicHomeomorph` at `J`, with
`SymplecticGeometry`
`.orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`
for the square of the footprint maps into the closed strata at `I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (Definition 6.1.6, condition 3).
-/

public section

noncomputable section

open CategoryTheory Set TopCat SymplecticGeometry MonoidalClosed Set.Notation
open scoped TensorProduct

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
  (k : Type u) [CommRing k] {A' : Type u} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- **The slice comparison of the closed strata commutes with relabelling.** For `I ⊆ J` in `A'`
and a stratum `s`, write `W'` for the part of the slice of the relabelled atlas at `I ⊆ J` in the
closed stratum of `s` of `σ.relabel f hf` at `J`, and `W` for the part of the slice of `𝒜` at
`f I ⊆ f J` in the closed stratum `Y_(f J)^s` of `σ`. Write `e : W' ≃ₜ W` for
`regLocusSliceInterRelabelHomeomorph`, `φ_J`, `φ_I` for `relabelRegStratumIicHomeomorph` at `J`
and `I`, `i`, `i'` for the inclusions of `W`, `W'` into the closed strata, `ψ`, `ψ'` for their
footprint maps into the closed strata at `f I` and `I`, `R_J`, `R_I` for
`relabelRegStratumIicOrientationSheafIso`, and
`M : k ⊗ o(∏_(α ∈ J ∖ I) E_(f α)) ≃ k ⊗ o(E_(f J ∖ f I))` for the base change of
`LinearEquiv.orientationModuleEquiv` for `LinearEquiv.piFinsetMap` followed by
`LinearEquiv.piFinsetCongr` for `(J ∖ I).map f = f J ∖ f I`. Two morphisms agree:

* `e^*` of `regStratumSliceNormalOrientationIso` of `σ` at `f I ⊆ f J` and `s`, then the
  identification `e^* ψ^* ≅ ψ'^* φ_I^*` for the square of the footprint maps, then `ψ'^*` of
  `R_I`;
* the twist moved past `e^*`, then, inside the twist, the identification `e^* i^* ≅ i'^* φ_J^*`
  of the pullbacks along the two factorizations of `W' → Y_(f J)^s`, followed by `i'^*` of
  `R_J`; then the precomposition with `M`, and `regStratumSliceNormalOrientationIso` of
  `σ.relabel f hf` at `I ⊆ J` and `s`. -/
theorem
  pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso
    {I J : Finset A'} (h : I ⊆ J) (s : S) :
    (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap)).map
        (σ.regStratumSliceNormalOrientationIso k (Finset.map_subset_map.2 h) s).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (f := ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap)
        (g := ofHom (𝒜.regLocusSliceInterFootprint (Finset.map_subset_map.2 h)
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff (Finset.map_subset_map.2 h) s)))
        (f' := ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))
        (g' := ofHom (σ.relabelRegStratumIicHomeomorph f hf I s).toContinuousMap)
        (by
          rw [σ.relabelRegStratumIicHomeomorph_def f hf I s]
          exact 𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint f hf h
            ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)
            (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)
            (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf I s))).hom.app
        ((σ.isManifoldBoundaryPair_regStratumIic (I.map f) s).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (σ.relabelRegStratumIicOrientationSheafIso k f hf I s).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α))))
        (ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap)).hom.app
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (σ.regStratumIic (J.map f) s ↓∩ 𝒜.regLocusSlice (Finset.map_subset_map.2 h))))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic (J.map f) s).orientationSheaf k)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
              (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)).toContinuousMap)
            (g := ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic (J.map f) s ↓∩ 𝒜.regLocusSlice (Finset.map_subset_map.2 h))))
            (h := ofHom (ContinuousMap.subtypeVal
                ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)) ≫
              ofHom (σ.relabelRegStratumIicHomeomorph f hf J s).toContinuousMap)
            (by
              rw [σ.relabelRegStratumIicHomeomorph_def f hf J s]
              exact 𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_subtypeVal f hf h
                (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s))).hom.app
            ((σ.isManifoldBoundaryPair_regStratumIic (J.map f) s).orientationSheaf k) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))
            (g := ofHom (σ.relabelRegStratumIicHomeomorph f hf J s).toContinuousMap)
            rfl).inv.app
            ((σ.isManifoldBoundaryPair_regStratumIic (J.map f) s).orientationSheaf k) ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
            (σ.relabelRegStratumIicOrientationSheafIso k f hf J s).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
            LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
            ℤ k _ _).toLinearMap))).app
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).obj
          (((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k)) ≫
      ((σ.relabel f hf).regStratumSliceNormalOrientationIso k h s).hom := by
  have h' : I.map f ⊆ J.map f := Finset.map_subset_map.2 h
  have hC := σ.isNormalCoordinate_regStratumSlice h' s
  have hC' := (σ.relabel f hf).isNormalCoordinate_regStratumSlice h s
  let := (σ.isManifoldBoundaryPair_regStratumIic (J.map f) s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic (I.map f) s).chartedSpace
  let := ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  let := ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  let := hC.chartedSpace
  let := hC'.chartedSpace
  -- the comparisons along the footprint maps into the closed strata at `I` and along `e`
  have hfp :=
    orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph k
    (modelWithCornersHalfSpaceOrSelf
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E (f α)) : ℤ)).toNat)
    (modelWithCornersHalfSpaceOrSelf
      (dim s + ∑ α ∈ I.map f, (Module.finrank ℝ (E α) : ℤ)).toNat)
    (modelWithCornersHalfSpaceOrSelf
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E (f α)) : ℤ)).toNat)
    (modelWithCornersHalfSpaceOrSelf
      (dim s + ∑ α ∈ I.map f, (Module.finrank ℝ (E α) : ℤ)).toNat)
    (by rw [Finset.sum_map])
    (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
      (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s))
    (σ.relabelRegStratumIicHomeomorph f hf I s)
    (𝒜.regLocusSliceInterFootprint h' (σ.regLocusSliceFootprint_mem_regStratumIic_iff h' s))
    ((𝒜.relabel f hf).regLocusSliceInterFootprint h
      ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s))
    (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h'
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h' s))
    ((𝒜.relabel f hf).isLocalHomeomorph_regLocusSliceInterFootprint h
      ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s))
    (fun x ↦ by
      rw [σ.relabelRegStratumIicHomeomorph_def f hf I s]
      exact ConcreteCategory.congr_hom
        (𝒜.ofHom_regLocusSliceInterRelabelHomeomorph_comp_regLocusSliceInterFootprint f hf h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s)
          (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf I s)) x)
  -- the slice isomorphisms
  have hsl := hC.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq
    k hC' (by rw [Finset.sum_map]) (by rw [Finset.sum_map])
    (σ.relabelRegStratumIicHomeomorph f hf J s)
    (𝒜.regLocusSliceInterRelabelHomeomorph f hf h
      (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf J s))
    (fun x ↦ by
      ext
      rw [coe_coe_coe_regLocusSliceInterRelabelHomeomorph_apply,
        coe_coe_relabelRegStratumIicHomeomorph_apply])
    (LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
      LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).symm.toContinuousLinearEquiv
    (funext fun y ↦ by
      rw [Function.comp_apply, Function.comp_apply, LinearEquiv.coe_toContinuousLinearEquiv',
        LinearEquiv.eq_symm_apply, LinearEquiv.trans_apply,
        coe_coe_relabelRegStratumIicHomeomorph_apply]
      exact 𝒜.piFinsetCongr_piFinsetMap_kuranishiSdiff_relabel f hf I J _)
  simp only [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv,
    LinearEquiv.orientationModuleEquiv_symm, LinearEquiv.baseChange_symm,
    LinearEquiv.symm_symm] at hsl
  rw [regStratumSliceNormalOrientationIso_hom, regStratumSliceNormalOrientationIso_hom,
    relabelRegStratumIicOrientationSheafIso_def, relabelRegStratumIicOrientationSheafIso_def,
    IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def,
    IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  -- read the orientation sheaves of the four closed strata in their charts
  generalize (σ.isManifoldBoundaryPair_regStratumIic (J.map f) s).orientationSheaf_def k = e₁
  generalize (σ.isManifoldBoundaryPair_regStratumIic (J.map f) s).orientationSheaf k = F₁ at e₁ ⊢
  subst e₁
  generalize (σ.isManifoldBoundaryPair_regStratumIic (I.map f) s).orientationSheaf_def k = e₂
  generalize (σ.isManifoldBoundaryPair_regStratumIic (I.map f) s).orientationSheaf k = F₂ at e₂ ⊢
  subst e₂
  generalize ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic J s).orientationSheaf_def k =
    e₃
  generalize ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k =
    F₃ at e₃ ⊢
  subst e₃
  generalize ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k =
    e₄
  generalize ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k =
    F₄ at e₄ ⊢
  subst e₄
  simp only [eqToHom_refl, eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans,
    Iso.trans_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  -- the two spellings `(isoOfHomeo φ).hom` and `ofHom φ.toContinuousMap` of the pullback along
  -- `φ` are equal by definition, so the `eqToHom` that joins them is the identity
  simp only [Iso.trans_hom, eqToIso.hom]
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  -- the comparison along the footprint maps, through the one along `e`; the comparisons along
  -- `ψ` then cancel, and the slice isomorphisms are related by `hsl`
  simp only [← Category.assoc] at hfp
  rw [← Iso.comp_inv_eq] at hfp
  simp only [Category.assoc] at hfp
  rw [Functor.map_comp, Category.assoc, ← hfp, Iso.inv_hom_id_map_assoc, reassoc_of% hsl]

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
