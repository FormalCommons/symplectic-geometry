/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# The slice isomorphism of the boundary stratification through the slice of `σ`

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by `(S, ∂S)`,
`𝒜' = 𝒜.boundaryAtlas` its boundary atlas and `σ' = σ.boundaryStratification`. For `h : I ⊆ J`
and a boundary face `s`, write `f = boundaryRegStratumIicHomeomorph J s : Y'_J ≃ₜ Y_J^s` for the
identification of the closed strata of `s`, `C` for the slice `𝒜.regLocusSlice h`, `C'` for the
slice of `𝒜'`, `D = f ⁻¹' (Y_J^s ↓∩ C) ⊆ Y'_J` and `D' = Y'_J ↓∩ C'`. The slice comparison
`σ'.regStratumSliceNormalOrientationIso` is built on `D'` from the normal coordinate `ν'` of
`σ'.isNormalCoordinate_regStratumSlice h s`, while the lemma that compares slice isomorphisms
along a local homeomorphism, applied to `f` (`SymplecticGeometry.IsNormalCoordinate`'s lemma
`sliceOrientationSheafIso_comm_of_isLocalHomeomorph`), speaks of the slice isomorphism of `D` for
the normal coordinate `ν ∘ f`, `ν` that of `σ.isNormalCoordinate_regStratumSlice h s`. This file
relates the two.

## Main results

* `boundaryRegStratumIic_preimage_regLocusSlice`: `D' = D`, by
  `mem_regLocusSlice_boundaryAtlas_iff`.
* `isNormalCoordinate_boundaryRegStratumIicHomeomorph_preimage_regStratumSlice`: `ν ∘ f` is a
  normal coordinate of `D` for the charts of `Y'_J`, by
  `SymplecticGeometry.IsNormalCoordinate.comp_of_finrank_eq`.
* `kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp`: `ν' = ν ∘ f`.
* `pullback_map_sliceOrientationSheafIso_boundaryRegStratumIicHomeomorph_preimage`: the pullback
  along `D' ≃ₜ D` (`Homeomorph.setCongr`) of the slice isomorphism of `ν ∘ f`, followed by the
  comparison `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along it, is the slice
  isomorphism of `ν'`, after the twist is moved past the pullback and the pullbacks along the two
  factorizations of `D' → Y'_J` are identified. It is the case of the identity of `Y'_J`, with the
  identity as the linear equivalence of the normal spaces, of
  `SymplecticGeometry.IsNormalCoordinate`'s lemma
  `pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq`, as
  `pushforward_map_sliceOrientationSheafIso_regLocusSlice_boundary` (in the namespace
  `TauCeti.ImplicitAtlasWithBoundary`)
  applies its pushforward form to the regular loci.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalClosed Set Set.Notation SymplecticGeometry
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
  {I J : Finset A} (h : I ⊆ J) (s : bdS)

/-- The part of the slice of the boundary atlas in the closed stratum of `s` of the boundary
stratification is the preimage, under `boundaryRegStratumIicHomeomorph J s`, of the part
`Y_J^s ↓∩ C_IJ` of the slice of `𝒜` in the closed stratum `Y_J^s` of `σ`. -/
theorem boundaryRegStratumIic_preimage_regLocusSlice :
    σ.boundaryStratification.regStratumIic J s ↓∩
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h =
      σ.boundaryRegStratumIicHomeomorph J s ⁻¹' (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) := by
  ext y
  rw [mem_preimage, mem_preimage, mem_preimage, coe_boundaryRegStratumIicHomeomorph_apply]
  exact 𝒜.mem_regLocusSlice_boundaryAtlas_iff

/-- **The normal coordinate of the slice of `σ`, read in the boundary stratification.** The
normal coordinate `s_(J∖I)` of the slice `C_IJ ∩ Y_J^s` of `σ`
(`isNormalCoordinate_regStratumSlice`), composed with `boundaryRegStratumIicHomeomorph J s`, is a
normal coordinate of the preimage of that slice, for the charts of the closed stratum of `s` of
the boundary stratification. -/
theorem isNormalCoordinate_boundaryRegStratumIicHomeomorph_preimage_regStratumSlice :
    letI := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
    IsNormalCoordinate
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      ((fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
        ∘ σ.boundaryRegStratumIicHomeomorph J s)
      (σ.boundaryRegStratumIicHomeomorph J s ⁻¹' (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) :=
  letI := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  (σ.isNormalCoordinate_regStratumSlice h s).comp_of_finrank_eq
    (σ.boundaryRegStratumIicHomeomorph J s).isLocalHomeomorph rfl

/-- The normal coordinate `s_(J∖I)` of the boundary atlas on the closed stratum of `s` of the
boundary stratification is the normal coordinate `s_(J∖I)` of `𝒜` on `Y_J^s` after
`boundaryRegStratumIicHomeomorph J s`. -/
theorem kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp :
    (fun y : σ.boundaryStratification.regStratumIic J s ↦
        kuranishiSdiff 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.kuranishi I J
          ((y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J) : 𝒜.boundary J)) =
      (fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
        ∘ σ.boundaryRegStratumIicHomeomorph J s := by
  funext y α
  simp

section OrientationSheaf

variable (k : Type u) [CommRing k]

/-- **The slice isomorphism of the boundary stratification through the preimage of the slice of
`σ`.** Write `f = boundaryRegStratumIicHomeomorph J s`, `Y'_J` for the closed stratum of `s` of
the boundary stratification with its charts, `D = f ⁻¹' (Y_J^s ↓∩ C_IJ)`, `D'` for the part of
the slice of the boundary atlas in `Y'_J`, `φ : D' ≃ₜ D` for `Homeomorph.setCongr` of
`boundaryRegStratumIic_preimage_regLocusSlice`, `i`, `i'` for the inclusions of `D`, `D'`, and
`Hom(Λ, -)` for the twist by `Λ = k ⊗ o(E_(J∖I))`. Two morphisms
`φ^* Hom(Λ, i^* 𝔬_(Y'_J)) ⟶ 𝔬_(D')` agree:

* `φ^*` of the slice isomorphism of `D` for the normal coordinate `ν ∘ f`
  (`isNormalCoordinate_boundaryRegStratumIicHomeomorph_preimage_regStratumSlice`), then the
  comparison `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `φ`;
* the twist moved past `φ^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification of the pullbacks along `i ∘ φ = id ∘ i'` and of `i'^*` of the comparison
  `orientationSheafPullbackIsoOfFinrankEq` along the identity of `Y'_J`, then the slice
  isomorphism of `D'` for the normal coordinate of `σ'.isNormalCoordinate_regStratumSlice h s`,
  on which `σ'.regStratumSliceNormalOrientationIso` is built. -/
theorem pullback_map_sliceOrientationSheafIso_boundaryRegStratumIicHomeomorph_preimage :
    letI := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
    letI := (σ.isNormalCoordinate_boundaryRegStratumIicHomeomorph_preimage_regStratumSlice h
      s).chartedSpace
    letI := (σ.boundaryStratification.isNormalCoordinate_regStratumSlice h s).chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{u} k) (TopCat.ofHom (Homeomorph.setCongr
        (σ.boundaryRegStratumIic_preimage_regLocusSlice h s)).toContinuousMap)).map
        ((σ.isNormalCoordinate_boundaryRegStratumIicHomeomorph_preimage_regStratumSlice h
          s).sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k
        (modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
        (modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat) rfl
        (Homeomorph.setCongr (σ.boundaryRegStratumIic_preimage_regLocusSlice h s))).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (TopCat.ofHom (Homeomorph.setCongr
          (σ.boundaryRegStratumIic_preimage_regLocusSlice h s)).toContinuousMap)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.subtypeVal
            (σ.boundaryRegStratumIicHomeomorph J s ⁻¹'
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).obj
          (orientationSheaf k (σ.boundaryStratification.regStratumIic J s)
            (modelWithCornersHalfSpaceOrSelf.{u}
              (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat))) ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := TopCat.ofHom (Homeomorph.setCongr
              (σ.boundaryRegStratumIic_preimage_regLocusSlice h s)).toContinuousMap)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal (σ.boundaryRegStratumIicHomeomorph J s ⁻¹'
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal
                (σ.boundaryStratification.regStratumIic J s ↓∩
                  𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)) ≫
              TopCat.ofHom (Homeomorph.refl _).toContinuousMap)
            (by ext; rfl)).hom.app
            (orientationSheaf k (σ.boundaryStratification.regStratumIic J s)
              (modelWithCornersHalfSpaceOrSelf.{u}
                (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat)) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal
                (σ.boundaryStratification.regStratumIic J s ↓∩
                  𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))
            (g := TopCat.ofHom (Homeomorph.refl _).toContinuousMap) rfl).inv.app
            (orientationSheaf k (σ.boundaryStratification.regStratumIic J s)
              (modelWithCornersHalfSpaceOrSelf.{u}
                (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat)) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.subtypeVal
            (σ.boundaryStratification.regStratumIic J s ↓∩
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
            (orientationSheafPullbackIsoOfFinrankEq k
              (modelWithCornersHalfSpaceOrSelf.{u}
                (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat)
              (modelWithCornersHalfSpaceOrSelf.{u}
                (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat) rfl
              (Homeomorph.refl _)).hom) ≫
      ((σ.boundaryStratification.isNormalCoordinate_regStratumSlice h s).sliceOrientationSheafIso
        k).hom := by
  let := (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  have key :=
    (σ.isNormalCoordinate_boundaryRegStratumIicHomeomorph_preimage_regStratumSlice h
      s).pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq k
      (σ.boundaryStratification.isNormalCoordinate_regStratumSlice h s) rfl rfl
      (Homeomorph.refl _)
      (Homeomorph.setCongr (σ.boundaryRegStratumIic_preimage_regLocusSlice h s))
      (fun _ ↦ rfl) (ContinuousLinearEquiv.refl ℝ _)
      (σ.kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp s)
  rw [key]
  -- the twist by the identity of `E_(J∖I)` is the identity
  simp only [ContinuousLinearEquiv.toLinearEquiv_refl, LinearEquiv.orientationModuleEquiv_refl,
    LinearEquiv.baseChange_refl, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap,
    ModuleCat.ofHom_id, MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp]

end OrientationSheaf

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
