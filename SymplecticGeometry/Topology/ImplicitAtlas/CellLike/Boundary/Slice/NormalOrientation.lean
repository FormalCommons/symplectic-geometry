/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The slice comparisons of the closed strata of the boundary stratification and of `σ`

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by `(S, ∂S)`,
`𝒜' = 𝒜.boundaryAtlas` its boundary atlas and `σ' = σ.boundaryStratification`. For `h : I ⊆ J`
and a boundary face `s`, write `Y'_I`, `Y'_J` for the closed strata of `s` of `σ'` and `Y_I`,
`Y_J` for those of `σ`, `φ_I : Y'_I ≃ₜ Y_I` and `φ_J : Y'_J ≃ₜ Y_J` for
`boundaryRegStratumIicHomeomorph`, and `φ : D' ≃ₜ D` for the homeomorphism
`boundaryRegStratumSliceHomeomorph h s` between the parts `D' ⊆ Y'_J` and `D ⊆ Y_J` of the slices
of `𝒜'` and `𝒜`.

* `regStratumSliceNormalOrientationIso_boundaryStratification`: the slice comparison
  `regStratumSliceNormalOrientationIso` of `σ'` on `D'`, with the transports of orientation
  sheaves
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
  along `φ_J` (inside the twist) and along `φ_I` (after the footprint map), is the inverse image
  along `φ` of the slice comparison of `σ` on `D`, between the identifications of iterated
  inverse images around the squares `ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph` and
  `ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph`. There is no sign.

It is the case `σ' = σ.boundaryStratification`, `I' = I`, `J' = J`, with `M` the identity of
`E_(J ∖ I)`, of `pullback_map_regStratumSliceNormalOrientationIso_hom_of_homeomorph`
(`CellLike/SliceOrientation/Basic.lean`): the normal coordinates correspond by
`kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp`, and the footprint maps by
`ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph`. The precomposition
with the identity twist drops out, as in
`pullback_map_regStratumSliceNormalOrientationIso_hom_of_homeomorph_of_eq`, and the rest is a
rearrangement: the two lemmas read the pullback along `φ` through `TopCat.isoOfHomeo` and
`TopCat.ofHom`, and identify the iterated inverse images around the two squares in opposite
directions (`TopCat.Sheaf.pullbackCompIsoOfComm_symm_hom_app`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalClosed Set Set.Notation TopCat SymplecticGeometry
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

variable (k : Type u) [CommRing k]

open IsManifoldBoundaryPair in
/-- **The slice comparisons of the boundary stratification and of `σ`.** For `I ⊆ J` and a
boundary face `s`, write `D'` for the part of the slice of the boundary atlas in the closed stratum
`Y'_J` of `s` of `σ' = σ.boundaryStratification`, `D = Y_J^s ↓∩ C_IJ` for that of `σ`,
`i' : D' → Y'_J`, `i : D → Y_J^s` for the inclusions, `ψ' : D' → Y'_I`, `ψ : D → Y_I^s` for the
footprint maps, `φ_J`, `φ_I` for `boundaryRegStratumIicHomeomorph J s` and `… I s`, and
`φ : D' ≃ₜ D` for `boundaryRegStratumSliceHomeomorph h s`, so that `i' ≫ φ_J = φ ≫ i` and
`ψ' ≫ φ_I = φ ≫ ψ`. Write `θ_J : φ_J^* o_(Y_J^s) ≅ o_(Y'_J)` and `θ_I : φ_I^* o_(Y_I^s) ≅ o_(Y'_I)`
for the transports
`TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`.
Two morphisms of sheaves of `k`-modules on `D'`, from `Hom(k ⊗ o(E_(J∖I)), i'^* φ_J^* o_(Y_J^s))`
to `ψ'^* o_(Y'_I)`, agree:

* the twist of `i'^* θ_J`, followed by the slice comparison
  `regStratumSliceNormalOrientationIso` of `σ'`;
* the twist of the identification `i'^* φ_J^* ≅ φ^* i^*` of the first square
  (`TopCat.Sheaf.pullbackCompIsoOfComm`), the twist moved past `φ^*`
  (`TopCat.Sheaf.pullbackSheafComposeIso`), `φ^*` of the slice comparison of `σ`, the
  identification `φ^* ψ^* ≅ ψ'^* φ_I^*` of the second square, and `ψ'^* θ_I`.

There is no sign. -/
theorem regStratumSliceNormalOrientationIso_boundaryStratification :
    (sheafCompose _ (𝕆[k, E](I, J))).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ.isManifoldBoundaryPair_regStratumIic J s)
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s) rfl
          (σ.boundaryRegStratumIicHomeomorph J s)).hom) ≫
      (σ.boundaryStratification.regStratumSliceNormalOrientationIso k h s).hom =
    (sheafCompose _ (𝕆[k, E](I, J))).map ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)).hom.app _) ≫
      (Sheaf.pullbackSheafComposeIso (𝕆[k, E](I, J)) (isoOfHomeo (X := of _) (Y := of _)
        (σ.boundaryRegStratumSliceHomeomorph h s)).hom).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.boundaryRegStratumSliceHomeomorph h s)).hom).map
        (σ.regStratumSliceNormalOrientationIso k h s).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s)).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ.isManifoldBoundaryPair_regStratumIic I s)
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s) rfl
          (σ.boundaryRegStratumIicHomeomorph I s)).hom := by
  have key := σ.pullback_map_regStratumSliceNormalOrientationIso_hom_of_homeomorph k
    σ.boundaryStratification h s h s rfl rfl (σ.boundaryRegStratumIicHomeomorph J s)
    (σ.boundaryRegStratumSliceHomeomorph h s) (σ.boundaryRegStratumIicHomeomorph I s)
    (σ.coe_boundaryRegStratumSliceHomeomorph_apply h s) (LinearEquiv.refl ℝ _)
    (fun y ↦ congrFun (σ.kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp s) y)
    (fun x ↦ (ConcreteCategory.congr_hom
      (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s) x).symm)
  -- the twist by the identity of the normal factor is the identity
  simp only [LinearEquiv.orientationModuleEquiv_refl, LinearEquiv.baseChange_refl,
    LinearEquiv.refl_toLinearMap, ModuleCat.ofHom_id, MonoidalClosed.pre_id, sheafCompose_id,
    NatTrans.id_app, Category.id_comp] at key
  -- write the pullback along `φ` with `TopCat.ofHom`, as `key` does; the proofs of the two
  -- squares mention `φ`, so they are reverted for the rewrite
  generalize σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s = w₁
  generalize σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s = w₂
  revert w₁ w₂
  rw [isoOfHomeo_hom (X := of _) (Y := of _) (σ.boundaryRegStratumSliceHomeomorph h s)]
  intro w₁ w₂
  -- the square of the footprint maps read the other way, then `key`
  rw [← Sheaf.pullbackCompIsoOfComm_symm_hom_app, key, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc]
  congr 2
  -- inside the twist, the identifications around the first square cancel
  simp only [Sheaf.pullbackCompIsoOfComm_hom_app, Category.assoc]
  rw [reassoc_of% Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq _ _ w₁ rfl,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
