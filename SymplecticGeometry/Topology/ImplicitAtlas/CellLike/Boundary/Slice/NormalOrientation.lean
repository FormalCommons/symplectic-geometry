/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphInterior
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.InteriorLocalHomeomorph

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

It is the case `f = φ_J`, `f' = φ_I` of
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph`
(`OrientationSheaf/Slice/InteriorLocalHomeomorph.lean`), whose hypotheses on the transports are
`pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph`
(`OrientationSheaf/HomeomorphInterior.lean`). That lemma speaks of the preimage `φ_J⁻¹(D)` with
the normal coordinate `ν ∘ φ_J`, which equal `D'` (`boundaryRegStratumIic_preimage_regLocusSlice`)
and the normal coordinate of `σ'` (`kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp`) only up to
equality; a private step restates it with these, and the orientation sheaves read through
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`, as variables with equations, which it
substitutes. The proof follows that of `sliceNormalOrientationIso_regStratumIicOrientationIso`
(`CellLike/SliceTopStratum.lean`), which applies the same lemma to the inclusions of closed strata
of full dimension.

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

section Generic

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

open Manifold Module in
/-- `IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph` for homeomorphisms
`f : Y ≃ₜ Z`, `f' : Y' ≃ₜ Z'`, restated so that each object that its caller has only up to
equality is a variable with an equation, which the proof substitutes: sheaves `O` equal to the
orientation sheaves, maps of `TopCat` equal to `f` and `f'`, a slice `D` equal to `f⁻¹(C)` with
a normal coordinate `ν'` equal to `ν ∘ f`, and a map `a : D → C` over `f`. The slice
comparisons are written with these equalities as `eqToHom`, as in
`regStratumSliceNormalOrientationIso_hom`. -/
private theorem sliceOrientationSheafIso_comm_of_homeomorph_aux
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
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal D))).map θ) ≫
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal D))).map
          (eqToHom hOY)) ≫
      (hN.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k IY' IY' ψ hψ).inv ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ψ)).map (eqToHom hOY'.symm)) =
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) hsqJ).hom.app OZ) ≫
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        a).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) a).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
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
  have key := IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph k hEY hEY'
    f.toContinuousMap _ f'.toContinuousMap _ _ _ cY cY' hθ hθ' hN' hN ψC hψC ψ hψ
    (fun x ↦ ConcreteCategory.congr_hom hsqI x)
  -- the identifications of iterated pullbacks around a square do not depend on how its
  -- diagonal is written
  have hc : ∀ {P Q R U : TopCat.{u}} {f₁ : P ⟶ Q} {g₁ : Q ⟶ U} {f₂ : P ⟶ R} {g₂ : R ⟶ U}
      {h₁ h₂ : P ⟶ U} (e₁ : f₁ ≫ g₁ = h₁) (e₂ : f₂ ≫ g₂ = h₁) (e₁' : f₁ ≫ g₁ = h₂)
      (e₂' : f₂ ≫ g₂ = h₂) (G : U.Sheaf (ModuleCat.{u} k)),
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₁).hom.app G ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₂).inv.app G =
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₁').hom.app G ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₂').inv.app G := by
    intros
    subst_vars
    rfl
  rw [Sheaf.pullbackCompIsoOfComm_hom_app, Sheaf.pullbackCompIsoOfComm_inv_app,
    hc hsqJ rfl rfl hsqJ.symm, hc rfl hsqI hsqI.symm rfl]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Functor.map_comp, Category.assoc] at key ⊢
  exact key

end Generic

variable (k : Type u) [CommRing k]

/-- The twist by `k ⊗ o(E_(J∖I))`. -/
local notation3:max "𝕆 " I:max J:max =>
  ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))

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
    (sheafCompose _ (𝕆 I J)).map ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ.isManifoldBoundaryPair_regStratumIic J s)
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic J s)
          (σ.boundaryRegStratumIicHomeomorph J s)).hom) ≫
      (σ.boundaryStratification.regStratumSliceNormalOrientationIso k h s).hom =
    (sheafCompose _ (𝕆 I J)).map ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)).hom.app _) ≫
      (Sheaf.pullbackSheafComposeIso (𝕆 I J) (isoOfHomeo (X := of _) (Y := of _)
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
          (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s)
          (σ.boundaryRegStratumIicHomeomorph I s)).hom := by
  have hY := σ.isManifoldBoundaryPair_regStratumIic
  have hY' := σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic
  have hfp := σ.regLocusSliceFootprint_mem_regStratumIic_iff h (s : S)
  have hfp' := σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s
  let := (hY J s).chartedSpace
  let := (hY I s).chartedSpace
  let := (hY' J s).chartedSpace
  let := (hY' I s).chartedSpace
  rw [regStratumSliceNormalOrientationIso_hom, regStratumSliceNormalOrientationIso_hom]
  exact sliceOrientationSheafIso_comm_of_homeomorph_aux k rfl rfl
    (σ.boundaryRegStratumIicHomeomorph J s) (σ.boundaryRegStratumIicHomeomorph I s) _
    (isoOfHomeo_hom _) _ (isoOfHomeo_hom _) _ ((hY J s).orientationSheaf_def k) _
    ((hY' J s).orientationSheaf_def k) _ ((hY I s).orientationSheaf_def k) _
    ((hY' I s).orientationSheaf_def k) _ _ inferInstance inferInstance
    (pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k (hY J s) (hY' J s) _)
    (pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k (hY I s) (hY' I s) _)
    (σ.isNormalCoordinate_regStratumSlice h s)
    (σ.kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp s)
    (σ.boundaryRegStratumIic_preimage_regLocusSlice h s)
    (σ.boundaryStratification.isNormalCoordinate_regStratumSlice h s)
    _ (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h hfp) _
    (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceInterFootprint h
      hfp') _ _ _

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
