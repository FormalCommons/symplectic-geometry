/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.RegStratumComap
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# The slice comparison of the closed strata under a change of poset

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a poset `S`, let
`e : S' ≃o S` be an order isomorphism, and let `σ.comap e hdim hbdS` be the stratification of the
same atlas by `S'` (`CellLike/Comap.lean`). For `I ⊆ J` and `s' : S'`, write `Y'_J`, `Y'_I` for
the closed strata of `s'` of the change of poset, `Y_J`, `Y_I` for those of `e s'` of `σ`, `C` for
the slice of `X_J^reg` over `X_I^reg`, and `W' = Y'_J ↓∩ C`, `W = Y_J ↓∩ C`. The closed strata
agree as subsets of the regular loci (`regStratumIic_comap`), so `W'` and `W` are the same points.

* `comapRegStratumIicSliceHomeomorph e hdim hbdS h s'`: the homeomorphism `W' ≃ₜ W`, the
  restriction (`Homeomorph.subtype`) of `comapRegStratumIicHomeomorph e hdim hbdS J s'`.
* `ofHom_comapRegStratumIicSliceHomeomorph_comp_subtypeVal` and
  `ofHom_comapRegStratumIicSliceHomeomorph_comp_regLocusSliceInterFootprint`: it commutes with the
  inclusions of `W'`, `W` into `Y'_J`, `Y_J` and with the footprint maps into `Y'_I`, `Y_I`, along
  `comapRegStratumIicHomeomorph` at `J` and at `I`, as squares of `TopCat`.
* The main theorem,
  `pullback_map_regStratumSliceNormalOrientationIso_hom_comp_comapRegStratumIicOrientationSheafIso`:
  the slice comparisons `regStratumSliceNormalOrientationIso` of `σ.comap e hdim hbdS` at `s'` and
  of `σ` at `e s'` agree under `W' ≃ₜ W` and the comparisons
  `comapRegStratumIicOrientationSheafIso` of the orientation sheaves of the closed strata at `J`
  and `I`. Unlike the relabelling, the change of poset keeps the index set, so the normal factor
  `E_(J ∖ I)` is the same on both sides and no identification of normal factors enters.

The statements follow those of `CellLike/SliceOrientation/Relabel.lean`, for the change of poset
in place of the relabelling, and the proof follows the proof of
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso`
there: once the
orientation sheaves of the closed strata are read in their charts
(`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`), it applies
`SymplecticGeometry.IsNormalCoordinate`
`.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv`
to the normal coordinates `isNormalCoordinate_regStratumSlice`, along
`comapRegStratumIicHomeomorph` at `J` and `I`, with the identity of the normal factor, whose twist
is removed as in
`SymplecticGeometry.IsNormalCoordinate`
`.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq_of_eq_comp`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, condition 3).
-/

public section

noncomputable section

open CategoryTheory Set TopCat SymplecticGeometry MonoidalClosed Set.Notation

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {S S' : Type*} [Preorder S] [Preorder S'] {dim : S → ℤ} {dim' : S' → ℤ}
  {bdS : LowerSet S} {bdS' : LowerSet S'} (σ : 𝒜.CellLikeStratification S dim bdS)
  (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')

/-- For `I ⊆ J` and `s' : S'`, the part of the slice `C_IJ` in the closed stratum of `s'` of the
change of poset `σ.comap e hdim hbdS` at `J` is homeomorphic to its part in the closed stratum
`Y_J^(e s')` of `σ`, by the restriction of `comapRegStratumIicHomeomorph e hdim hbdS J s'`, the
identity on the points of `X_J^reg`. -/
def comapRegStratumIicSliceHomeomorph {I J : Finset A} (h : I ⊆ J) (s' : S') :
    (σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h ≃ₜ
      σ.regStratumIic J (e s') ↓∩ 𝒜.regLocusSlice h :=
  (σ.comapRegStratumIicHomeomorph e hdim hbdS J s').subtype fun y ↦ by
    rw [mem_preimage, mem_preimage, coe_comapRegStratumIicHomeomorph_apply]

/-- `comapRegStratumIicSliceHomeomorph` is the restriction of `comapRegStratumIicHomeomorph`. -/
theorem comapRegStratumIicSliceHomeomorph_def {I J : Finset A} (h : I ⊆ J) (s' : S') :
    σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s' =
      (σ.comapRegStratumIicHomeomorph e hdim hbdS J s').subtype fun y ↦ by
        rw [mem_preimage, mem_preimage, coe_comapRegStratumIicHomeomorph_apply] :=
  (rfl)

/-- The homeomorphism `comapRegStratumIicSliceHomeomorph` is `comapRegStratumIicHomeomorph` on
the points of the closed strata. -/
@[simp]
theorem coe_comapRegStratumIicSliceHomeomorph_apply {I J : Finset A} (h : I ⊆ J) (s' : S')
    (y : (σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h) :
    (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s' y : σ.regStratumIic J (e s')) =
      σ.comapRegStratumIicHomeomorph e hdim hbdS J s' y := by
  rw [comapRegStratumIicSliceHomeomorph_def, Homeomorph.subtype_apply_coe]

/-- For `I ⊆ J` and `s' : S'`, `comapRegStratumIicSliceHomeomorph` and
`comapRegStratumIicHomeomorph e hdim hbdS J s'` commute with the inclusions of the parts of the
slice into the closed strata of `s'` of the change of poset and of `e s'` of `σ` at `J`, as a
square of morphisms of `TopCat`, with the latter through `TopCat.isoOfHomeo`. -/
theorem ofHom_comapRegStratumIicSliceHomeomorph_comp_subtypeVal {I J : Finset A} (h : I ⊆ J)
    (s' : S') :
    ofHom (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s').toContinuousMap ≫
      ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J (e s') ↓∩ 𝒜.regLocusSlice h)) =
    ofHom (ContinuousMap.subtypeVal
        ((σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h)) ≫
      (isoOfHomeo (X := of _) (Y := of _)
        (σ.comapRegStratumIicHomeomorph e hdim hbdS J s')).hom := by
  ext y : 1
  exact σ.coe_comapRegStratumIicSliceHomeomorph_apply e hdim hbdS h s' y

/-- For `I ⊆ J` and `s' : S'`, `comapRegStratumIicSliceHomeomorph` and
`comapRegStratumIicHomeomorph e hdim hbdS I s'` commute with the footprint maps of the parts of the
slice into the closed strata of `s'` of the change of poset and of `e s'` of `σ` at `I`, as a
square of morphisms of `TopCat`, with the latter through `TopCat.isoOfHomeo`. -/
theorem ofHom_comapRegStratumIicSliceHomeomorph_comp_regLocusSliceInterFootprint
    {I J : Finset A} (h : I ⊆ J) (s' : S') :
    ofHom (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s').toContinuousMap ≫
      ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h (e s'))) =
    ofHom (𝒜.regLocusSliceInterFootprint h
        ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')) ≫
      (isoOfHomeo (X := of _) (Y := of _)
        (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom := by
  ext y : 1
  refine Subtype.ext ?_
  simp only [ConcreteCategory.comp_apply, isoOfHomeo_hom, hom_ofHom,
    Homeomorph.coe_toContinuousMap, coe_regLocusSliceInterFootprint_apply,
    coe_comapRegStratumIicHomeomorph_apply]
  refine congrArg (𝒜.regLocusSliceFootprint h) (Subtype.ext ?_)
  rw [ContinuousMap.coe_preimageValInclusion_apply, ContinuousMap.coe_preimageValInclusion_apply,
    coe_comapRegStratumIicSliceHomeomorph_apply, coe_comapRegStratumIicHomeomorph_apply]

variable (k : Type u) [CommRing k]

/-- **The slice comparison of the closed strata commutes with the change of poset.** For `I ⊆ J`
and `s' : S'`, write `W'` for the part of the slice `C_IJ` in the closed stratum of `s'` of
`σ.comap e hdim hbdS` at `J`, and `W` for its part in the closed stratum `Y_J^(e s')` of `σ`.
Write `φ : W' ≃ₜ W` for `comapRegStratumIicSliceHomeomorph`, `φ_J`, `φ_I` for
`comapRegStratumIicHomeomorph` at `J` and `I`, `i`, `i'` for the inclusions of `W`, `W'` into the
closed strata at `J`, `ψ`, `ψ'` for their footprint maps into the closed strata at `I`, and `R_J`,
`R_I` for `comapRegStratumIicOrientationSheafIso` at `J` and `I`. Two morphisms agree:

* `φ^*` of `regStratumSliceNormalOrientationIso` of `σ` at `I ⊆ J` and `e s'`, then the
  identification `φ^* ψ^* ≅ ψ'^* φ_I^*` for the square of the footprint maps, then `ψ'^*` of
  `R_I`;
* the twist by `k ⊗ o(E_(J ∖ I))` moved past `φ^*`, then, inside the twist, the identification
  `φ^* i^* ≅ i'^* φ_J^*` of the pullbacks along the two factorizations of `W' → Y_J^(e s')`,
  followed by `i'^*` of `R_J`; then `regStratumSliceNormalOrientationIso` of `σ.comap e hdim hbdS`
  at `I ⊆ J` and `s'`. -/
theorem
  pullback_map_regStratumSliceNormalOrientationIso_hom_comp_comapRegStratumIicOrientationSheafIso
    {I J : Finset A} (h : I ⊆ J) (s' : S') :
    (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s').toContinuousMap)).map
        (σ.regStratumSliceNormalOrientationIso k h (e s')).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (f := ofHom (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s').toContinuousMap)
        (g := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h (e s'))))
        (f' := ofHom (𝒜.regLocusSliceInterFootprint h
          ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')))
        (g' := (isoOfHomeo (X := of _) (Y := of _)
          (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom)
        (σ.ofHom_comapRegStratumIicSliceHomeomorph_comp_regLocusSliceInterFootprint e hdim hbdS
          h s')).hom.app
        ((σ.isManifoldBoundaryPair_regStratumIic I (e s')).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s')))).map
        (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s').hom =
    (Sheaf.pullbackSheafComposeIso 𝕆[k, E](I, J)
        (ofHom (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s').toContinuousMap)).hom.app
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (σ.regStratumIic J (e s') ↓∩ 𝒜.regLocusSlice h)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic J (e s')).orientationSheaf k)) ≫
      (sheafCompose _ 𝕆[k, E](I, J)).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s').toContinuousMap)
            (g := ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic J (e s') ↓∩ 𝒜.regLocusSlice h)))
            (h := ofHom (ContinuousMap.subtypeVal
                ((σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h)) ≫
              (isoOfHomeo (X := of _) (Y := of _)
                (σ.comapRegStratumIicHomeomorph e hdim hbdS J s')).hom)
            (σ.ofHom_comapRegStratumIicSliceHomeomorph_comp_subtypeVal e hdim hbdS h s')).hom.app
            ((σ.isManifoldBoundaryPair_regStratumIic J (e s')).orientationSheaf k) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (ContinuousMap.subtypeVal
              ((σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h)))
            (g := (isoOfHomeo (X := of _) (Y := of _)
              (σ.comapRegStratumIicHomeomorph e hdim hbdS J s')).hom)
            rfl).inv.app
            ((σ.isManifoldBoundaryPair_regStratumIic J (e s')).orientationSheaf k) ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              ((σ.comap e hdim hbdS).regStratumIic J s' ↓∩ 𝒜.regLocusSlice h)))).map
            (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS J k s').hom) ≫
      ((σ.comap e hdim hbdS).regStratumSliceNormalOrientationIso k h s').hom := by
  have hC := σ.isNormalCoordinate_regStratumSlice h (e s')
  have hC' := (σ.comap e hdim hbdS).isNormalCoordinate_regStratumSlice h s'
  let := (σ.isManifoldBoundaryPair_regStratumIic J (e s')).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I (e s')).chartedSpace
  let := ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic J s').chartedSpace
  let := ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s').chartedSpace
  let := hC.chartedSpace
  let := hC'.chartedSpace
  -- the naturality of the slice comparisons followed by the inverse comparisons along the
  -- footprint maps into the closed strata at `I`, for `comapRegStratumIicHomeomorph` at `J` and
  -- `I` and the identity of the normal factor
  open IsNormalCoordinate in
  have key :=
pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv k
    (modelWithCornersHalfSpaceOrSelf
      (dim (e s') + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
    (modelWithCornersHalfSpaceOrSelf
      (dim' s' + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
    hC hC' (by rw [hdim]) (by rw [hdim])
    (σ.comapRegStratumIicHomeomorph e hdim hbdS J s')
    (σ.comapRegStratumIicSliceHomeomorph e hdim hbdS h s')
    (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')
    (σ.coe_comapRegStratumIicSliceHomeomorph_apply e hdim hbdS h s')
    (ContinuousLinearEquiv.refl ℝ _) (funext fun y ↦ by
      rw [Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.coe_refl', id_eq,
        coe_comapRegStratumIicHomeomorph_apply])
    (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h (e s')))
    (𝒜.regLocusSliceInterFootprint h
      ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s'))
    (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h (e s')))
    (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
      ((σ.comap e hdim hbdS).regLocusSliceFootprint_mem_regStratumIic_iff h s'))
    (fun x ↦ ConcreteCategory.congr_hom
      (σ.ofHom_comapRegStratumIicSliceHomeomorph_comp_regLocusSliceInterFootprint e hdim hbdS
        h s') x)
  -- the twist by the identity of the normal factor is the identity
  simp only [ContinuousLinearEquiv.toLinearEquiv_refl, LinearEquiv.orientationModuleEquiv_refl,
    LinearEquiv.baseChange_refl, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap,
    ModuleCat.ofHom_id, MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app,
    Category.id_comp] at key
  rw [regStratumSliceNormalOrientationIso_hom, regStratumSliceNormalOrientationIso_hom,
    comapRegStratumIicOrientationSheafIso_def, comapRegStratumIicOrientationSheafIso_def,
    IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def,
    IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  -- read the orientation sheaves of the four closed strata in their charts
  generalize (σ.isManifoldBoundaryPair_regStratumIic J (e s')).orientationSheaf_def k = e₁
  generalize (σ.isManifoldBoundaryPair_regStratumIic J (e s')).orientationSheaf k = F₁ at e₁ ⊢
  subst e₁
  generalize (σ.isManifoldBoundaryPair_regStratumIic I (e s')).orientationSheaf_def k = e₂
  generalize (σ.isManifoldBoundaryPair_regStratumIic I (e s')).orientationSheaf k = F₂ at e₂ ⊢
  subst e₂
  generalize ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic J s').orientationSheaf_def
    k = e₃
  generalize ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic J s').orientationSheaf k =
    F₃ at e₃ ⊢
  subst e₃
  generalize ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s').orientationSheaf_def
    k = e₄
  generalize ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s').orientationSheaf k =
    F₄ at e₄ ⊢
  subst e₄
  simp only [eqToHom_refl, eqToIso_refl, Functor.mapIso_refl, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  -- the pullbacks along `comapRegStratumIicHomeomorph` at `J` and `I` are written with
  -- `TopCat.isoOfHomeo` here and with `TopCat.ofHom` in `key`; the equalities
  -- `TopCat.isoOfHomeo_hom` that join them go into the comparisons of the commutative squares
  rw [← Sheaf.pullbackCompIsoOfComm_hom_app_assoc] at key ⊢
  simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp (Sheaf.pullback _ _), Category.assoc]
    at key ⊢
  simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rw [Sheaf.pullbackCompIsoOfComm_hom_app_comp_pullback_map_eqToHom_assoc
      (hg := isoOfHomeo_hom _),
    Sheaf.pullbackCompIsoOfComm_hom_app_comp_pullback_map_eqToHom_assoc
      (hg := isoOfHomeo_hom _)]
  exact key

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
