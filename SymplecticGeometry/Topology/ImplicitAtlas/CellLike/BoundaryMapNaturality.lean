/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
public import SymplecticGeometry.Topology.Sheaves.BaseChange
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph

/-!
# Naturality of the boundary maps of closed strata under homeomorphisms

Let `σ₁` and `σ₂` be cell-like stratifications of two implicit atlases with boundary with the same
groups `Γ` and representations `E`, by preorders `S₁` and `S₂`, where the dimension function of
`σ₁` is that of `σ₂` after a map `e : S₁ → S₂`. For `t < t'` in `S₁` with `e t < e t'` and
`dim (e t') = dim (e t) + 1`, suppose given homeomorphisms `φ_t : Y₁^t ≃ₜ Y₂^{e t}` and
`φ_t' : Y₁^t' ≃ₜ Y₂^{e t'}` of the closed strata of the regular loci at `I`, and
`ψ : ∂Y₁^t' ≃ₜ ∂Y₂^{e t'}` of the boundaries of the closed strata at `t'`, such that `φ_t` and
`φ_t'` commute with the inclusions `Y^t ⊆ Y^t'` and `ψ` is `φ_t'` on `∂Y^t' ⊆ Y^t'`; then `φ_t`
is also `ψ` on `Y^t ⊆ ∂Y^t'`.

* `pushforward_map_regStratumBoundaryMap_of_homeomorph`: the boundary map `regStratumBoundaryMap`
  of `σ₁`, pushed forward along `φ_t` and followed by the transport of orientation sheaves along
  `φ_t`, is the inverse base change isomorphism of the square of the inclusions, followed by the
  inverse image of the transport along `φ_t'` and by the boundary map of `σ₂`. The transports
  are `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair` in the namespace
  `TauCeti.IsManifoldBoundaryPair`, since the closed strata are manifolds with boundary of the same
  dimension, each with charts of its own. The dimension function of `σ₁` must be `dim ∘ e` as a
  term, since these transports ask for the same dimension on both sides.

The proof compares stalks at the points outside `∂Y₁^t`; a homeomorphism of manifolds with
boundary of the same dimension keeps the interior
(`IsLocalHomeomorph.mem_modelWithCorners_interior_iff`), so these are the points that `φ_t`
sends outside `∂Y₂^{e t}`. There both boundary maps are read on stalks
(`stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap`), and the claim is the
naturality of `orientationSheafRestrictMap` and `orientationSheafBoundaryIso` under
homeomorphisms.

Its two cases in the library are the restricted stratification
(`pushforward_map_regStratumBoundaryMap_restrictCellLikeStratification` in
`CellLike/Restrict/Basic.lean`) and the boundary stratification
(`pushforward_map_regStratumBoundaryMap_boundaryStratification` in
`CellLike/Boundary/ClosedStratum.lean`), where the three homeomorphisms are the identity on points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

open _root_.CategoryTheory _root_.TopCat Module SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type u} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d₁ d₂ : ℤ} {𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d₁}
  {𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d₂} {S₁ S₂ : Type*} [Preorder S₁]
  [Preorder S₂] {dim : S₂ → ℤ} {bdS₁ : LowerSet S₁} {bdS₂ : LowerSet S₂} {e : S₁ → S₂}

/-- The model with corners of the charts of a closed stratum or of its boundary, of dimension
`n`. -/
local notation "𝕄 " n:max => modelWithCornersHalfSpaceOrSelf (Int.toNat n)

/-- A homeomorphism `φ : Y₁^t ≃ₜ Y₂^{e t}` of closed strata of the same dimension keeps the
interior: a point that `φ` sends outside `∂Y₂^{e t}` lies outside `∂Y₁^t`. -/
private theorem coe_notMem_regStratumIio_of_homeomorph
    (σ₁ : 𝒜₁.CellLikeStratification S₁ (fun t ↦ dim (e t)) bdS₁)
    (σ₂ : 𝒜₂.CellLikeStratification S₂ dim bdS₂) (I : Finset A) {t : S₁}
    (φ : σ₁.regStratumIic I t ≃ₜ σ₂.regStratumIic I (e t)) (y : σ₁.regStratumIic I t)
    (hy : (φ y : 𝒜₂.regLocus I) ∉ σ₂.regStratumIio I (e t)) :
    (y : 𝒜₁.regLocus I) ∉ σ₁.regStratumIio I t := by
  have h₁ := σ₁.isManifoldBoundaryPair_regStratumIic I t
  have h₂ := σ₂.isManifoldBoundaryPair_regStratumIic I (e t)
  let := h₁.chartedSpace
  let := h₂.chartedSpace
  have hi := (φ.isLocalHomeomorph.mem_modelWithCorners_interior_iff
    (𝕄 (dim (e t) + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)))
    (𝕄 (dim (e t) + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))) rfl y).1
  rw [h₁.interior_chartedSpace, h₂.interior_chartedSpace] at hi
  exact hi hy

/-- The step of `pushforward_map_regStratumBoundaryMap_of_homeomorph` after both boundary maps are
read at stalks: at a point `y'` outside `∂Y₁^t`, the stalk map of `σ₁.regStratumBoundaryMap` at
`y'`, preceded by the map from the stalk of the pushforward along `φ'` at `i₂ (φ y') = φ' (i₁ y')`
to the stalk at `i₁ y'` and followed by the stalk map of the transport along `φ` at `y'`, is the
stalk map at `i₂ (φ y')` of the transport along `φ'` followed by the stalk map of
`σ₂.regStratumBoundaryMap` at `φ y'`. -/
private theorem stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap_of_homeomorph
    (σ₁ : 𝒜₁.CellLikeStratification S₁ (fun t ↦ dim (e t)) bdS₁)
    (σ₂ : 𝒜₂.CellLikeStratification S₂ dim bdS₂) (I : Finset A) (k : Type u) [Ring k]
    {t t' : S₁} (htt' : t < t') (hett' : e t < e t') (hdim : dim (e t') = dim (e t) + 1)
    (φ : σ₁.regStratumIic I t ≃ₜ σ₂.regStratumIic I (e t))
    (φ' : σ₁.regStratumIic I t' ≃ₜ σ₂.regStratumIic I (e t'))
    (ψ : σ₁.regStratumIio I t' ≃ₜ σ₂.regStratumIio I (e t'))
    (hφ : ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) ≫
        (isoOfHomeo (X := of _) (Y := of _) φ').hom =
      (isoOfHomeo (X := of _) (Y := of _) φ).hom ≫
        ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hett'.le)))
    (hψ : ∀ z, (ψ z : 𝒜₂.regLocus I) = φ' (inclusion regStratumIio_subset_regStratumIic z))
    (y' : σ₁.regStratumIic I t) (hy' : (y' : 𝒜₁.regLocus I) ∉ σ₁.regStratumIio I t) :
    (((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ').hom).obj
        ((σ₁.isManifoldBoundaryPair_regStratumIic I t').orientationSheaf
          k)).presheaf.stalkSpecializes
        (specializes_of_eq (ConcreteCategory.congr_hom hφ y')) ≫
      Presheaf.stalkPushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ').hom
        ((σ₁.isManifoldBoundaryPair_regStratumIic I t').orientationSheaf k).presheaf
        (inclusion (regStratumIic_subset_regStratumIic htt'.le) y')) ≫
      (Sheaf.stalkPullbackIso (ModuleCat.{u} k)
        (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
        ((σ₁.isManifoldBoundaryPair_regStratumIic I t').orientationSheaf k) y').hom ≫
      (Presheaf.stalkFunctor (ModuleCat.{u} k) y').map
        (σ₁.regStratumBoundaryMap I k htt' hdim).hom ≫
      ((σ₂.isManifoldBoundaryPair_regStratumIic I
        (e t)).orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k
        (σ₁.isManifoldBoundaryPair_regStratumIic I t) φ y').hom =
    (Presheaf.stalkFunctor (ModuleCat.{u} k)
        (inclusion (regStratumIic_subset_regStratumIic hett'.le) (φ y'))).map
        ((σ₂.isManifoldBoundaryPair_regStratumIic I
          (e t')).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ₁.isManifoldBoundaryPair_regStratumIic I t') φ').hom.hom ≫
      (Sheaf.stalkPullbackIso (ModuleCat.{u} k)
        (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hett'.le)))
        ((σ₂.isManifoldBoundaryPair_regStratumIic I (e t')).orientationSheaf k) (φ y')).hom ≫
      (Presheaf.stalkFunctor (ModuleCat.{u} k) (φ y')).map
        (σ₂.regStratumBoundaryMap I k hett' hdim).hom := by
  have hφψ : ∀ y, ψ (inclusion (regStratumIic_subset_regStratumIio htt') y) =
      inclusion (regStratumIic_subset_regStratumIio hett') (φ y) := fun y ↦
    Subtype.ext ((hψ _).trans (congrArg Subtype.val (ConcreteCategory.congr_hom hφ y)))
  let := (σ₂.isManifoldBoundaryPair_regStratumIic I (e t')).boundary.chartedSpace
  let := (σ₁.isManifoldBoundaryPair_regStratumIic I t').boundary.chartedSpace
  have hR := IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafRestrictMap_hom_naturality k
    (𝕄 (dim (e t') + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1))
    (𝕄 (dim (e t') + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1))
    (σ₂.isManifoldBoundaryPair_regStratumIic I (e t))
    (regStratumIic_subset_regStratumIio hett')
    (isOpen_regStratumIic_diff_regStratumIio hett' hdim)
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
    (σ₁.isManifoldBoundaryPair_regStratumIic I t)
    (regStratumIic_subset_regStratumIio htt')
    (isOpen_regStratumIic_diff_regStratumIio htt' hdim)
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
    ψ φ hφψ y' hy'
  -- read both boundary maps on stalks
  refine Eq.trans ?_ (whisker_eq _ (stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap
    I k hett' hdim _).symm)
  refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker
    (stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap I k htt' hdim y') _))) ?_
  simp only [Category.assoc]
  -- `Eq.trans (whisker_eq …)` in place of `rw` from here on: the stalk at `i₁ y'` of the
  -- pushforward along `φ'` is that of the presheaf pushforward only by unfolding, so the goal is
  -- not type correct at reducible transparency and `rw` finds no instance of the left sides
  -- the naturality of `orientationSheafRestrictMap` along `ψ` and `φ`, and of
  -- `orientationSheafBoundaryIso` along `φ'`, after comparing the two transports of the
  -- orientation sheaf of the boundary of `Y₁^t'`
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ hR))))) ?_
  have hB := (σ₂.isManifoldBoundaryPair_regStratumIic I (e t')).boundary
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (hB.orientationSheaf_def_comp_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_assoc k
      (σ₁.isManifoldBoundaryPair_regStratumIic I t').boundary ψ
      (inclusion (regStratumIic_subset_regStratumIio htt') y') _))))) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _
    (IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality_assoc k
      (σ₁.isManifoldBoundaryPair_regStratumIic I t')
      (σ₂.isManifoldBoundaryPair_regStratumIic I (e t')) φ' ψ hψ
      (inclusion (regStratumIic_subset_regStratumIio htt') y') _))) ?_
  -- the points `ψ (inclusion _ y')` and `inclusion _ (φ y')` of `∂Y₂^{e t'}` are equal (`hφψ`), and
  -- the stalk maps that follow are natural in the point (`eqToHom_naturality`); `erw`: the
  -- points of the goal are `ofHom` and `isoOfHomeo` applied to `y'`, which are the points of the
  -- family only by unfolding these coercions
  erw [reassoc_of% eqToHom_naturality (fun p : σ₂.regStratumIio I (e t') ↦
      (Sheaf.stalkPullbackIso (ModuleCat.{u} k)
          (ofHom (ContinuousMap.inclusion regStratumIio_subset_regStratumIic))
          ((σ₂.isManifoldBoundaryPair_regStratumIic I (e t')).orientationSheaf k) p).hom ≫
        (Presheaf.stalkFunctor (ModuleCat.{u} k) p).map
          ((σ₂.isManifoldBoundaryPair_regStratumIic I
            (e t')).orientationSheafBoundaryIso k).hom.hom ≫
        (Presheaf.stalkFunctor (ModuleCat.{u} k) p).map (eqToHom (hB.orientationSheaf_def k)).hom)
    (hφψ y')]
  -- the stalk map of the transport along `φ'` at `i₁ y'`, moved to the point `i₂ (φ y')`, which is
  -- `φ' (i₁ y')` by `hφ`; what is left are identifications of stalks at equal points
  have hS := Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph (X := of _)
    (Y := of _) φ'
    ((σ₂.isManifoldBoundaryPair_regStratumIic I
      (e t')).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
      (σ₁.isManifoldBoundaryPair_regStratumIic I t') φ') (𝟙 _)
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) y')
  -- `erw`: the identity in `hS` is that of an object of the full subcategory of sheaves, so
  -- `Functor.map_id` and `Category.id_comp` apply only after unfolding its underlying morphism
  erw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.id_comp,
    ← IsManifoldBoundaryPair.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def] at hS
  -- `eqToHom_refl`: the stalks at `(isoOfHomeo φ').hom p` and at `φ' p` agree by unfolding
  replace hS := hS.trans
    (whisker_eq _ ((whisker_eq _ (eqToHom_refl _ _)).trans (Category.comp_id _)))
  -- `erw`: the two ends of this `eqToHom` are the stalks at `ofHom (inclusion _) y'` and at
  -- `inclusion _ y'`, which are equal only by unfolding `ofHom`
  erw [eqToHom_refl, Category.id_comp, Category.assoc]
  refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker hS.symm _))) ?_
  refine Eq.trans ((Category.assoc _ _ _).symm.trans ((eq_whisker
    (Presheaf.stalkSpecializes_stalkFunctor_map _ _) _).trans (Category.assoc _ _ _))) ?_
  refine whisker_eq _ ?_
  rw [← TopCat.Presheaf.eqToHom_congrArg_stalk _ (ConcreteCategory.congr_hom hφ y').symm,
    eqToHom_trans_assoc]
  -- `erw`: the target of the first `eqToHom` and the source of the second are one stalk, its point
  -- written once through the coercions `ofHom` and `isoOfHomeo` and once without them
  erw [eqToHom_trans_assoc]
  -- the two sides differ only in writing the points `i₂ (φ y')` through `ofHom` and `isoOfHomeo`
  rfl

/-- The statement of `pushforward_map_regStratumBoundaryMap_of_homeomorph` at the stalk at `φ y'`,
for a point `y'` outside `∂Y₁^t`. -/
private theorem stalkFunctor_map_pushforward_map_regStratumBoundaryMap_of_homeomorph
    (σ₁ : 𝒜₁.CellLikeStratification S₁ (fun t ↦ dim (e t)) bdS₁)
    (σ₂ : 𝒜₂.CellLikeStratification S₂ dim bdS₂) (I : Finset A) (k : Type u) [Ring k]
    {t t' : S₁} (htt' : t < t') (hett' : e t < e t') (hdim : dim (e t') = dim (e t) + 1)
    (φ : σ₁.regStratumIic I t ≃ₜ σ₂.regStratumIic I (e t))
    (φ' : σ₁.regStratumIic I t' ≃ₜ σ₂.regStratumIic I (e t'))
    (ψ : σ₁.regStratumIio I t' ≃ₜ σ₂.regStratumIio I (e t'))
    (hφ : ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) ≫
        (isoOfHomeo (X := of _) (Y := of _) φ').hom =
      (isoOfHomeo (X := of _) (Y := of _) φ).hom ≫
        ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hett'.le)))
    (hψ : ∀ z, (ψ z : 𝒜₂.regLocus I) = φ' (inclusion regStratumIio_subset_regStratumIic z))
    (y' : σ₁.regStratumIic I t) (hy' : (y' : 𝒜₁.regLocus I) ∉ σ₁.regStratumIio I t) :
    (Presheaf.stalkFunctor (ModuleCat.{u} k) ((isoOfHomeo (X := of _) (Y := of _) φ).hom y')).map
      ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ).hom).map
          (σ₁.regStratumBoundaryMap I k htt' hdim) ≫
        ((σ₂.isManifoldBoundaryPair_regStratumIic I
          (e t)).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ₁.isManifoldBoundaryPair_regStratumIic I t) φ).hom).hom =
    (Presheaf.stalkFunctor (ModuleCat.{u} k) ((isoOfHomeo (X := of _) (Y := of _) φ).hom y')).map
      ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) φ') (isoOfHomeo (X := of _) (Y := of _) φ) hφ).inv.app
          ((σ₁.isManifoldBoundaryPair_regStratumIic I t').orientationSheaf k) ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hett'.le)))).map
          ((σ₂.isManifoldBoundaryPair_regStratumIic I
            (e t')).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
            (σ₁.isManifoldBoundaryPair_regStratumIic I t') φ').hom ≫
        σ₂.regStratumBoundaryMap I k hett' hdim).hom := by
  have hBC := Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app (ModuleCat.{u} k)
    (i := (isoOfHomeo (X := of _) (Y := of _) φ').hom)
    (i' := (isoOfHomeo (X := of _) (Y := of _) φ).hom) hφ
    ((σ₁.isManifoldBoundaryPair_regStratumIic I t').orientationSheaf k) y'
  -- the left side is the stalk map of the boundary map of `σ₁` at `y'`
  -- `eqToHom_refl`: the stalks at `(isoOfHomeo φ).hom y'` and at `φ y'` agree by unfolding
  rw [(Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph (X := of _) (Y := of _) φ
    ((σ₂.isManifoldBoundaryPair_regStratumIic I
      (e t)).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
      (σ₁.isManifoldBoundaryPair_regStratumIic I t) φ)
    (σ₁.regStratumBoundaryMap I k htt' hdim) y').trans
    (whisker_eq _ (whisker_eq _ ((whisker_eq _ (eqToHom_refl _ _)).trans (Category.comp_id _)))),
    ← IsManifoldBoundaryPair.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  -- cancel the stalk map of the base change isomorphism
  refine (cancel_epi ((Presheaf.stalkFunctor (ModuleCat.{u} k) _).map
    ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) φ') (isoOfHomeo (X := of _) (Y := of _) φ) hφ).hom.app
        ((σ₁.isManifoldBoundaryPair_regStratumIic I t').orientationSheaf k)).hom)).1 ?_
  -- `erw`: the stalks of the pushforward sheaves are those of the presheaf pushforwards only by
  -- unfolding, so the goal is not type correct at reducible transparency and `rw` fails
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  erw [Iso.hom_inv_id_map_assoc ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) φ') (isoOfHomeo (X := of _) (Y := of _) φ) hφ).app _)
    (sheafToPresheaf _ _ ⋙ Presheaf.stalkFunctor _ _)]
  rw [Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom]
  have hBC' := (Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans hBC)
  refine ((Category.assoc _ _ _).symm.trans (eq_whisker hBC' _)).trans ?_
  simp only [Category.assoc]
  refine (Iso.inv_comp_eq _).2 ?_
  -- move the transport along `φ'` past the inverse image
  refine Eq.trans ?_ (Sheaf.stalkPullbackIso_hom_naturality_assoc (A := ModuleCat.{u} k)
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hett'.le)))
    ((σ₂.isManifoldBoundaryPair_regStratumIic I
      (e t')).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
      (σ₁.isManifoldBoundaryPair_regStratumIic I t') φ').hom
    ((isoOfHomeo (X := of _) (Y := of _) φ).hom y') _)
  exact stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap_of_homeomorph σ₁ σ₂ I k
    htt' hett' hdim φ φ' ψ hφ hψ y' hy'


/-- **Naturality of the boundary maps of closed strata.** Let `σ₁`, `σ₂` be cell-like
stratifications whose dimension functions agree through `e : S₁ → S₂`, and let `t < t'` in `S₁`
with `e t < e t'` and `dim (e t') = dim (e t) + 1`. Let `φ : Y₁^t ≃ₜ Y₂^{e t}`,
`φ' : Y₁^t' ≃ₜ Y₂^{e t'}` and `ψ : ∂Y₁^t' ≃ₜ ∂Y₂^{e t'}` be homeomorphisms of the closed strata at
`I` and of the boundaries at `t'`, such that `φ'` and `φ` commute with the inclusions `i₁, i₂` of
`Y^t` in `Y^t'` (`hφ`) and `ψ` is `φ'` on `∂Y₁^t'` (`hψ`); then `φ` is also `ψ` on `Y₁^t ⊆ ∂Y₁^t'`.

Then the pushforward along `φ` of the boundary map `σ₁.regStratumBoundaryMap`, followed by the
transport of orientation sheaves along `φ`, is the inverse base change isomorphism
`φ_* i₁^* ≅ i₂^* φ'_*` of the square `hφ`, followed by `i₂^*` of the transport along `φ'` and by
the boundary map `σ₂.regStratumBoundaryMap`. -/
theorem pushforward_map_regStratumBoundaryMap_of_homeomorph
    (σ₁ : 𝒜₁.CellLikeStratification S₁ (fun t ↦ dim (e t)) bdS₁)
    (σ₂ : 𝒜₂.CellLikeStratification S₂ dim bdS₂) (I : Finset A) (k : Type u) [Ring k]
    {t t' : S₁} (htt' : t < t') (hett' : e t < e t') (hdim : dim (e t') = dim (e t) + 1)
    (φ : σ₁.regStratumIic I t ≃ₜ σ₂.regStratumIic I (e t))
    (φ' : σ₁.regStratumIic I t' ≃ₜ σ₂.regStratumIic I (e t'))
    (ψ : σ₁.regStratumIio I t' ≃ₜ σ₂.regStratumIio I (e t'))
    (hφ : ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) ≫
        (isoOfHomeo (X := of _) (Y := of _) φ').hom =
      (isoOfHomeo (X := of _) (Y := of _) φ).hom ≫
        ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hett'.le)))
    (hψ : ∀ z, (ψ z : 𝒜₂.regLocus I) = φ' (inclusion regStratumIio_subset_regStratumIic z)) :
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ).hom).map
        (σ₁.regStratumBoundaryMap I k htt' hdim) ≫
      ((σ₂.isManifoldBoundaryPair_regStratumIic I
        (e t)).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
        (σ₁.isManifoldBoundaryPair_regStratumIic I t) φ).hom =
    (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) φ') (isoOfHomeo (X := of _) (Y := of _) φ) hφ).inv.app
        ((σ₁.isManifoldBoundaryPair_regStratumIic I t').orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hett'.le)))).map
        ((σ₂.isManifoldBoundaryPair_regStratumIic I
          (e t')).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ₁.isManifoldBoundaryPair_regStratumIic I t') φ').hom ≫
      σ₂.regStratumBoundaryMap I k hett' hdim := by
  -- compare the stalks at the points `φ y'`; these have `y'` outside `∂Y₁^t`
  refine (σ₂.isManifoldBoundaryPair_regStratumIic I (e t)).orientationSheaf_hom_ext k
    fun y hy ↦ ?_
  obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (isoOfHomeo (X := of _) (Y := of _) φ).hom).2 y
  exact stalkFunctor_map_pushforward_map_regStratumBoundaryMap_of_homeomorph σ₁ σ₂ I k htt' hett'
    hdim φ φ' ψ hφ hψ y' (coe_notMem_regStratumIio_of_homeomorph σ₁ σ₂ I φ y' hy)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
