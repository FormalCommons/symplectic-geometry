/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum.Basic
public import SymplecticGeometry.Topology.Sheaves.BaseChange.Iso
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph

/-!
# Naturality of the boundary maps of closed strata under homeomorphisms

Let `σ₁` and `σ₂` be cell-like stratifications, by preorders `S₁` and `S₂` with dimension
functions `dim₁` and `dim₂`, of two implicit atlases with boundary, each with index data of its
own, and let `I₁` and `I₂` be finite sets of indices of the two atlases. Let `t < t'` in `S₁`
and `s < s'` in `S₂` with `dim₁ t' = dim₁ t + 1` and `dim₂ s' = dim₂ s + 1`, such that the
closed strata `Y₁^t` of `σ₁` at `I₁` and `Y₂^s` of `σ₂` at `I₂` have the same
dimension `dim₁ t + ∑ α ∈ I₁, dim E₁_α = dim₂ s + ∑ α ∈ I₂, dim E₂_α` (then so do the closed
strata at `t'` and `s'`). Suppose given homeomorphisms `φ_t : Y₁^t ≃ₜ Y₂^s` and
`φ_t' : Y₁^t' ≃ₜ Y₂^s'` of these closed strata of the regular loci, and
`ψ : ∂Y₁^t' ≃ₜ ∂Y₂^s'` of the boundaries of the closed strata at `t'`, such that `φ_t` and
`φ_t'` commute with the inclusions `Y^t ⊆ Y^t'` and `ψ` is `φ_t'` on `∂Y^t' ⊆ Y^t'`; then `φ_t`
is also `ψ` on `Y^t ⊆ ∂Y^t'`.

* `pushforward_map_regStratumBoundaryMap_of_homeomorph`: the boundary map `regStratumBoundaryMap`
  of `σ₁`, pushed forward along `φ_t` and followed by the transport of orientation sheaves along
  `φ_t`, is the inverse base change isomorphism of the square of the inclusions, followed by the
  inverse image of the transport along `φ_t'` and by the boundary map of `σ₂`. The transports
  are `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair` in the namespace
  `TauCeti.IsManifoldBoundaryPair`, since the closed strata are manifolds with boundary of the same
  dimension, each with charts of its own; they take the equation of the two dimensions as a
  hypothesis, so the dimension functions and index sets need not agree as terms.
* `pullback_map_regStratumBoundaryMap_of_homeomorph`: the same statement in terms of inverse
  images along `φ_t` and `φ_t'` and the transports
  `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`, obtained from the first by
  the adjunction `φ_t^* ⊣ (φ_t)_*`.

The proof compares stalks at the points outside `∂Y₁^t`; a homeomorphism of manifolds with
boundary of the same dimension keeps the boundary
(`TauCeti.IsManifoldBoundaryPair.coe_apply_mem_iff_of_isLocalHomeomorph`), so these are the
points that `φ_t` sends outside `∂Y₂^s`. There both boundary maps are read on stalks
(`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryMap` of
`TauCeti.IsManifoldBoundaryPair`), and the claim is the
naturality of `orientationSheafRestrictMap` and `orientationSheafBoundaryIso` under
homeomorphisms.

The library uses it four times, each time for a stratification built from a stratification `σ`
by `S` and compared with `σ`, so `σ₂ = σ` and `S₂ = S`; in each use the homeomorphisms send a
point to itself in the space of thickenings of `σ` at `I₂`:

* the restricted stratification
  (`pushforward_map_regStratumBoundaryMap_restrictCellLikeStratification` in
  `CellLike/Restrict/Basic.lean`), with `S₁` an interval `Iic` of `S`, `I₁ = I₂ = I`, and the
  homeomorphisms `restrictRegStratumIicHomeomorph` and `restrictRegStratumIioHomeomorph`;
* the boundary stratification
  (`pushforward_map_regStratumBoundaryMap_boundaryStratification` in
  `CellLike/Boundary/ClosedStratum.lean`), with `S₁` the lower set `bdS` of `S`, `I₁ = I₂ = I`,
  and the homeomorphisms `boundaryRegStratumIicHomeomorph` and `boundaryRegStratumIioHomeomorph`,
  restrictions of the inclusion of the regular locus of the boundary atlas;
* the relabelled stratification
  (`pullback_map_regStratumBoundaryMap_comp_relabelRegStratumIicOrientationSheafIso_hom` in
  `CellLike/RegStratumRelabel.lean`), which compares `σ.relabel f hf` at `I` with `σ` at
  `I.map f`: here `S₁ = S`, but the atlases and index sets differ, the homeomorphisms are
  `relabelRegStratumIicHomeomorph` and `relabelRegStratumIioHomeomorph`, and the two dimensions
  agree by `Finset.sum_map`;
* the change of poset
  (`pullback_map_regStratumBoundaryMap_comp_comapRegStratumIicOrientationSheafIso_hom` in
  `CellLike/RegStratumComap.lean`), which compares `σ.comap e hdim hbdS` at `I` with `σ` at `I`:
  here `S₁ = S'`, `I₁ = I₂ = I`, the homeomorphisms are `comapRegStratumIicHomeomorph` and
  `comapRegStratumIioHomeomorph`, and the two dimensions agree by `hdim`.

The last two uses apply `pullback_map_regStratumBoundaryMap_of_homeomorph` directly.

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

variable {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂] {Γ₁ : A₁ → Type*} {Γ₂ : A₂ → Type*}
  [∀ α, Group (Γ₁ α)] [∀ α, Finite (Γ₁ α)] [∀ α, Group (Γ₂ α)] [∀ α, Finite (Γ₂ α)]
  {E₁ : A₁ → Type*} [∀ α, NormedAddCommGroup (E₁ α)] [∀ α, NormedSpace ℝ (E₁ α)]
  [∀ α, FiniteDimensional ℝ (E₁ α)] {E₂ : A₂ → Type*} [∀ α, NormedAddCommGroup (E₂ α)]
  [∀ α, NormedSpace ℝ (E₂ α)] [∀ α, FiniteDimensional ℝ (E₂ α)]
  {ρ₁ : ∀ α, Representation ℝ (Γ₁ α) (E₁ α)} {ρ₂ : ∀ α, Representation ℝ (Γ₂ α) (E₂ α)}
  {T₁ : Finset A₁ → Type u} {T₂ : Finset A₂ → Type u} [∀ I, TopologicalSpace (T₁ I)]
  [∀ I, T2Space (T₁ I)] [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A₁, ((α : I) → Γ₁ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A₂, ((α : I) → Γ₂ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d₁ d₂ : ℤ} {𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ X₁ bd₁ d₁}
  {𝒜₂ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ X₂ bd₂ d₂} {S₁ S₂ : Type*} [Preorder S₁]
  [Preorder S₂] {dim₁ : S₁ → ℤ} {dim₂ : S₂ → ℤ} {bdS₁ : LowerSet S₁} {bdS₂ : LowerSet S₂}
  {s s' : S₂}

/-- The model with corners of the charts of a closed stratum or of its boundary, of dimension
`n`. -/
local notation "𝕄 " n:max => modelWithCornersHalfSpaceOrSelf (Int.toNat n)

/-- The step of `pushforward_map_regStratumBoundaryMap_of_homeomorph` after both boundary maps are
read at stalks: at a point `y'` outside `∂Y₁^t`, the stalk map of `σ₁.regStratumBoundaryMap` at
`y'`, preceded by the map from the stalk of the pushforward along `φ'` at `i₂ (φ y') = φ' (i₁ y')`
to the stalk at `i₁ y'` and followed by the stalk map of the transport along `φ` at `y'`, is the
stalk map at `i₂ (φ y')` of the transport along `φ'` followed by the stalk map of
`σ₂.regStratumBoundaryMap` at `φ y'`. -/
private theorem stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap_of_homeomorph
    (σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁) (σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂)
    (I₁ : Finset A₁) (I₂ : Finset A₂) (k : Type u) [Ring k] {t t' : S₁} (htt' : t < t')
    (hss' : s < s') (hdim₁ : dim₁ t' = dim₁ t + 1) (hdim₂ : dim₂ s' = dim₂ s + 1)
    (hn : dim₁ t + ∑ α ∈ I₁, (finrank ℝ (E₁ α) : ℤ) =
      dim₂ s + ∑ α ∈ I₂, (finrank ℝ (E₂ α) : ℤ))
    (φ : σ₁.regStratumIic I₁ t ≃ₜ σ₂.regStratumIic I₂ s)
    (φ' : σ₁.regStratumIic I₁ t' ≃ₜ σ₂.regStratumIic I₂ s')
    (ψ : σ₁.regStratumIio I₁ t' ≃ₜ σ₂.regStratumIio I₂ s')
    (hφ : ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) ≫
        (isoOfHomeo (X := of _) (Y := of _) φ').hom =
      (isoOfHomeo (X := of _) (Y := of _) φ).hom ≫
        ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hss'.le)))
    (hψ : ∀ z, (ψ z : 𝒜₂.regLocus I₂) = φ' (inclusion regStratumIio_subset_regStratumIic z))
    (y' : σ₁.regStratumIic I₁ t) (hy' : (y' : 𝒜₁.regLocus I₁) ∉ σ₁.regStratumIio I₁ t) :
    (((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ').hom).obj
        ((σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').orientationSheaf
          k)).presheaf.stalkSpecializes
        (specializes_of_eq (ConcreteCategory.congr_hom hφ y')) ≫
      Presheaf.stalkPushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ').hom
        ((σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').orientationSheaf k).presheaf
        (inclusion (regStratumIic_subset_regStratumIic htt'.le) y')) ≫
      (Sheaf.stalkPullbackIso (ModuleCat.{u} k)
        (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
        ((σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').orientationSheaf k) y').hom ≫
      (Presheaf.stalkFunctor (ModuleCat.{u} k) y').map
        (σ₁.regStratumBoundaryMap I₁ k htt' hdim₁).hom ≫
      ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
        s).orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k
        (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) hn φ y').hom =
    (Presheaf.stalkFunctor (ModuleCat.{u} k)
        (inclusion (regStratumIic_subset_regStratumIic hss'.le) (φ y'))).map
        ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
          s').orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t') (by omega) φ').hom.hom ≫
      (Sheaf.stalkPullbackIso (ModuleCat.{u} k)
        (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hss'.le)))
        ((σ₂.isManifoldBoundaryPair_regStratumIic I₂ s').orientationSheaf k) (φ y')).hom ≫
      (Presheaf.stalkFunctor (ModuleCat.{u} k) (φ y')).map
        (σ₂.regStratumBoundaryMap I₂ k hss' hdim₂).hom := by
  have hφψ : ∀ y, ψ (inclusion (regStratumIic_subset_regStratumIio htt') y) =
      inclusion (regStratumIic_subset_regStratumIio hss') (φ y) := fun y ↦
    Subtype.ext ((hψ _).trans (congrArg Subtype.val (ConcreteCategory.congr_hom hφ y)))
  let := (σ₂.isManifoldBoundaryPair_regStratumIic I₂ s').boundary.chartedSpace
  let := (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').boundary.chartedSpace
  have hR := IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafRestrictMap_hom_naturality k
    (𝕄 (dim₂ s' + ∑ α ∈ I₂, (finrank ℝ (E₂ α) : ℤ) - 1))
    (𝕄 (dim₁ t' + ∑ α ∈ I₁, (finrank ℝ (E₁ α) : ℤ) - 1))
    (σ₂.isManifoldBoundaryPair_regStratumIic I₂ s)
    (regStratumIic_subset_regStratumIio hss')
    (isOpen_regStratumIic_diff_regStratumIio hss' hdim₂)
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
    (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) hn
    (regStratumIic_subset_regStratumIio htt')
    (isOpen_regStratumIic_diff_regStratumIio htt' hdim₁)
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
    ψ φ hφψ y' hy'
  -- read both boundary maps on stalks
  rw [regStratumBoundaryMap_def, regStratumBoundaryMap_def]
  open IsManifoldBoundaryPair in
  refine Eq.trans ?_ (whisker_eq _
    (stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryMap
      k (σ₂.isManifoldBoundaryPair_regStratumIic I₂ s')
      (σ₂.isManifoldBoundaryPair_regStratumIic I₂ s) (by omega)
      (regStratumIic_subset_regStratumIio hss')
      (isOpen_regStratumIic_diff_regStratumIio hss' hdim₂) _).symm)
  open IsManifoldBoundaryPair in
  refine Eq.trans (whisker_eq _
    (stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryMap_assoc
      k (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t')
      (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) (by omega)
      (regStratumIic_subset_regStratumIio htt')
      (isOpen_regStratumIic_diff_regStratumIio htt' hdim₁) y' _)) ?_
  -- `Eq.trans (whisker_eq …)` in place of `rw` from here on: the stalk at `i₁ y'` of the
  -- pushforward along `φ'` is that of the presheaf pushforward only by unfolding, so the goal is
  -- not type correct at reducible transparency and `rw` finds no instance of the left sides
  -- the naturality of `orientationSheafRestrictMap` along `ψ` and `φ`, and of
  -- `orientationSheafBoundaryIso` along `φ'`, after comparing the two transports of the
  -- orientation sheaf of the boundary of `Y₁^t'`
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ hR))))) ?_
  have hB := (σ₂.isManifoldBoundaryPair_regStratumIic I₂ s').boundary
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (hB.orientationSheaf_def_comp_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_assoc k
      (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').boundary (by omega) ψ
      (inclusion (regStratumIic_subset_regStratumIio htt') y') _))))) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _
    (IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality_assoc k
      (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t')
      (σ₂.isManifoldBoundaryPair_regStratumIic I₂ s') (by omega) φ' ψ hψ
      (inclusion (regStratumIic_subset_regStratumIio htt') y') _))) ?_
  -- the points `ψ (inclusion _ y')` and `inclusion _ (φ y')` of `∂Y₂^s'` are equal (`hφψ`), and
  -- the stalk maps that follow are natural in the point (`eqToHom_naturality`); `erw`: the
  -- points of the goal are `ofHom` and `isoOfHomeo` applied to `y'`, which are the points of the
  -- family only by unfolding these coercions
  erw [reassoc_of% eqToHom_naturality (fun p : σ₂.regStratumIio I₂ s' ↦
      (Sheaf.stalkPullbackIso (ModuleCat.{u} k)
          (ofHom (ContinuousMap.inclusion regStratumIio_subset_regStratumIic))
          ((σ₂.isManifoldBoundaryPair_regStratumIic I₂ s').orientationSheaf k) p).hom ≫
        (Presheaf.stalkFunctor (ModuleCat.{u} k) p).map
          ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
            s').orientationSheafBoundaryIso k).hom.hom ≫
        (Presheaf.stalkFunctor (ModuleCat.{u} k) p).map (eqToHom (hB.orientationSheaf_def k)).hom)
    (hφψ y')]
  -- the stalk map of the transport along `φ'` at `i₂ (φ y') = φ' (i₁ y')`
  rw [(σ₂.isManifoldBoundaryPair_regStratumIic I₂ s')
    |>.stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom k
      (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t') (by omega) φ'
      (inclusion (regStratumIic_subset_regStratumIic htt'.le) y')
      (inclusion (regStratumIic_subset_regStratumIic hss'.le) (φ y'))
      (ConcreteCategory.congr_hom hφ y')]
  -- `erw`: these `eqToHom`s join stalks at points written once through `ofHom` and once without
  -- it, which agree only by unfolding `ofHom`
  erw [eqToHom_refl, Category.id_comp, eqToHom_trans_assoc]
  -- the two sides differ only in writing the points `i₂ (φ y')` through `ofHom` and `isoOfHomeo`
  rfl

/-- The statement of `pushforward_map_regStratumBoundaryMap_of_homeomorph` at the stalk at `φ y'`,
for a point `y'` outside `∂Y₁^t`. -/
private theorem stalkFunctor_map_pushforward_map_regStratumBoundaryMap_of_homeomorph
    (σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁) (σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂)
    (I₁ : Finset A₁) (I₂ : Finset A₂) (k : Type u) [Ring k] {t t' : S₁} (htt' : t < t')
    (hss' : s < s') (hdim₁ : dim₁ t' = dim₁ t + 1) (hdim₂ : dim₂ s' = dim₂ s + 1)
    (hn : dim₁ t + ∑ α ∈ I₁, (finrank ℝ (E₁ α) : ℤ) =
      dim₂ s + ∑ α ∈ I₂, (finrank ℝ (E₂ α) : ℤ))
    (φ : σ₁.regStratumIic I₁ t ≃ₜ σ₂.regStratumIic I₂ s)
    (φ' : σ₁.regStratumIic I₁ t' ≃ₜ σ₂.regStratumIic I₂ s')
    (ψ : σ₁.regStratumIio I₁ t' ≃ₜ σ₂.regStratumIio I₂ s')
    (hφ : ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) ≫
        (isoOfHomeo (X := of _) (Y := of _) φ').hom =
      (isoOfHomeo (X := of _) (Y := of _) φ).hom ≫
        ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hss'.le)))
    (hψ : ∀ z, (ψ z : 𝒜₂.regLocus I₂) = φ' (inclusion regStratumIio_subset_regStratumIic z))
    (y' : σ₁.regStratumIic I₁ t) (hy' : (y' : 𝒜₁.regLocus I₁) ∉ σ₁.regStratumIio I₁ t) :
    (Presheaf.stalkFunctor (ModuleCat.{u} k) ((isoOfHomeo (X := of _) (Y := of _) φ).hom y')).map
      ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ).hom).map
          (σ₁.regStratumBoundaryMap I₁ k htt' hdim₁) ≫
        ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
          s).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) hn φ).hom).hom =
    (Presheaf.stalkFunctor (ModuleCat.{u} k) ((isoOfHomeo (X := of _) (Y := of _) φ).hom y')).map
      ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) φ') (isoOfHomeo (X := of _) (Y := of _) φ) hφ).inv.app
          ((σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').orientationSheaf k) ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hss'.le)))).map
          ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
            s').orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
            (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t') (by omega) φ').hom ≫
        σ₂.regStratumBoundaryMap I₂ k hss' hdim₂).hom := by
  have hBC := Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app (ModuleCat.{u} k)
    (i := (isoOfHomeo (X := of _) (Y := of _) φ').hom)
    (i' := (isoOfHomeo (X := of _) (Y := of _) φ).hom) hφ
    ((σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').orientationSheaf k) y'
  -- the left side is the stalk map of the boundary map of `σ₁` at `y'`
  rw [(σ₂.isManifoldBoundaryPair_regStratumIic I₂ s)
    |>.stalkFunctor_map_comp_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
      k (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) hn φ
      (σ₁.regStratumBoundaryMap I₁ k htt' hdim₁) y']
  -- cancel the stalk map of the base change isomorphism
  refine (cancel_epi ((Presheaf.stalkFunctor (ModuleCat.{u} k) _).map
    ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) φ') (isoOfHomeo (X := of _) (Y := of _) φ) hφ).hom.app
        ((σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').orientationSheaf k)).hom)).1 ?_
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
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hss'.le)))
    ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
      s').orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
      (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t') (by omega) φ').hom
    ((isoOfHomeo (X := of _) (Y := of _) φ).hom y') _)
  exact stalkPullbackIso_hom_comp_stalkFunctor_map_regStratumBoundaryMap_of_homeomorph σ₁ σ₂ I₁ I₂ k
    htt' hss' hdim₁ hdim₂ hn φ φ' ψ hφ hψ y' hy'


/-- **Naturality of the boundary maps of closed strata.** Let `σ₁`, `σ₂` be cell-like
stratifications with dimension functions `dim₁`, `dim₂`, let `I₁`, `I₂` be finite sets of indices
of their atlases, and let `t < t'` in `S₁` and `s < s'` in `S₂` with
`dim₁ t' = dim₁ t + 1` and `dim₂ s' = dim₂ s + 1`, such that the closed strata `Y₁^t` at
`I₁` and `Y₂^s` at `I₂` have the same dimension (`hn`). Let `φ : Y₁^t ≃ₜ Y₂^s`,
`φ' : Y₁^t' ≃ₜ Y₂^s'` and `ψ : ∂Y₁^t' ≃ₜ ∂Y₂^s'` be homeomorphisms of the closed strata
and of the boundaries at `t'`, such that `φ'` and `φ` commute with the inclusions `i₁, i₂` of
`Y^t` in `Y^t'` (`hφ`) and `ψ` is `φ'` on `∂Y₁^t'` (`hψ`); then `φ` is also `ψ` on `Y₁^t ⊆ ∂Y₁^t'`.

Then the pushforward along `φ` of the boundary map `σ₁.regStratumBoundaryMap`, followed by the
transport of orientation sheaves along `φ`, is the inverse base change isomorphism
`φ_* i₁^* ≅ i₂^* φ'_*` of the square `hφ`, followed by `i₂^*` of the transport along `φ'` and by
the boundary map `σ₂.regStratumBoundaryMap`. -/
theorem pushforward_map_regStratumBoundaryMap_of_homeomorph
    (σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁) (σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂)
    (I₁ : Finset A₁) (I₂ : Finset A₂) (k : Type u) [Ring k] {t t' : S₁} (htt' : t < t')
    (hss' : s < s') (hdim₁ : dim₁ t' = dim₁ t + 1) (hdim₂ : dim₂ s' = dim₂ s + 1)
    (hn : dim₁ t + ∑ α ∈ I₁, (finrank ℝ (E₁ α) : ℤ) =
      dim₂ s + ∑ α ∈ I₂, (finrank ℝ (E₂ α) : ℤ))
    (φ : σ₁.regStratumIic I₁ t ≃ₜ σ₂.regStratumIic I₂ s)
    (φ' : σ₁.regStratumIic I₁ t' ≃ₜ σ₂.regStratumIic I₂ s')
    (ψ : σ₁.regStratumIio I₁ t' ≃ₜ σ₂.regStratumIio I₂ s')
    (hφ : ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) ≫
        (isoOfHomeo (X := of _) (Y := of _) φ').hom =
      (isoOfHomeo (X := of _) (Y := of _) φ).hom ≫
        ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hss'.le)))
    (hψ : ∀ z, (ψ z : 𝒜₂.regLocus I₂) = φ' (inclusion regStratumIio_subset_regStratumIic z)) :
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ).hom).map
        (σ₁.regStratumBoundaryMap I₁ k htt' hdim₁) ≫
      ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
        s).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
        (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) hn φ).hom =
    (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) φ') (isoOfHomeo (X := of _) (Y := of _) φ) hφ).inv.app
        ((σ₁.isManifoldBoundaryPair_regStratumIic I₁ t').orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hss'.le)))).map
        ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
          s').orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t') (by omega) φ').hom ≫
      σ₂.regStratumBoundaryMap I₂ k hss' hdim₂ := by
  -- compare the stalks at the points `φ y'`; these have `y'` outside `∂Y₁^t`
  refine (σ₂.isManifoldBoundaryPair_regStratumIic I₂ s).orientationSheaf_hom_ext k
    fun y hy ↦ ?_
  obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (isoOfHomeo (X := of _) (Y := of _) φ).hom).2 y
  exact stalkFunctor_map_pushforward_map_regStratumBoundaryMap_of_homeomorph σ₁ σ₂ I₁ I₂ k htt'
    hss' hdim₁ hdim₂ hn φ φ' ψ hφ hψ y' (((σ₂.isManifoldBoundaryPair_regStratumIic I₂
      s).coe_apply_mem_iff_of_isLocalHomeomorph
        (hn ▸ σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) φ.isLocalHomeomorph y').not.1
      hy)

open IsManifoldBoundaryPair in
/-- **Naturality of the boundary maps of closed strata, by inverse image.** In the setting of
`pushforward_map_regStratumBoundaryMap_of_homeomorph`, the inverse image along `φ` of the boundary
map `σ₂.regStratumBoundaryMap`, followed by the transport
`orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` of orientation sheaves along
`φ`, is the identification `φ^* i₂^* ≅ i₁^* φ'^*` of the square `hφ`, followed by `i₁^*` of the
transport along `φ'` and by the boundary map `σ₁.regStratumBoundaryMap`. It is the adjoint
transpose of `pushforward_map_regStratumBoundaryMap_of_homeomorph` under `φ^* ⊣ φ_*`. -/
theorem pullback_map_regStratumBoundaryMap_of_homeomorph
    (σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁) (σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂)
    (I₁ : Finset A₁) (I₂ : Finset A₂) (k : Type u) [Ring k] {t t' : S₁} (htt' : t < t')
    (hss' : s < s') (hdim₁ : dim₁ t' = dim₁ t + 1) (hdim₂ : dim₂ s' = dim₂ s + 1)
    (hn : dim₁ t + ∑ α ∈ I₁, (finrank ℝ (E₁ α) : ℤ) =
      dim₂ s + ∑ α ∈ I₂, (finrank ℝ (E₂ α) : ℤ))
    (φ : σ₁.regStratumIic I₁ t ≃ₜ σ₂.regStratumIic I₂ s)
    (φ' : σ₁.regStratumIic I₁ t' ≃ₜ σ₂.regStratumIic I₂ s')
    (ψ : σ₁.regStratumIio I₁ t' ≃ₜ σ₂.regStratumIio I₂ s')
    (hφ : ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)) ≫
        (isoOfHomeo (X := of _) (Y := of _) φ').hom =
      (isoOfHomeo (X := of _) (Y := of _) φ).hom ≫
        ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hss'.le)))
    (hψ : ∀ z, (ψ z : 𝒜₂.regLocus I₂) = φ' (inclusion regStratumIio_subset_regStratumIic z)) :
    (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _) φ).hom).map
        (σ₂.regStratumBoundaryMap I₂ k hss' hdim₂) ≫
      ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
        s).orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
        (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) hn φ).hom =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) hφ.symm).hom.app
        ((σ₂.isManifoldBoundaryPair_regStratumIic I₂ s').orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))).map
        ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
          s').orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t') (by omega) φ').hom ≫
      σ₁.regStratumBoundaryMap I₁ k htt' hdim₁ := by
  have key := pushforward_map_regStratumBoundaryMap_of_homeomorph σ₁ σ₂ I₁ I₂ k htt' hss' hdim₁
    hdim₂ hn φ φ' ψ hφ hψ
  -- solve the pushforward form for the boundary map of `σ₂` followed by the inverse of the
  -- transport by pushforward along `φ`
  rw [← Iso.eq_comp_inv, Category.assoc, Category.assoc, eq_comm, ← Iso.app_inv, Iso.inv_comp_eq,
    ← Functor.mapIso_hom, ← Iso.eq_inv_comp, Functor.mapIso_inv, Iso.app_hom] at key
  -- both transports by inverse image are adjoint transposes of the transports by pushforward;
  -- transpose the claim under `φ^* ⊣ φ_*` and move the base change morphism to the inverse image
  -- side
  rw [(Equiv.eq_symm_apply _).2 ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
      s).homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom k
      (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t) hn φ),
    (Equiv.eq_symm_apply _).2 ((σ₂.isManifoldBoundaryPair_regStratumIic I₂
      s').homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom k
      (σ₁.isManifoldBoundaryPair_regStratumIic I₁ t') (by omega) φ'),
    ← Adjunction.homEquiv_naturality_left_symm, key,
    Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm,
    Sheaf.homEquiv_symm_pullback_map_comp_pullbackPushforwardBaseChange_app, Category.assoc]

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
