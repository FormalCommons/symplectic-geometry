/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Sign
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.IsoUnit
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The model condition at a top stratum along a change of poset

Let `σ` be a cell-like stratification by a poset `S` of an implicit atlas with boundary `𝒜` of
virtual dimension `d`, `o` orientation data of `σ` over `k`, `e : S' ≃o S` an order isomorphism
with `dim ∘ e = dim'` and `e ⁻¹' bdS = bdS'`, and `o.comap e hdim hbdS` the orientation data of
`σ.comap e hdim hbdS` (`CellLike/Orientation/Comap/Basic.lean`). For a stratum `t'` with
`dim' t' = d`, the model condition asks that `normalIso I t'` be the identification of
`k ⊗ o_(e t')` with `k` by a generator `b` of the line (`Orientation.topLineIsoUnit`), followed by
`regStratumIicOrientationIso`. This file shows that the condition passes from `o` at `e t'` to
`o.comap e hdim hbdS` at `t'`:

* `regStratumIicOrientationIso_comap_hom`: `regStratumIicOrientationIso` of `σ.comap e hdim hbdS`
  at `I` and `t'` is that of `σ` at `I` and `e t'`, pulled back along
  `φ = comapRegStratumIicHomeomorph e hdim hbdS I t'`, after the identification `j'^* ≅ φ^* j^*`
  of the inclusions of the closed strata (`φ ≫ j = j'`) and before the comparison
  `comapRegStratumIicOrientationSheafIso` of the orientation sheaves of the closed strata. It is
  the naturality `TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso_hom_naturality` for
  the square with the identity of `X_I^reg` (`orientationSheafPullbackIsoOfFinrankEq_refl_hom`).
* `Orientation.topLineIsoUnit_comap`: the identification `topLineIsoUnit b` of the data along `e`
  is that of `o`, since the line of `t'` is that of `e t'`.
* `Orientation.comap_normalIso_eq_of_normalIso_eq`: if `o.normalIso I (e t')` is the model
  isomorphism for `b`, then so is `(o.comap e hdim hbdS).normalIso I t'`; and
  `Orientation.exists_comap_normalIso_eq` gives the form with one generator for every `I`.

The statements and proofs follow those of `CellLike/Orientation/Relabel/TopStratum.lean`
(`regStratumIicOrientationIso_relabel_hom`, `Orientation.relabel_normalIso_eq_of_normalIso_map_eq`,
`Orientation.exists_relabel_normalIso_eq`) for the relabelled stratification. Since the atlas does
not change, the comparison of the orientation sheaves of the regular loci drops out.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1 (the top
  strata of Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

section RegStratumIicOrientationIso

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S S' : Type*} [Preorder S] [Preorder S']
  {dim : S → ℤ} {dim' : S' → ℤ} {bdS : LowerSet S} {bdS' : LowerSet S'}
  {σ : 𝒜.CellLikeStratification S dim bdS} (k : Type u) [Ring k]
  (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')

/-- **The orientation sheaf of a closed stratum of full dimension, along a change of poset.** For
a stratum `t'` with `dim' t' = d` and a finite `I`, `regStratumIicOrientationIso` of
`σ.comap e hdim hbdS` at `I` and `t'` is the inverse of the identification of the pullbacks along
the two sides of `isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal`, followed by
the pullback along `comapRegStratumIicHomeomorph e hdim hbdS I t'` of
`regStratumIicOrientationIso` of `σ` at `I` and `e t'`, and by the comparison
`comapRegStratumIicOrientationSheafIso` of the orientation sheaves of the closed strata. -/
theorem regStratumIicOrientationIso_comap_hom (I : Finset A) {t' : S'} (ht : dim' t' = d) :
    letI := 𝒜.regLocusChartedSpace I
    ((σ.comap e hdim hbdS).regStratumIicOrientationIso I k ht).hom =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I
            t')).inv.app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.comapRegStratumIicHomeomorph e hdim hbdS I t')).hom).map
            (σ.regStratumIicOrientationIso I k ((hdim t').trans ht)).hom ≫
        (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k t').hom := by
  let := 𝒜.regLocusChartedSpace I
  have hw := σ.isoOfHomeo_comapRegStratumIicHomeomorph_hom_comp_ofHom_subtypeVal e hdim hbdS I t'
  -- the square of the naturality, with the identity of `X_I^reg` as `Homeomorph.refl`
  have w : ofHom (ContinuousMap.subtypeVal ((σ.comap e hdim hbdS).regStratumIic I t')) ≫
      ofHom (Homeomorph.refl (𝒜.regLocus I)).toContinuousMap =
      (isoOfHomeo (X := of _) (Y := of _)
        (σ.comapRegStratumIicHomeomorph e hdim hbdS I t')).hom ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I (e t'))) := by
    rw [hw, Homeomorph.toContinuousMap_refl, ofHom_id, Category.comp_id]
  rw [regStratumIicOrientationIso_def, regStratumIicOrientationIso_def,
    comapRegStratumIicOrientationSheafIso_def,
    IsManifoldBoundaryPair.pullbackOrientationSheafIso_hom_naturality k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) _ _ _ _
      (by rw [hdim]) (isOpen_regStratumIic_diff_regStratumIio_of_dim_eq I ht)
      (by rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def, ht]) (hΦφ := w),
    orientationSheafPullbackIsoOfFinrankEq_refl_hom k _ _ _ rfl]
  simp only [eqToHom_refl, Category.comp_id, Functor.map_comp, Category.assoc]
  rw [Sheaf.pullbackCompIsoOfComm_hom_app_comp_pullback_map_eqToHom_assoc]
  case hg => rw [Homeomorph.toContinuousMap_refl, ofHom_id]
  -- what is left is a coherence of the identifications of iterated pullbacks
  have w' : ofHom (ContinuousMap.subtypeVal ((σ.comap e hdim hbdS).regStratumIic I t')) ≫ 𝟙 _ =
      (isoOfHomeo (X := of _) (Y := of _)
        (σ.comapRegStratumIicHomeomorph e hdim hbdS I t')).hom ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I (e t'))) := by
    rw [hw, Category.comp_id]
  have h := congrArg Iso.hom (Sheaf.pullbackCompIsoOfComm_symm_app (A := ModuleCat.{u} k) w'
    (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))
  rw [Iso.app_hom, Iso.symm_hom, Iso.app_hom] at h
  rw [← h, Sheaf.pullbackCompIsoOfComm_inv_app_comp_pullback_map_pullbackIdIso_hom_app_assoc _ hw,
    Iso.inv_hom_id_app_assoc]

end RegStratumIicOrientationIso

namespace Orientation

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S S' : Type*} [Preorder S] [Preorder S']
  {dim : S → ℤ} {dim' : S' → ℤ} {bdS : LowerSet S} {bdS' : LowerSet S'}
  {σ : 𝒜.CellLikeStratification S dim bdS} {k : Type u} [CommRing k]
  (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')
  (o : σ.Orientation k)

/-- The identification `topLineIsoUnit` of the orientation data along `e`, for a generator `b`
of the line of `t'`, is that of `o` for `b` as a generator of the line of `e t'`. -/
@[simp]
theorem topLineIsoUnit_comap {t' : S'} (b : Module.Basis Unit ℤ (o.line (e t'))) :
    (o.comap e hdim hbdS).topLineIsoUnit b = o.topLineIsoUnit (k := k) b :=
  ((o.comap e hdim hbdS).topLineIsoUnit_def b).trans (o.topLineIsoUnit_def b).symm

/-- **The model condition at a stratum of full dimension, for `comapNormalIso`.** Let `t'` be a
stratum with `dim' t' = d`, `b` a generator of the line of `e t'` and `I` finite. If
`o.normalIso I (e t')` is the evaluation at `1 ⊗ b ()` followed by `regStratumIicOrientationIso`
of `σ` at `I` and `e t'`, then `o.comapNormalIso e hdim hbdS I t'` is the evaluation at
`1 ⊗ b ()` followed by `regStratumIicOrientationIso` of `σ.comap e hdim hbdS` at `I` and `t'`. -/
theorem comapNormalIso_eq_of_normalIso_eq {t' : S'} (ht : dim' t' = d)
    (b : Module.Basis Unit ℤ (o.line (e t'))) (I : Finset A)
    (h : o.normalIso I (e t') =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
        σ.regStratumIicOrientationIso I k ((hdim t').trans ht)) :
    o.comapNormalIso e hdim hbdS I t' =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
        (σ.comap e hdim hbdS).regStratumIicOrientationIso I k ht := by
  let := 𝒜.regLocusChartedSpace I
  ext : 1
  rw [comapNormalIso_hom, h, Iso.trans_hom, Iso.app_hom, Iso.trans_hom, Iso.app_hom,
    regStratumIicOrientationIso_comap_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [Sheaf.pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app_assoc]
  simp [NatTrans.naturality_assoc]

/-- **The model condition at a stratum of full dimension passes along a change of poset.** Let
`t'` be a stratum with `dim' t' = d`, `b` a generator of the line of `e t'` and `I` finite. If
`o.normalIso I (e t')` is the evaluation at `1 ⊗ b ()` followed by `regStratumIicOrientationIso`
of `σ` at `I` and `e t'`, then `(o.comap e hdim hbdS).normalIso I t'` is the evaluation at
`1 ⊗ b ()` followed by `regStratumIicOrientationIso` of `σ.comap e hdim hbdS` at `I` and `t'`. -/
theorem comap_normalIso_eq_of_normalIso_eq {t' : S'} (ht : dim' t' = d)
    (b : Module.Basis Unit ℤ (o.line (e t'))) (I : Finset A)
    (h : o.normalIso I (e t') =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
        σ.regStratumIicOrientationIso I k ((hdim t').trans ht)) :
    (o.comap e hdim hbdS).normalIso I t' =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit ((o.comap e hdim hbdS).topLineIsoUnit b)).app _ ≪≫
        (σ.comap e hdim hbdS).regStratumIicOrientationIso I k ht := by
  rw [topLineIsoUnit_comap]
  -- The left side is stated with `(o.comap e hdim hbdS).line t'`, which is `o.line (e t')` only
  -- after unfolding `Orientation.comap`, so a rewrite with `comap_normalIso` gives an ill-typed
  -- motive; `Eq.trans` checks the two types up to that unfolding instead.
  exact (o.comap_normalIso e hdim hbdS I t').trans
    (o.comapNormalIso_eq_of_normalIso_eq e hdim hbdS ht b I h)

/-- **The model condition at a stratum of full dimension, for every index set.** If some
generator `b` of the line of `e t'`, for a stratum `t'` with `dim' t' = d`, makes
`o.normalIso I (e t')` the model isomorphism for every finite `I`, then the same generator makes
`(o.comap e hdim hbdS).normalIso I t'` the model isomorphism for every finite `I`. -/
theorem exists_comap_normalIso_eq {t' : S'} (ht : dim' t' = d)
    (h : ∃ b : Module.Basis Unit ℤ (o.line (e t')), ∀ I, o.normalIso I (e t') =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
        σ.regStratumIicOrientationIso I k ((hdim t').trans ht)) :
    ∃ b : Module.Basis Unit ℤ ((o.comap e hdim hbdS).line t'), ∀ I,
      (o.comap e hdim hbdS).normalIso I t' =
        (Sheaf.sheafComposeIhomIsoOfIsoUnit
            ((o.comap e hdim hbdS).topLineIsoUnit (k := k) b)).app _ ≪≫
          (σ.comap e hdim hbdS).regStratumIicOrientationIso I k ht :=
  h.imp fun b hb I ↦ o.comap_normalIso_eq_of_normalIso_eq e hdim hbdS ht b I (hb I)

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
