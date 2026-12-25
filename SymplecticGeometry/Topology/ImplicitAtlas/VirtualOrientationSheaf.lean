/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OverlapOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.OrientationSheafTrans
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.Topology.Sheaves.Over
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import SymplecticGeometry.Topology.Sheaves.Restrict.Pushforward

/-!
# The virtual orientation sheaf

Let `𝒜` be an implicit atlas with boundary on `X`. For `I ⊆ J`, the chart orientation sheaves
`chartOrientationSheaf 𝒜 k I` on `V_I` and `chartOrientationSheaf 𝒜 k J` on `V_J` are compared over
an open `U ⊆ V_I ∩ V_J` of `X` by
`TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso`, as isomorphisms between the
restrictions to `U` of their pushforwards `ι_I_* 𝓛_I`, `ι_J_* 𝓛_J` to `X`. This file glues these
sheaves into the virtual orientation sheaf of `X`, the sheaf of families of sections of the
`ι_I_* 𝓛_I` that correspond under these comparisons.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso_trans`: the cocycle
  identity. For `I ⊆ J ⊆ K` and `U ⊆ V_I ∩ V_J ∩ V_K`, the comparison for `I ⊆ K` is the
  comparison for `I ⊆ J` followed by the one for `J ⊆ K`.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso_refl`: the comparison for
  `I ⊆ I` is the identity, a consequence of the cocycle identity.
* `restrictAlongInclusion_map_chartOrientationSheafRestrictIso_hom`: the comparison on an open
  `V ≤ U` is the restriction to `V` of the comparison on `U`.
* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafTransitionIso 𝒜 k I J U`: for any
  finite `I`, `J` and `U ⊆ V_I ∩ V_J`, the comparison of the restrictions to `U` of `ι_I_* 𝓛_I`
  and `ι_J_* 𝓛_J` through `ι_(I ∪ J)_* 𝓛_(I ∪ J)`. It is `chartOrientationSheafRestrictIso` for
  `I ⊆ J` (`chartOrientationSheafTransitionIso_of_subset`), satisfies the cocycle identity
  (`chartOrientationSheafTransitionIso_trans`), its inverse is the comparison of `J` with `I`
  (`chartOrientationSheafTransitionIso_symm`), and it commutes with shrinking the open
  (`restrictAlongInclusion_map_chartOrientationSheafTransitionIso_hom`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheaf 𝒜 k`: the sheaf `𝔬_X` of compatible
  families, the multiequalizer in sheaves of `k`-modules on `X` of the `ι_I_* 𝓛_I`, over all
  finite `I`, cut out by one condition for each `ChartOverlap`: an inclusion `I ⊆ J` with an open
  `U ⊆ V_I ∩ V_J`. Asking the condition on every such `U`, and not only on `V_I ∩ V_J`, gives the
  same sheaf and states the compatibility of the components directly in the restricted form.
* `virtualOrientationSheafπ 𝒜 k I`, the projection to `ι_I_* 𝓛_I`, with the compatibility of the
  projections under `chartOrientationSheafRestrictIso`
  (`sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom`).
* `virtualOrientationSheafLift`: a compatible family of maps from a sheaf `F` to the `ι_I_* 𝓛_I`
  (`IsCompatibleOrientationFamily`) is a map `F ⟶ 𝔬_X` (`virtualOrientationSheafLift_π`), unique
  by `virtualOrientationSheaf_hom_ext`; the projections are compatible
  (`isCompatibleOrientationFamily_virtualOrientationSheafπ`).
* `virtualOrientationSheafRestrictLift`: over an open `U` of `X`, a family of maps from a sheaf
  `F` on `U` to the restrictions to `U` of the `ι_I_* 𝓛_I`, compatible on every open `W ≤ U`
  (`IsCompatibleOrientationFamilyOn`), is a map from `F` to the restriction of `𝔬_X` to `U`
  (`virtualOrientationSheafRestrictLift_π`), unique by `virtualOrientationSheafRestrict_hom_ext`;
  the components of every such map are compatible
  (`comp_sheafRestrict_map_virtualOrientationSheafπ_compatible`). The restriction to `U` of the
  multifork that defines `𝔬_X` is a limit (`isLimitSheafRestrictVirtualOrientationSheaf`,
  by `TopologicalSpace.Opens.preservesLimitsOfShape_sheafRestrict`); the conditions of the
  restricted diagram are checked on `W ⊓ U`, where they are determined
  (`TopologicalSpace.Opens.sheafRestrict_pushforward_hom_ext`) and where the restrictions of the
  maps of the multicospan are computed in
  `SymplecticGeometry.Topology.Sheaves.Restrict.Pushforward`.
* `sheafRestrict_map_virtualOrientationSheafLift`: the restriction to `U` of the lift of a
  compatible family is the lift over `U` of the restricted family, which is compatible by
  `IsCompatibleOrientationFamily.sheafRestrict_map`.
* `virtualOrientationSheafFootprintIso 𝒜 k I U`: over an open `U` of `X` inside the footprint
  `V_I`, for instance `V_I` itself, the restriction to `U` of the projection to `ι_I_* 𝓛_I` is an
  isomorphism of the restrictions to `U` of `𝔬_X` and of `ι_I_* 𝓛_I`. For `I ⊆ J` and `U` inside
  `V_I ∩ V_J`, the isomorphisms for `I` and `J` differ by `chartOrientationSheafRestrictIso`
  (`virtualOrientationSheafFootprintIso_trans_chartOrientationSheafRestrictIso`). The `J`-th
  component of its inverse is `chartOrientationSheafTransitionLift 𝒜 k I J U`, the comparison of
  `I` with `J` on `V_J ⊓ U`, extended to `U` by
  `TopologicalSpace.Opens.sheafRestrictPushforwardLift` since `ι_J_* 𝓛_J` is a pushforward from
  `V_J`. These components are compatible because the comparisons satisfy the cocycle identity
  (`isCompatibleOrientationFamilyOn_chartOrientationSheafTransitionLift`).

The cocycle identity is proved on germs, on the regular zero set `Z_K`. Two sections of `𝓛_K`
agree when the `Γ_K`-invariant sections of `𝓕_K = o_(X_K^reg) ⊗ o_(E_K)^∨` that they are have
the same germs.
At a point of `Z_K` over `U`, which lies in the slices `W_IK` and `W_JK`, the germ description of
each comparison
(`stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso`) turns
both sides into the germ of the section on the `I` side, once the comparison for `I ⊆ K` on
stalks is written as the two others
(`stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom`).

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used, not
even for the isomorphisms over the footprints; they are needed only for the identifications of
`𝔬_X` with sheaves on the charts.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 (the implicit atlas, its charts and the slices) and Definition A.6.2 (the
  orientation sheaf).
-/

public section

open CategoryTheory Limits Opposite TopCat TopologicalSpace SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [CommRing k]

/-- **The cocycle identity of the comparisons of the chart orientation sheaves.** Let
`I ⊆ J ⊆ K` and `U` an open of `X` inside `V_I ∩ V_J ∩ V_K`. On `U`, the comparison
`chartOrientationSheafRestrictIso` of the restrictions of `ι_I_* 𝓛_I` and `ι_K_* 𝓛_K` for
`I ⊆ K` is the comparison for `I ⊆ J` followed by the comparison for `J ⊆ K`. -/
theorem chartOrientationSheafRestrictIso_trans {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) (hUK : (U : Set X) ⊆ 𝒜.footprint K) :
    𝒜.chartOrientationSheafRestrictIso k (hIJ.trans hJK) U hUI hUK =
      𝒜.chartOrientationSheafRestrictIso k hIJ U hUI hUJ ≪≫
        𝒜.chartOrientationSheafRestrictIso k hJK U hUJ hUK := by
  ext D : 4
  induction D using Opposite.rec with | op D => ?_
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (U.sheafRestrict_obj_obj_obj'
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint K)))).obj
      (𝒜.chartOrientationSheaf k K)) D))).1
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (Sheaf.pushforward_obj_obj_obj
    (ofHom (ContinuousMap.subtypeVal (𝒜.footprint K))) (𝒜.chartOrientationSheaf k K)
    (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D)))).1
  apply (ConcreteCategory.bijective_of_isIso
    ((eqToHom (𝒜.chartOrientationSheaf_def k K)).hom.app _)).1
  apply ((𝒜.regZeroSetOrientationEquivariantStructure k K).invariantPushforwardObjEquiv
    (ofHom (𝒜.regZeroSetFootprint K)) (𝒜.regZeroSetFootprint_restrictAction K) _).injective
  apply Subtype.ext
  refine TopCat.Presheaf.section_ext _ _ _ _ fun y hy ↦ ?_
  have hyU : (𝒜.regZeroSetFootprint K y : X) ∈ U := by
    obtain ⟨a, -, ha⟩ := hy
    exact (congrArg (· ∈ U) ha).mp a.property
  have hIK : y ∈ 𝒜.regZeroSetSlice (hIJ.trans hJK) :=
    (𝒜.mem_regZeroSetSlice_iff_footprint_mem _ y).2 (hUI hyU)
  let z : TopCat.of (𝒜.regZeroSetSlice (hIJ.trans hJK)) := ⟨y, hIK⟩
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.stalkPullbackIso _
    (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice (hIJ.trans hJK))))
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : K) → E α))))).obj
      (𝒜.regZeroSetOrientationSheaf k K)) z).hom).1
  apply (ConcreteCategory.bijective_of_isIso ((Presheaf.stalkFunctor _ z).map
    ((sheafToPresheaf _ _).map (𝒜.regZeroSetSliceOrientationIso k (hIJ.trans hJK)).hom))).1
  apply (ConcreteCategory.bijective_of_isIso (Sheaf.stalkPullbackIso _
    (ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)))
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
      (𝒜.regZeroSetOrientationSheaf k I)) z).inv).1
  symm
  -- In what follows the stalks are taken at points that agree only after unfolding (`z` in
  -- `Z_K` through `W_IK` or through `W_JK`, and `ψ_JK (j z)` against `q z`), so the rewrites
  -- are `erw`; the comparisons of the three pairs are rewritten by their germ formula.
  erw [𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom_apply k hIJ hJK z]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  erw [𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso k
    hJK U hUJ hUK D _ (ofHom (ContinuousMap.inclusion
      (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) z) hy]
  erw [Iso.hom_inv_id_apply, Presheaf.germ_comp_eqToHom_stalk_apply _
    (𝒜.coe_regZeroSetSliceFootprintRestrict_apply hIJ hJK z).symm]
  erw [𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso k
    hIJ U hUI hUJ D s (ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) z) _]
  erw [Iso.hom_inv_id_apply, Presheaf.germ_comp_eqToHom_stalk_apply _
    (ConcreteCategory.congr_hom (𝒜.ofHom_regZeroSetSliceFootprintRestrict_comp hIJ hJK) z)]
  erw [𝒜.stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso k
    (hIJ.trans hJK) U hUI hUK D s z hy]
  erw [Iso.hom_inv_id_apply]
  -- the two germs differ only in their proofs of membership
  rfl

/-- **The comparison for `I ⊆ I` is the identity.** For an open `U` of `X` inside `V_I`, the
comparison `chartOrientationSheafRestrictIso` of the restriction of `ι_I_* 𝓛_I` to `U` with
itself, for the inclusion `I ⊆ I`, is the identity. It follows from the cocycle identity
`chartOrientationSheafRestrictIso_trans` for `I ⊆ I ⊆ I`, which says that this isomorphism is
idempotent. -/
@[simp]
theorem chartOrientationSheafRestrictIso_refl {I : Finset A} (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    𝒜.chartOrientationSheafRestrictIso k subset_rfl U hU hU = Iso.refl _ := by
  have h := 𝒜.chartOrientationSheafRestrictIso_trans k (subset_refl I) subset_rfl U hU hU hU
  ext1
  simpa using (congrArg (fun e ↦ e.hom ≫
    (𝒜.chartOrientationSheafRestrictIso k subset_rfl U hU hU).inv) h).symm

/-- **The comparison commutes with shrinking the open.** Let `I ⊆ J`, `U` an open of `X` inside
`V_I ∩ V_J`, and `V ≤ U` another open. Restricting the comparison
`chartOrientationSheafRestrictIso h U` on `U` to `V`, the restrictions to `V` of the restrictions
to `U` being identified with the restrictions to `V` by Tau Ceti's
`TopologicalSpace.Opens.sheafRestrictionCompositionIso`, gives the comparison
`chartOrientationSheafRestrictIso h V` on `V`. -/
theorem restrictAlongInclusion_map_chartOrientationSheafRestrictIso_hom {I J : Finset A}
    (h : I ⊆ J) {U V : Opens (TopCat.of X)} (hVU : V ≤ U) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    (Opens.sheafRestrictionCompositionIso hVU).inv.app _ ≫
        (Opens.restrictAlongInclusion hVU).map
          (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom ≫
        (Opens.sheafRestrictionCompositionIso hVU).hom.app _ =
      (𝒜.chartOrientationSheafRestrictIso k h V ((SetLike.coe_subset_coe.2 hVU).trans hUI)
        ((SetLike.coe_subset_coe.2 hVU).trans hUJ)).hom := by
  -- On an open `D` of `V`, the identifications by `sheafRestrictionCompositionIso` are `eqToHom`s,
  -- and the two comparisons agree up to `eqToHom`s since `D` has the same image in `X` seen in `U`
  -- or in `V` (`chartOrientationSheafRestrictIso_hom_hom_app_eq_of_functor_obj_eq`).
  rw [← Iso.app_inv, Iso.inv_comp_eq]
  ext D : 3
  induction D using Opposite.rec with | op D => ?_
  have hD : U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj ((Opens.inclusionSites hVU).obj D) =
      V.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D :=
    ((Opens.inclusionSitesCompIso hVU).app D).to_eq
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, Iso.app_hom,
    Opens.sheafRestrictionCompositionIso_hom_app_hom_app,
    Opens.sheafRestrictionCompositionIso_hom_app_hom_app,
    Subsingleton.elim ((Opens.inclusionSitesCompIso hVU).inv.app D).op (eqToHom (congrArg op hD)),
    eqToHom_map, eqToHom_map, Opens.restrictAlongInclusion_map_hom_app,
    𝒜.chartOrientationSheafRestrictIso_hom_hom_app_eq_of_functor_obj_eq k h hUI hUJ
      ((SetLike.coe_subset_coe.2 hVU).trans hUI) ((SetLike.coe_subset_coe.2 hVU).trans hUJ) hD]
  -- The rewrites leave sections over `D` written both as sections of the restriction to `V` and
  -- through `restrictAlongInclusion`, which agree only after unfolding: so `erw`, and the two
  -- remaining `eqToHom`s, between the same objects up to that unfolding, agree by `rfl`.
  erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

/-! ### The comparison of any two sets of indices -/

/-- **The comparison of the chart orientation sheaves of any two sets of indices.** For finite
`I`, `J` and an open `U` of `X` inside `V_I ∩ V_J`, the open `U` lies in `V_(I ∪ J)`
(`footprint_inter_footprint_subset_footprint_union`), and the restrictions to `U` of `ι_I_* 𝓛_I`
and `ι_J_* 𝓛_J` are compared through that of `ι_(I ∪ J)_* 𝓛_(I ∪ J)`: by the comparison
`chartOrientationSheafRestrictIso` for `I ⊆ I ∪ J`, followed by the inverse of the one for
`J ⊆ I ∪ J`. For `I ⊆ J` it is `chartOrientationSheafRestrictIso`
(`chartOrientationSheafTransitionIso_of_subset`). -/
noncomputable def chartOrientationSheafTransitionIso (I J : Finset A) (U : Opens (TopCat.of X))
    (hUI : (U : Set X) ⊆ 𝒜.footprint I) (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint I)))).obj (𝒜.chartOrientationSheaf k I)) ≅
      U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint J)))).obj (𝒜.chartOrientationSheaf k J)) :=
  𝒜.chartOrientationSheafRestrictIso k Finset.subset_union_left U hUI
      (fun _ hx ↦ 𝒜.footprint_inter_footprint_subset_footprint_union I J ⟨hUI hx, hUJ hx⟩) ≪≫
    (𝒜.chartOrientationSheafRestrictIso k Finset.subset_union_right U hUJ
      (fun _ hx ↦ 𝒜.footprint_inter_footprint_subset_footprint_union I J ⟨hUI hx, hUJ hx⟩)).symm

theorem chartOrientationSheafTransitionIso_def (I J : Finset A) (U : Opens (TopCat.of X))
    (hUI : (U : Set X) ⊆ 𝒜.footprint I) (hUJ : (U : Set X) ⊆ 𝒜.footprint J)
    (hU : (U : Set X) ⊆ 𝒜.footprint (I ∪ J)) :
    𝒜.chartOrientationSheafTransitionIso k I J U hUI hUJ =
      𝒜.chartOrientationSheafRestrictIso k Finset.subset_union_left U hUI hU ≪≫
        (𝒜.chartOrientationSheafRestrictIso k Finset.subset_union_right U hUJ hU).symm :=
  (rfl)

/-- **The comparison may be taken through any larger set of indices.** For `I ⊆ L`, `J ⊆ L` and
an open `U` of `X` inside `V_I ∩ V_J ∩ V_L`, the comparison of the restrictions to `U` of
`ι_I_* 𝓛_I` and `ι_J_* 𝓛_J` is `chartOrientationSheafRestrictIso` for `I ⊆ L` followed by the
inverse of the one for `J ⊆ L`. -/
theorem chartOrientationSheafTransitionIso_eq {I J L : Finset A} (hIL : I ⊆ L) (hJL : J ⊆ L)
    (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) (hUL : (U : Set X) ⊆ 𝒜.footprint L) :
    𝒜.chartOrientationSheafTransitionIso k I J U hUI hUJ =
      𝒜.chartOrientationSheafRestrictIso k hIL U hUI hUL ≪≫
        (𝒜.chartOrientationSheafRestrictIso k hJL U hUJ hUL).symm := by
  have hU : (U : Set X) ⊆ 𝒜.footprint (I ∪ J) :=
    fun _ hx ↦ 𝒜.footprint_inter_footprint_subset_footprint_union I J ⟨hUI hx, hUJ hx⟩
  rw [𝒜.chartOrientationSheafTransitionIso_def k I J U hUI hUJ hU,
    𝒜.chartOrientationSheafRestrictIso_trans k Finset.subset_union_left
      (Finset.union_subset hIL hJL) U hUI hU hUL,
    𝒜.chartOrientationSheafRestrictIso_trans k Finset.subset_union_right
      (Finset.union_subset hIL hJL) U hUJ hU hUL]
  ext1
  simp

/-- **For `I ⊆ J`, the comparison is `chartOrientationSheafRestrictIso`.** -/
theorem chartOrientationSheafTransitionIso_of_subset {I J : Finset A} (h : I ⊆ J)
    (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    𝒜.chartOrientationSheafTransitionIso k I J U hUI hUJ =
      𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ := by
  rw [𝒜.chartOrientationSheafTransitionIso_eq k h subset_rfl U hUI hUJ hUJ,
    chartOrientationSheafRestrictIso_refl]
  exact Iso.trans_refl _

/-- The comparison of the restrictions to `U` of `ι_I_* 𝓛_I` with itself is the identity. -/
@[simp]
theorem chartOrientationSheafTransitionIso_self (I : Finset A) (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    𝒜.chartOrientationSheafTransitionIso k I I U hU hU = Iso.refl _ := by
  rw [𝒜.chartOrientationSheafTransitionIso_of_subset k subset_rfl,
    chartOrientationSheafRestrictIso_refl]

/-- **The cocycle identity of the comparisons.** For finite `I`, `J`, `K` and an open `U` of `X`
inside `V_I ∩ V_J ∩ V_K`, the comparison of `I` with `J` followed by that of `J` with `K` is the
comparison of `I` with `K`. -/
theorem chartOrientationSheafTransitionIso_trans (I J K : Finset A) (U : Opens (TopCat.of X))
    (hUI : (U : Set X) ⊆ 𝒜.footprint I) (hUJ : (U : Set X) ⊆ 𝒜.footprint J)
    (hUK : (U : Set X) ⊆ 𝒜.footprint K) :
    𝒜.chartOrientationSheafTransitionIso k I J U hUI hUJ ≪≫
        𝒜.chartOrientationSheafTransitionIso k J K U hUJ hUK =
      𝒜.chartOrientationSheafTransitionIso k I K U hUI hUK := by
  have hU : (U : Set X) ⊆ 𝒜.footprint (I ∪ J ∪ K) := fun _ hx ↦
    𝒜.footprint_inter_footprint_subset_footprint_union _ K
      ⟨𝒜.footprint_inter_footprint_subset_footprint_union I J ⟨hUI hx, hUJ hx⟩, hUK hx⟩
  have hI : I ⊆ I ∪ J ∪ K := Finset.subset_union_left.trans Finset.subset_union_left
  have hJ : J ⊆ I ∪ J ∪ K := Finset.subset_union_right.trans Finset.subset_union_left
  have hK : K ⊆ I ∪ J ∪ K := Finset.subset_union_right
  rw [𝒜.chartOrientationSheafTransitionIso_eq k hI hJ U hUI hUJ hU,
    𝒜.chartOrientationSheafTransitionIso_eq k hJ hK U hUJ hUK hU,
    𝒜.chartOrientationSheafTransitionIso_eq k hI hK U hUI hUK hU]
  ext1
  simp

/-- The inverse of the comparison of `I` with `J` is the comparison of `J` with `I`. -/
theorem chartOrientationSheafTransitionIso_symm (I J : Finset A) (U : Opens (TopCat.of X))
    (hUI : (U : Set X) ⊆ 𝒜.footprint I) (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    (𝒜.chartOrientationSheafTransitionIso k I J U hUI hUJ).symm =
      𝒜.chartOrientationSheafTransitionIso k J I U hUJ hUI := by
  have hU : (U : Set X) ⊆ 𝒜.footprint (I ∪ J) :=
    fun _ hx ↦ 𝒜.footprint_inter_footprint_subset_footprint_union I J ⟨hUI hx, hUJ hx⟩
  rw [𝒜.chartOrientationSheafTransitionIso_def k I J U hUI hUJ hU,
    𝒜.chartOrientationSheafTransitionIso_eq k Finset.subset_union_right Finset.subset_union_left
      U hUJ hUI hU]
  ext1
  simp

/-- **The comparison of any two sets of indices commutes with shrinking the open.** For finite `I`,
`J`, an open `U` of `X` inside `V_I ∩ V_J` and an open `V ≤ U`, restricting the comparison
`chartOrientationSheafTransitionIso 𝒜 k I J U` on `U` to `V` gives the comparison on `V`, the
restrictions to `V` of the restrictions to `U` being identified with the restrictions to `V` by
Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`. -/
theorem restrictAlongInclusion_map_chartOrientationSheafTransitionIso_hom (I J : Finset A)
    {U V : Opens (TopCat.of X)} (hVU : V ≤ U) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    (Opens.sheafRestrictionCompositionIso hVU).inv.app _ ≫
        (Opens.restrictAlongInclusion hVU).map
          (𝒜.chartOrientationSheafTransitionIso k I J U hUI hUJ).hom ≫
        (Opens.sheafRestrictionCompositionIso hVU).hom.app _ =
      (𝒜.chartOrientationSheafTransitionIso k I J V ((SetLike.coe_subset_coe.2 hVU).trans hUI)
        ((SetLike.coe_subset_coe.2 hVU).trans hUJ)).hom := by
  have hU : (U : Set X) ⊆ 𝒜.footprint (I ∪ J) :=
    fun _ hx ↦ 𝒜.footprint_inter_footprint_subset_footprint_union I J ⟨hUI hx, hUJ hx⟩
  have e₁ := 𝒜.restrictAlongInclusion_map_chartOrientationSheafRestrictIso_hom k
    Finset.subset_union_left hVU hUI hU
  have e₂ := 𝒜.restrictAlongInclusion_map_chartOrientationSheafRestrictIso_hom k
    Finset.subset_union_right hVU hUJ hU
  rw [𝒜.chartOrientationSheafTransitionIso_def k I J U hUI hUJ hU,
    𝒜.chartOrientationSheafTransitionIso_def k I J V _ _ ((SetLike.coe_subset_coe.2 hVU).trans hU),
    Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Iso.eq_comp_inv, ← e₁, ← e₂]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### The sheaf of compatible families -/

/-- An inclusion `I ⊆ J` of finite sets of indices of `𝒜` together with an open `U` of `X` inside
`V_I ∩ V_J`: the data over which `chartOrientationSheafRestrictIso` compares the pushforwards
`ι_I_* 𝓛_I` and `ι_J_* 𝓛_J`. These index the conditions that cut the virtual orientation sheaf
out of the pushforwards. -/
@[ext]
structure ChartOverlap where
  /-- The smaller set of indices `I`. -/
  fst : Finset A
  /-- The larger set of indices `J`. -/
  snd : Finset A
  /-- `I ⊆ J`. -/
  fst_subset_snd : fst ⊆ snd
  /-- The open `U` of `X`. -/
  opens : Opens (TopCat.of X)
  /-- `U ⊆ V_I`. -/
  opens_subset_footprint_fst : (opens : Set X) ⊆ 𝒜.footprint fst
  /-- `U ⊆ V_J`. -/
  opens_subset_footprint_snd : (opens : Set X) ⊆ 𝒜.footprint snd

/-- The diagram whose limit is the virtual orientation sheaf. Its objects on the left are the
pushforwards `ι_I_* 𝓛_I` to `X` of the chart orientation sheaves `chartOrientationSheaf 𝒜 k I`
along the inclusions `ι_I : V_I → X`. For `b = (I ⊆ J, U)` a `ChartOverlap`, the object on the
right is the pushforward along `U → X` of the restriction of `ι_J_* 𝓛_J` to `U`; the map to it
from `ι_J_* 𝓛_J` is the unit of `TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction`, and
the map from `ι_I_* 𝓛_I` corresponds under that adjunction to restriction to `U` followed by
`chartOrientationSheafRestrictIso`. -/
-- exposed so that the projections `virtualOrientationSheafπ` have the pushforwards as targets
@[expose] noncomputable def virtualOrientationMulticospanIndex :
    MulticospanIndex ⟨Finset A, 𝒜.ChartOverlap, ChartOverlap.fst, ChartOverlap.snd⟩
      (TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)) where
  left I := (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
    (𝒜.chartOrientationSheaf k I)
  right b := (Sheaf.pushforward _ b.opens.ofHomVal).obj (b.opens.sheafRestrict.obj
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint b.snd)))).obj
      (𝒜.chartOrientationSheaf k b.snd)))
  fst b := (b.opens.sheafRestrictPushforwardAdjunction _).homEquiv _ _
    (𝒜.chartOrientationSheafRestrictIso k b.fst_subset_snd b.opens b.opens_subset_footprint_fst
      b.opens_subset_footprint_snd).hom
  snd b := (b.opens.sheafRestrictPushforwardAdjunction _).unit.app _

/-- **The virtual orientation sheaf** `𝔬_X` of an implicit atlas with boundary `𝒜` on `X`, with
coefficients in `k`: the sheaf of compatible families of sections of the chart orientation
sheaves. It is the limit of the pushforwards `ι_I_* 𝓛_I` to `X` of the sheaves
`chartOrientationSheaf 𝒜 k I` on the regular footprints `V_I`, over all finite `I`, subject to the
condition that for `I ⊆ J` and every open `U ⊆ V_I ∩ V_J`, the restrictions to `U` of the `I`-th
and the `J`-th components correspond under `chartOrientationSheafRestrictIso`
(`sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom`). As a
limit of sheaves, it is a sheaf.

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`): the sheaf; its isomorphisms with the
chart orientation sheaves are not stated here. -/
noncomputable def virtualOrientationSheaf :
    TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X) :=
  multiequalizer (𝒜.virtualOrientationMulticospanIndex k)

theorem virtualOrientationSheaf_def :
    𝒜.virtualOrientationSheaf k = multiequalizer (𝒜.virtualOrientationMulticospanIndex k) :=
  (rfl)

/-- The projection of the virtual orientation sheaf to the pushforward `ι_I_* 𝓛_I` of the chart
orientation sheaf of `I` along the inclusion `ι_I : V_I → X`: the `I`-th component of a
compatible family. -/
noncomputable def virtualOrientationSheafπ (I : Finset A) :
    𝒜.virtualOrientationSheaf k ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I) :=
  eqToHom (𝒜.virtualOrientationSheaf_def k) ≫
    Multiequalizer.ι (𝒜.virtualOrientationMulticospanIndex k) I

theorem virtualOrientationSheafπ_def (I : Finset A) :
    𝒜.virtualOrientationSheafπ k I = eqToHom (𝒜.virtualOrientationSheaf_def k) ≫
      Multiequalizer.ι (𝒜.virtualOrientationMulticospanIndex k) I :=
  (rfl)

/-- **The components of the virtual orientation sheaf are compatible.** For `I ⊆ J` and an open
`U` of `X` inside `V_I ∩ V_J`, the restriction to `U` of the projection to `ι_I_* 𝓛_I`, followed
by `chartOrientationSheafRestrictIso`, is the restriction to `U` of the projection to
`ι_J_* 𝓛_J`. -/
@[reassoc]
theorem sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom
    {I J : Finset A} (h : I ⊆ J) (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) ≫
        (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom =
      U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k J) := by
  refine (((U.sheafRestrictPushforwardAdjunction _).homEquiv_naturality_left_square_iff _ _
    (𝟙 _) _).1 ?_).trans (Category.id_comp _)
  rw [Adjunction.homEquiv_id, Adjunction.unit_naturality, virtualOrientationSheafπ_def,
    virtualOrientationSheafπ_def]
  exact (Category.assoc _ _ _).trans <| (_ ≫= Multiequalizer.condition
    (𝒜.virtualOrientationMulticospanIndex k) ⟨I, J, h, U, hUI, hUJ⟩).trans
      (Category.assoc _ _ _).symm

/-- A family of maps `f I : F ⟶ ι_I_* 𝓛_I`, over all finite `I`, from a sheaf `F` on `X` is
compatible when, for `I ⊆ J` and every open `U` of `X` inside `V_I ∩ V_J`, the restriction of
`f I` to `U` followed by `chartOrientationSheafRestrictIso` is the restriction of `f J` to `U`.
These are the families of components of the maps `F ⟶ 𝔬_X`
(`isCompatibleOrientationFamily_virtualOrientationSheafπ`, `virtualOrientationSheafLift`). -/
def IsCompatibleOrientationFamily {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    (f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)) : Prop :=
  ∀ ⦃I J : Finset A⦄ (h : I ⊆ J) (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J),
    U.sheafRestrict.map (f I) ≫ (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom =
      U.sheafRestrict.map (f J)

theorem isCompatibleOrientationFamily_def {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    (f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)) :
    𝒜.IsCompatibleOrientationFamily k f ↔
      ∀ ⦃I J : Finset A⦄ (h : I ⊆ J) (U : Opens (TopCat.of X))
        (hUI : (U : Set X) ⊆ 𝒜.footprint I) (hUJ : (U : Set X) ⊆ 𝒜.footprint J),
        U.sheafRestrict.map (f I) ≫ (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom =
          U.sheafRestrict.map (f J) :=
  Iff.rfl

variable {𝒜 k} in
/-- A compatible family stays compatible after precomposition with a map of sheaves. -/
theorem IsCompatibleOrientationFamily.comp {F G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    {f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)}
    (hf : 𝒜.IsCompatibleOrientationFamily k f) (φ : G ⟶ F) :
    𝒜.IsCompatibleOrientationFamily k (fun I ↦ φ ≫ f I) :=
  (𝒜.isCompatibleOrientationFamily_def k _).2 fun I J h U hUI hUJ ↦ by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc,
      (𝒜.isCompatibleOrientationFamily_def k f).1 hf h U hUI hUJ]

/-- The projections `virtualOrientationSheafπ 𝒜 k I` form a compatible family; so do the
components `f ≫ virtualOrientationSheafπ 𝒜 k I` of every map `f : F ⟶ 𝔬_X`
(`IsCompatibleOrientationFamily.comp`). -/
theorem isCompatibleOrientationFamily_virtualOrientationSheafπ :
    𝒜.IsCompatibleOrientationFamily k (𝒜.virtualOrientationSheafπ k) :=
  (𝒜.isCompatibleOrientationFamily_def k _).2 fun _ _ h U hUI hUJ ↦
    𝒜.sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom k h U
      hUI hUJ

/-- **A compatible family defines a map to the virtual orientation sheaf.** Let `F` be a sheaf on
`X` with maps `f I : F ⟶ ι_I_* 𝓛_I` that form a compatible family
(`IsCompatibleOrientationFamily`): for `I ⊆ J` and every open `U ⊆ V_I ∩ V_J`, the restriction
of `f I` to `U` followed by `chartOrientationSheafRestrictIso` is the restriction of `f J` to
`U`. Then the `f I` are the components of a map `F ⟶ 𝔬_X`
(`virtualOrientationSheafLift_π`), which is unique by `virtualOrientationSheaf_hom_ext`. -/
noncomputable def virtualOrientationSheafLift {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    (f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I))
    (hf : 𝒜.IsCompatibleOrientationFamily k f) :
    F ⟶ 𝒜.virtualOrientationSheaf k :=
  Multiequalizer.lift (𝒜.virtualOrientationMulticospanIndex k) _ f (fun b ↦ by
    have e := (b.opens.sheafRestrictPushforwardAdjunction _).homEquiv_naturality_left_square
      (f b.fst) _ (𝟙 _) _
      (((𝒜.isCompatibleOrientationFamily_def k f).1 hf b.fst_subset_snd b.opens
        b.opens_subset_footprint_fst b.opens_subset_footprint_snd).trans (Category.id_comp _).symm)
    rw [Adjunction.homEquiv_id, Adjunction.unit_naturality] at e
    exact e) ≫
    eqToHom (𝒜.virtualOrientationSheaf_def k).symm

@[reassoc (attr := simp)]
theorem virtualOrientationSheafLift_π {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    (f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I))
    (hf : 𝒜.IsCompatibleOrientationFamily k f) (I : Finset A) :
    𝒜.virtualOrientationSheafLift k f hf ≫ 𝒜.virtualOrientationSheafπ k I = f I := by
  rw [virtualOrientationSheafLift, virtualOrientationSheafπ_def]
  -- `rw` cannot see through the type of `Multiequalizer.lift … f …`, whose components have the
  -- pushforwards as targets only after unfolding `virtualOrientationMulticospanIndex`
  refine (Category.assoc _ _ _).trans <| (_ ≫= eqToHom_trans_assoc _ _ _).trans <|
    (_ ≫= (eqToHom_refl _ _ =≫ _)).trans <| (_ ≫= Category.id_comp _).trans ?_
  exact Multiequalizer.lift_ι _ _ _ _ _

/-- Two maps to the virtual orientation sheaf are equal when their components are. -/
@[ext]
theorem virtualOrientationSheaf_hom_ext {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    {f g : F ⟶ 𝒜.virtualOrientationSheaf k}
    (h : ∀ I, f ≫ 𝒜.virtualOrientationSheafπ k I = g ≫ 𝒜.virtualOrientationSheafπ k I) :
    f = g := by
  refine (cancel_mono (eqToHom (𝒜.virtualOrientationSheaf_def k))).1 <|
    Multiequalizer.hom_ext _ _ _ fun I ↦ ?_
  have hI := h I
  rw [virtualOrientationSheafπ_def] at hI
  exact (Category.assoc _ _ _).trans <| hI.trans (Category.assoc _ _ _).symm

/-! ### Maps into the restriction of the virtual orientation sheaf to an open -/

/-- Over an open `U` of `X`, a family of maps `g I` from a sheaf `F` on `U` to the restrictions
to `U` of the `ι_I_* 𝓛_I`, over all finite `I`, is compatible when, for `I ⊆ J` and every open
`W ≤ U` inside `V_I ∩ V_J`, the restriction of `g I` to `W` followed by
`chartOrientationSheafRestrictIso` is the restriction of `g J` to `W`, the restrictions from `U`
to `W` being identified with the restrictions from `X` to `W` by Tau Ceti's
`TopologicalSpace.Opens.sheafRestrictionCompositionIso`. These are the families of components of
the maps from `F` to the restriction of `𝔬_X` to `U`
(`comp_sheafRestrict_map_virtualOrientationSheafπ_compatible`,
`virtualOrientationSheafRestrictLift`). -/
def IsCompatibleOrientationFamilyOn (U : Opens (TopCat.of X))
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    (g : ∀ I : Finset A, F ⟶ U.sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I))) : Prop :=
  ∀ ⦃I J : Finset A⦄ (h : I ⊆ J) ⦃W : Opens (TopCat.of X)⦄ (hWU : W ≤ U)
    (hWI : (W : Set X) ⊆ 𝒜.footprint I) (hWJ : (W : Set X) ⊆ 𝒜.footprint J),
    (Opens.restrictAlongInclusion hWU).map (g I) ≫
        (Opens.sheafRestrictionCompositionIso hWU).hom.app _ ≫
        (𝒜.chartOrientationSheafRestrictIso k h W hWI hWJ).hom =
      (Opens.restrictAlongInclusion hWU).map (g J) ≫
        (Opens.sheafRestrictionCompositionIso hWU).hom.app _

theorem isCompatibleOrientationFamilyOn_def (U : Opens (TopCat.of X))
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    (g : ∀ I : Finset A, F ⟶ U.sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I))) :
    𝒜.IsCompatibleOrientationFamilyOn k U g ↔
      ∀ ⦃I J : Finset A⦄ (h : I ⊆ J) ⦃W : Opens (TopCat.of X)⦄ (hWU : W ≤ U)
        (hWI : (W : Set X) ⊆ 𝒜.footprint I) (hWJ : (W : Set X) ⊆ 𝒜.footprint J),
        (Opens.restrictAlongInclusion hWU).map (g I) ≫
            (Opens.sheafRestrictionCompositionIso hWU).hom.app _ ≫
            (𝒜.chartOrientationSheafRestrictIso k h W hWI hWJ).hom =
          (Opens.restrictAlongInclusion hWU).map (g J) ≫
            (Opens.sheafRestrictionCompositionIso hWU).hom.app _ :=
  Iff.rfl

variable {𝒜 k} in
/-- A compatible family over an open stays compatible after precomposition with a map of
sheaves. -/
theorem IsCompatibleOrientationFamilyOn.comp {U : Opens (TopCat.of X)}
    {F G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    {g : ∀ I : Finset A, F ⟶ U.sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I))}
    (hg : 𝒜.IsCompatibleOrientationFamilyOn k U g) (φ : G ⟶ F) :
    𝒜.IsCompatibleOrientationFamilyOn k U (fun I ↦ φ ≫ g I) :=
  (𝒜.isCompatibleOrientationFamilyOn_def k U _).2 fun I J h W hWU hWI hWJ ↦ by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      (𝒜.isCompatibleOrientationFamilyOn_def k U g).1 hg h hWU hWI hWJ]

variable {𝒜 k} in
/-- The restrictions to an open `U` of a compatible family of maps `f I : F ⟶ ι_I_* 𝓛_I` form a
compatible family over `U`. -/
theorem IsCompatibleOrientationFamily.sheafRestrict_map
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    {f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)}
    (hf : 𝒜.IsCompatibleOrientationFamily k f) (U : Opens (TopCat.of X)) :
    𝒜.IsCompatibleOrientationFamilyOn k U (fun I ↦ U.sheafRestrict.map (f I)) :=
  (𝒜.isCompatibleOrientationFamilyOn_def k U _).2 fun I J h W hWU hWI hWJ ↦ by
    -- `sheafRestrictionCompositionIso` is natural; its source functor is a composite, so the
    -- naturality square is stated with the two functors applied one after the other
    have n : ∀ I : Finset A, (Opens.restrictAlongInclusion hWU).map (U.sheafRestrict.map (f I)) ≫
          (Opens.sheafRestrictionCompositionIso hWU).hom.app _ =
        (Opens.sheafRestrictionCompositionIso hWU).hom.app _ ≫ W.sheafRestrict.map (f I) :=
      fun I ↦ (Opens.sheafRestrictionCompositionIso hWU).hom.naturality _
    rw [reassoc_of% n, n, (𝒜.isCompatibleOrientationFamily_def k f).1 hf h W hWI hWJ]

/-- **The components of a map into the restriction of the virtual orientation sheaf are
compatible.** Let `U` be an open of `X` and `f` a map from a sheaf `F` on `U` to the restriction of
`𝔬_X` to `U`. For `I ⊆ J` and an open `W ≤ U` inside `V_I ∩ V_J`, the restriction to `W` of the
`I`-th component `f ≫ U.sheafRestrict.map (virtualOrientationSheafπ 𝒜 k I)`, followed by
`chartOrientationSheafRestrictIso`, is the restriction to `W` of the `J`-th component, the
restrictions from `U` to `W` being identified with the restrictions from `X` to `W` by Tau Ceti's
`TopologicalSpace.Opens.sheafRestrictionCompositionIso`. These are the conditions of
`virtualOrientationSheafRestrictLift`. -/
@[reassoc]
theorem comp_sheafRestrict_map_virtualOrientationSheafπ_compatible {U : Opens (TopCat.of X)}
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    (f : F ⟶ U.sheafRestrict.obj (𝒜.virtualOrientationSheaf k)) {I J : Finset A} (h : I ⊆ J)
    {W : Opens (TopCat.of X)} (hWU : W ≤ U) (hWI : (W : Set X) ⊆ 𝒜.footprint I)
    (hWJ : (W : Set X) ⊆ 𝒜.footprint J) :
    (Opens.restrictAlongInclusion hWU).map
        (f ≫ U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I)) ≫
        (Opens.sheafRestrictionCompositionIso hWU).hom.app _ ≫
        (𝒜.chartOrientationSheafRestrictIso k h W hWI hWJ).hom =
      (Opens.restrictAlongInclusion hWU).map
          (f ≫ U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k J)) ≫
        (Opens.sheafRestrictionCompositionIso hWU).hom.app _ :=
  (𝒜.isCompatibleOrientationFamilyOn_def k U _).1
    (((𝒜.isCompatibleOrientationFamily_virtualOrientationSheafπ k).sheafRestrict_map U).comp f)
    h hWU hWI hWJ

/-- The condition of `virtualOrientationMulticospanIndex` at `(I ⊆ J, W)`, restricted to an open
`U` of `X`: for maps `g I` from a sheaf `F` on `U` to the restrictions to `U` of the `ι_I_* 𝓛_I`
that are compatible on every open `W' ≤ U` inside `V_I ∩ V_J`, the composites of `g I` and `g J`
with the restrictions to `U` of the two maps of the multicospan agree. It is checked on
`W ⊓ U`, where it is the compatibility on `W' = W ⊓ U`, after
`restrictAlongInclusion_map_chartOrientationSheafRestrictIso_hom` has written the restriction of
the comparison on `W` as the comparison on `W ⊓ U`. -/
private theorem sheafRestrict_map_virtualOrientationMulticospanIndex_condition
    {U : Opens (TopCat.of X)} {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    (g : ∀ I : Finset A, F ⟶ U.sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)))
    (hg : 𝒜.IsCompatibleOrientationFamilyOn k U g)
    (b : 𝒜.ChartOverlap) :
    g b.fst ≫ U.sheafRestrict.map ((𝒜.virtualOrientationMulticospanIndex k).fst b) =
      g b.snd ≫ U.sheafRestrict.map ((𝒜.virtualOrientationMulticospanIndex k).snd b) := by
  obtain ⟨I, J, h, W, hWI, hWJ⟩ := b
  -- the two maps of the multicospan at `(I ⊆ J, W)`, as `virtualOrientationMulticospanIndex`
  -- defines them
  change g I ≫ U.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction _).homEquiv _ _
      (𝒜.chartOrientationSheafRestrictIso k h W hWI hWJ).hom) =
    g J ≫ U.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction _).unit.app
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
        (𝒜.chartOrientationSheaf k J)))
  have hVU : W ⊓ U ≤ U := inf_le_right
  have hVW : W ⊓ U ≤ W := inf_le_left
  refine Opens.sheafRestrict_pushforward_hom_ext ?_
  -- an isomorphism out of the restriction of the target to `W ⊓ U`
  refine (cancel_mono ((Opens.sheafRestrictionCompositionIso hVU).app _ ≪≫
    ((Opens.sheafRestrictionCompositionIso hVW).app _).symm ≪≫
    (Opens.restrictAlongInclusion hVW).mapIso (W.sheafRestrictPushforwardIso _) ≪≫
    (Opens.sheafRestrictionCompositionIso hVW).app _).hom).1 ?_
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [Opens.restrictAlongInclusion_map_sheafRestrict_map_homEquiv_assoc,
    Opens.restrictAlongInclusion_map_sheafRestrict_map_unit_app_assoc,
    𝒜.restrictAlongInclusion_map_chartOrientationSheafRestrictIso_hom k h hVW hWI hWJ,
    Iso.inv_hom_id_app, Category.comp_id]
  exact (𝒜.isCompatibleOrientationFamilyOn_def k U g).1 hg h hVU (fun _ hx ↦ hWI hx.1)
    (fun _ hx ↦ hWJ hx.1)

/-- The restriction to an open `U` of the multifork of `virtualOrientationMulticospanIndex`, whose
point is the virtual orientation sheaf, is a limit multifork. -/
noncomputable def isLimitSheafRestrictVirtualOrientationSheaf (U : Opens (TopCat.of X)) :
    IsLimit ((Multiequalizer.multifork (𝒜.virtualOrientationMulticospanIndex k)).map
      U.sheafRestrict) :=
  Multifork.isLimitMapOfPreserves _ _ (limit.isLimit _)

/-- **A map into the restriction of the virtual orientation sheaf to an open.** Let `U` be an
open of `X`, and `F` a sheaf on `U` with maps `g I` from `F` to the restrictions to `U` of the
`ι_I_* 𝓛_I` that form a compatible family over `U` (`IsCompatibleOrientationFamilyOn`): for
`I ⊆ J` and every open `W ≤ U` inside `V_I ∩ V_J`, the restriction of `g I` to `W` followed by
`chartOrientationSheafRestrictIso` is the restriction of `g J` to `W`. Then the `g I` are the
components of a map from `F` to the restriction of `𝔬_X` to `U`
(`virtualOrientationSheafRestrictLift_π`), which is unique by
`virtualOrientationSheafRestrict_hom_ext`. The components of every such map form such a family
(`comp_sheafRestrict_map_virtualOrientationSheafπ_compatible`). -/
noncomputable def virtualOrientationSheafRestrictLift {U : Opens (TopCat.of X)}
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    (g : ∀ I : Finset A, F ⟶ U.sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)))
    (hg : 𝒜.IsCompatibleOrientationFamilyOn k U g) :
    F ⟶ U.sheafRestrict.obj (𝒜.virtualOrientationSheaf k) :=
  Multifork.IsLimit.lift (𝒜.isLimitSheafRestrictVirtualOrientationSheaf k U) g
    (𝒜.sheafRestrict_map_virtualOrientationMulticospanIndex_condition k g hg)

/-- The components of `virtualOrientationSheafRestrictLift k g hg` are the maps `g I`. -/
@[reassoc (attr := simp)]
theorem virtualOrientationSheafRestrictLift_π {U : Opens (TopCat.of X)}
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    (g : ∀ I : Finset A, F ⟶ U.sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)))
    (hg : 𝒜.IsCompatibleOrientationFamilyOn k U g) (I : Finset A) :
    𝒜.virtualOrientationSheafRestrictLift k g hg ≫
        U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) = g I := by
  refine Eq.trans ?_ (Multifork.IsLimit.fac (𝒜.isLimitSheafRestrictVirtualOrientationSheaf k U) g
    (𝒜.sheafRestrict_map_virtualOrientationMulticospanIndex_condition k g hg) I)
  -- `virtualOrientationSheafπ` is the projection of the multifork, after the `eqToHom` of
  -- `virtualOrientationSheaf_def`, an identity
  rw [virtualOrientationSheafπ_def]
  exact _ ≫= congrArg U.sheafRestrict.map ((eqToHom_refl _ _ =≫ _).trans (Category.id_comp _))

/-- Two maps into the restriction of the virtual orientation sheaf to an open `U` are equal when
their composites with the restrictions to `U` of all the projections `virtualOrientationSheafπ`
are. -/
theorem virtualOrientationSheafRestrict_hom_ext {U : Opens (TopCat.of X)}
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    {f f' : F ⟶ U.sheafRestrict.obj (𝒜.virtualOrientationSheaf k)}
    (h : ∀ I, f ≫ U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) =
      f' ≫ U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I)) :
    f = f' := by
  refine Multifork.IsLimit.hom_ext (𝒜.isLimitSheafRestrictVirtualOrientationSheaf k U) fun I ↦ ?_
  -- as in `virtualOrientationSheafRestrictLift_π`, the `eqToHom` of `virtualOrientationSheaf_def`
  -- is an identity
  have e := congrArg U.sheafRestrict.map ((𝒜.virtualOrientationSheafπ_def k I).trans
    ((eqToHom_refl _ _ =≫ _).trans (Category.id_comp _)))
  exact (f ≫= e).symm.trans ((h I).trans (f' ≫= e))

/-- **The restriction of the lift of a compatible family is the lift of its restriction.** For a
compatible family of maps `f I : F ⟶ ι_I_* 𝓛_I` and an open `U` of `X`, the restriction to `U` of
`virtualOrientationSheafLift k f hf` is `virtualOrientationSheafRestrictLift` of the restrictions
to `U` of the `f I`. -/
theorem sheafRestrict_map_virtualOrientationSheafLift
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    (f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I))
    (hf : 𝒜.IsCompatibleOrientationFamily k f) (U : Opens (TopCat.of X)) :
    U.sheafRestrict.map (𝒜.virtualOrientationSheafLift k f hf) =
      𝒜.virtualOrientationSheafRestrictLift k (fun I ↦ U.sheafRestrict.map (f I))
        (hf.sheafRestrict_map U) :=
  𝒜.virtualOrientationSheafRestrict_hom_ext k fun I ↦ by
    rw [virtualOrientationSheafRestrictLift_π, ← Functor.map_comp, virtualOrientationSheafLift_π]

/-! ### The virtual orientation sheaf over a footprint -/

/-- **The components of the virtual orientation sheaf correspond under the comparisons.** For
finite `I`, `J` and an open `U` of `X` inside `V_I ∩ V_J`, the restriction to `U` of the
projection to `ι_I_* 𝓛_I`, followed by `chartOrientationSheafTransitionIso 𝒜 k I J U`, is the
restriction to `U` of the projection to `ι_J_* 𝓛_J`. -/
@[reassoc]
theorem sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafTransitionIso_hom
    (I J : Finset A) (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) ≫
        (𝒜.chartOrientationSheafTransitionIso k I J U hUI hUJ).hom =
      U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k J) := by
  have hU : (U : Set X) ⊆ 𝒜.footprint (I ∪ J) :=
    fun _ hx ↦ 𝒜.footprint_inter_footprint_subset_footprint_union I J ⟨hUI hx, hUJ hx⟩
  rw [𝒜.chartOrientationSheafTransitionIso_def k I J U hUI hUJ hU, Iso.trans_hom, Iso.symm_hom,
    sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom_assoc,
    Iso.comp_inv_eq,
    sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom]

/-- **The comparison of two sets of indices, extended from `U ∩ V_J` to `U`.** For finite `I`, `J`
and an open `U` of `X` inside `V_I`, the map from the restriction to `U` of `ι_I_* 𝓛_I` to that of
`ι_J_* 𝓛_J` whose restriction to `V_J ⊓ U` is the comparison
`chartOrientationSheafTransitionIso 𝒜 k I J (V_J ⊓ U)`
(`restrictAlongInclusion_map_chartOrientationSheafTransitionLift`). It is the lift
`TopologicalSpace.Opens.sheafRestrictPushforwardLift`, which exists and is unique since
`ι_J_* 𝓛_J` is a pushforward from `V_J`. These maps are the components of the inverse of
`virtualOrientationSheafFootprintIso 𝒜 k I U`. -/
noncomputable def chartOrientationSheafTransitionLift (I J : Finset A) (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint I)))).obj (𝒜.chartOrientationSheaf k I)) ⟶
      U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint J)))).obj (𝒜.chartOrientationSheaf k J)) :=
  IsOpen.sheafRestrictPushforwardLift (X := TopCat.of X) (𝒜.isOpen_footprint J)
    ((Opens.sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
      (𝒜.chartOrientationSheafTransitionIso k I J (⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩ ⊓ U)
        (fun _ hx ↦ hU hx.2) (fun _ hx ↦ hx.1)).hom ≫
      (Opens.sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
      (Opens.restrictAlongInclusion inf_le_left).map
        (IsOpen.sheafRestrictPushforwardIso (X := TopCat.of X) (𝒜.isOpen_footprint J)
          (𝒜.chartOrientationSheaf k J)).hom)

theorem chartOrientationSheafTransitionLift_def (I J : Finset A) (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    𝒜.chartOrientationSheafTransitionLift k I J U hU =
      IsOpen.sheafRestrictPushforwardLift (X := TopCat.of X) (𝒜.isOpen_footprint J)
        ((Opens.sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
          (𝒜.chartOrientationSheafTransitionIso k I J
            ((⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩ : Opens (TopCat.of X)) ⊓ U)
            (fun _ hx ↦ hU hx.2) (fun _ hx ↦ hx.1)).hom ≫
          (Opens.sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
          (Opens.restrictAlongInclusion inf_le_left).map
            (IsOpen.sheafRestrictPushforwardIso (X := TopCat.of X) (𝒜.isOpen_footprint J)
              (𝒜.chartOrientationSheaf k J)).hom) :=
  (rfl)

/-- The extended comparison of `I` with itself is the identity. -/
@[simp]
theorem chartOrientationSheafTransitionLift_self (I : Finset A) (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    𝒜.chartOrientationSheafTransitionLift k I I U hU = 𝟙 _ := by
  refine Eq.trans ?_ (Opens.sheafRestrictPushforwardLift_restrictAlongInclusion_map
    (W := (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X))) (𝟙 _))
  rw [CategoryTheory.Functor.map_id, Category.id_comp,
    Opens.restrictAlongInclusionSheafRestrictPushforwardIso_hom,
    chartOrientationSheafTransitionLift_def, IsOpen.sheafRestrictPushforwardLift_def,
    IsOpen.sheafRestrictPushforwardIso_def,
    𝒜.chartOrientationSheafTransitionIso_self k I
      ((⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)) ⊓ U) (fun _ hx ↦ hx.1),
    Iso.refl_hom, Category.id_comp]
  -- the two sides differ only in writing the inclusion `V_I → X` as
  -- `ofHom (ContinuousMap.subtypeVal _)` or as the reducible `Opens.ofHomVal`
  rfl

/-- **The extended comparison restricts to the comparison.** For finite `I`, `J`, an open `U` of
`X` inside `V_I` and an open `W ≤ U` inside `V_J`, the restriction to `W` of
`chartOrientationSheafTransitionLift 𝒜 k I J U` is `chartOrientationSheafTransitionIso 𝒜 k I J W`,
the restrictions to `W` of the restrictions to `U` being identified with the restrictions to `W`
by Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`. -/
theorem restrictAlongInclusion_map_chartOrientationSheafTransitionLift (I J : Finset A)
    {U W : Opens (TopCat.of X)} (hU : (U : Set X) ⊆ 𝒜.footprint I) (hWU : W ≤ U)
    (hWJ : (W : Set X) ⊆ 𝒜.footprint J) :
    (Opens.restrictAlongInclusion hWU).map (𝒜.chartOrientationSheafTransitionLift k I J U hU) ≫
        (Opens.sheafRestrictionCompositionIso hWU).hom.app _ =
      (Opens.sheafRestrictionCompositionIso hWU).hom.app _ ≫
        (𝒜.chartOrientationSheafTransitionIso k I J W ((SetLike.coe_subset_coe.2 hWU).trans hU)
          hWJ).hom := by
  let V : Opens (TopCat.of X) := ⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩
  have h : W ≤ V ⊓ U := le_inf hWJ hWU
  have hWV : W ≤ V := hWJ
  have hP : V ⊓ U ≤ U := inf_le_right
  have hPV : V ⊓ U ≤ V := inf_le_left
  have hPI : ((V ⊓ U : Opens (TopCat.of X)) : Set X) ⊆ 𝒜.footprint I := fun _ hx ↦ hU hx.2
  have hPJ : ((V ⊓ U : Opens (TopCat.of X)) : Set X) ⊆ 𝒜.footprint J := fun _ hx ↦ hx.1
  have key := Opens.restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le (W := V) h
    ((Opens.sheafRestrictionCompositionIso hP).hom.app _ ≫
      (𝒜.chartOrientationSheafTransitionIso k I J (V ⊓ U) hPI hPJ).hom ≫
      (Opens.sheafRestrictionCompositionIso hPV).inv.app _ ≫
      (Opens.restrictAlongInclusion hPV).map
        (Opens.sheafRestrictPushforwardIso V (𝒜.chartOrientationSheaf k J)).hom)
  rw [Opens.restrictAlongInclusionSheafRestrictPushforwardIso_hom] at key
  have hT := 𝒜.restrictAlongInclusion_map_chartOrientationSheafTransitionIso_hom k I J h hPI hPJ
  have hA := Opens.restrictAlongInclusionCompIso_inv_app_comp_restrictAlongInclusion_map hP h
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
      (𝒜.chartOrientationSheaf k I))
  have hS := Opens.sheafRestrictionCompositionIso_inv_app_comp_restrictAlongInclusion_map hPV h
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
      (𝒜.chartOrientationSheaf k J))
  refine (cancel_mono ((Opens.sheafRestrictionCompositionIso hWV).inv.app _ ≫
      (Opens.restrictAlongInclusion hWV).map
        (Opens.sheafRestrictPushforwardIso V (𝒜.chartOrientationSheaf k J)).hom)).1 ?_
  rw [chartOrientationSheafTransitionLift_def, IsOpen.sheafRestrictPushforwardLift_def,
    IsOpen.sheafRestrictPushforwardIso_def]
  -- `key` writes the inclusion `V_J → X` as the reducible `Opens.ofHomVal`
  refine (Category.assoc _ _ _).trans (key.trans ?_)
  have hT' : (Opens.sheafRestrictionCompositionIso h).inv.app _ ≫
      (Opens.restrictAlongInclusion h).map
        (𝒜.chartOrientationSheafTransitionIso k I J (V ⊓ U) hPI hPJ).hom =
      (𝒜.chartOrientationSheafTransitionIso k I J W ((SetLike.coe_subset_coe.2 hWU).trans hU)
          hWJ).hom ≫ (Opens.sheafRestrictionCompositionIso h).inv.app _ := by
    rw [← hT]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hN : (Opens.restrictAlongInclusionCompIso _ hPV h).inv.app _ ≫
      (Opens.restrictAlongInclusion h).map ((Opens.restrictAlongInclusion hPV).map
        (Opens.sheafRestrictPushforwardIso V (𝒜.chartOrientationSheaf k J)).hom) ≫
      (Opens.restrictAlongInclusionCompIso _ hPV h).hom.app _ =
      (Opens.restrictAlongInclusion hWV).map
        (Opens.sheafRestrictPushforwardIso V (𝒜.chartOrientationSheaf k J)).hom := by
    have n : (Opens.restrictAlongInclusion hWV).map
          (Opens.sheafRestrictPushforwardIso V (𝒜.chartOrientationSheaf k J)).hom ≫
          (Opens.restrictAlongInclusionCompIso _ hPV h).inv.app _ =
        (Opens.restrictAlongInclusionCompIso _ hPV h).inv.app _ ≫
          (Opens.restrictAlongInclusion h).map ((Opens.restrictAlongInclusion hPV).map
            (Opens.sheafRestrictPushforwardIso V (𝒜.chartOrientationSheaf k J)).hom) :=
      (Opens.restrictAlongInclusionCompIso _ hPV h).inv.naturality _
    rw [← reassoc_of% n, Iso.inv_hom_id_app]
    exact Category.comp_id _
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hA, reassoc_of% hT', reassoc_of% hS]
  -- `hN` writes the inclusion `V_J → X` as `Opens.ofHomVal`, so it is applied up to unfolding
  exact (_ ≫= _ ≫= _ ≫= hN).trans (Category.assoc _ _ _).symm

/-- For an open `U` of `X` inside `V_I`, the extended comparisons
`chartOrientationSheafTransitionLift 𝒜 k I J U`, over all finite `J`, form a compatible family over
`U`: on an open `W ≤ U` inside `V_J ∩ V_K`, they are the comparisons of `I` with `J` and with `K`,
which differ by `chartOrientationSheafRestrictIso` for `J ⊆ K` by the cocycle identity. -/
theorem isCompatibleOrientationFamilyOn_chartOrientationSheafTransitionLift (I : Finset A)
    (U : Opens (TopCat.of X)) (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    𝒜.IsCompatibleOrientationFamilyOn k U
      (fun J ↦ 𝒜.chartOrientationSheafTransitionLift k I J U hU) :=
  (𝒜.isCompatibleOrientationFamilyOn_def k U _).2 fun J K h W hWU hWJ hWK ↦ by
    rw [reassoc_of% (𝒜.restrictAlongInclusion_map_chartOrientationSheafTransitionLift k I J hU hWU
        hWJ), 𝒜.restrictAlongInclusion_map_chartOrientationSheafTransitionLift k I K hU hWU hWK,
      ← 𝒜.chartOrientationSheafTransitionIso_of_subset k h W hWJ hWK, ← Iso.trans_hom,
      chartOrientationSheafTransitionIso_trans]

/-- For an open `U` of `X` inside `V_I`, the restriction to `U` of the projection to `ι_I_* 𝓛_I`,
followed by `chartOrientationSheafTransitionLift 𝒜 k I J U`, is the restriction to `U` of the
projection to `ι_J_* 𝓛_J`. Both are maps into the restriction to `U` of a pushforward from `V_J`,
so it is enough to compare them on `V_J ⊓ U`, where this is
`sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafTransitionIso_hom`. -/
@[reassoc]
theorem sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafTransitionLift
    (I J : Finset A) (U : Opens (TopCat.of X)) (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) ≫
        𝒜.chartOrientationSheafTransitionLift k I J U hU =
      U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k J) := by
  have hP : (⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩ : Opens (TopCat.of X)) ⊓ U ≤ U := inf_le_right
  have n : ∀ I : Finset A, (Opens.restrictAlongInclusion hP).map
        (U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I)) ≫
        (Opens.sheafRestrictionCompositionIso hP).hom.app _ =
      (Opens.sheafRestrictionCompositionIso hP).hom.app _ ≫
        (_ ⊓ U).sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) :=
    fun I ↦ (Opens.sheafRestrictionCompositionIso hP).hom.naturality _
  have e : (Opens.restrictAlongInclusion hP).map (U.sheafRestrict.map
        (𝒜.virtualOrientationSheafπ k I) ≫ 𝒜.chartOrientationSheafTransitionLift k I J U hU) ≫
        (Opens.sheafRestrictionCompositionIso hP).hom.app _ =
      (Opens.restrictAlongInclusion hP).map (U.sheafRestrict.map
        (𝒜.virtualOrientationSheafπ k J)) ≫
        (Opens.sheafRestrictionCompositionIso hP).hom.app _ := by
    rw [Functor.map_comp, Category.assoc,
      𝒜.restrictAlongInclusion_map_chartOrientationSheafTransitionLift k I J hU hP
        (fun _ hx ↦ hx.1),
      reassoc_of% n, n]
    exact _ ≫=
      𝒜.sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafTransitionIso_hom
      k I J ((⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩ : Opens (TopCat.of X)) ⊓ U)
      (fun _ hx ↦ hU hx.2) (fun _ hx ↦ hx.1)
  exact Opens.sheafRestrict_pushforward_hom_ext
    (W := (⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩ : Opens (TopCat.of X)))
    ((Iso.cancel_iso_hom_right _ _ ((Opens.sheafRestrictionCompositionIso hP).app _)).1 e)

/-- **The virtual orientation sheaf over a footprint.** For an open `U` of `X` inside the footprint
`V_I`, the restriction of the projection `virtualOrientationSheafπ 𝒜 k I` to `U` is an isomorphism
from the restriction of `𝔬_X` to `U` to that of `ι_I_* 𝓛_I`
(`virtualOrientationSheafFootprintIso_hom`). For `U = V_I`, the restriction of `ι_I_* 𝓛_I` is
`chartOrientationSheaf 𝒜 k I` by `IsOpen.sheafRestrictPushforwardIso`. The `J`-th component of
the inverse is `chartOrientationSheafTransitionLift 𝒜 k I J U`
(`virtualOrientationSheafFootprintIso_inv_comp_sheafRestrict_map_virtualOrientationSheafπ`).
For `I ⊆ J` and `U` inside `V_I ∩ V_J`, the isomorphisms for `I` and `J` differ by
`chartOrientationSheafRestrictIso`
(`virtualOrientationSheafFootprintIso_trans_chartOrientationSheafRestrictIso`). -/
noncomputable def virtualOrientationSheafFootprintIso (I : Finset A) (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    U.sheafRestrict.obj (𝒜.virtualOrientationSheaf k) ≅
      U.sheafRestrict.obj ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal
        (𝒜.footprint I)))).obj (𝒜.chartOrientationSheaf k I)) where
  hom := U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I)
  inv := 𝒜.virtualOrientationSheafRestrictLift k
    (fun J ↦ 𝒜.chartOrientationSheafTransitionLift k I J U hU)
    (𝒜.isCompatibleOrientationFamilyOn_chartOrientationSheafTransitionLift k I U hU)
  hom_inv_id := 𝒜.virtualOrientationSheafRestrict_hom_ext k fun J ↦ by
    rw [Category.assoc, virtualOrientationSheafRestrictLift_π,
      sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafTransitionLift]
    exact (Category.id_comp _).symm
  inv_hom_id := by
    rw [virtualOrientationSheafRestrictLift_π, chartOrientationSheafTransitionLift_self]

/-- The isomorphism `virtualOrientationSheafFootprintIso 𝒜 k I U` is the restriction to `U` of the
projection to `ι_I_* 𝓛_I`. -/
@[simp]
theorem virtualOrientationSheafFootprintIso_hom (I : Finset A) (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    (𝒜.virtualOrientationSheafFootprintIso k I U hU).hom =
      U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) :=
  (rfl)

/-- The `J`-th component of the inverse of `virtualOrientationSheafFootprintIso 𝒜 k I U` is the
extended comparison `chartOrientationSheafTransitionLift 𝒜 k I J U`. -/
@[reassoc (attr := simp)]
theorem virtualOrientationSheafFootprintIso_inv_comp_sheafRestrict_map_virtualOrientationSheafπ
    (I J : Finset A) (U : Opens (TopCat.of X)) (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    (𝒜.virtualOrientationSheafFootprintIso k I U hU).inv ≫
        U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k J) =
      𝒜.chartOrientationSheafTransitionLift k I J U hU :=
  𝒜.virtualOrientationSheafRestrictLift_π k _
    (𝒜.isCompatibleOrientationFamilyOn_chartOrientationSheafTransitionLift k I U hU) J

/-- For finite `I`, `J` and an open `U` of `X` inside `V_I ∩ V_J`, the isomorphism
`virtualOrientationSheafFootprintIso` for `I`, followed by the comparison
`chartOrientationSheafTransitionIso 𝒜 k I J U`, is the isomorphism for `J`. -/
theorem virtualOrientationSheafFootprintIso_trans_chartOrientationSheafTransitionIso
    (I J : Finset A) (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    𝒜.virtualOrientationSheafFootprintIso k I U hUI ≪≫
        𝒜.chartOrientationSheafTransitionIso k I J U hUI hUJ =
      𝒜.virtualOrientationSheafFootprintIso k J U hUJ := by
  ext1
  rw [Iso.trans_hom, virtualOrientationSheafFootprintIso_hom,
    virtualOrientationSheafFootprintIso_hom,
    sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafTransitionIso_hom]

/-- **The isomorphisms over the footprints are compatible.** For `I ⊆ J` and an open `U` of `X`
inside `V_I ∩ V_J`, the isomorphism `virtualOrientationSheafFootprintIso` for `I`, followed by
`chartOrientationSheafRestrictIso`, is the isomorphism for `J`. -/
theorem virtualOrientationSheafFootprintIso_trans_chartOrientationSheafRestrictIso
    {I J : Finset A} (h : I ⊆ J) (U : Opens (TopCat.of X)) (hUI : (U : Set X) ⊆ 𝒜.footprint I)
    (hUJ : (U : Set X) ⊆ 𝒜.footprint J) :
    𝒜.virtualOrientationSheafFootprintIso k I U hUI ≪≫
        𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ =
      𝒜.virtualOrientationSheafFootprintIso k J U hUJ := by
  rw [← 𝒜.chartOrientationSheafTransitionIso_of_subset k h U hUI hUJ,
    virtualOrientationSheafFootprintIso_trans_chartOrientationSheafTransitionIso]

end TauCeti.ImplicitAtlasWithBoundary

end
