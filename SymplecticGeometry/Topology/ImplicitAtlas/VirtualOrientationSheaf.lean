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
import TauCeti.CategoryTheory.Sites.Continuous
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
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheaf 𝒜 k`: the sheaf `𝔬_X` of compatible
  families, the multiequalizer in sheaves of `k`-modules on `X` of the `ι_I_* 𝓛_I`, over all
  finite `I`, cut out by one condition for each `ChartOverlap`: an inclusion `I ⊆ J` with an open
  `U ⊆ V_I ∩ V_J`. Asking the condition on every such `U`, and not only on `V_I ∩ V_J`, gives the
  same sheaf and states the compatibility of the components directly in the restricted form.
* `virtualOrientationSheafπ 𝒜 k I`, the projection to `ι_I_* 𝓛_I`, with the compatibility of the
  projections under `chartOrientationSheafRestrictIso`
  (`sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom`).
* `virtualOrientationSheafLift`: a compatible family of maps from a sheaf `F` to the `ι_I_* 𝓛_I`
  is a map `F ⟶ 𝔬_X` (`virtualOrientationSheafLift_π`), unique by
  `virtualOrientationSheaf_hom_ext`.
* `virtualOrientationSheafRestrictLift`: over an open `U` of `X`, a family of maps from a sheaf
  `F` on `U` to the restrictions to `U` of the `ι_I_* 𝓛_I`, compatible on every open `W ≤ U`, is a
  map from `F` to the restriction of `𝔬_X` to `U` (`virtualOrientationSheafRestrictLift_π`),
  unique by `virtualOrientationSheafRestrict_hom_ext`. The restriction to `U` preserves the limit
  that defines `𝔬_X` (`isLimitSheafRestrictVirtualOrientationSheaf`, by Tau Ceti's
  `CategoryTheory.Functor.preservesLimitsOfShape_sheafPushforwardContinuous`); the conditions of the
  restricted diagram are checked on `W ⊓ U`, where they are determined
  (`TopologicalSpace.Opens.restrictAlongInclusion_map_injective_sheafRestrict_pushforward`).

The cocycle identity is proved on germs, on the regular zero set `Z_K`. Two sections of `𝓛_K`
agree when the `Γ_K`-invariant sections of `𝓕_K = o_(X_K^reg) ⊗ o_(E_K)^∨` that they are have
the same germs.
At a point of `Z_K` over `U`, which lies in the slices `W_IK` and `W_JK`, the germ description of
each comparison
(`stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso`) turns
both sides into the germ of the section on the `I` side, once the comparison for `I ⊆ K` on
stalks is written as the two others
(`stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom`).

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used; they
are needed only to identify `𝔬_X` with the chart sheaves.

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
      (𝒜.chartOrientationSheafRestrictIso k h V (fun _ hx ↦ hUI (hVU hx))
        (fun _ hx ↦ hUJ (hVU hx))).hom := by
  ext D : 3
  induction D using Opposite.rec with | op D => ?_
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  -- the images in `X` of `D` and of `D` seen as an open of `U` are the same open
  have hD : U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj ((Opens.inclusionSites hVU).obj D) =
      V.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D :=
    le_antisymm ((Opens.inclusionSitesCompIso hVU).hom.app D).le
      ((Opens.inclusionSitesCompIso hVU).inv.app D).le
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (𝒜.chartOrientationSheafRestrictIso_hom_hom_app k h V _ _ D).symm s)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app]
  simp only [ConcreteCategory.comp_apply]
  apply eq_of_heq
  -- The two sides are the same chain of restriction maps and of a component of
  -- `chartOrientationSheafIso h`, at opens that are equal by `hD`; they are compared as
  -- heterogeneous equalities, link by link.
  have hc : ∀ (F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)) y,
      ((Opens.sheafRestrictionCompositionIso hVU).hom.app F).hom.app (op D) y ≍ y := by
    intro F y
    rw [Opens.sheafRestrictionCompositionIso_hom_app_hom_app,
      Subsingleton.elim ((Opens.inclusionSitesCompIso hVU).inv.app D).op
        (eqToHom (congrArg op hD)), eqToHom_map]
    exact TauCeti.eqToHom_apply_heq _ _
  have happ : ∀ {W W' : (Opens (TopCat.of (𝒜.footprintInter I J)))ᵒᵖ} (_ : W = W') y y',
      y ≍ y' → (𝒜.chartOrientationSheafIso k h).hom.hom.app W y ≍
        (𝒜.chartOrientationSheafIso k h).hom.hom.app W' y' := by
    rintro W _ rfl y _ ⟨⟩
    rfl
  have hU := fun y ↦ ConcreteCategory.congr_hom (𝒜.chartOrientationSheafRestrictIso_hom_hom_app k
    h U hUI hUJ ((Opens.inclusionSites hVU).obj D)) y
  simp only [ConcreteCategory.comp_apply] at hU
  refine (hc _ _).trans ((heq_of_eq (hU _)).trans ?_)
  repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine HEq.symm ?_
  repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine HEq.symm ?_
  refine Functor.map_apply_heq _ (by rw [hD]) (by rw [hD]) (Subsingleton.helim (by rw [hD]) _ _) ?_
  repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine HEq.symm ?_
  repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine HEq.symm ?_
  refine happ (by rw [hD]) _ _ ?_
  repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine HEq.symm ?_
  repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine HEq.symm ?_
  refine Functor.map_apply_heq _ (by rw [hD]) (by rw [hD]) (Subsingleton.helim (by rw [hD]) _ _) ?_
  repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine HEq.symm ?_
  repeat refine (TauCeti.eqToHom_apply_heq _ _).trans ?_
  refine (heq_of_eq ?_).trans (hc _ _)
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.inv_hom_id_app, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
    ConcreteCategory.id_apply]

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

/-- **A compatible family defines a map to the virtual orientation sheaf.** Let `F` be a sheaf on
`X` with maps `f I : F ⟶ ι_I_* 𝓛_I` such that, for `I ⊆ J` and every open `U ⊆ V_I ∩ V_J`, the
restriction of `f I` to `U` followed by `chartOrientationSheafRestrictIso` is the restriction of
`f J` to `U`. Then the `f I` are the components of a map `F ⟶ 𝔬_X`
(`virtualOrientationSheafLift_π`), which is unique by `virtualOrientationSheaf_hom_ext`. -/
noncomputable def virtualOrientationSheafLift {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    (f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I))
    (hf : ∀ {I J : Finset A} (h : I ⊆ J) (U : Opens (TopCat.of X))
      (hUI : (U : Set X) ⊆ 𝒜.footprint I) (hUJ : (U : Set X) ⊆ 𝒜.footprint J),
      U.sheafRestrict.map (f I) ≫ (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom =
        U.sheafRestrict.map (f J)) :
    F ⟶ 𝒜.virtualOrientationSheaf k :=
  Multiequalizer.lift (𝒜.virtualOrientationMulticospanIndex k) _ f (fun b ↦ by
    have e := (b.opens.sheafRestrictPushforwardAdjunction _).homEquiv_naturality_left_square
      (f b.fst) _ (𝟙 _) _
      ((hf b.fst_subset_snd b.opens b.opens_subset_footprint_fst
        b.opens_subset_footprint_snd).trans (Category.id_comp _).symm)
    rw [Adjunction.homEquiv_id, Adjunction.unit_naturality] at e
    exact e) ≫
    eqToHom (𝒜.virtualOrientationSheaf_def k).symm

@[reassoc (attr := simp)]
theorem virtualOrientationSheafLift_π {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)}
    (f : ∀ I : Finset A, F ⟶
      (Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I))
    (hf : ∀ {I J : Finset A} (h : I ⊆ J) (U : Opens (TopCat.of X))
      (hUI : (U : Set X) ⊆ 𝒜.footprint I) (hUJ : (U : Set X) ⊆ 𝒜.footprint J),
      U.sheafRestrict.map (f I) ≫ (𝒜.chartOrientationSheafRestrictIso k h U hUI hUJ).hom =
        U.sheafRestrict.map (f J)) (I : Finset A) :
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
    (hg : ∀ {I J : Finset A} (h : I ⊆ J) {W : Opens (TopCat.of X)} (hWU : W ≤ U)
      (hWI : (W : Set X) ⊆ 𝒜.footprint I) (hWJ : (W : Set X) ⊆ 𝒜.footprint J),
      (Opens.restrictAlongInclusion hWU).map (g I) ≫
          (Opens.sheafRestrictionCompositionIso hWU).hom.app _ ≫
          (𝒜.chartOrientationSheafRestrictIso k h W hWI hWJ).hom =
        (Opens.restrictAlongInclusion hWU).map (g J) ≫
          (Opens.sheafRestrictionCompositionIso hWU).hom.app _)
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
  have hVI : ((W ⊓ U : Opens (TopCat.of X)) : Set X) ⊆ 𝒜.footprint I := fun _ hx ↦ hWI hx.1
  have hVJ : ((W ⊓ U : Opens (TopCat.of X)) : Set X) ⊆ 𝒜.footprint J := fun _ hx ↦ hWJ hx.1
  refine Opens.restrictAlongInclusion_map_injective_sheafRestrict_pushforward ?_
  -- an isomorphism out of the restriction of the target to `W ⊓ U`
  refine (cancel_mono ((Opens.sheafRestrictionCompositionIso hVU).app _ ≪≫
    ((Opens.sheafRestrictionCompositionIso hVW).app _).symm ≪≫
    (Opens.restrictAlongInclusion hVW).mapIso (W.sheafRestrictPushforwardIso _)).hom).1 ?_
  have n₁ : ∀ {Y Z : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)} (x : Y ⟶ Z),
      (Opens.restrictAlongInclusion hVU).map (U.sheafRestrict.map x) ≫
          (Opens.sheafRestrictionCompositionIso hVU).hom.app Z =
        (Opens.sheafRestrictionCompositionIso hVU).hom.app Y ≫ (W ⊓ U).sheafRestrict.map x :=
    fun x ↦ (Opens.sheafRestrictionCompositionIso hVU).hom.naturality x
  have n₂ : ∀ {Y Z : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X)} (x : Y ⟶ Z),
      (W ⊓ U).sheafRestrict.map x ≫ (Opens.sheafRestrictionCompositionIso hVW).inv.app Z =
        (Opens.sheafRestrictionCompositionIso hVW).inv.app Y ≫
          (Opens.restrictAlongInclusion hVW).map (W.sheafRestrict.map x) :=
    fun x ↦ (Opens.sheafRestrictionCompositionIso hVW).inv.naturality x
  have hfst := (W.sheafRestrictPushforwardAdjunction (ModuleCat.{w} k)).homEquiv_counit
    (g := (W.sheafRestrictPushforwardAdjunction _).homEquiv _ _
      (𝒜.chartOrientationSheafRestrictIso k h W hWI hWJ).hom)
  have htri := (W.sheafRestrictPushforwardAdjunction (ModuleCat.{w} k)).left_triangle_components
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
      (𝒜.chartOrientationSheaf k J))
  rw [Equiv.symm_apply_apply, Opens.sheafRestrictPushforwardAdjunction_counit_app] at hfst
  rw [Opens.sheafRestrictPushforwardAdjunction_counit_app] at htri
  rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  -- the target of the unit, written as the target of the multicospan's map
  have n₁' := n₁ (Z := (Sheaf.pushforward _ W.ofHomVal).obj (W.sheafRestrict.obj
    ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj
      (𝒜.chartOrientationSheaf k J)))) ((W.sheafRestrictPushforwardAdjunction _).unit.app _)
  rw [reassoc_of% n₁, reassoc_of% n₁', reassoc_of% n₂, reassoc_of% n₂, ← Functor.map_comp,
    ← Functor.map_comp, ← hfst, htri, CategoryTheory.Functor.map_id,
    Category.comp_id]
  have hs := 𝒜.restrictAlongInclusion_map_chartOrientationSheafRestrictIso_hom k h hVW hWI hWJ
  rw [← cancel_mono ((Opens.sheafRestrictionCompositionIso hVW).hom.app _), Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, hs, Iso.inv_hom_id_app,
    Category.comp_id]
  exact hg h hVU hVI hVJ

/-- The restriction to an open `U` of the limit cone of `virtualOrientationMulticospanIndex` is a
limit cone. -/
noncomputable def isLimitSheafRestrictVirtualOrientationSheaf (U : Opens (TopCat.of X)) :
    IsLimit (U.sheafRestrict.mapCone
      (limit.cone (𝒜.virtualOrientationMulticospanIndex k).multicospan)) :=
  -- Tau Ceti's `Functor.preservesLimitsOfShape_sheafPushforwardContinuous`, which instance search
  -- finds only once `Opens.sheafRestrict` is unfolded to the pushforward that it is
  haveI : PreservesLimitsOfShape
      (WalkingMulticospan ⟨Finset A, 𝒜.ChartOverlap, ChartOverlap.fst, ChartOverlap.snd⟩)
      (U.sheafRestrict (C := ModuleCat.{w} k)) := by
    delta Opens.sheafRestrict
    infer_instance
  isLimitOfPreserves U.sheafRestrict (limit.isLimit _)

/-- The projection `virtualOrientationSheafπ` is the projection of the limit cone. (It is private
since its statement needs the body of `virtualOrientationSheaf`, which is not exposed.) -/
private theorem virtualOrientationSheafπ_eq_limit_π (I : Finset A) :
    𝒜.virtualOrientationSheafπ k I =
      limit.π (𝒜.virtualOrientationMulticospanIndex k).multicospan (WalkingMulticospan.left I) :=
  (𝒜.virtualOrientationSheafπ_def k I).trans ((eqToHom_refl _ _ =≫ _).trans (Category.id_comp _))

/-- **A map into the restriction of the virtual orientation sheaf to an open.** Let `U` be an
open of `X`, and `F` a sheaf on `U` with maps `g I` from `F` to the restrictions to `U` of the
`ι_I_* 𝓛_I` such that, for `I ⊆ J` and every open `W ≤ U` inside `V_I ∩ V_J`, the restriction of
`g I` to `W` followed by `chartOrientationSheafRestrictIso` is the restriction of `g J` to `W`,
the restrictions from `U` to `W` being identified with the restrictions from `X` to `W` by
Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`. Then the `g I` are the
components of a map from `F` to the restriction of `𝔬_X` to `U`
(`virtualOrientationSheafRestrictLift_π`), which is unique by
`virtualOrientationSheafRestrict_hom_ext`. -/
noncomputable def virtualOrientationSheafRestrictLift {U : Opens (TopCat.of X)}
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    (g : ∀ I : Finset A, F ⟶ U.sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)))
    (hg : ∀ {I J : Finset A} (h : I ⊆ J) {W : Opens (TopCat.of X)} (hWU : W ≤ U)
      (hWI : (W : Set X) ⊆ 𝒜.footprint I) (hWJ : (W : Set X) ⊆ 𝒜.footprint J),
      (Opens.restrictAlongInclusion hWU).map (g I) ≫
          (Opens.sheafRestrictionCompositionIso hWU).hom.app _ ≫
          (𝒜.chartOrientationSheafRestrictIso k h W hWI hWJ).hom =
        (Opens.restrictAlongInclusion hWU).map (g J) ≫
          (Opens.sheafRestrictionCompositionIso hWU).hom.app _) :
    F ⟶ U.sheafRestrict.obj (𝒜.virtualOrientationSheaf k) :=
  (𝒜.isLimitSheafRestrictVirtualOrientationSheaf k U).lift
    { pt := F
      π :=
        { app := fun x ↦ match x with
            | WalkingMulticospan.left I => g I
            | WalkingMulticospan.right b =>
                g b.fst ≫ U.sheafRestrict.map ((𝒜.virtualOrientationMulticospanIndex k).fst b)
          naturality := by
            rintro (_ | _) (_ | _) (_ | _ | _)
            · exact (Category.id_comp _).trans (Category.comp_id _).symm
            · exact Category.id_comp _
            · exact (Category.id_comp _).trans
                (𝒜.sheafRestrict_map_virtualOrientationMulticospanIndex_condition k g hg _)
            · exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
                (congrArg _ (CategoryTheory.Functor.map_id _ _).symm)) } }

/-- The components of `virtualOrientationSheafRestrictLift k g hg` are the maps `g I`. -/
@[reassoc (attr := simp)]
theorem virtualOrientationSheafRestrictLift_π {U : Opens (TopCat.of X)}
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    (g : ∀ I : Finset A, F ⟶ U.sheafRestrict.obj
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.chartOrientationSheaf k I)))
    (hg : ∀ {I J : Finset A} (h : I ⊆ J) {W : Opens (TopCat.of X)} (hWU : W ≤ U)
      (hWI : (W : Set X) ⊆ 𝒜.footprint I) (hWJ : (W : Set X) ⊆ 𝒜.footprint J),
      (Opens.restrictAlongInclusion hWU).map (g I) ≫
          (Opens.sheafRestrictionCompositionIso hWU).hom.app _ ≫
          (𝒜.chartOrientationSheafRestrictIso k h W hWI hWJ).hom =
        (Opens.restrictAlongInclusion hWU).map (g J) ≫
          (Opens.sheafRestrictionCompositionIso hWU).hom.app _) (I : Finset A) :
    𝒜.virtualOrientationSheafRestrictLift k g hg ≫
        U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) = g I := by
  rw [virtualOrientationSheafRestrictLift, virtualOrientationSheafπ_eq_limit_π]
  exact (𝒜.isLimitSheafRestrictVirtualOrientationSheaf k U).fac _ (WalkingMulticospan.left I)

/-- Two maps into the restriction of the virtual orientation sheaf to an open `U` are equal when
their composites with the restrictions to `U` of all the projections `virtualOrientationSheafπ`
are. -/
theorem virtualOrientationSheafRestrict_hom_ext {U : Opens (TopCat.of X)}
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of U)}
    {f f' : F ⟶ U.sheafRestrict.obj (𝒜.virtualOrientationSheaf k)}
    (h : ∀ I, f ≫ U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I) =
      f' ≫ U.sheafRestrict.map (𝒜.virtualOrientationSheafπ k I)) :
    f = f' := by
  simp only [virtualOrientationSheafπ_eq_limit_π] at h
  refine (𝒜.isLimitSheafRestrictVirtualOrientationSheaf k U).hom_ext ?_
  rintro (I | b)
  · exact h I
  · rw [Functor.mapCone_π_app, limit.cone_π, ← limit.w _ (WalkingMulticospan.Hom.fst b),
      Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((h b.fst =≫ _).trans (Category.assoc _ _ _))

end TauCeti.ImplicitAtlasWithBoundary

end
