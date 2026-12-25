/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OverlapOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.OrientationSheafTrans

/-!
# The virtual orientation sheaf

Let `𝒜` be an implicit atlas with boundary on `X`. For `I ⊆ J`, the chart orientation sheaves
`chartOrientationSheaf 𝒜 k I` on `V_I` and `chartOrientationSheaf 𝒜 k J` on `V_J` are compared over
an open `U ⊆ V_I ∩ V_J` of `X` by
`TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso`, as isomorphisms between the
restrictions to `U` of their pushforwards `ι_I_* 𝓛_I`, `ι_J_* 𝓛_J` to `X`. This file starts the
gluing of these sheaves into the virtual orientation sheaf of `X`.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafRestrictIso_trans`: the cocycle
  identity. For `I ⊆ J ⊆ K` and `U ⊆ V_I ∩ V_J ∩ V_K`, the comparison for `I ⊆ K` is the
  comparison for `I ⊆ J` followed by the one for `J ⊆ K`.

The proof is on germs, on the regular zero set `Z_K`. Two sections of `𝓛_K` agree when the
`Γ_K`-invariant sections of `𝓕_K = o_(X_K^reg) ⊗ o_(E_K)^∨` that they are have the same germs.
At a point of `Z_K` over `U`, which lies in the slices `W_IK` and `W_JK`, the germ description of
each comparison
(`stalkFunctor_map_regZeroSetSliceOrientationIso_hom_germ_chartOrientationSheafRestrictIso`) turns
both sides into the germ of the section on the `I` side, once the comparison for `I ⊆ K` on
stalks is written as the two others
(`stalkFunctor_map_regZeroSetSliceOrientationIso_trans_hom`).

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 (the implicit atlas, its charts and the slices) and Definition A.6.2 (the
  orientation sheaf).
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace SymplecticGeometry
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

end TauCeti.ImplicitAtlasWithBoundary

end
