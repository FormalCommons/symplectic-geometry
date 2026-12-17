/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.Data
public import TauCeti.RepresentationTheory.Intertwining.Transport

import SymplecticGeometry.Geometry.Lie.GroupLieAlgebraLieHom
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import SymplecticGeometry.Geometry.Lie.Adjoint.Splitting
import SymplecticGeometry.Geometry.Manifold.Algebra.SMul

/-!
# The action of `K` on the splitting and on Tau Ceti's fibre `𝔪* × V`

Let `D : SymplecticGeometry.LocalModelData K V` be the data of the Marle–Guillemin–Sternberg
local model `G ×_K (𝔪* × V)`, with its `Ad_K`-invariant splitting `𝔤 = 𝔥 ⊕ 𝔪 ⊕ 𝔮`. This file
gives the action of `K` on the fibre `StrongDual ℝ 𝔪 × V` of Tau Ceti's local model, and proves
the hypotheses of Tau Ceti's normal form
(`TauCeti/Geometry/Symplectic/Cotangent/Bundle/Induced/NormalForm.lean`) about it.

The splittings `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)` and `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)` are splittings of subrepresentations
(Mathlib's lattice of `Subrepresentation`). The action of `K` on `StrongDual ℝ 𝔪` is the dual
`D.adjoint𝔪.dual` of the adjoint representation on `𝔪`, read on continuous linear forms. By
`TauCeti.Lie.dualMap_projectionOnto_dual`, applied to the second splitting, the value
of `k • a` on the `𝔪`-component of `ξ ∈ 𝔤` is `a (P (Ad_{k⁻¹} ξ))`, with `P : 𝔤 → 𝔪` the
projection along `𝔥 ⊕ 𝔮`. This gives the equivariance of `a ↦ a ∘ P`, and the smoothness of the
action, since the adjoint action is smooth on `G` (Tau Ceti's
`TauCeti.Lie.contMDiff_adjointContinuousLinearMap`).

Tau Ceti's normal form takes its fibre as `StrongDual ℝ 𝔪 × V`, with the product of an action of
`K` on `StrongDual ℝ 𝔪` and one on `V`, and four hypotheses `hf`, `hfK`, `hσK`, `hμ` on
`localModelMap` and `localModelForm`. For the actions `D.strongDual𝔪DistribMulAction` and
`D.repDistribMulAction`, this file proves the smoothness of the product action and the last three
hypotheses, from Tau Ceti's `TauCeti.CotangentBundle.localModelMap_smul`,
`TauCeti.CotangentBundle.mpullback_smul_localModelForm` and
`TauCeti.CotangentBundle.isMomentMap_localModelForm`; the first is
`(TauCeti.CotangentBundle.contDiff_localModelMap ..).contMDiff`. The equivariance of `localModelMap`
asks that `τ` be fixed by `K`, that `R` intertwine the adjoint actions, which follows from the
injectivity of the differential of `K → G` and the equivariance of the projection onto `𝔥` (Tau
Ceti's `Subrepresentation.isIntertwiningMap_projectionOnto`), that `a ↦ a ∘ P` intertwine the
action of `K` on `𝔪*` with the coadjoint representation, and that `K` preserve `σ`.

## Main definitions

* `SymplecticGeometry.LocalModelData.strongDual𝔪DistribMulAction`: the action of `K` on `𝔪*`,
  read as continuous linear forms, by the dual of `SymplecticGeometry.LocalModelData.adjoint𝔪`.

## Main results

* `SymplecticGeometry.LocalModelData.isCompl_sub𝔥_sup`,
  `SymplecticGeometry.LocalModelData.isCompl_sub𝔪_sup`: the splittings `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)` and
  `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)` as subrepresentations.
* `SymplecticGeometry.LocalModelData.strongDual𝔪DistribMulAction_smul_proj𝔪`:
  `(k • a) (P ξ) = a (P (Ad_{k⁻¹} ξ))`.
* `SymplecticGeometry.LocalModelData.proj𝔨_adjointContinuousLinearMap`,
  `SymplecticGeometry.LocalModelData.strongDual𝔪DistribMulAction_smul_comp_proj𝔪`: the maps `R`
  and `a ↦ a ∘ P` of Tau Ceti's local model are equivariant.
* `SymplecticGeometry.LocalModelData.contMDiffSMul_strongDual𝔪DistribMulAction`,
  `SymplecticGeometry.LocalModelData.contMDiffSMul_strongDual𝔪_prod`: the actions of `K` on
  `StrongDual ℝ 𝔪` and on `StrongDual ℝ 𝔪 × V` are smooth.
* `SymplecticGeometry.LocalModelData.localModelMap_smul`,
  `SymplecticGeometry.LocalModelData.mpullback_smul_localModelForm`,
  `SymplecticGeometry.LocalModelData.isMomentMap_localModelForm`: the hypotheses `hfK`, `hσK`
  and `hμ` of `TauCeti.CotangentBundle.balancedProductInducedForm` for the data.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985).
-/

public section

open TauCeti TauCeti.Lie
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticGeometry

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace LocalModelData

variable {K : Subgroup G} [IsClosed (K : Set G)] [CompactSpace K] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (D : LocalModelData (I := I) K (F := F) V)

/-! ### The invariant sums -/

/-- The splitting `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)` as subrepresentations of the adjoint representation of `K`. -/
theorem isCompl_sub𝔥_sup : IsCompl D.sub𝔥 (D.sub𝔪 ⊔ D.sub𝔮) := by
  rw [← Subrepresentation.isCompl_toSubmodule, Subrepresentation.toSubmodule_sup,
    toSubmodule_sub𝔥, toSubmodule_sub𝔪, toSubmodule_sub𝔮]
  exact D.isCompl_𝔥_sup

/-- The splitting `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)` as subrepresentations of the adjoint representation of `K`. -/
theorem isCompl_sub𝔪_sup : IsCompl D.sub𝔪 (D.sub𝔥 ⊔ D.sub𝔮) := by
  rw [← Subrepresentation.isCompl_toSubmodule, Subrepresentation.toSubmodule_sup,
    toSubmodule_sub𝔥, toSubmodule_sub𝔪, toSubmodule_sub𝔮]
  exact D.isCompl_𝔪_sup

/-! ### The action of `K` on `𝔪*` read as continuous linear forms -/

/-- The linear action of `K` on `StrongDual ℝ 𝔪`, the space of continuous linear forms on `𝔪`:
the dual `D.adjoint𝔪.dual` of the adjoint representation of `K` on `𝔪`, read on continuous linear
forms. It depends on `D`, so it is not a global instance: use it with
`letI := D.strongDual𝔪DistribMulAction`. -/
@[instance_reducible]
def strongDual𝔪DistribMulAction : DistribMulAction K (StrongDual ℝ D.𝔪E) :=
  DistribMulAction.compHom _ (Representation.transport D.adjoint𝔪.dual
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ D.𝔪E ≃ₗ[ℝ] StrongDual ℝ D.𝔪E))

/-- The action of `K` on `𝔪*`: `k • a` is the continuous linear form of
`D.adjoint𝔪.dual k a`. -/
theorem strongDual𝔪DistribMulAction_smul_def (k : K) (a : StrongDual ℝ D.𝔪E) :
    letI := D.strongDual𝔪DistribMulAction
    k • a = LinearMap.toContinuousLinearMap (D.adjoint𝔪.dual k (a : D.𝔪E →ₗ[ℝ] ℝ)) :=
  Representation.transport_apply _ _ k a

/-- `k • a`, read as a linear form on `𝔪`, is `D.adjoint𝔪.dual k a`. -/
theorem coe_strongDual𝔪DistribMulAction_smul (k : K) (a : StrongDual ℝ D.𝔪E) :
    letI := D.strongDual𝔪DistribMulAction
    ((k • a : StrongDual ℝ D.𝔪E) : D.𝔪E →ₗ[ℝ] ℝ) = D.adjoint𝔪.dual k (a : D.𝔪E →ₗ[ℝ] ℝ) := by
  rw [strongDual𝔪DistribMulAction_smul_def, LinearMap.coe_toContinuousLinearMap]

/-- The value of `k • a` on the `𝔪`-component of `ξ ∈ 𝔤`:
`(k • a) (proj𝔪 ξ) = a (proj𝔪 (Ad_{k⁻¹} ξ))`. -/
theorem strongDual𝔪DistribMulAction_smul_proj𝔪 (k : K) (a : StrongDual ℝ D.𝔪E)
    (ξ : GroupLieAlgebra I G) :
    letI := D.strongDual𝔪DistribMulAction
    (k • a) (D.proj𝔪 ξ) = a (D.proj𝔪 (adjointContinuousLinearMap (I := I) (k : G)⁻¹ ξ)) := by
  let := D.strongDual𝔪DistribMulAction
  have h := LinearMap.congr_fun (dualMap_projectionOnto_dual D.isCompl_sub𝔪_sup k
    (a : D.𝔪E →ₗ[ℝ] ℝ)) ξ
  rw [LinearMap.dualMap_apply, ← adjoint𝔪_def] at h
  have e : ((a.comp D.proj𝔪 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) =
      (Submodule.projectionOnto _ _ D.isCompl_𝔪_sup).dualMap (a : D.𝔪E →ₗ[ℝ] ℝ) :=
    LinearMap.ext fun ζ ↦ congrArg a (D.proj𝔪_apply ζ)
  rw [← ContinuousLinearMap.coe_coe, coe_strongDual𝔪DistribMulAction_smul, proj𝔪_apply]
  -- `h` is stated with `D.sub𝔪.toSubmodule` and `(D.sub𝔥 ⊔ D.sub𝔮).toSubmodule`, which are `D.𝔪`
  -- and `D.𝔥 ⊔ D.𝔮` by definition, so its projection is that of `D.proj𝔪`.
  refine (h.trans (coadjointRepresentation_apply _ _ _)).trans
    ((LinearMap.congr_fun e.symm _).trans ?_)
  -- The linear map underlying `a.comp D.proj𝔪` is applied through its coercion.
  exact ContinuousLinearMap.comp_apply _ _ _

/-- The action of `K` on `𝔪*` is smooth: the value of `k • a` on `m ∈ 𝔪` is
`a (proj𝔪 (Ad_{k⁻¹} m))`, by `strongDual𝔪DistribMulAction_smul_proj𝔪`, and the adjoint action
is smooth on `G` (Tau Ceti's `TauCeti.Lie.contMDiff_adjointContinuousLinearMap`). -/
theorem contMDiffSMul_strongDual𝔪DistribMulAction :
    letI := D.strongDual𝔪DistribMulAction
    ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ D.𝔪E) ∞ K (StrongDual ℝ D.𝔪E) := by
  let := D.strongDual𝔪DistribMulAction
  have hK := SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) K
  have hAd := (contMDiff_adjointContinuousLinearMap (I := I) (G := G)).comp
    ((contMDiff_inv I ∞).comp hK)
  refine ⟨fun p ↦ contMDiffAt_clm_apply.2 fun m ↦ ?_⟩
  have hw : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, StrongDual ℝ D.𝔪E)) 𝓘(ℝ, D.𝔪E) ∞
      fun q : K × StrongDual ℝ D.𝔪E ↦
        D.proj𝔪 (adjointContinuousLinearMap (I := I) (q.1 : G)⁻¹ (m : E)) :=
    D.proj𝔪.contMDiff.comp ((hAd.comp contMDiff_fst).clm_apply contMDiff_const)
  refine ((contMDiff_snd.clm_apply hw).congr fun q ↦ ?_).contMDiffAt
  conv_lhs => rw [← D.proj𝔪_coe m]
  exact D.strongDual𝔪DistribMulAction_smul_proj𝔪 q.1 q.2 (m : E)

/-- The action of `K` on Tau Ceti's fibre `𝔪* × V`, the product of the actions
`D.strongDual𝔪DistribMulAction` on `𝔪*` and `D.repDistribMulAction` on `V`, is smooth. This is the
instance on `StrongDual ℝ 𝔪 × V` that Tau Ceti's
`TauCeti.CotangentBundle.balancedProductInducedForm` takes. -/
theorem contMDiffSMul_strongDual𝔪_prod :
    letI := D.strongDual𝔪DistribMulAction
    letI := D.repDistribMulAction
    ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ D.𝔪E × V) ∞ K (StrongDual ℝ D.𝔪E × V) := by
  let := D.strongDual𝔪DistribMulAction
  let := D.repDistribMulAction
  have := D.contMDiffSMul_strongDual𝔪DistribMulAction
  have := D.contMDiffSMul_repDistribMulAction
  infer_instance

/-! ### The hypotheses of Tau Ceti's normal form -/

/-- The projection `proj𝔨 : 𝔤 → Lie(K)` intertwines the adjoint actions of `K` on `𝔤` and on
the Lie algebra of `K`. -/
theorem proj𝔨_adjointContinuousLinearMap (k : K) (ξ : GroupLieAlgebra I G) :
    D.proj𝔨 (adjointContinuousLinearMap (I := I) (k : G) ξ) =
      adjointContinuousLinearMap (I := 𝓘(ℝ, F)) k (D.proj𝔨 ξ) := by
  refine (K.injective_groupLieAlgebraMap_subtype (I := I)) ?_
  rw [groupLieAlgebraMap_subtype_proj𝔨, MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap,
    groupLieAlgebraMap_subtype_proj𝔨, Subgroup.coe_subtype]
  have h := congrArg Subtype.val
    ((Subrepresentation.isIntertwiningMap_projectionOnto D.isCompl_sub𝔥_sup).isIntertwining k ξ)
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, adjointRepresentation_apply, ← adjoint𝔥_def] at h
  -- The projection in `h` is stated with `D.sub𝔥.toSubmodule` and
  -- `(D.sub𝔪 ⊔ D.sub𝔮).toSubmodule`, which are `D.𝔥` and `D.𝔪 ⊔ D.𝔮` by definition.
  exact h.trans ((D.coe_adjoint𝔥_apply k _).trans (adjointRepresentation_apply _ _))

/-- Composition with the projection `proj𝔪 : 𝔤 → 𝔪` intertwines the action of `K` on `𝔪*` with
the coadjoint representation: `(k • a) ∘ proj𝔪 = (a ∘ proj𝔪) ∘ Ad_{k⁻¹}`. This is the hypothesis
`hPK` of Tau Ceti's `TauCeti.CotangentBundle.localModelMap_smul`. -/
theorem strongDual𝔪DistribMulAction_smul_comp_proj𝔪 (k : K) (a : StrongDual ℝ D.𝔪E) :
    letI := D.strongDual𝔪DistribMulAction
    (k • a).comp D.proj𝔪 =
      (a.comp D.proj𝔪).comp (adjointContinuousLinearMap (I := I) (k : G)⁻¹) := by
  let := D.strongDual𝔪DistribMulAction
  ext ξ
  -- Both sides are `a (proj𝔪 (Ad_{k⁻¹} ξ))`, the right one by the definition of `comp`.
  exact D.strongDual𝔪DistribMulAction_smul_proj𝔪 k a ξ

/-- Tau Ceti's fibre moment map `localModelMap σ τ proj𝔪 proj𝔨` of the data is equivariant:
`f (k • z) = f z ∘ Ad_{k⁻¹}` for the actions `D.strongDual𝔪DistribMulAction` on `𝔪*` and
`D.repDistribMulAction` on `V`. This is the hypothesis `hfK` of
`TauCeti.CotangentBundle.balancedProductInducedForm`, by Tau Ceti's
`TauCeti.CotangentBundle.localModelMap_smul`. -/
theorem localModelMap_smul (k : K) (z : StrongDual ℝ D.𝔪E × V) :
    letI := D.strongDual𝔪DistribMulAction
    letI := D.repDistribMulAction
    haveI := D.smulCommClass_repDistribMulAction
    haveI := D.contMDiffSMul_repDistribMulAction
    CotangentBundle.localModelMap D.σ
        ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ)
        D.proj𝔪 D.proj𝔨 (k • z) =
      CotangentBundle.localModelMap D.σ
        ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ)
        D.proj𝔪 D.proj𝔨 z ∘L adjointContinuousLinearMap (I := I) (k : G)⁻¹ := by
  let := D.strongDual𝔪DistribMulAction
  let := D.repDistribMulAction
  have := D.smulCommClass_repDistribMulAction
  have := D.contMDiffSMul_repDistribMulAction
  refine CotangentBundle.localModelMap_smul _ _ _ _ (fun k ↦ ContinuousLinearMap.ext fun ξ ↦ ?_)
    D.strongDual𝔪DistribMulAction_smul_comp_proj𝔪 (fun k ξ ↦ ?_) D.σ_smul_smul k z
  · exact (coadjointRepresentation_apply _ _ _).symm.trans
      (congrArg (· ξ) (D.coadjointRepresentation_τ k))
  · rw [← Subgroup.coe_inv]
    exact D.proj𝔨_adjointContinuousLinearMap k⁻¹ ξ

/-- Tau Ceti's fibre form `localModelForm 𝔪 σ`, the pullback of `σ` to `𝔪* × V`, is invariant
under the action of `K` on `𝔪* × V`. This is the hypothesis `hσK` of
`TauCeti.CotangentBundle.balancedProductInducedForm`, by Tau Ceti's
`TauCeti.CotangentBundle.mpullback_smul_localModelForm`. -/
theorem mpullback_smul_localModelForm (k : K) :
    letI := D.strongDual𝔪DistribMulAction
    letI := D.repDistribMulAction
    SmoothForm.mpullback (fun z : StrongDual ℝ D.𝔪E × V ↦ k • z)
        (haveI := D.contMDiffSMul_strongDual𝔪_prod
        ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k)
        (CotangentBundle.localModelForm D.𝔪E D.σ) =
      CotangentBundle.localModelForm D.𝔪E D.σ :=
  letI := D.strongDual𝔪DistribMulAction
  letI := D.repDistribMulAction
  haveI := D.smulCommClass_repDistribMulAction
  haveI := D.contMDiffSMul_repDistribMulAction
  haveI := D.contMDiffSMul_strongDual𝔪_prod
  CotangentBundle.mpullback_smul_localModelForm (F := F) D.σ k (D.σ_smul_smul k)

/-- Tau Ceti's fibre moment map `localModelMap σ τ proj𝔪 proj𝔨` of the data, restricted to the
Lie algebra of `K`, is a moment map for the action of `K` on `(𝔪* × V, localModelForm 𝔪 σ)`.
This is the hypothesis `hμ` of `TauCeti.CotangentBundle.balancedProductInducedForm`, by Tau Ceti's
`TauCeti.CotangentBundle.isMomentMap_localModelForm`. -/
theorem isMomentMap_localModelForm :
    letI := D.strongDual𝔪DistribMulAction
    letI := D.repDistribMulAction
    haveI := D.smulCommClass_repDistribMulAction
    haveI := D.contMDiffSMul_repDistribMulAction
    haveI := D.contMDiffSMul_strongDual𝔪_prod
    (CotangentBundle.localModelForm D.𝔪E D.σ).IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ D.𝔪E × V)
        (StrongDual ℝ D.𝔪E × V))
      fun z ↦ (CotangentBundle.localModelMap D.σ ((LinearMap.toContinuousLinearMap :
          (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ) D.proj𝔪 D.proj𝔨 z : E →ₗ[ℝ] ℝ) ∘ₗ
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap :=
  letI := D.strongDual𝔪DistribMulAction
  letI := D.repDistribMulAction
  haveI := D.smulCommClass_repDistribMulAction
  haveI := D.contMDiffSMul_repDistribMulAction
  haveI := D.contMDiffSMul_strongDual𝔪_prod
  CotangentBundle.isMomentMap_localModelForm D.σ _ D.proj𝔪 D.proj𝔨 D.σ_smul_smul
    D.proj𝔪_groupLieAlgebraMap_subtype D.proj𝔨_groupLieAlgebraMap_subtype

end LocalModelData

end SymplecticGeometry

end
