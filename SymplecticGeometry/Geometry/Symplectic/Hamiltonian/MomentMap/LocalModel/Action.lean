/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.Data
public import TauCeti.RepresentationTheory.Intertwining.Transport

import SymplecticGeometry.Geometry.Lie.Adjoint.Coadjoint
import SymplecticGeometry.Geometry.Lie.GroupLieAlgebraLieHom
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Dual
import SymplecticGeometry.Geometry.Lie.Adjoint.Splitting
import SymplecticGeometry.Geometry.Manifold.Algebra.SMul

/-!
# The action of `K` on the splitting and on Tau Ceti's fibre `𝔪* × V`

Let `D : SymplecticGeometry.LocalModelData K V A` be the data of the Marle–Guillemin–Sternberg
local model `G ×_K (𝔪* × V)`, with its `Ad_K`-invariant splitting `𝔤 = 𝔥 ⊕ 𝔪 ⊕ 𝔮` and the
identification `A ≃ 𝔪*`. This file gives the action of `K` on the fibre `StrongDual ℝ 𝔪 × V` of
Tau Ceti's local model, and proves the hypotheses of Tau Ceti's normal form
(`TauCeti/Geometry/Symplectic/Cotangent/Bundle/Induced/NormalForm.lean`) about it.

First the linear algebra: the splittings `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)` and `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)` are splittings
of subrepresentations (Mathlib's lattice of `Subrepresentation`), so the extension by zero
`ι𝔪 : 𝔪* → 𝔤*` intertwines the dual of the adjoint representation of `K` on `𝔪` with the
coadjoint representation of `K` on `𝔤*`. This is the case of the splitting of
`TauCeti.Lie.dualMap_projectionOnto_dual`, which follows the route described in the module
docstring of Tau Ceti's `TauCeti/Geometry/Lie/Adjoint/Splitting.lean`. The representation `repA`
of `K` on `A` is the dual of the adjoint representation on `𝔪`, transported to `A` by
`D.equivDual𝔪`. It is smooth because the functionals `η ↦ ι𝔪 η ξ`, for `ξ ∈ 𝔤`, separate the
points of `A`, and by `ι𝔪_repA` their values on `repA k η` are coefficients of the coadjoint
representation, which are smooth on `G` (Tau Ceti's
`TauCeti.Lie.contMDiff_coadjointRepresentation_apply`).

Tau Ceti's normal form takes its fibre as `StrongDual ℝ 𝔪 × V`, with the product of an action of
`K` on `StrongDual ℝ 𝔪` and one on `V`, and four hypotheses `hf`, `hfK`, `hσK`, `hμ` on
`localModelMap` and `localModelForm`. For the actions `D.strongDual𝔪DistribMulAction`, carried
over from `repA`, and `D.repDistribMulAction`, this file proves the smoothness of the product
action and the last three hypotheses, from Tau Ceti's
`TauCeti.CotangentBundle.localModelMap_smul`,
`TauCeti.CotangentBundle.mpullback_smul_localModelForm` and
`TauCeti.CotangentBundle.isMomentMap_localModelForm`; the first is
`(TauCeti.CotangentBundle.contDiff_localModelMap ..).contMDiff`. The equivariance of `localModelMap`
asks that `τ` be fixed by `K`, that `R` intertwine the adjoint actions, which follows from the
injectivity of the differential of `K → G` and the equivariance of the projection onto `𝔥` (Tau
Ceti's `Subrepresentation.isIntertwiningMap_projectionOnto`), that `a ↦ a ∘ P` intertwine the
action of `K` on `𝔪*` with the coadjoint representation, which is `ι𝔪_repA`, and that `K`
preserve `σ`.

## Main definitions

* `SymplecticGeometry.LocalModelData.repA`: the representation of `K` on `A ≃ 𝔪*`, the dual of
  `SymplecticGeometry.LocalModelData.adjoint𝔪`.
* `SymplecticGeometry.LocalModelData.strongDual𝔪DistribMulAction`: the action of `K` on `𝔪*`,
  read as continuous linear forms, carried over from `repA`.

## Main results

* `SymplecticGeometry.LocalModelData.isCompl_sub𝔥_sup`,
  `SymplecticGeometry.LocalModelData.isCompl_sub𝔪_sup`: the splittings `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)` and
  `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)` as subrepresentations.
* `SymplecticGeometry.LocalModelData.ι𝔪_symm_adjoint𝔪_dual`: `ι𝔪` is equivariant.
* `SymplecticGeometry.LocalModelData.ι𝔪_repA`: `ι𝔪 (repA k η) = Ad*_k (ι𝔪 η)`.
* `SymplecticGeometry.LocalModelData.contMDiff_repA_apply`,
  `SymplecticGeometry.LocalModelData.contMDiff_repA`: the representation on `A` is smooth.
* `SymplecticGeometry.LocalModelData.proj𝔨_adjointContinuousLinearMap`,
  `SymplecticGeometry.LocalModelData.equivStrongDual𝔪_repA_comp_proj𝔪`,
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
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (D : LocalModelData (I := I) K (F := F) V A)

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

/-! ### Equivariance of the extension by zero -/

/-- The extension by zero `𝔪* → 𝔤*` is equivariant: it takes the dual of the adjoint
representation of `K` on `𝔪` to the coadjoint representation. Here `𝔪*` is read in `A` through
`D.equivDual𝔪`. -/
theorem ι𝔪_symm_adjoint𝔪_dual (k : K) (f : Module.Dual ℝ D.𝔪) :
    D.ι𝔪 (D.equivDual𝔪.symm (D.adjoint𝔪.dual k f)) =
      coadjointRepresentation ℝ I G k (D.ι𝔪 (D.equivDual𝔪.symm f)) := by
  rw [ι𝔪_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, adjoint𝔪_def]
  -- The lemma is stated with `D.sub𝔪.toSubmodule` and `(D.sub𝔥 ⊔ D.sub𝔮).toSubmodule`, which
  -- are `D.𝔪` and `D.𝔥 ⊔ D.𝔮` by definition.
  exact dualMap_projectionOnto_dual D.isCompl_sub𝔪_sup k f

/-! ### The representation of `K` on `A ≃ 𝔪*` -/

/-- The representation of `K` on `A`: the dual of the adjoint representation of `K` on `𝔪`,
transported to `A` by the identification `D.equivDual𝔪 : A ≃ 𝔪*` (Tau Ceti's
`Representation.transport`). -/
def repA : Representation ℝ K A :=
  Representation.transport D.adjoint𝔪.dual D.equivDual𝔪.symm

theorem repA_def : D.repA = Representation.transport D.adjoint𝔪.dual D.equivDual𝔪.symm :=
  (rfl)

theorem repA_apply (k : K) (η : A) :
    D.repA k η = D.equivDual𝔪.symm (D.adjoint𝔪.dual k (D.equivDual𝔪 η)) := by
  rw [repA_def, Representation.transport_apply, LinearEquiv.symm_symm]

@[simp]
theorem equivDual𝔪_repA (k : K) (η : A) :
    D.equivDual𝔪 (D.repA k η) = D.adjoint𝔪.dual k (D.equivDual𝔪 η) := by
  rw [repA_apply, LinearEquiv.apply_symm_apply]

/-- The extension by zero `ι𝔪 : A → 𝔤*` intertwines the representation of `K` on `A ≃ 𝔪*` with
the coadjoint representation: `ι𝔪 (repA k η) = Ad*_k (ι𝔪 η)`. -/
theorem ι𝔪_repA (k : K) (η : A) :
    D.ι𝔪 (D.repA k η) = coadjointRepresentation ℝ I G k (D.ι𝔪 η) := by
  rw [repA_apply, ι𝔪_symm_adjoint𝔪_dual, LinearEquiv.symm_apply_apply]

/-- The orbit maps `k ↦ repA k η` of the representation of `K` on `A ≃ 𝔪*` are smooth. -/
theorem contMDiff_repA_apply (η : A) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ fun k : K ↦ D.repA k η := by
  have hK := SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) K
  -- The functionals `η ↦ ι𝔪 η ξ` separate the points of `A`, and their values on `repA k η` are
  -- coadjoint matrix coefficients, by `ι𝔪_repA`.
  have hs : ∀ g ∈ Set.range fun ξ ↦ (Module.Dual.eval ℝ _ ξ).comp D.ι𝔪,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun k : K ↦ g (D.repA k η) := by
    rintro _ ⟨ξ, rfl⟩
    simp only [LinearMap.comp_apply, Module.Dual.eval_apply, ι𝔪_repA]
    exact (contMDiff_coadjointRepresentation_apply (D.ι𝔪 η) ξ).comp hK
  refine (contMDiff_linearMap_comp_of_dual (contMDiff_dual_apply_of_separating
    (fun z hz ↦ ?_) hs) (LinearMap.id : A →ₗ[ℝ] A)).congr fun k ↦ (LinearMap.id_apply _).symm
  obtain ⟨ξ, hξ⟩ : ∃ ξ : D.𝔪, D.equivDual𝔪 z ξ ≠ 0 := by
    by_contra! h
    exact hz (D.equivDual𝔪.map_eq_zero_iff.1 (LinearMap.ext h))
  exact ⟨_, ⟨ξ, rfl⟩, by simpa [ι𝔪_apply_coe] using hξ⟩

/-- The representation of `K` on `A ≃ 𝔪*` is smooth: `(k, η) ↦ repA k η` is smooth on `K × A`. -/
theorem contMDiff_repA :
    ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, A)) 𝓘(ℝ, A) ∞ fun p : K × A ↦ D.repA p.1 p.2 := by
  have hL : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A →L[ℝ] A) ∞
      fun k : K ↦ LinearMap.toContinuousLinearMap (D.repA k) :=
    fun k ↦ contMDiffAt_clm_apply.2 fun η ↦ (D.contMDiff_repA_apply η).contMDiffAt
  exact (hL.comp contMDiff_fst).clm_apply contMDiff_snd

/-! ### The action of `K` on `𝔪*` read as continuous linear forms -/

/-- The linear action of `K` on `StrongDual ℝ 𝔪`, the space of continuous linear forms on `𝔪`,
carried over from the representation `repA` of `K` on `A` by `equivStrongDual𝔪 : A ≃ 𝔪*`. It
depends on `D`, so it is not a global instance: use it with
`letI := D.strongDual𝔪DistribMulAction`. -/
@[instance_reducible]
def strongDual𝔪DistribMulAction : DistribMulAction K (StrongDual ℝ D.𝔪E) :=
  DistribMulAction.compHom _ (Representation.transport D.repA D.equivStrongDual𝔪.toLinearEquiv)

/-- The action of `K` on `𝔪*`: `k • a` is `a` carried to `A` by `equivStrongDual𝔪`, acted on by
`repA k`, and carried back. -/
theorem strongDual𝔪DistribMulAction_smul_def (k : K) (a : StrongDual ℝ D.𝔪E) :
    letI := D.strongDual𝔪DistribMulAction
    k • a = D.equivStrongDual𝔪 (D.repA k (D.equivStrongDual𝔪.symm a)) :=
  Representation.transport_apply D.repA D.equivStrongDual𝔪.toLinearEquiv k a

/-- The action of `K` on `𝔪*` is that of `repA` on `A`, read through `equivStrongDual𝔪`. Not a
simp lemma: its left side is a scalar multiplication by an action that is not an instance. -/
theorem strongDual𝔪DistribMulAction_smul (k : K) (η : A) :
    letI := D.strongDual𝔪DistribMulAction
    k • D.equivStrongDual𝔪 η = D.equivStrongDual𝔪 (D.repA k η) := by
  rw [strongDual𝔪DistribMulAction_smul_def, ContinuousLinearEquiv.symm_apply_apply]

/-- The action of `K` on `𝔪*` carried over from `repA` is smooth. -/
theorem contMDiffSMul_strongDual𝔪DistribMulAction :
    letI := D.strongDual𝔪DistribMulAction
    ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ D.𝔪E) ∞ K (StrongDual ℝ D.𝔪E) := by
  let := D.strongDual𝔪DistribMulAction
  have he : ContDiff ℝ ∞ fun a : StrongDual ℝ D.𝔪E ↦ D.equivStrongDual𝔪.symm a :=
    -- Without the explicit spaces, elaboration fails to unify the normed topology of
    -- `StrongDual ℝ D.𝔪E` with the topology of continuous linear maps that `symm` carries.
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := StrongDual ℝ D.𝔪E) (F := A)
      D.equivStrongDual𝔪.symm
  have hA : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, StrongDual ℝ D.𝔪E)) (𝓘(ℝ, F).prod 𝓘(ℝ, A)) ∞
      fun p : K × StrongDual ℝ D.𝔪E ↦ (p.1, D.equivStrongDual𝔪.symm p.2) :=
    contMDiff_fst.prodMk (he.contMDiff.comp contMDiff_snd)
  refine ⟨(D.equivStrongDual𝔪.contDiff.contMDiff.comp (D.contMDiff_repA.comp hA)).congr
    fun p ↦ ?_⟩
  exact strongDual𝔪DistribMulAction_smul_def D p.1 p.2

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

/-- Composition with the projection `proj𝔪 : 𝔤 → 𝔪` intertwines the representation of `K` on
`A ≃ 𝔪*` with the coadjoint representation: `(repA k η) ∘ proj𝔪 = (η ∘ proj𝔪) ∘ Ad_{k⁻¹}`. -/
theorem equivStrongDual𝔪_repA_comp_proj𝔪 (k : K) (η : A) :
    (D.equivStrongDual𝔪 (D.repA k η)).comp D.proj𝔪 =
      ((D.equivStrongDual𝔪 η).comp D.proj𝔪).comp (adjointContinuousLinearMap (I := I) (k : G)⁻¹) :=
  ContinuousLinearMap.ext fun ξ : GroupLieAlgebra I G ↦
    (D.equivStrongDual𝔪_apply_proj𝔪 _ ξ).trans <| by
    rw [ι𝔪_repA, coadjointRepresentation_apply, ← equivStrongDual𝔪_apply_proj𝔪]
    exact (ContinuousLinearMap.comp_apply _ _ _).symm

/-- Composition with the projection `proj𝔪 : 𝔤 → 𝔪` intertwines the action of `K` on `𝔪*` with
the coadjoint representation: `(k • a) ∘ proj𝔪 = (a ∘ proj𝔪) ∘ Ad_{k⁻¹}`. This is the hypothesis
`hPK` of Tau Ceti's `TauCeti.CotangentBundle.localModelMap_smul`. -/
theorem strongDual𝔪DistribMulAction_smul_comp_proj𝔪 (k : K) (a : StrongDual ℝ D.𝔪E) :
    letI := D.strongDual𝔪DistribMulAction
    (k • a).comp D.proj𝔪 =
      (a.comp D.proj𝔪).comp (adjointContinuousLinearMap (I := I) (k : G)⁻¹) := by
  let := D.strongDual𝔪DistribMulAction
  obtain ⟨η, rfl⟩ := D.equivStrongDual𝔪.surjective a
  rw [strongDual𝔪DistribMulAction_smul, equivStrongDual𝔪_repA_comp_proj𝔪]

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
  CotangentBundle.mpullback_smul_localModelForm (F := F) D.σ D.σ_smul_smul k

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
