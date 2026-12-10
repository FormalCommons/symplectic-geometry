/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Linear

import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import SymplecticGeometry.Geometry.Lie.GroupLieAlgebraLieHom
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.LinearAlgebra.Prod

/-!
# The data of the Marle–Guillemin–Sternberg local model

Let `G` be a real Lie group with Lie algebra `𝔤` and `K` a compact closed subgroup of `G`, the
`H` of the local model `G ×_H (𝔪* × V)` of a Hamiltonian action near an orbit. The subgroup
carries a Lie group structure, modelled on a normed space `F`, for which it acts smoothly on `G`
by left multiplication: these are the instance arguments with which Tau Ceti's balanced product
`TauCeti.BalancedProduct K (Subgroup.RightTranslation K) Z` is a manifold, and the closed-subgroup
structure `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed` gives one.

`SymplecticGeometry.LocalModelData K V A` bundles the rest of the data:

* a covector `τ ∈ 𝔤*` fixed by the coadjoint action of `K`;
* the Lie algebra `𝔥` of `K`, as the image in `𝔤` of the differential at `1` of the inclusion;
* submodules `𝔪` and `𝔮` of `𝔤`, invariant under the adjoint action of `K`, with
  `𝔥 ⊕ 𝔪 = 𝔤_τ` and `𝔤_τ ⊕ 𝔮 = 𝔤`, where `𝔤_τ` is the coadjoint stabilizer
  `lieAnnihilator ℝ 𝔤 τ`, in the form of Tau Ceti's linear normal form;
* a finite-dimensional symplectic vector space `(V, σ)` with a smooth representation of `K` by
  linear symplectomorphisms, and its infinitesimal map `ρ : 𝔥 → sp(V, σ)`, which is the
  derivative at `1` of the orbit maps `k ↦ k • v`;
* a normed space `A` with a linear isomorphism `A ≃ 𝔪*`, which gives `𝔪*` a norm.

The splitting `𝔤 = 𝔥 ⊕ 𝔪 ⊕ 𝔮` gives the extension by zero `ι𝔪 : 𝔪* → 𝔤*`, and the linear data
that Tau Ceti's `TauCeti.CotangentBundle.localModelMap` takes: the projection `P : 𝔤 → 𝔪` along
`𝔥 ⊕ 𝔮`, the projection `R` of `𝔤` onto `𝔥` along `𝔪 ⊕ 𝔮` read in the Lie algebra of `K`
through the differential of the inclusion, which is injective
(`Subgroup.injective_groupLieAlgebraMap_subtype`, the case of the inclusion of
`ContMDiffMonoidMorphism.groupLieAlgebraLieHom_injective`), and `A ≃ 𝔪*` with `𝔪*` read as
continuous linear forms. Tau Ceti's local model (`TauCeti/Geometry/Symplectic/Cotangent/Bundle/
Induced/Model.lean`) then gives the fibre moment map and the fibre form of the model.

## Main definitions

* `SymplecticGeometry.LocalModelData`: the data.
* `SymplecticGeometry.LocalModelData.ι𝔪`: the extension by zero given by the splitting.
* `SymplecticGeometry.LocalModelData.sub𝔥`, `SymplecticGeometry.LocalModelData.sub𝔪`,
  `SymplecticGeometry.LocalModelData.sub𝔮`: `𝔥`, `𝔪` and `𝔮` as subrepresentations of the
  adjoint representation of `K` on `𝔤`.
* `SymplecticGeometry.LocalModelData.adjoint𝔥`, `SymplecticGeometry.LocalModelData.adjoint𝔪`,
  `SymplecticGeometry.LocalModelData.adjoint𝔮`, `SymplecticGeometry.LocalModelData.repV`: the
  representations of `K` on `𝔥`, `𝔪`, `𝔮` and `V`.
* `SymplecticGeometry.LocalModelData.proj𝔪`, `SymplecticGeometry.LocalModelData.proj𝔨`,
  `SymplecticGeometry.LocalModelData.equivStrongDual𝔪`: the maps `P`, `R` and `A ≃ 𝔪*` of Tau
  Ceti's local model.
* `SymplecticGeometry.LocalModelData.repDistribMulAction`: the action of `K` on `V` by `rep`.

## Main results

* `SymplecticGeometry.LocalModelData.isCompl_𝔥_sup`,
  `SymplecticGeometry.LocalModelData.isCompl_𝔪_sup`: `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)` and `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)`.
* `SymplecticGeometry.LocalModelData.isCompl_range_groupLieAlgebraMap_subtype_range_coprod`: the
  image of `(m, q) ↦ m + q` on `𝔪 × 𝔮` is a complement of `𝔥`.
* `SymplecticGeometry.LocalModelData.adjointRepresentation_mem_𝔥`: `𝔥` is invariant under the
  adjoint action of `K`.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985).
-/

public section

open Bundle TauCeti TauCeti.Lie TauCeti.Manifold TauCeti.CotangentBundle
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticGeometry

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The data of the Marle–Guillemin–Sternberg local model `G ×_K (𝔪* × V)` for a compact closed
subgroup `K` of `G` with a Lie group structure on which it acts smoothly on `G`: a covector `τ`
fixed by `K`, the Lie algebra `𝔥` of `K` in `𝔤`, a `K`-invariant splitting
`𝔤 = 𝔥 ⊕ 𝔪 ⊕ 𝔮` with `𝔥 ⊕ 𝔪 = 𝔤_τ`, a smooth symplectic representation of `K` on `(V, σ)`
with its infinitesimal map `ρ : 𝔥 → sp(V, σ)`, and an isomorphism of `A` with `𝔪*`. -/
structure LocalModelData (K : Subgroup G) [IsClosed (K : Set G)] [CompactSpace K]
    [FiniteDimensional ℝ F] [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K]
    [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] where
  /-- The covector `τ ∈ 𝔤*` of the orbit. -/
  τ : Module.Dual ℝ (GroupLieAlgebra I G)
  /-- `τ` is fixed by the coadjoint action of `K`. -/
  coadjointRepresentation_τ : ∀ k : K, coadjointRepresentation ℝ I G k τ = τ
  /-- The Lie algebra `𝔥` of `K`, as a subspace of `𝔤`. -/
  𝔥 : Submodule ℝ (GroupLieAlgebra I G)
  /-- `𝔥` is the image of the differential at `1` of the inclusion `K → G`. -/
  range_groupLieAlgebraMap_subtype :
    LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap = 𝔥
  /-- The complement `𝔪` of `𝔥` in `𝔤_τ`. -/
  𝔪 : Submodule ℝ (GroupLieAlgebra I G)
  /-- The complement `𝔮` of `𝔤_τ` in `𝔤`. -/
  𝔮 : Submodule ℝ (GroupLieAlgebra I G)
  disjoint_𝔥_𝔪 : Disjoint 𝔥 𝔪
  𝔥_sup_𝔪 : 𝔥 ⊔ 𝔪 = (lieAnnihilator ℝ (GroupLieAlgebra I G) τ).toSubmodule
  isCompl_𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) τ).toSubmodule 𝔮
  adjointRepresentation_mem_𝔪 : ∀ (k : K) {ξ}, ξ ∈ 𝔪 → adjointRepresentation ℝ I G k ξ ∈ 𝔪
  adjointRepresentation_mem_𝔮 : ∀ (k : K) {ξ}, ξ ∈ 𝔮 → adjointRepresentation ℝ I G k ξ ∈ 𝔮
  /-- The symplectic form `σ` on `V`. -/
  σ : SymplecticForm V
  /-- The representation of `K` on `V`. -/
  rep : K →* V ≃ₗ[ℝ] V
  isSymplectomorphism_rep : ∀ k, SymplecticForm.IsSymplectomorphism σ σ (rep k)
  contMDiff_rep : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun p : K × V ↦ rep p.1 p.2
  /-- The infinitesimal map `𝔥 → sp(V, σ)` of the representation. -/
  ρ : 𝔥 →ₗ[ℝ] skewAdjointLieSubalgebra σ.toBilinForm
  /-- `ρ` is the derivative at `1` of the orbit maps `k ↦ rep k v`. Use
  `LocalModelData.mfderiv_rep_apply`, which needs no proof of membership in `𝔥`. -/
  mfderiv_rep_apply_of_mem : ∀ (ξ : GroupLieAlgebra 𝓘(ℝ, F) K)
    (hξ : K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I ξ ∈ 𝔥) (v : V),
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) (fun k : K ↦ rep k v) 1 ξ =
      (ρ ⟨_, hξ⟩ : Module.End ℝ V) v
  /-- The identification of `A` with `𝔪*`. -/
  equivDual𝔪 : A ≃ₗ[ℝ] Module.Dual ℝ 𝔪

namespace LocalModelData

variable {K : Subgroup G} [IsClosed (K : Set G)] [CompactSpace K] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (D : LocalModelData (I := I) K (F := F) V A)

/-- The differential at `1` of the inclusion `K → G` takes values in `𝔥`. -/
theorem groupLieAlgebraMap_subtype_mem_𝔥 (ξ : GroupLieAlgebra 𝓘(ℝ, F) K) :
    K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I ξ ∈ D.𝔥 :=
  D.range_groupLieAlgebraMap_subtype ▸ LinearMap.mem_range_self _ ξ

theorem 𝔪_le_lieAnnihilator : D.𝔪 ≤ (lieAnnihilator ℝ (GroupLieAlgebra I G) D.τ).toSubmodule :=
  D.𝔥_sup_𝔪 ▸ le_sup_right

/-- The splitting `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)`. -/
theorem isCompl_𝔥_sup : IsCompl D.𝔥 (D.𝔪 ⊔ D.𝔮) :=
  D.disjoint_𝔥_𝔪.isCompl_sup_right_of_isCompl_sup_left (D.𝔥_sup_𝔪 ▸ D.isCompl_𝔮)

/-- The splitting `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)`. -/
theorem isCompl_𝔪_sup : IsCompl D.𝔪 (D.𝔥 ⊔ D.𝔮) :=
  D.disjoint_𝔥_𝔪.symm.isCompl_sup_right_of_isCompl_sup_left
    (sup_comm D.𝔥 D.𝔪 ▸ D.𝔥_sup_𝔪 ▸ D.isCompl_𝔮)

/-! ### The action of `K` on the splitting -/

/-- The Lie algebra `𝔥` of `K` is invariant under the adjoint action of `K`. -/
theorem adjointRepresentation_mem_𝔥 (k : K) {ξ : GroupLieAlgebra I G} (hξ : ξ ∈ D.𝔥) :
    adjointRepresentation ℝ I G k ξ ∈ D.𝔥 := by
  rw [← D.range_groupLieAlgebraMap_subtype] at hξ ⊢
  obtain ⟨ζ, rfl⟩ := hξ
  refine ⟨adjointContinuousLinearMap (I := 𝓘(ℝ, F)) k ζ, ?_⟩
  rw [ContinuousLinearMap.coe_coe, MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap,
    adjointRepresentation_apply, Subgroup.coe_subtype]

/-! ### The splitting as subrepresentations -/

-- The three definitions below are exposed so that other files see `D.sub𝔥.toSubmodule` as `D.𝔥`
-- by definition: the types of the API, such as `Module.Dual ℝ D.𝔥`, are stated with `D.𝔥`.

/-- The Lie algebra `𝔥` of `K`, as a subrepresentation of the adjoint representation of `K` on
`𝔤`. -/
@[expose]
def sub𝔥 : Subrepresentation ((adjointRepresentation ℝ I G).comp K.subtype) :=
  ⟨D.𝔥, fun k _ hξ ↦ D.adjointRepresentation_mem_𝔥 k hξ⟩

/-- The complement `𝔪` of `𝔥` in `𝔤_τ`, as a subrepresentation of the adjoint representation of
`K` on `𝔤`. -/
@[expose]
def sub𝔪 : Subrepresentation ((adjointRepresentation ℝ I G).comp K.subtype) :=
  ⟨D.𝔪, fun k _ hξ ↦ D.adjointRepresentation_mem_𝔪 k hξ⟩

/-- The complement `𝔮` of `𝔤_τ` in `𝔤`, as a subrepresentation of the adjoint representation of
`K` on `𝔤`. -/
@[expose]
def sub𝔮 : Subrepresentation ((adjointRepresentation ℝ I G).comp K.subtype) :=
  ⟨D.𝔮, fun k _ hξ ↦ D.adjointRepresentation_mem_𝔮 k hξ⟩

@[simp]
theorem toSubmodule_sub𝔥 : D.sub𝔥.toSubmodule = D.𝔥 :=
  (rfl)

@[simp]
theorem toSubmodule_sub𝔪 : D.sub𝔪.toSubmodule = D.𝔪 :=
  (rfl)

@[simp]
theorem toSubmodule_sub𝔮 : D.sub𝔮.toSubmodule = D.𝔮 :=
  (rfl)

@[simp]
theorem mem_sub𝔥 {ξ : GroupLieAlgebra I G} : ξ ∈ D.sub𝔥 ↔ ξ ∈ D.𝔥 :=
  Iff.rfl

@[simp]
theorem mem_sub𝔪 {ξ : GroupLieAlgebra I G} : ξ ∈ D.sub𝔪 ↔ ξ ∈ D.𝔪 :=
  Iff.rfl

@[simp]
theorem mem_sub𝔮 {ξ : GroupLieAlgebra I G} : ξ ∈ D.sub𝔮 ↔ ξ ∈ D.𝔮 :=
  Iff.rfl

/-- The adjoint representation of `K` on its Lie algebra `𝔥`. -/
def adjoint𝔥 : Representation ℝ K D.𝔥 :=
  D.sub𝔥.toRepresentation

theorem adjoint𝔥_def : D.adjoint𝔥 = D.sub𝔥.toRepresentation :=
  (rfl)

/-- The adjoint representation of `K` on `𝔪`. -/
def adjoint𝔪 : Representation ℝ K D.𝔪 :=
  D.sub𝔪.toRepresentation

theorem adjoint𝔪_def : D.adjoint𝔪 = D.sub𝔪.toRepresentation :=
  (rfl)

/-- The adjoint representation of `K` on `𝔮`. -/
def adjoint𝔮 : Representation ℝ K D.𝔮 :=
  D.sub𝔮.toRepresentation

theorem adjoint𝔮_def : D.adjoint𝔮 = D.sub𝔮.toRepresentation :=
  (rfl)

@[simp]
theorem coe_adjoint𝔥_apply (k : K) (h : D.𝔥) :
    (D.adjoint𝔥 k h : GroupLieAlgebra I G) = adjointRepresentation ℝ I G k h :=
  (rfl)

@[simp]
theorem coe_adjoint𝔪_apply (k : K) (m : D.𝔪) :
    (D.adjoint𝔪 k m : GroupLieAlgebra I G) = adjointRepresentation ℝ I G k m :=
  (rfl)

@[simp]
theorem coe_adjoint𝔮_apply (k : K) (q : D.𝔮) :
    (D.adjoint𝔮 k q : GroupLieAlgebra I G) = adjointRepresentation ℝ I G k q :=
  (rfl)

/-- The representation `rep` of `K` on `V`, as a `Representation`. -/
def repV : Representation ℝ K V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp D.rep

@[simp]
theorem repV_apply (k : K) (v : V) : D.repV k v = D.rep k v :=
  (rfl)

/-! ### The extension by zero -/

/-- The extension by zero `A ≃ 𝔪* → 𝔤*` given by the splitting: `ι𝔪 η` is the covector
`equivDual𝔪 η` on `𝔪` and vanishes on `𝔥 ⊕ 𝔮`. -/
def ι𝔪 : A →ₗ[ℝ] Module.Dual ℝ (GroupLieAlgebra I G) :=
  (Submodule.projectionOnto _ _ D.isCompl_𝔪_sup).dualMap ∘ₗ D.equivDual𝔪.toLinearMap

theorem ι𝔪_def :
    D.ι𝔪 = (Submodule.projectionOnto _ _ D.isCompl_𝔪_sup).dualMap ∘ₗ
      D.equivDual𝔪.toLinearMap :=
  (rfl)

/-- `ι𝔪 η` evaluates `equivDual𝔪 η` on the `𝔪`-component of a vector, taken along `𝔥 ⊕ 𝔮`. -/
theorem ι𝔪_apply (η : A) (ξ : GroupLieAlgebra I G) :
    D.ι𝔪 η ξ = D.equivDual𝔪 η (Submodule.projectionOnto _ _ D.isCompl_𝔪_sup ξ) := by
  rw [ι𝔪_def, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap]

@[simp]
theorem ι𝔪_apply_coe (η : A) (ξ : D.𝔪) : D.ι𝔪 η ξ = D.equivDual𝔪 η ξ := by
  rw [ι𝔪_apply, Submodule.projectionOnto_apply_left]

/-! ### The linear data of Tau Ceti's local model -/

/-- The subspace `𝔪` of `𝔤`, read as a subspace of the model space `E` of `G`, which `𝔤` is by
definition. This gives `𝔪` the norm of `E`, so that it is a normed space, as Tau Ceti's
`TauCeti.CotangentBundle.localModelMap` requires. -/
abbrev 𝔪E : Submodule ℝ E :=
  D.𝔪

/-- The projection `𝔤 → 𝔪` along `𝔥 ⊕ 𝔮`, as a continuous linear map: the map `P` of Tau Ceti's
`TauCeti.CotangentBundle.localModelMap`. -/
def proj𝔪 : E →L[ℝ] D.𝔪E :=
  LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ _ D.isCompl_𝔪_sup)

theorem proj𝔪_apply (ξ : GroupLieAlgebra I G) :
    D.proj𝔪 ξ = Submodule.projectionOnto _ _ D.isCompl_𝔪_sup ξ :=
  (rfl)

/-- The projection `𝔤 → 𝔪` along `𝔥 ⊕ 𝔮` vanishes on the image of the Lie algebra of `K`. -/
@[simp]
theorem proj𝔪_groupLieAlgebraMap_subtype (κ : GroupLieAlgebra 𝓘(ℝ, F) K) :
    D.proj𝔪 (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0 := by
  rw [proj𝔪_apply, Submodule.projectionOnto_apply_of_mem_right _
    (Submodule.mem_sup_left (D.groupLieAlgebraMap_subtype_mem_𝔥 κ))]
  -- The zeros of `𝔪` and of `𝔪E` agree by definition.
  rfl

/-- The projection `𝔤 → 𝔪` along `𝔥 ⊕ 𝔮` is the identity on `𝔪`. -/
@[simp]
theorem proj𝔪_coe (m : D.𝔪) : D.proj𝔪 (m : GroupLieAlgebra I G) = m := by
  rw [proj𝔪_apply]
  exact Submodule.projectionOnto_apply_left _ m

/-- The projection `𝔤 → 𝔪` along `𝔥 ⊕ 𝔮` vanishes on `𝔥 ⊕ 𝔮`. -/
theorem proj𝔪_apply_of_mem_sup {ξ} (hξ : ξ ∈ D.𝔥 ⊔ D.𝔮) : D.proj𝔪 ξ = 0 := by
  rw [proj𝔪_apply, Submodule.projectionOnto_apply_of_mem_right _ hξ]
  -- The zeros of `𝔪` and of `𝔪E` agree by definition.
  rfl

/-- `𝔤` is the direct sum of the image of the Lie algebra of `K` and of the image of `𝔪 × 𝔮`
under `(m, q) ↦ m + q`. -/
theorem isCompl_range_groupLieAlgebraMap_subtype_range_coprod :
    IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (D.𝔪.subtype.coprod D.𝔮.subtype)) := by
  rw [D.range_groupLieAlgebraMap_subtype, LinearMap.range_coprod, Submodule.range_subtype,
    Submodule.range_subtype]
  exact D.isCompl_𝔥_sup

/-- The differential at `1` of the inclusion `K → G`, as a linear isomorphism of the Lie algebra
of `K` onto `𝔥`. -/
def equiv𝔥 : GroupLieAlgebra 𝓘(ℝ, F) K ≃ₗ[ℝ] D.𝔥 :=
  (LinearEquiv.ofInjective (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap
    (K.injective_groupLieAlgebraMap_subtype (I := I))).trans
    (LinearEquiv.ofEq _ _ D.range_groupLieAlgebraMap_subtype)

@[simp]
theorem coe_equiv𝔥_apply (κ : GroupLieAlgebra 𝓘(ℝ, F) K) :
    (D.equiv𝔥 κ : GroupLieAlgebra I G) = K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ :=
  (rfl)

/-- The projection of `𝔤` onto `𝔥` along `𝔪 ⊕ 𝔮`, read in the Lie algebra of `K` through the
differential of the inclusion `K → G`: the map `R` of Tau Ceti's
`TauCeti.CotangentBundle.localModelMap`. -/
def proj𝔨 : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K :=
  LinearMap.toContinuousLinearMap
    (D.equiv𝔥.symm.toLinearMap ∘ₗ Submodule.projectionOnto _ _ D.isCompl_𝔥_sup :
      E →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K)

theorem proj𝔨_apply (ξ : GroupLieAlgebra I G) :
    D.proj𝔨 ξ = D.equiv𝔥.symm (Submodule.projectionOnto _ _ D.isCompl_𝔥_sup ξ) :=
  (rfl)

/-- The image in `𝔤` of `proj𝔨 ξ` is the projection of `ξ` onto `𝔥` along `𝔪 ⊕ 𝔮`. -/
theorem groupLieAlgebraMap_subtype_proj𝔨 (ξ : GroupLieAlgebra I G) :
    K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I (D.proj𝔨 ξ) =
      Submodule.projectionOnto _ _ D.isCompl_𝔥_sup ξ := by
  rw [proj𝔨_apply, ← coe_equiv𝔥_apply D (D.equiv𝔥.symm _), LinearEquiv.apply_symm_apply]

/-- `proj𝔨` is a left inverse of the differential at `1` of the inclusion `K → G`. -/
@[simp]
theorem proj𝔨_groupLieAlgebraMap_subtype (κ : GroupLieAlgebra 𝓘(ℝ, F) K) :
    D.proj𝔨 (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ := by
  refine (K.injective_groupLieAlgebraMap_subtype (I := I)) ?_
  rw [groupLieAlgebraMap_subtype_proj𝔨, ← coe_equiv𝔥_apply D κ,
    Submodule.projectionOnto_apply_left]

/-- The identification `A ≃ 𝔪*` of the data, with `𝔪*` read as the space of continuous linear
forms on `𝔪`, the form in which Tau Ceti's `TauCeti.CotangentBundle.localModelMap` takes it. -/
def equivStrongDual𝔪 : A ≃L[ℝ] StrongDual ℝ D.𝔪E :=
  (D.equivDual𝔪.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

@[simp]
theorem equivStrongDual𝔪_apply (η : A) (m : D.𝔪) : D.equivStrongDual𝔪 η m = D.equivDual𝔪 η m :=
  (rfl)

/-- `η ∈ A`, read as a continuous linear form on `𝔪` and then as a linear form, is
`D.equivDual𝔪 η`. -/
@[simp]
theorem toLinearMap_equivStrongDual𝔪 (η : A) :
    (D.equivStrongDual𝔪 η : D.𝔪E →ₗ[ℝ] ℝ) = D.equivDual𝔪 η :=
  LinearMap.ext (D.equivStrongDual𝔪_apply η)

/-- `η ∈ A ≃ 𝔪*` composed with the projection `𝔤 → 𝔪` along `𝔥 ⊕ 𝔮` is `ι𝔪 η`. -/
theorem equivStrongDual𝔪_apply_proj𝔪 (η : A) (ξ : GroupLieAlgebra I G) :
    D.equivStrongDual𝔪 η (D.proj𝔪 ξ) = D.ι𝔪 η ξ := by
  rw [proj𝔪_apply, equivStrongDual𝔪_apply, ι𝔪_apply]

/-- The linear action of `K` on `V` given by `rep`. It depends on `D`, so it is not a global
instance: use it with `letI := D.repDistribMulAction`. -/
@[instance_reducible]
def repDistribMulAction : DistribMulAction K V :=
  DistribMulAction.compHom V D.rep

/-- The action of `K` on `V`. Not a simp lemma: its left side is a scalar multiplication by an
action that is not an instance. -/
theorem repDistribMulAction_smul (k : K) (v : V) :
    letI := D.repDistribMulAction
    k • v = D.rep k v :=
  (rfl)

/-- The action of `K` on `V` commutes with multiplication by real scalars. -/
theorem smulCommClass_repDistribMulAction :
    letI := D.repDistribMulAction
    SMulCommClass K ℝ V :=
  letI := D.repDistribMulAction
  ⟨fun k c v ↦ (D.rep k).map_smul c v⟩

/-- The action of `K` on `V` is smooth. -/
theorem contMDiffSMul_repDistribMulAction :
    letI := D.repDistribMulAction
    ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V :=
  letI := D.repDistribMulAction
  ⟨D.contMDiff_rep⟩

/-- The action of `K` on `V` preserves `σ`. -/
theorem σ_smul_smul (k : K) (u w : V) :
    letI := D.repDistribMulAction
    D.σ (k • u) (k • w) = D.σ u w := by
  rw [D.repDistribMulAction_smul k u, D.repDistribMulAction_smul k w]
  exact (D.isSymplectomorphism_rep k).apply u w

end LocalModelData

end SymplecticGeometry
