/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
public import SymplecticGeometry.Geometry.Symplectic.Cotangent.Bundle.Induced.Basic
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

The splitting `𝔤 = 𝔥 ⊕ 𝔪 ⊕ 𝔮` gives the extensions by zero `ι𝔥 : 𝔥* → 𝔤*` and
`ι𝔪 : 𝔪* → 𝔤*`, and with them the local model's moment map `μ_V : V → 𝔥*`, its covectors
`ν (η, v) = τ + ι𝔪 η + ι𝔥 (μ_V v)` and its two-form `-d⟨ν, θ⟩ + pr_V^* σ` on `G × (A × V)`,
Tau Ceti's induced form (`TauCeti.CotangentBundle.inducedForm`) of `ν` and of `pr_V^* σ`, where
`θ` is the left-invariant Maurer–Cartan form.

The same splitting gives the linear data that Tau Ceti's `TauCeti.CotangentBundle.localModelMap`
takes: the projection `P : 𝔤 → 𝔪` along `𝔥 ⊕ 𝔮`, the projection `R` of `𝔤` onto `𝔥` along
`𝔪 ⊕ 𝔮` read in the Lie algebra of `K` through the differential of the inclusion, which is
injective (`Subgroup.injective_groupLieAlgebraMap_subtype`, the case of the inclusion of
`ContMDiffMonoidMorphism.groupLieAlgebraLieHom_injective`), and
`A ≃ 𝔪*` with `𝔪*` read as continuous linear forms. The covectors `ν`, read as continuous linear
forms, are that map, `ν (η, v) = τ + η ∘ P + μ_V(v) ∘ R`, where Tau Ceti's quadratic moment map of
the action of `K` on `(V, σ)` composed with `R` is `ι𝔥 ∘ μ_V`, by `mfderiv_rep_apply`; their
smoothness is Tau Ceti's `TauCeti.CotangentBundle.contDiff_localModelMap`, and the two-form is
defined from them.

The values of the form come from
`TauCeti.CotangentBundle.eval₂_inducedForm_of_tangentSpaceProdEquiv_eq`, with the value of
`pr_V^* σ` from `TauCeti.SymplecticForm.eval₂_mpullback_snd_constSmooth`. Its slices come from
`TauCeti.CotangentBundle.mpullback_prodMk_inducedForm`, its closedness from
`TauCeti.CotangentBundle.isClosed_inducedForm`, and its invariance under left translation from
`TauCeti.CotangentBundle.mpullback_prodMap_mul_left_inducedForm`.

## Main definitions

* `SymplecticGeometry.LocalModelData`: the data.
* `SymplecticGeometry.LocalModelData.ι𝔥`, `SymplecticGeometry.LocalModelData.ι𝔪`: the
  extensions by zero given by the splitting.
* `SymplecticGeometry.LocalModelData.momentMap`, `SymplecticGeometry.LocalModelData.covector`,
  `SymplecticGeometry.LocalModelData.form`: `μ_V`, `ν` and the two-form.
* `SymplecticGeometry.LocalModelData.sub𝔥`, `SymplecticGeometry.LocalModelData.sub𝔪`,
  `SymplecticGeometry.LocalModelData.sub𝔮`: `𝔥`, `𝔪` and `𝔮` as subrepresentations of the
  adjoint representation of `K` on `𝔤`.
* `SymplecticGeometry.LocalModelData.adjoint𝔥`, `SymplecticGeometry.LocalModelData.adjoint𝔪`,
  `SymplecticGeometry.LocalModelData.adjoint𝔮`, `SymplecticGeometry.LocalModelData.repV`: the
  representations of `K` on `𝔥`, `𝔪`, `𝔮` and `V`.
* `SymplecticGeometry.LocalModelData.proj𝔪`, `SymplecticGeometry.LocalModelData.proj𝔨`,
  `SymplecticGeometry.LocalModelData.equivStrongDual𝔪`: the maps `P`, `R` and `A ≃ 𝔪*` of Tau
  Ceti's local model.
* `SymplecticGeometry.LocalModelData.fiberEquivStrongDual𝔪`: the identification of `A × V` with
  Tau Ceti's fibre `StrongDual ℝ 𝔪 × V`.
* `SymplecticGeometry.LocalModelData.repDistribMulAction`: the action of `K` on `V` by `rep`.
* `SymplecticGeometry.LocalModelData.ofBot`: the data for the trivial subgroup, with `𝔪 = 𝔤_τ`
  and the trivial representation.

## Main results

* `SymplecticGeometry.LocalModelData.mfderiv_rep_apply`: `ρ` is the derivative at `1` of the
  representation.
* `SymplecticGeometry.LocalModelData.isCompl_𝔥_sup`,
  `SymplecticGeometry.LocalModelData.isCompl_𝔪_sup`: `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)` and `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)`.
* `SymplecticGeometry.LocalModelData.injective_coprod_subtype_𝔪_𝔮`,
  `SymplecticGeometry.LocalModelData.isCompl_range_groupLieAlgebraMap_subtype_range_coprod`:
  `(m, q) ↦ m + q` is injective on `𝔪 × 𝔮`, and its image is a complement of `𝔥`.
* `SymplecticGeometry.LocalModelData.map_projectionOnto_lieAnnihilator_eq_top`,
  `SymplecticGeometry.LocalModelData.lieAnnihilator_inf_ker_projectionOnto`: the projection
  `𝔤 → 𝔪` along `𝔥 ⊕ 𝔮` maps `𝔤_τ` onto `𝔪`, and its kernel meets `𝔤_τ` in `𝔥`.
* `SymplecticGeometry.LocalModelData.adjointRepresentation_mem_𝔥`: `𝔥` is invariant under the
  adjoint action of `K`.
* `SymplecticGeometry.LocalModelData.covectorCLM`: the covectors as continuous linear forms.
* `SymplecticGeometry.LocalModelData.linearActionMomentMap_proj𝔨`: Tau Ceti's quadratic moment map
  of `V` composed with `R` is `ι𝔥 ∘ μ_V`.
* `SymplecticGeometry.LocalModelData.covectorCLM_eq_localModelMap`: the covectors, as continuous
  linear forms, are Tau Ceti's `TauCeti.CotangentBundle.localModelMap` read through
  `A × V ≃ 𝔪* × V`.
* `SymplecticGeometry.LocalModelData.contMDiff_covector_apply`: the components of `ν` are smooth.
* `SymplecticGeometry.LocalModelData.fderiv_covector_apply`: the derivative of `p ↦ ν p ξ` at
  `(η, v)` sends `(a, b)` to `(ι𝔪 a + ι𝔥 (dμ_V(v) b)) ξ`, with `dμ_V(v) b` the covector
  `ζ ↦ σ (ρ ζ v, b)` (`TauCeti.SymplecticForm.linearMomentMapCompPolar`).
* `SymplecticGeometry.LocalModelData.fderiv_covectorCLM_apply`: the same derivative, for the
  covectors as continuous linear forms.
* `SymplecticGeometry.LocalModelData.isClosed_form`,
  `SymplecticGeometry.LocalModelData.mpullback_mul_left_form`,
  `SymplecticGeometry.LocalModelData.mpullback_prodMk_form`: the form is closed, invariant under
  `(g, η, v) ↦ (k * g, η, v)`, and on the slice `G × {p}` the left-invariant Kirillov form of
  `ν p`.
* `SymplecticGeometry.LocalModelData.eval₂_form_of_tangentSpaceProdEquiv_eq`,
  `SymplecticGeometry.LocalModelData.eval₂_form_one_of_tangentSpaceProdEquiv_eq`: at `(g, η, v)`,
  and at `(1, η, v)`, the form pairs `(d(L_g) ξᵢ, aᵢ, bᵢ)` to
  `ν ⁅ξ₁, ξ₂⁆ - (ι𝔪 a₁ + ι𝔥 (dμ_V(v) b₁)) ξ₂ + (ι𝔪 a₂ + ι𝔥 (dμ_V(v) b₂)) ξ₁ + σ (b₁, b₂)`.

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

/-- `ρ` is the derivative at `1` of the orbit maps `k ↦ rep k v`: the derivative in the
direction `ξ` is `ρ` of the image of `ξ` in `𝔥`, applied to `v`. -/
theorem mfderiv_rep_apply (ξ : GroupLieAlgebra 𝓘(ℝ, F) K) (v : V) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) (fun k : K ↦ D.rep k v) 1 ξ =
      (D.ρ ⟨_, D.groupLieAlgebraMap_subtype_mem_𝔥 ξ⟩ : Module.End ℝ V) v :=
  D.mfderiv_rep_apply_of_mem ξ _ v

theorem 𝔥_le_lieAnnihilator : D.𝔥 ≤ (lieAnnihilator ℝ (GroupLieAlgebra I G) D.τ).toSubmodule :=
  D.𝔥_sup_𝔪 ▸ le_sup_left

theorem 𝔪_le_lieAnnihilator : D.𝔪 ≤ (lieAnnihilator ℝ (GroupLieAlgebra I G) D.τ).toSubmodule :=
  D.𝔥_sup_𝔪 ▸ le_sup_right

/-- The splitting `𝔤 = 𝔥 ⊕ (𝔪 ⊕ 𝔮)`. -/
theorem isCompl_𝔥_sup : IsCompl D.𝔥 (D.𝔪 ⊔ D.𝔮) :=
  D.disjoint_𝔥_𝔪.isCompl_sup_right_of_isCompl_sup_left (D.𝔥_sup_𝔪 ▸ D.isCompl_𝔮)

/-- The splitting `𝔤 = 𝔪 ⊕ (𝔥 ⊕ 𝔮)`. -/
theorem isCompl_𝔪_sup : IsCompl D.𝔪 (D.𝔥 ⊔ D.𝔮) :=
  D.disjoint_𝔥_𝔪.symm.isCompl_sup_right_of_isCompl_sup_left
    (sup_comm D.𝔥 D.𝔪 ▸ D.𝔥_sup_𝔪 ▸ D.isCompl_𝔮)

/-- The sum map `𝔪 × 𝔮 → 𝔤`, `(m, q) ↦ m + q`, is injective, since `𝔪` and `𝔮` are
independent. -/
theorem injective_coprod_subtype_𝔪_𝔮 :
    Function.Injective (D.𝔪.subtype.coprod D.𝔮.subtype) :=
  Submodule.injective_coprod_subtype_of_disjoint
    (D.isCompl_𝔪_sup.disjoint.mono_right le_sup_right)

/-- The projection `𝔤 → 𝔪` along `𝔥 ⊕ 𝔮` maps the coadjoint stabilizer `𝔤_τ` onto `𝔪`. -/
theorem map_projectionOnto_lieAnnihilator_eq_top :
    (lieAnnihilator ℝ (GroupLieAlgebra I G) D.τ).toSubmodule.map
      (Submodule.projectionOnto _ _ D.isCompl_𝔪_sup) = ⊤ :=
  eq_top_iff.2 fun m _ ↦
    ⟨m, D.𝔪_le_lieAnnihilator m.property, Submodule.projectionOnto_apply_left _ m⟩

/-- The kernel of the projection `𝔤 → 𝔪` along `𝔥 ⊕ 𝔮` meets the coadjoint stabilizer `𝔤_τ`
in `𝔥`: `(𝔥 ⊕ 𝔪) ∩ (𝔥 ⊕ 𝔮) = 𝔥`. -/
theorem lieAnnihilator_inf_ker_projectionOnto :
    (lieAnnihilator ℝ (GroupLieAlgebra I G) D.τ).toSubmodule ⊓
      LinearMap.ker (Submodule.projectionOnto _ _ D.isCompl_𝔪_sup) = D.𝔥 := by
  rw [Submodule.ker_projectionOnto, ← D.𝔥_sup_𝔪, sup_inf_assoc_of_le _ le_sup_left,
    D.isCompl_𝔪_sup.inf_eq_bot, sup_bot_eq]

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

/-! ### The extensions by zero -/

/-- The extension by zero `𝔥* → 𝔤*` given by the splitting: `ι𝔥 f` is `f` on `𝔥` and vanishes on
`𝔪 ⊕ 𝔮`. -/
def ι𝔥 : Module.Dual ℝ D.𝔥 →ₗ[ℝ] Module.Dual ℝ (GroupLieAlgebra I G) :=
  (Submodule.projectionOnto _ _ D.isCompl_𝔥_sup).dualMap

theorem ι𝔥_def :
    D.ι𝔥 = (Submodule.projectionOnto _ _ D.isCompl_𝔥_sup).dualMap :=
  (rfl)

@[simp]
theorem ι𝔥_apply_coe (f : Module.Dual ℝ D.𝔥) (ξ : D.𝔥) : D.ι𝔥 f ξ = f ξ := by
  rw [ι𝔥_def, LinearMap.dualMap_apply, Submodule.projectionOnto_apply_left]

theorem ι𝔥_apply_of_mem_sup (f : Module.Dual ℝ D.𝔥) {ξ} (hξ : ξ ∈ D.𝔪 ⊔ D.𝔮) :
    D.ι𝔥 f ξ = 0 := by
  rw [ι𝔥_def, LinearMap.dualMap_apply,
    Submodule.projectionOnto_apply_of_mem_right _ hξ, map_zero]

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

theorem ι𝔪_apply_of_mem_sup (η : A) {ξ} (hξ : ξ ∈ D.𝔥 ⊔ D.𝔮) : D.ι𝔪 η ξ = 0 := by
  rw [ι𝔪_apply, Submodule.projectionOnto_apply_of_mem_right _ hξ, map_zero]

/-! ### The moment map, the covectors and the two-form -/

/-- The moment map `μ_V : V → 𝔥*` of the infinitesimal action `ρ` of `𝔥` on `(V, σ)`,
`μ_V v ξ = ½ σ (ρ ξ v, v)`. -/
def momentMap (v : V) : Module.Dual ℝ D.𝔥 :=
  D.σ.linearMomentMapComp D.ρ v

theorem momentMap_def (v : V) : D.momentMap v = D.σ.linearMomentMapComp D.ρ v :=
  (rfl)

@[simp]
theorem momentMap_apply (v : V) (ξ : D.𝔥) :
    D.momentMap v ξ = D.σ ((D.ρ ξ : Module.End ℝ V) v) v / 2 := by
  rw [momentMap_def, SymplecticForm.linearMomentMapComp_apply]

/-- The moment map `μ_V` vanishes at the origin of `V`. -/
@[simp]
theorem momentMap_zero : D.momentMap 0 = 0 := by
  rw [momentMap_def, SymplecticForm.linearMomentMapComp_zero]

/-- The covectors `ν (η, v) = τ + ι𝔪 η + ι𝔥 (μ_V v)` of the local model, on `A × V`. -/
def covector (p : A × V) : Module.Dual ℝ (GroupLieAlgebra I G) :=
  D.τ + D.ι𝔪 p.1 + D.ι𝔥 (D.momentMap p.2)

theorem covector_def (p : A × V) :
    D.covector p = D.τ + D.ι𝔪 p.1 + D.ι𝔥 (D.momentMap p.2) :=
  (rfl)

@[simp]
theorem covector_apply (η : A) (v : V) (ξ : GroupLieAlgebra I G) :
    D.covector (η, v) ξ = D.τ ξ + D.ι𝔪 η ξ + D.ι𝔥 (D.momentMap v) ξ := by
  rw [covector_def, LinearMap.add_apply, LinearMap.add_apply]

/-- At the origin of `A × V`, the covector of the local model is `τ`. -/
@[simp]
theorem covector_zero : D.covector 0 = D.τ := by
  ext ξ
  rw [Prod.zero_eq_mk, covector_apply, map_zero, momentMap_zero, map_zero,
    LinearMap.zero_apply, add_zero, add_zero]

/-- The covectors `ν` of the local model, read as continuous linear forms on `𝔤`, the form in which
Tau Ceti's `TauCeti.CotangentBundle.inducedForm` takes them. -/
def covectorCLM (p : A × V) : E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] E →L[ℝ] ℝ) (D.covector p)

theorem covectorCLM_def (p : A × V) :
    D.covectorCLM p =
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] E →L[ℝ] ℝ) (D.covector p) :=
  (rfl)

@[simp]
theorem covectorCLM_apply (p : A × V) (ξ : GroupLieAlgebra I G) :
    D.covectorCLM p ξ = D.covector p ξ :=
  (rfl)

@[simp]
theorem toLinearMap_covectorCLM (p : A × V) : (D.covectorCLM p : E →ₗ[ℝ] ℝ) = D.covector p :=
  (rfl)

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

/-- The identification `(η, v) ↦ (equivStrongDual𝔪 η, v)` of the fibre `A × V` of the local model
with Tau Ceti's fibre `StrongDual ℝ 𝔪 × V`. -/
def fiberEquivStrongDual𝔪 : (A × V) ≃L[ℝ] (StrongDual ℝ D.𝔪E × V) :=
  D.equivStrongDual𝔪.prodCongr (ContinuousLinearEquiv.refl ℝ V)

@[simp]
theorem fiberEquivStrongDual𝔪_apply (p : A × V) :
    D.fiberEquivStrongDual𝔪 p = (D.equivStrongDual𝔪 p.1, p.2) :=
  (rfl)

/-- The identification `A × V ≃ 𝔪* × V` is smooth. -/
theorem contDiff_fiberEquivStrongDual𝔪 : ContDiff ℝ ∞ D.fiberEquivStrongDual𝔪 :=
  -- Without the explicit spaces, elaboration fails to unify the normed topology of
  -- `StrongDual ℝ D.𝔪E` with the topology of continuous linear maps that the equivalence carries.
  ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := A × V) (F := StrongDual ℝ D.𝔪E × V)
    D.fiberEquivStrongDual𝔪

/-- The inverse `𝔪* × V ≃ A × V` of the identification is smooth. -/
theorem contDiff_fiberEquivStrongDual𝔪_symm : ContDiff ℝ ∞ D.fiberEquivStrongDual𝔪.symm :=
  -- The explicit spaces are needed for the same reason as in `contDiff_fiberEquivStrongDual𝔪`.
  ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := StrongDual ℝ D.𝔪E × V) (F := A × V)
    D.fiberEquivStrongDual𝔪.symm

/-- The identification `A × V ≃ 𝔪* × V` is smooth, as a map of manifolds. -/
theorem contMDiff_fiberEquivStrongDual𝔪 :
    ContMDiff 𝓘(ℝ, A × V) 𝓘(ℝ, StrongDual ℝ D.𝔪E × V) ∞ D.fiberEquivStrongDual𝔪 :=
  D.contDiff_fiberEquivStrongDual𝔪.contMDiff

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

/-- The moment map `μ_V` of the data, extended by zero to `𝔤*`, is the quadratic moment map
`TauCeti.SymplecticForm.linearActionMomentMap` of the action of `K` on `(V, σ)` composed with
`proj𝔨`. -/
theorem linearActionMomentMap_proj𝔨 (v : V) (ξ : GroupLieAlgebra I G) :
    letI := D.repDistribMulAction
    haveI := D.smulCommClass_repDistribMulAction
    haveI := D.contMDiffSMul_repDistribMulAction
    SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K D.σ v (D.proj𝔨 ξ) =
      D.ι𝔥 (D.momentMap v) ξ := by
  let := D.repDistribMulAction
  have := D.smulCommClass_repDistribMulAction
  have := D.contMDiffSMul_repDistribMulAction
  have hξ : (⟨_, D.groupLieAlgebraMap_subtype_mem_𝔥 (D.proj𝔨 ξ)⟩ : D.𝔥) =
      Submodule.projectionOnto _ _ D.isCompl_𝔥_sup ξ :=
    Subtype.ext (D.groupLieAlgebraMap_subtype_proj𝔨 ξ)
  rw [SymplecticForm.linearActionMomentMap_apply, fundamentalLinearMap_apply,
    mvfderiv_apply_eq_mfderiv_apply, ι𝔥_def, LinearMap.dualMap_apply, momentMap_apply, ← hξ,
    ← mfderiv_rep_apply]
  -- `k • v` is `rep k v` for the action `repDistribMulAction`, by definition.
  rfl

/-- The covectors of the local model, read as continuous linear forms, are Tau Ceti's
`TauCeti.CotangentBundle.localModelMap` of `σ`, `τ`, `proj𝔪` and `proj𝔨`, read on `A × V`
through `fiberEquivStrongDual𝔪`. -/
theorem covectorCLM_eq_localModelMap (p : A × V) :
    letI := D.repDistribMulAction
    haveI := D.smulCommClass_repDistribMulAction
    haveI := D.contMDiffSMul_repDistribMulAction
    D.covectorCLM p = localModelMap D.σ
      ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ) D.proj𝔪 D.proj𝔨
      (D.fiberEquivStrongDual𝔪 p) := by
  let := D.repDistribMulAction
  have := D.smulCommClass_repDistribMulAction
  have := D.contMDiffSMul_repDistribMulAction
  obtain ⟨η, v⟩ := p
  rw [fiberEquivStrongDual𝔪_apply]
  refine ContinuousLinearMap.ext fun ξ ↦
    (D.covectorCLM_apply _ ξ).trans ((D.covector_apply η v ξ).trans
    (.trans ?_ (localModelMap_apply _ _ _ _ _ ξ).symm))
  -- `τ`, read as a continuous linear form, takes the values of `τ`.
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (D.equivStrongDual𝔪_apply_proj𝔪 η ξ).symm)
    (D.linearActionMomentMap_proj𝔨 v ξ).symm

/-- The covectors of the local model, read as continuous linear forms on `𝔤`, form a smooth map
on `A × V`. -/
theorem contMDiff_covectorCLM : ContMDiff 𝓘(ℝ, A × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ D.covectorCLM := by
  let := D.repDistribMulAction
  have := D.smulCommClass_repDistribMulAction
  have := D.contMDiffSMul_repDistribMulAction
  exact ((contDiff_localModelMap D.σ
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ) D.proj𝔪
      D.proj𝔨).contMDiff.comp D.contMDiff_fiberEquivStrongDual𝔪).congr
    D.covectorCLM_eq_localModelMap

/-- The components `p ↦ ν p ξ` of the covectors of the local model are smooth on `A × V`. -/
theorem contMDiff_covector_apply (ξ : GroupLieAlgebra I G) :
    ContMDiff 𝓘(ℝ, A × V) 𝓘(ℝ) ∞ fun p : A × V ↦ D.covector p ξ :=
  (D.contMDiff_covectorCLM.clm_apply contMDiff_const).congr fun p ↦ (D.covectorCLM_apply p ξ).symm

/-- The derivative of the component `p ↦ ν p ξ` of the covectors of the local model at `(η, v)`
sends `(a, b)` to `(ι𝔪 a + ι𝔥 (dμ_V(v) b)) ξ`, where `dμ_V(v) b = σ.linearMomentMapCompPolar ρ v b`
is the covector `ζ ↦ σ (ρ ζ v, b)` on `𝔥`. At the origin, Tau Ceti's
`TauCeti.CotangentBundle.fderiv_localModelMap_zero` gives it too; here the point is arbitrary. -/
theorem fderiv_covector_apply (ξ : GroupLieAlgebra I G) (η a : A) (v b : V) :
    fderiv ℝ (fun p : A × V ↦ D.covector p ξ) (η, v) (a, b) =
      (D.ι𝔪 a + D.ι𝔥 (D.σ.linearMomentMapCompPolar D.ρ v b)) ξ := by
  have hV : DifferentiableAt ℝ
      (fun x ↦ (Module.Dual.eval ℝ _ ξ ∘ₗ D.ι𝔥) (D.σ.linearMomentMapComp D.ρ x)) v :=
    (D.σ.contDiff_linearMomentMapComp D.ρ _).differentiable (by simp) v
  have h := ((hasFDerivAt_const (D.τ ξ) (η, v)).add
    ((LinearMap.toContinuousLinearMap (Module.Dual.eval ℝ _ ξ ∘ₗ D.ι𝔪)).hasFDerivAt.comp (η, v)
      hasFDerivAt_fst)).add (hV.hasFDerivAt.comp (η, v) hasFDerivAt_snd)
  have hfun : (fun p : A × V ↦ D.covector p ξ) = (fun _ ↦ D.τ ξ) +
      LinearMap.toContinuousLinearMap (Module.Dual.eval ℝ _ ξ ∘ₗ D.ι𝔪) ∘ Prod.fst +
      (fun x ↦ (Module.Dual.eval ℝ _ ξ ∘ₗ D.ι𝔥) (D.σ.linearMomentMapComp D.ρ x)) ∘ Prod.snd := by
    funext p
    simp [covector_def, momentMap_def]
  rw [hfun, h.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    D.σ.fderiv_apply_linearMomentMapComp D.ρ]
  simp

/-- The derivative at `(η, v)` of the covectors `p ↦ ν p` of the local model, as continuous linear
forms, sends `(a, b)` to the form `ι𝔪 a + ι𝔥 (dμ_V(v) b)` on `𝔤`, where
`dμ_V(v) b = σ.linearMomentMapCompPolar ρ v b`. -/
theorem fderiv_covectorCLM_apply (ξ : GroupLieAlgebra I G) (η a : A) (v b : V) :
    fderiv ℝ D.covectorCLM (η, v) (a, b) ξ =
      (D.ι𝔪 a + D.ι𝔥 (D.σ.linearMomentMapCompPolar D.ρ v b)) ξ := by
  have hc : DifferentiableAt ℝ D.covectorCLM (η, v) :=
    (contMDiff_iff_contDiff.1 D.contMDiff_covectorCLM).differentiable (by simp) _
  refine (fderiv_clm_apply_const_apply hc ξ (a, b)).symm.trans ?_
  simp_rw [covectorCLM_apply]
  exact D.fderiv_covector_apply ξ η a v b

/-- The two-form `-d⟨ν, θ⟩ + pr_V^* σ` of the local model on `G × (A × V)`: Tau Ceti's induced
form `TauCeti.CotangentBundle.inducedForm` of the covectors `ν`, read as continuous linear forms,
and of the pullback of `σ` along `pr_V : A × V → V`; here `θ` is the left-invariant Maurer–Cartan
form of `G`. -/
def form : SmoothForm (I.prod 𝓘(ℝ, A × V)) (G × (A × V)) ℝ 2 :=
  inducedForm I G (SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff D.σ.constSmooth)
    D.contMDiff_covectorCLM

theorem form_def :
    D.form = inducedForm I G (SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff D.σ.constSmooth)
      D.contMDiff_covectorCLM :=
  (rfl)

/-- The two-form of the local model on `G × (A × V)` is closed. -/
theorem isClosed_form : D.form.IsClosed := by
  rw [form_def]
  exact isClosed_inducedForm _ ((SymplecticForm.isClosed_constSmooth D.σ).mpullback _ _)

/-- The two-form of the local model on `G × (A × V)` is invariant under left translation
`(g, η, v) ↦ (k * g, η, v)` of the factor `G`. -/
@[simp]
theorem mpullback_mul_left_form (k : G) :
    SmoothForm.mpullback (Prod.map (k * ·) id) (contMDiff_mul_left.prodMap contMDiff_id) D.form =
      D.form := by
  rw [form_def, mpullback_prodMap_mul_left_inducedForm]

/-- On the slice `G × {p}`, the two-form of the local model is the left-invariant Kirillov form
of the covector `ν p`. -/
@[simp]
theorem mpullback_prodMk_form (p : A × V) :
    SmoothForm.mpullback (fun g : G ↦ (g, p)) (contMDiff_id.prodMk contMDiff_const) D.form =
      (D.covector p).leftInvariantKirillovForm := by
  rw [form_def, mpullback_prodMk_inducedForm, toLinearMap_covectorCLM]

/-- **The two-form of the local model on left-trivialized tangent vectors.** At `(g, η, v)`, with
`ν = D.covector (η, v)`, the form pairs the tangent vectors `(d(L_g) ξᵢ, aᵢ, bᵢ)` to
`ν ⁅ξ₁, ξ₂⁆ - (ι𝔪 a₁ + ι𝔥 (dμ_V(v) b₁)) ξ₂ + (ι𝔪 a₂ + ι𝔥 (dμ_V(v) b₂)) ξ₁ + σ (b₁, b₂)`, where
`dμ_V(v) b = σ.linearMomentMapCompPolar ρ v b` is the covector `ζ ↦ σ (ρ ζ v, b)` on `𝔥`. -/
theorem eval₂_form_of_tangentSpaceProdEquiv_eq {g : G} {η : A} {v : V}
    {u₁ u₂ : TangentSpace (I.prod 𝓘(ℝ, A × V)) (g, (η, v))} {ξ₁ ξ₂ : GroupLieAlgebra I G}
    {a₁ a₂ : A} {b₁ b₂ : V}
    (hu₁ : tangentSpaceProdEquiv (g, (η, v)) u₁ = (mulInvariantVectorField ξ₁ g, (a₁, b₁)))
    (hu₂ : tangentSpaceProdEquiv (g, (η, v)) u₂ = (mulInvariantVectorField ξ₂ g, (a₂, b₂))) :
    D.form.eval₂ (g, (η, v)) u₁ u₂ =
      D.covector (η, v) ⁅ξ₁, ξ₂⁆ -
        (D.ι𝔪 a₁ + D.ι𝔥 (D.σ.linearMomentMapCompPolar D.ρ v b₁)) ξ₂ +
        (D.ι𝔪 a₂ + D.ι𝔥 (D.σ.linearMomentMapCompPolar D.ρ v b₂)) ξ₁ + D.σ b₁ b₂ := by
  rw [form_def, eval₂_inducedForm_of_tangentSpaceProdEquiv_eq D.contMDiff_covectorCLM _ hu₁ hu₂,
    fderiv_covectorCLM_apply, fderiv_covectorCLM_apply, covectorCLM_apply,
    SymplecticForm.eval₂_mpullback_snd_constSmooth]

/-- The two-form of the local model at `(1, η, v)`: with `ν = D.covector (η, v)`, it pairs the
tangent vectors `(ξᵢ, aᵢ, bᵢ)` to
`ν ⁅ξ₁, ξ₂⁆ - (ι𝔪 a₁ + ι𝔥 (dμ_V(v) b₁)) ξ₂ + (ι𝔪 a₂ + ι𝔥 (dμ_V(v) b₂)) ξ₁ + σ (b₁, b₂)`. -/
theorem eval₂_form_one_of_tangentSpaceProdEquiv_eq {η : A} {v : V}
    {u₁ u₂ : TangentSpace (I.prod 𝓘(ℝ, A × V)) ((1 : G), (η, v))} {ξ₁ ξ₂ : GroupLieAlgebra I G}
    {a₁ a₂ : A} {b₁ b₂ : V}
    (hu₁ : tangentSpaceProdEquiv ((1 : G), (η, v)) u₁ = (ξ₁, (a₁, b₁)))
    (hu₂ : tangentSpaceProdEquiv ((1 : G), (η, v)) u₂ = (ξ₂, (a₂, b₂))) :
    D.form.eval₂ ((1 : G), (η, v)) u₁ u₂ =
      D.covector (η, v) ⁅ξ₁, ξ₂⁆ -
        (D.ι𝔪 a₁ + D.ι𝔥 (D.σ.linearMomentMapCompPolar D.ρ v b₁)) ξ₂ +
        (D.ι𝔪 a₂ + D.ι𝔥 (D.σ.linearMomentMapCompPolar D.ρ v b₂)) ξ₁ + D.σ b₁ b₂ :=
  D.eval₂_form_of_tangentSpaceProdEquiv_eq
    (hu₁.trans (by rw [mulInvariantVectorField_one]))
    (hu₂.trans (by rw [mulInvariantVectorField_one]))

end LocalModelData

/-! ### The data for the trivial subgroup -/

section Bot

variable [IsClosed ((⊥ : Subgroup G) : Set G)] [FiniteDimensional ℝ F]
  [ChartedSpace F (⊥ : Subgroup G)] [LieGroup 𝓘(ℝ, F) ∞ (⊥ : Subgroup G)]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ (⊥ : Subgroup G) G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The data of the local model for the trivial subgroup `⊥` of `G`, any covector `τ` and any
symplectic vector space `(V, σ)`: `𝔥 = 0`, `𝔪 = 𝔤_τ`, `𝔮` a complement of `𝔤_τ`, the trivial
representation on `V`, and `A = ℝ^(dim 𝔪)`. -/
def LocalModelData.ofBot (τ : Module.Dual ℝ (GroupLieAlgebra I G)) (σ : SymplecticForm V) :
    LocalModelData (I := I) (⊥ : Subgroup G) (F := F) V
      (Fin (Module.finrank ℝ (lieAnnihilator ℝ (GroupLieAlgebra I G) τ).toSubmodule) → ℝ) where
  τ := τ
  coadjointRepresentation_τ k := by
    rw [Subsingleton.elim k 1, OneMemClass.coe_one, map_one, one_apply_eq_self]
  𝔥 := ⊥
  range_groupLieAlgebraMap_subtype := by
    have h : ((⊥ : Subgroup G).subtype : (⊥ : Subgroup G) → G) = fun _ ↦ 1 :=
      funext fun k ↦ Subgroup.mem_bot.1 k.property
    rw [LinearMap.range_eq_bot]
    ext ξ
    rw [ContinuousLinearMap.coe_coe, MonoidHom.groupLieAlgebraMap_apply, h, mfderiv_const,
      zero_apply, LinearMap.zero_apply]
  𝔪 := (lieAnnihilator ℝ (GroupLieAlgebra I G) τ).toSubmodule
  𝔮 := (Submodule.exists_isCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) τ).toSubmodule).choose
  disjoint_𝔥_𝔪 := disjoint_bot_left
  𝔥_sup_𝔪 := bot_sup_eq _
  isCompl_𝔮 :=
    (Submodule.exists_isCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) τ).toSubmodule).choose_spec
  adjointRepresentation_mem_𝔪 k ξ hξ := by
    rwa [Subsingleton.elim k 1, OneMemClass.coe_one, map_one, one_apply_eq_self]
  adjointRepresentation_mem_𝔮 k ξ hξ := by
    rwa [Subsingleton.elim k 1, OneMemClass.coe_one, map_one, one_apply_eq_self]
  σ := σ
  rep := 1
  isSymplectomorphism_rep k := by
    rw [MonoidHom.one_apply, LinearEquiv.one_eq_refl]
    exact SymplecticForm.IsSymplectomorphism.refl σ
  contMDiff_rep := by
    simp only [MonoidHom.one_apply, one_apply_eq_self]
    exact contMDiff_snd
  ρ := 0
  mfderiv_rep_apply_of_mem ξ hξ v := by
    have h : (fun k : (⊥ : Subgroup G) ↦ (1 : (⊥ : Subgroup G) →* V ≃ₗ[ℝ] V) k v) =
        fun _ ↦ v :=
      funext fun _ ↦ by rw [MonoidHom.one_apply, one_apply_eq_self]
    rw [h, mfderiv_const]
    simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero]
    exact zero_apply (F := F →L[ℝ] V) ξ
  equivDual𝔪 := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, Subspace.dual_finrank_eq])

end Bot

end SymplecticGeometry
