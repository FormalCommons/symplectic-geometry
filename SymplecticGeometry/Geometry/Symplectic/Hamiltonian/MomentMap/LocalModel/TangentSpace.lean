/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.Descent
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.LinearNormalForm
public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct.Tangent

/-!
# The tangent space of `G ×_K (A × V)` at `[1, 0]` and the linear normal form

Let `D : SymplecticGeometry.LocalModelData K V A` be the data of the local model, with descended
form `ω`, Tau Ceti's `TauCeti.CotangentBundle.balancedProductInducedForm`, on `Y = G ×_K (A × V)`
and projection `π : G × (A × V) → Y`. This file
identifies the tangent space of `Y` at `[1, 0]`, with `ω` and the action of `K`, with the linear
normal form model `(𝔪 × 𝔪*) × (𝔮 × V)` of Tau Ceti's `MomentMap/LinearNormalForm.lean`.

The identification `SymplecticGeometry.LocalModelData.linearModelEquiv` is Tau Ceti's
`TauCeti.BalancedProduct.tangentEquivOfIsCompl` at the fixed point `0` of `A × V`, for the sum map
`𝔪 × 𝔮 → 𝔤`, `(m, q) ↦ m + q`, which is injective and whose image is a complement of `𝔥`
(`SymplecticGeometry.LocalModelData.injective_coprod_subtype_𝔪_𝔮` and
`SymplecticGeometry.LocalModelData.isCompl_range_groupLieAlgebraMap_subtype_range_coprod`),
after the coordinates of the model are reordered as `(𝔪 × 𝔮) × (A × V)`. It sends `x` to
`dπ_(1, 0, 0) (linearModelMap x)`, with the tangent space of `G × (A × V)` at `(1, 0, 0)` read as
`𝔤 × A × V`; the file defines this reading of `dπ_(1, 0, 0)` once, as the linear map
`SymplecticGeometry.LocalModelData.mkTangentMap`. Its kernel is `𝔥 × 0`
(`SymplecticGeometry.LocalModelData.mem_ker_mfderiv_mk_one_zero_iff`) and it is onto, since `π`
is a submersion. The form `ω` at `[1, 0]` evaluates on images under `dπ` as `D.form` at
`(1, 0, 0)`, which on the range of `linearModelMap` is the model's form.
Finally, `k ∈ K` fixes `[1, 0]`, so `K` acts on the tangent space there by the differentials
of `y ↦ k • y`: Tau Ceti's `TauCeti.tangentRepresentationOfMemFixedPoints`, for the action of
`K` at its fixed point `[1, 0]`. Since `(k • ·) ∘ π = π ∘ c_k` with
`c_k (g, p) = (k g k⁻¹, k • p)`, it sends `dπ_(1, 0, 0) (ξ, p)` to `dπ_(1, 0, 0) (Ad_k ξ, k • p)`
(Tau Ceti's `TauCeti.BalancedProduct.mfderiv_smul_mfderiv_quotientMk_rightTranslation_one`, at
the fixed point `0`, on which `k` acts linearly). In the coordinates of `linearModelEquiv` this is
Tau Ceti's `TauCeti.BalancedProduct.mfderiv_smul_tangentEquivOfIsCompl`, with
`(m, q) ↦ (Ad_k m, Ad_k q)` as the lift of `Ad_k` along the sum map, so `linearModelEquiv` is
`K`-equivariant.

The file also splits the tangent space at `[1, 0]` into the directions `dπ_(1, 0, 0) (ξ, 0)`,
`ξ ∈ 𝔤`, tangent to the orbit of `[1, 0]`, and the fibre directions `dπ_(1, 0, 0) (0, p)`,
`p ∈ A × V`. The two kinds of direction span complementary subspaces, and `p ↦ dπ_(1, 0, 0) (0, p)`
is injective; both facts again come from the kernel and the surjectivity of `mkTangentMap`, composed
with `LinearMap.inl` and `LinearMap.inr`. The fibre map is `K`-equivariant because `d(k • ·)_[1, 0]`
sends `dπ_(1, 0, 0) (0, p)` to `dπ_(1, 0, 0) (0, k • p)`, as `Ad_k 0 = 0`.

## Main definitions

* `SymplecticGeometry.LocalModelData.mkTangentMap`: the linear map `y ↦ dπ_(1, 0, 0) y` from
  `𝔤 × (A × V)` to the tangent space of `G ×_K (A × V)` at `[1, 0]`.
* `SymplecticGeometry.LocalModelData.tangentRepresentationOneZero`: the representation
  `k ↦ d(k • ·)_[1, 0]` of `K` on the tangent space of `G ×_K (A × V)` at `[1, 0]`.
* `SymplecticGeometry.LocalModelData.linearModelEquiv`: the linear equivalence from the linear
  normal form model `(𝔪 × 𝔪*) × (𝔮 × V)` to the tangent space of `G ×_K (A × V)` at `[1, 0]`,
  built from Tau Ceti's `TauCeti.BalancedProduct.tangentEquivOfIsCompl`.
* `SymplecticGeometry.LocalModelData.fiberTangentMap`,
  `SymplecticGeometry.LocalModelData.orbitTangentMap`: the linear maps `p ↦ dπ_(1, 0, 0) (0, p)`
  and `ξ ↦ dπ_(1, 0, 0) (ξ, 0)` into the tangent space at `[1, 0]`.

## Main results

* `SymplecticGeometry.LocalModelData.ker_mkTangentMap`,
  `SymplecticGeometry.LocalModelData.surjective_mkTangentMap`: `mkTangentMap` has kernel `𝔥 × 0`
  and is onto.
* `SymplecticGeometry.LocalModelData.linearModelEquiv_apply`: `linearModelEquiv` sends `x` to
  `dπ_(1, 0, 0) (linearModelMap x)`.
* `SymplecticGeometry.LocalModelData.eval₂_balancedProductInducedForm_linearModelEquiv`: through
  `linearModelEquiv`, the descended form at `[1, 0]` is the form of the linear normal form model.
* `SymplecticGeometry.LocalModelData.tangentRepresentationOneZero_mkTangentMap`: `d(k • ·)_[1, 0]`
  sends `dπ_(1, 0, 0) (ξ, p)` to `dπ_(1, 0, 0) (Ad_k ξ, k • p)`.
* `SymplecticGeometry.LocalModelData.linearModelEquiv_linearModelRepresentation`:
  `linearModelEquiv` takes the representation of `K` on the model to
  `tangentRepresentationOneZero`.
* `SymplecticGeometry.LocalModelData.linearModelEquiv_mk_zero_mk_zero`: `linearModelEquiv` sends
  `((m, 0), (q, 0))` to `orbitTangentMap ξ = dπ_(1, 0, 0) (ξ, 0)` whenever `ξ - (m + q) ∈ 𝔥`.
* `SymplecticGeometry.LocalModelData.fiberTangentMap_smul`,
  `SymplecticGeometry.LocalModelData.injective_fiberTangentMap`,
  `SymplecticGeometry.LocalModelData.isCompl_range_orbitTangentMap_range_fiberTangentMap`: the
  fibre directions are `K`-equivariant, injective, and complementary to the orbit directions.
* `SymplecticGeometry.LocalModelData.map_fiberTangentMap_smul`,
  `SymplecticGeometry.LocalModelData.isCompl_range_range_comp_fiberTangentMap`: the same after a
  linear map `T` to a module `W`: equivariance when `T` takes `tangentRepresentationOneZero` to
  given endomorphisms of `W`, and the complement when `T` is an isomorphism.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985).
-/

public section

open TauCeti TauCeti.Lie TauCeti.Manifold TauCeti.CotangentBundle
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticGeometry

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace LocalModelData

variable {K : Subgroup G} [IsClosed (K : Set G)] [CompactSpace K] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (D : LocalModelData (I := I) K (F := F) V A)

/-- **The differential of the projection at `(1, 0, 0)`.** The linear map
`y ↦ dπ_(1, 0, 0) y` from `𝔤 × (A × V)`, read as the tangent space of `G × (A × V)` at
`(1, 0, 0)`, to the tangent space of `G ×_K (A × V)` at `[1, 0]`, where `π (g, p) = [g, p]`. -/
def mkTangentMap :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    (GroupLieAlgebra I G × (A × V)) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
        (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V))) :=
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  (mfderiv (I.prod 𝓘(ℝ, A × V)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
      (fun p : G × (A × V) ↦ BalancedProduct.mk K (K.toRightTranslation p.1) p.2)
      ((1 : G), ((0 : A), (0 : V)))).toLinearMap ∘ₗ
    (tangentSpaceProdEquiv ((1 : G), ((0 : A), (0 : V)))).symm.toLinearMap

theorem mkTangentMap_apply (y : GroupLieAlgebra I G × (A × V)) :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    D.mkTangentMap y =
      mfderiv (I.prod 𝓘(ℝ, A × V)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
        (fun p : G × (A × V) ↦ BalancedProduct.mk K (K.toRightTranslation p.1) p.2)
        ((1 : G), ((0 : A), (0 : V)))
        ((tangentSpaceProdEquiv ((1 : G), ((0 : A), (0 : V)))).symm y) :=
  (rfl)

/-- **The kernel of `dπ` at `(1, 0, 0)`.** The kernel of `mkTangentMap` is `𝔥 × 0`. -/
theorem ker_mkTangentMap : LinearMap.ker D.mkTangentMap = D.𝔥.prod ⊥ := by
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  ext y
  have hs : tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, A × V)) ((1 : G), ((0 : A), (0 : V)))
      ((tangentSpaceProdEquiv ((1 : G), ((0 : A), (0 : V)))).symm y) = y :=
    ContinuousLinearEquiv.apply_symm_apply _ y
  rw [LinearMap.mem_ker, mkTangentMap_apply, ← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker,
    D.mem_ker_mfderiv_mk_one_zero_iff, hs]
  -- `mem_ker_mfderiv_mk_one_zero_iff` states membership in `𝔥 × 0` read in the product of the
  -- tangent spaces of `G` and `A × V`, type synonyms of `𝔤` and `A × V`.
  exact Iff.rfl

/-- **`dπ` at `(1, 0, 0)` is onto.** `mkTangentMap` is surjective, since `π` is a
submersion. -/
theorem surjective_mkTangentMap : Function.Surjective D.mkTangentMap := by
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  exact ((BalancedProduct.isSubmersion_mk_toRightTranslation (K := K) (Z := A × V) (I := I)
    (IZ := 𝓘(ℝ, A × V)) (F := F)).surjective_mfderiv
    (x := ((1 : G), ((0 : A), (0 : V)))) (by simp)).comp
    (tangentSpaceProdEquiv ((1 : G), ((0 : A), (0 : V)))).symm.surjective

/-- **The linear normal form model is the tangent space at `[1, 0]`.** The linear equivalence
`((m, f), (q, b)) ↦ dπ_(1, 0, 0) (m + q, f, b)` from the linear normal form model
`(𝔪 × 𝔪*) × (𝔮 × V)` to the tangent space of `G ×_K (A × V)` at `[1, 0]`, where
`π (g, p) = [g, p]` and `f ∈ 𝔪*` is read in `A`. It is Tau Ceti's
`TauCeti.BalancedProduct.tangentEquivOfIsCompl` at the fixed point `0`, for the sum map
`𝔪 × 𝔮 → 𝔤`, after the coordinates are reordered to `(𝔪 × 𝔮) × (A × V)`. -/
def linearModelEquiv :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    ((D.𝔪 × Module.Dual ℝ D.𝔪) × (D.𝔮 × V)) ≃ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
        (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V))) :=
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  (LinearEquiv.prodProdProdComm ℝ D.𝔪 (Module.Dual ℝ D.𝔪) D.𝔮 V ≪≫ₗ
      (LinearEquiv.refl ℝ (D.𝔪 × D.𝔮)).prodCongr
        (D.equivDual𝔪.symm.prodCongr (LinearEquiv.refl ℝ V))) ≪≫ₗ
    BalancedProduct.tangentEquivOfIsCompl F (IZ := 𝓘(ℝ, A × V)) (z₀ := (0 : A × V))
      (fun k ↦ smul_zero k) D.injective_coprod_subtype_𝔪_𝔮
      D.isCompl_range_groupLieAlgebraMap_subtype_range_coprod

/-- `linearModelEquiv` sends `((m, f), (q, b))` to the image of `((m, q), (f, b))`, with `f` read
in `A`, under Tau Ceti's `TauCeti.BalancedProduct.tangentEquivOfIsCompl` for the sum map
`𝔪 × 𝔮 → 𝔤`. -/
theorem linearModelEquiv_eq_tangentEquivOfIsCompl (m : D.𝔪) (f : Module.Dual ℝ D.𝔪) (q : D.𝔮)
    (b : V) :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    D.linearModelEquiv ((m, f), (q, b)) =
      BalancedProduct.tangentEquivOfIsCompl F (IZ := 𝓘(ℝ, A × V)) (z₀ := (0 : A × V))
        (fun k ↦ smul_zero k) D.injective_coprod_subtype_𝔪_𝔮
        D.isCompl_range_groupLieAlgebraMap_subtype_range_coprod
        ((m, q), (D.equivDual𝔪.symm f, b)) :=
  (rfl)

/-- `linearModelEquiv` is `x ↦ dπ_(1, 0, 0) (linearModelMap x)`, where `π (g, p) = [g, p]`. -/
theorem linearModelEquiv_apply (x : (D.𝔪 × Module.Dual ℝ D.𝔪) × (D.𝔮 × V)) :
    D.linearModelEquiv x = D.mkTangentMap (D.linearModelMap x) := by
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  obtain ⟨⟨m, f⟩, q, b⟩ := x
  have hy := tangentSpaceProdEquiv_symm_apply (I := I) (J := 𝓘(ℝ, A × V))
    ((1 : G), ((0 : A), (0 : V))) (D.linearModelMap ((m, f), (q, b)))
  rw [linearModelEquiv_eq_tangentEquivOfIsCompl, BalancedProduct.tangentEquivOfIsCompl_apply,
    mkTangentMap_apply, BalancedProduct.mfderiv_mk_toRightTranslation, hy, linearModelMap_apply,
    LinearMap.coprod_apply, Submodule.subtype_apply, Submodule.subtype_apply]
  -- The two sides differ only in how `(m + q, f, b)` is typed: in the tangent space of
  -- `K.RightTranslation × (A × V)` at `(1, 0)`, or in `𝔤 × (A × V)`, and in writing the origin of
  -- `A × V` as `0` or as `(0, 0)`.
  rfl

/-- **The descended form at `[1, 0]` is the linear normal form.** Through `linearModelEquiv`, the
descended form `ω` of the local model at `[1, 0]` is the form of the linear normal form model
`(𝔪 × 𝔪*) × (𝔮 × V)`: the sum of the canonical form of `𝔪 × 𝔪*`, the Kirillov form of `τ` on
`𝔮` and `σ`. -/
theorem eval₂_balancedProductInducedForm_linearModelEquiv
    (x₁ x₂ : (D.𝔪 × Module.Dual ℝ D.𝔪) × (D.𝔮 × V)) :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := A × V) (I := I)
      (IZ := 𝓘(ℝ, A × V)) (F := F)
    SmoothBundleForm.eval₂
        (balancedProductInducedForm I G _ D.contMDiff_covectorCLM D.covectorCLM_smul
          D.mpullback_smul_mpullback_snd_constSmooth
          D.isMomentMap_mpullback_snd_constSmooth)
        (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V)))
        (D.linearModelEquiv x₁) (D.linearModelEquiv x₂) =
      (cotangentSymplecticForm.prod ((D.τ.kirillovSymplecticForm D.isCompl_𝔮).prod D.σ)) x₁ x₂ := by
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := A × V) (I := I)
    (IZ := 𝓘(ℝ, A × V)) (F := F)
  rw [linearModelEquiv_apply, linearModelEquiv_apply, mkTangentMap_apply, mkTangentMap_apply]
  exact (D.eval₂_balancedProductInducedForm_mfderiv_mk ((1 : G), ((0 : A), (0 : V))) _ _).trans
    (D.eval₂_form_one_zero_linearModelMap ((tangentSpaceProdEquiv _).apply_symm_apply _)
      ((tangentSpaceProdEquiv _).apply_symm_apply _))

/-- **The tangent representation of `K` at `[1, 0]`.** Each `k ∈ K` fixes `[1, 0]`, and acts on
the tangent space of `G ×_K (A × V)` at `[1, 0]` by the differential there of `y ↦ k • y`: Tau
Ceti's `TauCeti.tangentRepresentationOfMemFixedPoints` for the action of `K` at its fixed point
`[1, 0]`. -/
def tangentRepresentationOneZero :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    Representation ℝ K (TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
      (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V)))) :=
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := A × V) (I := I)
    (IZ := 𝓘(ℝ, A × V)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := A × V) (I := I)
    (IZ := 𝓘(ℝ, A × V)) (F := F)
  tangentRepresentationOfMemFixedPoints (G := K)
    (BalancedProduct.smul_mk_toRightTranslation_one (smul_zero (A := A × V))) fun k ↦
      ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) (k : G) _

theorem tangentRepresentationOneZero_apply (k : K)
    (u : letI := D.fiberDistribMulAction
      haveI := D.contMDiffSMul_fiberDistribMulAction
      letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
        (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V)))) :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    D.tangentRepresentationOneZero k u =
      mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
        (fun y : BalancedProduct K K.RightTranslation (A × V) ↦ (k : G) • y)
        (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V))) u := by
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  exact tangentRepresentationOfMemFixedPoints_apply _ _ _ u

/-- **The action of `K` at `[1, 0]`, read on `𝔤 × (A × V)`.** For `k ∈ K`, the tangent
representation of `k` at `[1, 0]`, the differential there of `y ↦ k • y`, sends `dπ_(1, 0, 0) y`
to `dπ_(1, 0, 0) (Ad_k y.1, k • y.2)`, where `π (g, p) = [g, p]`. The vector
`(Ad_k y.1, k • y.2)` is the image of `y` under the differential at `(1, 0, 0)` of
`c_k (g, p) = (k g k⁻¹, k • p)`, and `k • π = π ∘ c_k`. -/
theorem tangentRepresentationOneZero_mkTangentMap (k : K) (y : GroupLieAlgebra I G × (A × V)) :
    letI := D.fiberDistribMulAction
    D.tangentRepresentationOneZero k (D.mkTangentMap y) =
      D.mkTangentMap (adjointRepresentation ℝ I G k y.1, k • y.2) := by
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  -- This is Tau Ceti's isotropy action at `[1, z₀]`, for `z₀ = 0`, on which `k` acts linearly.
  rw [tangentRepresentationOneZero_apply, mkTangentMap_apply, mkTangentMap_apply,
    BalancedProduct.mfderiv_mk_toRightTranslation]
  refine (BalancedProduct.mfderiv_smul_mfderiv_quotientMk_rightTranslation_one (I := I)
    (IZ := 𝓘(ℝ, A × V)) (F := F) k (smul_zero (A := A × V) k) _).trans ?_
  rw [D.mfderiv_fiberDistribMulAction_const_smul, adjointRepresentation_apply]
  have hy := tangentSpaceProdEquiv_symm_apply (I := I) (J := 𝓘(ℝ, A × V))
    ((1 : G), ((0 : A), (0 : V))) y
  rw [hy]
  exact congrArg _ (tangentSpaceProdEquiv_symm_apply (I := I) (J := 𝓘(ℝ, A × V))
    ((1 : G), ((0 : A), (0 : V))) _).symm


/-- **`linearModelEquiv` is equivariant.** `linearModelEquiv` takes the action of `k ∈ K` on the
linear normal form model to the tangent representation of `K` at `[1, 0]`, the differential at
`[1, 0]` of `y ↦ k • y`. -/
theorem linearModelEquiv_linearModelRepresentation (k : K)
    (x : (D.𝔪 × Module.Dual ℝ D.𝔪) × (D.𝔮 × V)) :
    D.linearModelEquiv (D.linearModelRepresentation k x) =
      D.tangentRepresentationOneZero k (D.linearModelEquiv x) := by
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  obtain ⟨⟨m, f⟩, q, b⟩ := x
  -- Tau Ceti's isotropy action in the coordinates of `tangentEquivOfIsCompl`, with the lift
  -- `(m, q) ↦ (Ad_k m, Ad_k q)` of `Ad_k` along the sum map `𝔪 × 𝔮 → 𝔤`.
  rw [tangentRepresentationOneZero_apply, linearModelRepresentation_apply,
    linearModelEquiv_eq_tangentEquivOfIsCompl, linearModelEquiv_eq_tangentEquivOfIsCompl,
    BalancedProduct.mfderiv_smul_tangentEquivOfIsCompl (A := (D.adjoint𝔪 k).prodMap (D.adjoint𝔮 k))]
  · rw [LinearMap.prodMap_apply, mfderiv_fiberDistribMulAction_const_smul,
      fiberDistribMulAction_smul, repA_apply, LinearEquiv.apply_symm_apply, repV_apply]
  · rintro ⟨m', q'⟩
    rw [LinearMap.prodMap_apply, LinearMap.coprod_apply, LinearMap.coprod_apply, map_add,
      Submodule.subtype_apply, Submodule.subtype_apply, Submodule.subtype_apply,
      Submodule.subtype_apply, coe_adjoint𝔪_apply, coe_adjoint𝔮_apply, adjointRepresentation_apply,
      adjointRepresentation_apply]

/-! ### The fibre directions and the orbit directions at `[1, 0]` -/

/-- **The fibre directions at `[1, 0]`.** The linear map `p ↦ dπ_(1, 0, 0) (0, p)` from `A × V`
to the tangent space of `G ×_K (A × V)` at `[1, 0]`, where `π (g, p) = [g, p]`. -/
def fiberTangentMap :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    (A × V) →ₗ[ℝ] TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
      (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V))) :=
  D.mkTangentMap ∘ₗ LinearMap.inr ℝ (GroupLieAlgebra I G) (A × V)

theorem fiberTangentMap_def :
    D.fiberTangentMap = D.mkTangentMap ∘ₗ LinearMap.inr ℝ (GroupLieAlgebra I G) (A × V) :=
  (rfl)

theorem fiberTangentMap_apply (p : A × V) :
    D.fiberTangentMap p = D.mkTangentMap (0, p) :=
  (rfl)

/-- **The orbit directions at `[1, 0]`.** The linear map `ξ ↦ dπ_(1, 0, 0) (ξ, 0)` from `𝔤` to
the tangent space of `G ×_K (A × V)` at `[1, 0]`, where `π (g, p) = [g, p]`: the differential at
`1` of `g ↦ [g, 0] = g • [1, 0]`. -/
def orbitTangentMap :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    GroupLieAlgebra I G →ₗ[ℝ] TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
      (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V))) :=
  D.mkTangentMap ∘ₗ LinearMap.inl ℝ (GroupLieAlgebra I G) (A × V)

theorem orbitTangentMap_def :
    D.orbitTangentMap = D.mkTangentMap ∘ₗ LinearMap.inl ℝ (GroupLieAlgebra I G) (A × V) :=
  (rfl)

theorem orbitTangentMap_apply (ξ : GroupLieAlgebra I G) :
    D.orbitTangentMap ξ = D.mkTangentMap (ξ, 0) :=
  (rfl)

/-- **Directions of `𝔤` in the image of `linearModelEquiv`.** For `m ∈ 𝔪` and `q ∈ 𝔮`,
`linearModelEquiv ((m, 0), (q, 0))` is `orbitTangentMap ξ = dπ_(1, 0, 0) (ξ, 0)` for each `ξ ∈ 𝔤`
with `ξ - (m + q) ∈ 𝔥`, where `π (g, p) = [g, p]`. -/
theorem linearModelEquiv_mk_zero_mk_zero {ξ : GroupLieAlgebra I G} (m : D.𝔪) (q : D.𝔮)
    (hξ : ξ - (m + q) ∈ D.𝔥) :
    D.linearModelEquiv ((m, 0), (q, 0)) = D.orbitTangentMap ξ := by
  let := D.fiberDistribMulAction
  have := D.contMDiffSMul_fiberDistribMulAction
  let := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
  rw [linearModelEquiv_apply, orbitTangentMap_apply]
  -- The difference of the two directions is `(m + q - ξ, 0)`, in the kernel `𝔥 × 0` of `dπ`.
  refine (LinearMap.sub_mem_ker_iff (f := D.mkTangentMap)
    (x := D.linearModelMap ((m, 0), (q, 0))) (y := (ξ, 0))).1 ?_
  rw [ker_mkTangentMap, linearModelMap_apply, map_zero]
  exact ⟨(congrArg (· ∈ D.𝔥) (neg_sub ξ _)).mp (neg_mem hξ), sub_eq_zero.2 rfl⟩

/-- **The fibre directions are equivariant.** For `k ∈ K`, the tangent representation of `K` at
`[1, 0]`, the differential at `[1, 0]` of `y ↦ k • y`, sends `dπ_(1, 0, 0) (0, p)` to
`dπ_(1, 0, 0) (0, k • p)`. -/
theorem fiberTangentMap_smul (k : K) (p : A × V) :
    letI := D.fiberDistribMulAction
    D.fiberTangentMap (k • p) = D.tangentRepresentationOneZero k (D.fiberTangentMap p) := by
  let := D.fiberDistribMulAction
  rw [fiberTangentMap_apply, fiberTangentMap_apply, tangentRepresentationOneZero_mkTangentMap,
    map_zero]

/-- **The fibre directions are independent.** `p ↦ dπ_(1, 0, 0) (0, p)` is injective, since the
kernel of `dπ` at `(1, 0, 0)` is `𝔥 × 0`. -/
theorem injective_fiberTangentMap : Function.Injective D.fiberTangentMap := by
  rw [← LinearMap.ker_eq_bot, fiberTangentMap_def, LinearMap.ker_comp, ker_mkTangentMap,
    eq_bot_iff]
  exact fun p hp ↦ (Submodule.mem_prod.1 (Submodule.mem_comap.1 hp)).2

/-- **The fibre directions are a complement of the orbit directions.** In the tangent space of
`G ×_K (A × V)` at `[1, 0]`, the directions `dπ_(1, 0, 0) (ξ, 0)`, `ξ ∈ 𝔤`, and the directions
`dπ_(1, 0, 0) (0, p)`, `p ∈ A × V`, span complementary subspaces. -/
theorem isCompl_range_orbitTangentMap_range_fiberTangentMap :
    IsCompl (LinearMap.range D.orbitTangentMap) (LinearMap.range D.fiberTangentMap) := by
  -- The kernel `𝔥 × 0` of the surjective map `mkTangentMap` lies in `𝔤 × 0`.
  have hker : LinearMap.ker D.mkTangentMap ≤
      LinearMap.range (LinearMap.inl ℝ (GroupLieAlgebra I G) (A × V)) := by
    rw [ker_mkTangentMap, LinearMap.range_inl]
    exact fun y hy ↦ (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 hy).2
  have hc := LinearMap.isCompl_range_inl_inr (R := ℝ) (M := GroupLieAlgebra I G) (M₂ := A × V)
  rw [orbitTangentMap_def, fiberTangentMap_def, LinearMap.range_comp, LinearMap.range_comp]
  exact ⟨Submodule.disjoint_map_of_ker_le_left hc.disjoint hker,
    Submodule.codisjoint_map D.surjective_mkTangentMap hc.codisjoint⟩

/-- **Equivariance of the fibre directions, after a linear map.** Let `T` be a linear map from the
tangent space of `G ×_K (A × V)` at `[1, 0]` to a real module `W`, and for each `k ∈ K` let `R k`
be a linear endomorphism of `W`, such that `T` takes the tangent representation of `k` at
`[1, 0]` to `R k`. Then `T (dπ_(1, 0, 0) (0, k • p)) = R k (T (dπ_(1, 0, 0) (0, p)))`. -/
theorem map_fiberTangentMap_smul {W : Type*} [AddCommGroup W] [Module ℝ W] :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    ∀ (T : TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
        (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V))) →ₗ[ℝ] W)
      (R : K → W →ₗ[ℝ] W),
      (∀ (k : K) u, T (D.tangentRepresentationOneZero k u) = R k (T u)) →
      ∀ (k : K) (p : A × V), T (D.fiberTangentMap (k • p)) = R k (T (D.fiberTangentMap p)) := by
  intro T R hT k p
  rw [fiberTangentMap_smul, hT]

/-- **The fibre directions are a complement of the orbit directions, after a linear
isomorphism.** Let `T` be a linear isomorphism from the tangent space of `G ×_K (A × V)` at
`[1, 0]` to a real module `W`, and let `f : 𝔤 →ₗ[ℝ] W` be the composite of
`ξ ↦ dπ_(1, 0, 0) (ξ, 0)` with `T`. Then the range of `f` and the range of
`p ↦ T (dπ_(1, 0, 0) (0, p))` are complements in `W`. -/
theorem isCompl_range_range_comp_fiberTangentMap {W : Type*} [AddCommGroup W] [Module ℝ W] :
    letI := D.fiberDistribMulAction
    haveI := D.contMDiffSMul_fiberDistribMulAction
    letI := BalancedProduct.rightTranslationChartedSpace K (A × V) I 𝓘(ℝ, A × V) F
    ∀ (T : TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (A × V)))
        (BalancedProduct.mk K (K.toRightTranslation (1 : G)) ((0 : A), (0 : V))) ≃ₗ[ℝ] W)
      (f : GroupLieAlgebra I G →ₗ[ℝ] W),
      T.toLinearMap ∘ₗ D.orbitTangentMap = f →
      IsCompl (LinearMap.range f) (LinearMap.range (T.toLinearMap ∘ₗ D.fiberTangentMap)) := by
  intro T f hT
  rw [← hT, LinearMap.range_comp, LinearMap.range_comp]
  exact Submodule.isCompl_map T D.isCompl_range_orbitTangentMap_range_fiberTangentMap

end LocalModelData

end SymplecticGeometry

end
