/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.FDeriv.ContinuousLinearMap
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic

/-!
# Derivatives of vector- and operator-valued maps through their coordinates

Bounds on the real derivative and on the conjugate Wirtinger derivative `\bar∂` of a map whose
values are vectors of `EuclideanSpace ℂ ι`, linear operators on `EuclideanSpace 𝕜 ι`, or
pairs, by the same derivatives of its coordinates, its columns `y ↦ T y eₖ`, or its two
components. Together with the reverse bounds `EuclideanSpace.norm_fderiv_apply_le` and
`EuclideanSpace.norm_conjWirtingerDeriv_apply_le`, they reduce estimates for such maps to
estimates for scalar functions.

## Main results

* `ContinuousLinearMap.opNorm_le_sum_norm_apply_single`: a continuous semilinear map on
  `EuclideanSpace 𝕜 σ`, complex-antilinear ones included, has operator norm at most
  `∑ⱼ ‖L eⱼ‖`. The proof is that of Tau Ceti's
  `ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`, which states it for linear
  maps, for the standard basis.
* `EuclideanSpace.norm_conjWirtingerDeriv_le_sum_norm_conjWirtingerDeriv_apply`: for `F` into
  `EuclideanSpace ℂ ι`, `‖\bar∂F(x)‖ ≤ ∑ᵢ ‖\bar∂Fᵢ(x)‖`, the analogue of the bound
  `EuclideanSpace.norm_fderiv_le_sum_norm_fderiv_apply` on the real derivative.
* `EuclideanSpace.differentiableAt_clm_iff`: a map `T` into the `𝕜`-linear operators on
  `EuclideanSpace 𝕜 ι` is differentiable over `𝕜'` at `x` if and only if its columns
  `y ↦ T y eₖ` are. The proof writes `T y` as a sum of rank-one operators with Tau Ceti's
  `Module.Basis.sum_coord_smulRight`.
* `EuclideanSpace.norm_fderiv_clm_le_sum_norm_fderiv_apply_single`: `‖DT(x)‖` is at most the
  sum over `k` of the norms of the derivatives of the columns, by the library's
  `DifferentiableAt.fderiv_clm_apply_const_apply`.
* `TauCeti.conjWirtingerDeriv_clm_apply_const_apply`: for a map `T` into complex-linear maps,
  `\bar∂(y ↦ T y e)(x) v = \bar∂T(x) v e`.
* `EuclideanSpace.norm_conjWirtingerDeriv_clm_le_sum_norm_conjWirtingerDeriv_apply_single`: the
  same bound as above for `‖\bar∂T(x)‖`, for `T` into complex-linear operators.
* `TauCeti.norm_conjWirtingerDeriv_prodMk_le`: for a pair `y ↦ (F₁ y, F₂ y)`, `‖\bar∂(F₁, F₂)(x)‖`
  is at most the larger of `‖\bar∂F₁(x)‖` and `‖\bar∂F₂(x)‖`, by
  `TauCeti.conjWirtingerDeriv_prodMk_apply`, `\bar∂(F₁, F₂) v = (\bar∂F₁ v, \bar∂F₂ v)`. The
  library's `SymplecticGeometry.norm_fderiv_prodMk_le` is the same bound for the derivative,
  and Mathlib's `DifferentiableAt.prodMk` gives the differentiability of the pair.

For maps into `EuclideanSpace ℂ ι`, Mathlib's `differentiableAt_piLp` gives differentiability
from that of the coordinates.
-/

public section

open EuclideanSpace

section OpNorm

namespace ContinuousLinearMap

/-- A continuous semilinear map on `EuclideanSpace 𝕜 σ` has operator norm at most the sum of the
norms of its values on the standard basis vectors. This covers the complex-antilinear maps, for
which Tau Ceti's `ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis` does not
apply. -/
theorem opNorm_le_sum_norm_apply_single {𝕜 𝕜₂ σ G : Type*} [RCLike 𝕜] [NontriviallyNormedField 𝕜₂]
    [Fintype σ] [DecidableEq σ] [SeminormedAddCommGroup G] [NormedSpace 𝕜₂ G] {τ : 𝕜 →+* 𝕜₂}
    [RingHomIsometric τ] (L : EuclideanSpace 𝕜 σ →SL[τ] G) :
    ‖L‖ ≤ ∑ j, ‖L (EuclideanSpace.single j 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  -- Expand the argument in the standard basis and use semilinearity.
  conv_lhs => rw [← (EuclideanSpace.basisFun σ 𝕜).sum_repr v]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_smulₛₗ, norm_smul, RingHomIsometric.norm_map, mul_comm, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]
  gcongr
  exact PiLp.norm_apply_le v j

end ContinuousLinearMap

end OpNorm

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The conjugate Wirtinger derivative of a map into `EuclideanSpace ℂ ι` has norm at most the
sum of the norms of the conjugate Wirtinger derivatives of its coordinates. -/
theorem EuclideanSpace.norm_conjWirtingerDeriv_le_sum_norm_conjWirtingerDeriv_apply
    {F : V → EuclideanSpace ℂ ι} {x : V} :
    ‖TauCeti.conjWirtingerDeriv F x‖ ≤ ∑ i, ‖TauCeti.conjWirtingerDeriv (fun y ↦ F y i) x‖ := by
  by_cases hF : DifferentiableAt ℝ F x
  swap
  · rw [TauCeti.conjWirtingerDeriv_zero_of_not_differentiableAt hF, norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (PiLp.norm_le_sum_norm _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [TauCeti.conjWirtingerDeriv_euclidean_apply hF]
  exact ContinuousLinearMap.le_opNorm _ v

end Euclidean

section Operator

variable {𝕜' 𝕜 V W ι : Type*} [NontriviallyNormedField 𝕜'] [RCLike 𝕜] [NormedAlgebra 𝕜' 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜' V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedSpace 𝕜' W] [IsScalarTower 𝕜' 𝕜 W] [DecidableEq ι]
  {T : V → EuclideanSpace 𝕜 ι →L[𝕜] W} {x : V}

/-- A map into the `𝕜`-linear operators on `EuclideanSpace 𝕜 ι` is differentiable over `𝕜'` at
`x` if and only if each of its columns `y ↦ T y eₖ` is. -/
theorem EuclideanSpace.differentiableAt_clm_iff [Finite ι] :
    DifferentiableAt 𝕜' T x ↔
      ∀ k, DifferentiableAt 𝕜' (fun y ↦ T y (EuclideanSpace.single k (1 : 𝕜))) x := by
  have := Fintype.ofFinite ι
  refine ⟨fun hT k ↦ ?_, fun h ↦ ?_⟩
  · exact ((ContinuousLinearMap.apply 𝕜 W (EuclideanSpace.single k (1 : 𝕜))).restrictScalars
      𝕜').differentiableAt.comp x hT
  set b := (EuclideanSpace.basisFun ι 𝕜).toBasis
  have hb (k : ι) : b k = EuclideanSpace.single k 1 := by simp [b]
  have hT : T = fun y ↦ ∑ k, ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 _ W
      (LinearMap.toContinuousLinearMap (b.coord k)) (T y (EuclideanSpace.single k 1)) := by
    funext y
    simpa [hb] using (b.sum_coord_smulRight (T y)).symm
  rw [hT]
  exact DifferentiableAt.fun_sum fun k _ ↦ ((ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 _ W
    (LinearMap.toContinuousLinearMap (b.coord k))).restrictScalars 𝕜').differentiableAt.comp x
    (h k)

variable [Fintype ι]

/-- The derivative over `𝕜'` of a map `T` into the `𝕜`-linear operators on `EuclideanSpace 𝕜 ι`
has norm at most the sum of the norms of the derivatives of its columns `y ↦ T y eₖ`. -/
theorem EuclideanSpace.norm_fderiv_clm_le_sum_norm_fderiv_apply_single :
    ‖fderiv 𝕜' T x‖ ≤ ∑ k, ‖fderiv 𝕜' (fun y ↦ T y (EuclideanSpace.single k (1 : 𝕜))) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hT : DifferentiableAt 𝕜' T x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hT, _root_.zero_apply, norm_zero]
    positivity
  refine ((fderiv 𝕜' T x v).opNorm_le_sum_norm_apply_single).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← hT.fderiv_clm_apply_const_apply]
  exact ContinuousLinearMap.le_opNorm _ v

end Operator

section ConjWirtingerOperator

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {x : V}

/-- The conjugate Wirtinger derivative of `y ↦ T y e`, for a map `T` into complex-linear maps
that is real differentiable at `x`, is that of `T` applied to `e`. -/
theorem TauCeti.conjWirtingerDeriv_clm_apply_const_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : V → E →L[ℂ] W} (hT : DifferentiableAt ℝ T x) (e : E) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ T y e) x v = TauCeti.conjWirtingerDeriv T x v e := by
  have h := (ContinuousLinearMap.apply ℂ W e).conjWirtingerDeriv_comp_left hT
  simp only [ContinuousLinearMap.apply_apply] at h
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : V → EuclideanSpace ℂ ι →L[ℂ] W}

/-- The conjugate Wirtinger derivative of a map `T` into the complex-linear operators on
`EuclideanSpace ℂ ι` has norm at most the sum of the norms of the conjugate Wirtinger derivatives
of its columns `y ↦ T y eₖ`. -/
theorem EuclideanSpace.norm_conjWirtingerDeriv_clm_le_sum_norm_conjWirtingerDeriv_apply_single :
    ‖TauCeti.conjWirtingerDeriv T x‖ ≤
      ∑ k, ‖TauCeti.conjWirtingerDeriv (fun y ↦ T y (EuclideanSpace.single k (1 : ℂ))) x‖ := by
  by_cases hT : DifferentiableAt ℝ T x
  swap
  · rw [TauCeti.conjWirtingerDeriv_zero_of_not_differentiableAt hT, norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine ((TauCeti.conjWirtingerDeriv T x v).opNorm_le_sum_norm_apply_single).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← TauCeti.conjWirtingerDeriv_clm_apply_const_apply hT]
  exact ContinuousLinearMap.le_opNorm _ v

end ConjWirtingerOperator

section Prod

namespace TauCeti

variable {V W₁ W₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W₁]
  [NormedSpace ℂ W₁] [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] {F₁ : V → W₁} {F₂ : V → W₂}
  {x : V}

/-- The conjugate Wirtinger derivative of a pair `y ↦ (F₁ y, F₂ y)` of maps that are real
differentiable at `x` is, in each direction, the pair of their conjugate Wirtinger
derivatives. -/
theorem conjWirtingerDeriv_prodMk_apply (h₁ : DifferentiableAt ℝ F₁ x)
    (h₂ : DifferentiableAt ℝ F₂ x) (v : V) :
    conjWirtingerDeriv (fun y ↦ (F₁ y, F₂ y)) x v =
      (conjWirtingerDeriv F₁ x v, conjWirtingerDeriv F₂ x v) := by
  have hp := h₁.prodMk h₂
  have hfst := (ContinuousLinearMap.fst ℂ W₁ W₂).conjWirtingerDeriv_comp_left hp
  have hsnd := (ContinuousLinearMap.snd ℂ W₁ W₂).conjWirtingerDeriv_comp_left hp
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hfst hsnd
  rw [hfst, hsnd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

/-- The conjugate Wirtinger derivative of a pair `y ↦ (F₁ y, F₂ y)` has norm at most the larger
of the norms of the conjugate Wirtinger derivatives of `F₁` and `F₂`. -/
theorem norm_conjWirtingerDeriv_prodMk_le :
    ‖conjWirtingerDeriv (fun y ↦ (F₁ y, F₂ y)) x‖ ≤
      max ‖conjWirtingerDeriv F₁ x‖ ‖conjWirtingerDeriv F₂ x‖ := by
  by_cases h : DifferentiableAt ℝ F₁ x ∧ DifferentiableAt ℝ F₂ x
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [conjWirtingerDeriv_prodMk_apply h.1 h.2, Prod.norm_def,
      max_mul_of_nonneg _ _ (norm_nonneg v)]
    exact max_le_max (ContinuousLinearMap.le_opNorm _ v) (ContinuousLinearMap.le_opNorm _ v)
  · rw [conjWirtingerDeriv_zero_of_not_differentiableAt fun hp ↦ h ⟨hp.fst, hp.snd⟩, norm_zero]
    positivity

end TauCeti

end Prod

end
