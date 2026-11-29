/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic

/-!
# Derivatives of vector- and operator-valued maps through their coordinates

Bounds on the real derivative and on the conjugate Wirtinger derivative `\bar∂` of a map whose
values are vectors of `EuclideanSpace ℂ ι`, complex-linear operators on `EuclideanSpace ℂ ι`, or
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
* `ContinuousLinearMap.eq_sum_smulRight_apply_single`: an operator `T` on `EuclideanSpace 𝕜 ι`
  is the sum over `k` of the rank-one operators `v ↦ vₖ • T eₖ`.
* `DifferentiableAt.fderiv_real_clm_apply_const_apply`: for a map `T` into complex-linear
  operators, the real derivative of `y ↦ T y v` is `a ↦ DT(x) a v`.
* `EuclideanSpace.differentiableAt_clm_iff`: a map `T` into the complex-linear operators on
  `EuclideanSpace ℂ ι` is real differentiable at `x` if and only if its columns
  `y ↦ T y eₖ` are.
* `EuclideanSpace.norm_fderiv_clm_le_sum_norm_fderiv_apply_single` and
  `EuclideanSpace.norm_conjWirtingerDeriv_clm_le_sum_norm_conjWirtingerDeriv_apply_single`:
  `‖DT(x)‖` and `‖\bar∂T(x)‖` are at most the sums over `k` of the same norms of the columns.
* `norm_fderiv_prodMk_le` and `TauCeti.norm_conjWirtingerDeriv_prodMk_le`: for a pair
  `y ↦ (F₁ y, F₂ y)`, the two norms are at most the maxima of those of `F₁` and `F₂`, by
  Mathlib's `DifferentiableAt.fderiv_prodMk` and `ContinuousLinearMap.opNorm_prod`, and by
  `TauCeti.conjWirtingerDeriv_prodMk_apply`, `\bar∂(F₁, F₂) v = (\bar∂F₁ v, \bar∂F₂ v)`.
  Mathlib's `DifferentiableAt.prodMk` gives the differentiability of the pair.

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

/-- An operator `T` on `EuclideanSpace 𝕜 ι` is the sum over `k` of the rank-one operators
`v ↦ vₖ • T eₖ`. -/
theorem eq_sum_smulRight_apply_single {𝕜 ι W : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (T : EuclideanSpace 𝕜 ι →L[𝕜] W) :
    T = ∑ k, (EuclideanSpace.proj k).smulRight (T (EuclideanSpace.single k 1)) := by
  ext v
  conv_lhs => rw [← (EuclideanSpace.basisFun ι 𝕜).sum_repr v]
  simp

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

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq ι]
  {T : V → EuclideanSpace ℂ ι →L[ℂ] W} {x : V}

/-- The real derivative of the column `y ↦ T y v` of a map `T` into the complex-linear operators
is the derivative of `T` evaluated at `v`. -/
theorem DifferentiableAt.fderiv_real_clm_apply_const_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {T : V → E →L[ℂ] W}
    (hT : DifferentiableAt ℝ T x) (v : E) (a : V) :
    fderiv ℝ (fun y ↦ T y v) x a = fderiv ℝ T x a v := by
  have h := ((ContinuousLinearMap.apply ℂ W v).restrictScalars ℝ).fderiv_comp_left hT
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply] at h
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply]

omit [Fintype ι] in
/-- A map into the complex-linear operators on `EuclideanSpace ℂ ι` is real differentiable at `x`
if and only if each of its columns `y ↦ T y eₖ` is. -/
theorem EuclideanSpace.differentiableAt_clm_iff [Finite ι] :
    DifferentiableAt ℝ T x ↔
      ∀ k, DifferentiableAt ℝ (fun y ↦ T y (EuclideanSpace.single k (1 : ℂ))) x := by
  have := Fintype.ofFinite ι
  refine ⟨fun hT k ↦ ?_, fun h ↦ ?_⟩
  · exact ((ContinuousLinearMap.apply ℂ W (EuclideanSpace.single k (1 : ℂ))).restrictScalars
      ℝ).differentiableAt.comp x hT
  have hT : T = fun y ↦ ∑ k, ContinuousLinearMap.smulRightL ℂ ℂ ℂ _ W (EuclideanSpace.proj k)
      (T y (EuclideanSpace.single k 1)) := by
    funext y
    exact (T y).eq_sum_smulRight_apply_single
  rw [hT]
  exact DifferentiableAt.fun_sum fun k _ ↦ ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ _ W
    (EuclideanSpace.proj k)).restrictScalars ℝ).differentiableAt.comp x (h k)

/-- The real derivative of a map `T` into the complex-linear operators on `EuclideanSpace ℂ ι`
has norm at most the sum of the norms of the real derivatives of its columns `y ↦ T y eₖ`. -/
theorem EuclideanSpace.norm_fderiv_clm_le_sum_norm_fderiv_apply_single :
    ‖fderiv ℝ T x‖ ≤ ∑ k, ‖fderiv ℝ (fun y ↦ T y (EuclideanSpace.single k (1 : ℂ))) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hT : DifferentiableAt ℝ T x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hT, _root_.zero_apply, norm_zero]
    positivity
  refine ((fderiv ℝ T x v).opNorm_le_sum_norm_apply_single).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← hT.fderiv_real_clm_apply_const_apply]
  exact ContinuousLinearMap.le_opNorm _ v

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
  have h :=
    (ContinuousLinearMap.apply ℂ W (single k (1 : ℂ))).conjWirtingerDeriv_comp_left hT
  simp only [ContinuousLinearMap.apply_apply] at h
  refine (le_of_eq ?_).trans ((TauCeti.conjWirtingerDeriv
    (fun y ↦ T y (EuclideanSpace.single k 1)) x).le_opNorm v)
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

end Euclidean

section Prod

/-- The derivative of a pair `y ↦ (F₁ y, F₂ y)` has norm at most the larger of the norms of the
derivatives of `F₁` and `F₂`. -/
theorem norm_fderiv_prodMk_le {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {F₁ : E → F} {F₂ : E → G} {x : E} :
    ‖fderiv 𝕜 (fun y ↦ (F₁ y, F₂ y)) x‖ ≤ max ‖fderiv 𝕜 F₁ x‖ ‖fderiv 𝕜 F₂ x‖ := by
  by_cases h : DifferentiableAt 𝕜 F₁ x ∧ DifferentiableAt 𝕜 F₂ x
  · rw [h.1.fderiv_prodMk h.2, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  · rw [fderiv_zero_of_not_differentiableAt fun hp ↦ h ⟨hp.fst, hp.snd⟩, norm_zero]
    positivity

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
