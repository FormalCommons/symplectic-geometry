/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic

/-!
# Conjugate Wirtinger derivatives of vector- and operator-valued maps through coordinates

Bounds on the conjugate Wirtinger derivative `\bar∂` of a map whose values are vectors of
`EuclideanSpace ℂ ι`, complex-linear operators on `EuclideanSpace ℂ ι`, or pairs, by the
conjugate Wirtinger derivatives of its coordinates, its columns `y ↦ T y eₖ`, or its two
components. Together with the reverse bound `EuclideanSpace.norm_conjWirtingerDeriv_apply_le`,
they reduce estimates for such maps to estimates for scalar functions. The same bounds for the
real derivative of vector- and operator-valued maps are
`EuclideanSpace.norm_fderiv_le_sum_norm_fderiv_apply` and
`EuclideanSpace.norm_fderiv_clm_le_sum_norm_fderiv_apply_single`, in
`SymplecticGeometry/Analysis/InnerProductSpace/PiL2.lean`.

## Main results

* `EuclideanSpace.norm_conjWirtingerDeriv_le_sum_norm_conjWirtingerDeriv_apply`: for `F` into
  `EuclideanSpace ℂ ι`, `‖\bar∂F(x)‖ ≤ ∑ᵢ ‖\bar∂Fᵢ(x)‖`, the analogue of the bound
  `EuclideanSpace.norm_fderiv_le_sum_norm_fderiv_apply` on the real derivative.
* `TauCeti.conjWirtingerDeriv_clm_apply_const_apply`: for a map `T` into complex-linear maps,
  `\bar∂(y ↦ T y e)(x) v = \bar∂T(x) v e`.
* `TauCeti.conjWirtingerDeriv_clm_apply_apply`: the Leibniz rule
  `\bar∂(y ↦ T y (u y))(x) v = T x (\bar∂u(x) v) + \bar∂T(x) v (u x)`, of which the previous
  result is the case of a constant `u`.
* `EuclideanSpace.norm_conjWirtingerDeriv_clm_le_sum_norm_conjWirtingerDeriv_apply_single`: the
  bound `‖\bar∂T(x)‖ ≤ ∑ₖ ‖\bar∂(y ↦ T y eₖ)(x)‖`, for `T` into complex-linear operators.
* `TauCeti.norm_conjWirtingerDeriv_prodMk_le`: for a pair `y ↦ (F₁ y, F₂ y)`, `‖\bar∂(F₁, F₂)(x)‖`
  is at most the larger of `‖\bar∂F₁(x)‖` and `‖\bar∂F₂(x)‖`, by
  `TauCeti.conjWirtingerDeriv_prodMk_apply`, `\bar∂(F₁, F₂) v = (\bar∂F₁ v, \bar∂F₂ v)`. The
  library's `norm_fderiv_prodMk_le` is the same bound for the derivative,
  and Mathlib's `DifferentiableAt.prodMk` gives the differentiability of the pair.
* `EuclideanSpace.norm_conjWirtingerDeriv_clm_prod_le`: for `T` into the operators from
  `EuclideanSpace ℂ ι` to pairs of a vector and an endomorphism of `EuclideanSpace ℂ σ`, a bound
  on `‖\bar∂T(x)‖` from bounds on the conjugate Wirtinger derivatives of the coordinates and the
  matrix entries of its columns, by the bounds above. Its analogue for the real derivative is
  `EuclideanSpace.norm_fderiv_clm_prod_apply_le`.

For maps into `EuclideanSpace ℂ ι`, Mathlib's `differentiableAt_piLp` gives differentiability
from that of the coordinates.
-/

public section

open EuclideanSpace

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

/-- **The Leibniz rule for the conjugate Wirtinger derivative** of `y ↦ T y (u y)`, for a map `T`
into complex-linear maps and a map `u`, both real differentiable at `x`:
`\bar∂(T u)(x) v = T x (\bar∂u(x) v) + \bar∂T(x) v (u x)`. -/
theorem TauCeti.conjWirtingerDeriv_clm_apply_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : V → E →L[ℂ] W} {u : V → E} (hT : DifferentiableAt ℝ T x)
    (hu : DifferentiableAt ℝ u x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ T y (u y)) x v =
      T x (TauCeti.conjWirtingerDeriv u x v) + TauCeti.conjWirtingerDeriv T x v (u x) := by
  -- the real derivative of `y ↦ T y (u y)` sees `T y` as a real-linear map
  set R := ContinuousLinearMap.restrictScalarsL ℂ E W ℝ ℝ
  have hR : DifferentiableAt ℝ (fun y ↦ R (T y)) x := R.differentiableAt.comp x hT
  have hRf : fderiv ℝ (fun y ↦ R (T y)) x = R ∘L fderiv ℝ T x := R.fderiv_comp_left hT
  rw [show (fun y ↦ T y (u y)) = fun y ↦ R (T y) (u y) from rfl,
    TauCeti.conjWirtingerDeriv_apply, fderiv_clm_apply hR hu, hRf,
    TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
  simp only [ContinuousLinearMap.coe_restrict_scalarsL', add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply, smul_add, map_add,
    map_smul, smul_apply, R]
  abel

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

section ClmProd

variable {V ι σ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ]
  {T : V → EuclideanSpace ℂ ι →L[ℂ]
    EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ)} {x : V}

/-- Let `T` map into the operators from `EuclideanSpace ℂ ι` to pairs of a vector and an
endomorphism of `EuclideanSpace ℂ σ`. If, for each basis vector `eₖ`, the conjugate Wirtinger
derivatives at `x` of the coordinates `y ↦ (T y eₖ).1 i` and of the matrix entries
`y ↦ (T y eₖ).2 eⱼ i` have norm at most `c`, then
`‖\bar∂T(x)‖ ≤ card ι * ((card σ + card σ * card σ) * c)`. -/
theorem EuclideanSpace.norm_conjWirtingerDeriv_clm_prod_le {c : ℝ} (hc : 0 ≤ c)
    (h₁ : ∀ k i,
      ‖TauCeti.conjWirtingerDeriv (fun y ↦ (T y (EuclideanSpace.single k 1)).1 i) x‖ ≤ c)
    (h₂ : ∀ k i j, ‖TauCeti.conjWirtingerDeriv
      (fun y ↦ (T y (EuclideanSpace.single k 1)).2 (EuclideanSpace.single j 1) i) x‖ ≤ c) :
    ‖TauCeti.conjWirtingerDeriv T x‖ ≤
      Fintype.card ι * ((Fintype.card σ + Fintype.card σ * Fintype.card σ) * c) := by
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  refine (norm_conjWirtingerDeriv_clm_le_sum_norm_conjWirtingerDeriv_apply_single
    (T := T)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((Fintype.card σ + Fintype.card σ * Fintype.card σ) * c)
    fun k _ ↦ ?_).trans (by simp)
  refine TauCeti.norm_conjWirtingerDeriv_prodMk_le.trans (max_le ?_ ?_)
  · refine norm_conjWirtingerDeriv_le_sum_norm_conjWirtingerDeriv_apply.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h₁ k i).trans ?_
    simp only [nsmul_eq_mul, Finset.card_univ]
    nlinarith [mul_nonneg (mul_nonneg hn hn) hc]
  · refine norm_conjWirtingerDeriv_clm_le_sum_norm_conjWirtingerDeriv_apply_single.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card σ * c) fun j _ ↦ ?_).trans ?_
    · refine norm_conjWirtingerDeriv_le_sum_norm_conjWirtingerDeriv_apply.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h₂ k i j).trans (le_of_eq ?_)
      simp only [nsmul_eq_mul, Finset.card_univ]
    simp only [nsmul_eq_mul, Finset.card_univ]
    nlinarith [mul_nonneg hn hc]

end ClmProd

end
