/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contraction by a symmetric operator from a decay of its powers

For a symmetric operator `S` on an inner product space and a vector `w`, the sequence
`n ↦ ‖S ^ n w‖` is logarithmically convex: `‖S w‖ ^ 2 = re ⟪S ^ 2 w, w⟫ ≤ ‖S ^ 2 w‖ * ‖w‖`,
and the same holds for every power of `S`. Iterating along the powers `2 ^ k` gives
`‖S w‖ ^ 2 ^ k * ‖w‖ ≤ ‖S ^ 2 ^ k w‖ * ‖w‖ ^ 2 ^ k`. Hence a bound `‖S ^ n w‖ ≤ K * r ^ n * ‖w‖`
for every `n`, whatever the constant `K`, already gives `‖S w‖ ≤ r * ‖w‖`: the constant
disappears.

Applied to `S = exp A` for a symmetric `A`, this turns an exponential dichotomy of `A` with
constants `K` and rate `α`, given by a projection `P`, into a contraction by the factor
`Real.exp (-α)` of `exp A` on the range of `P` and of `exp (-A)` on its kernel, with constant
`1`. No spectral decomposition of `A` is needed, and `P` need not be an orthogonal projection.

## Main results

* `LinearMap.IsSymmetric.norm_apply_sq_le`: `‖S w‖ ^ 2 ≤ ‖S (S w)‖ * ‖w‖`.
* `LinearMap.IsSymmetric.norm_apply_pow_two_pow_mul_le`:
  `‖S w‖ ^ 2 ^ k * ‖w‖ ≤ ‖(S ^ 2 ^ k) w‖ * ‖w‖ ^ 2 ^ k`.
* `LinearMap.IsSymmetric.norm_apply_le_of_norm_pow_apply_le`: if `‖(S ^ n) w‖ ≤ K * r ^ n * ‖w‖`
  for every `n`, then `‖S w‖ ≤ r * ‖w‖`.
* `LinearMap.IsSymmetric.norm_exp_apply_le_of_norm_exp_smul_apply_le`: the case `S = exp A`.
* `LinearMap.IsSymmetric.norm_exp_apply_projection_le` and
  `LinearMap.IsSymmetric.norm_exp_neg_apply_sub_projection_le`: for an exponential dichotomy of a
  symmetric `A` given by an idempotent `P`, `‖exp A (P v)‖ ≤ Real.exp (-α) * ‖P v‖` and
  `‖exp (-A) (v - P v)‖ ≤ Real.exp (-α) * ‖v - P v‖`.
* `ContinuousLinearMap.norm_linearEquiv_exp_apply_projection_le` and
  `ContinuousLinearMap.norm_linearEquiv_exp_neg_apply_sub_projection_le`: the same for an
  operator of a finite-dimensional normed space `E` that is symmetric for an inner product
  carried to `E` by a linear equivalence `L`, with the dichotomy for the norm of `E` and the
  contraction for the norm `‖L ·‖`.

## Implementation notes

The squaring step is the pointwise form of the argument of Mathlib's
`IsSelfAdjoint.norm_pow_two_pow`, which gives `‖a ^ 2 ^ n‖ = ‖a‖ ^ 2 ^ n` for a self-adjoint
element of a `C⋆`-ring. For an inner product carried by `L`, the operators are conjugated by `L`,
which commutes with the exponential (`NormedSpace.map_exp`) and changes the constant `K` only.
The first step is the total-map form of Tau Ceti's `LinearPMap.IsFormalAdjoint.norm_apply_sq_le`
for partial linear maps.
-/

public section

open NormedSpace Filter
open scoped InnerProductSpace Topology

namespace LinearMap.IsSymmetric

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {S : E →ₗ[𝕜] E}

/-- For a symmetric operator `S`, `‖S w‖ ^ 2 = re ⟪S (S w), w⟫ ≤ ‖S (S w)‖ * ‖w‖`. -/
theorem norm_apply_sq_le (hS : S.IsSymmetric) (w : E) : ‖S w‖ ^ 2 ≤ ‖S (S w)‖ * ‖w‖ := by
  rw [← @inner_self_eq_norm_sq 𝕜, ← hS]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- For a symmetric operator `S`, `‖S w‖ ^ 2 ^ k * ‖w‖ ≤ ‖(S ^ 2 ^ k) w‖ * ‖w‖ ^ 2 ^ k`: the
logarithmic convexity of `n ↦ ‖(S ^ n) w‖` along the powers of `2`. -/
theorem norm_apply_pow_two_pow_mul_le (hS : S.IsSymmetric) (w : E) (k : ℕ) :
    ‖S w‖ ^ 2 ^ k * ‖w‖ ≤ ‖(S ^ 2 ^ k) w‖ * ‖w‖ ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases (norm_nonneg w).eq_or_lt with hw | hw
    · rw [← hw, zero_pow (by positivity), mul_zero, mul_zero]
    have h2 := (hS.pow (2 ^ k)).norm_apply_sq_le w
    rw [← mul_apply_eq_comp, ← pow_add] at h2
    have hsq := pow_le_pow_left₀ (by positivity) ih 2
    rw [pow_succ, mul_two]
    refine le_of_mul_le_mul_right ?_ hw
    calc ‖S w‖ ^ (2 ^ k + 2 ^ k) * ‖w‖ * ‖w‖ = (‖S w‖ ^ 2 ^ k * ‖w‖) ^ 2 := by ring
      _ ≤ (‖(S ^ 2 ^ k) w‖ * ‖w‖ ^ 2 ^ k) ^ 2 := hsq
      _ = ‖(S ^ 2 ^ k) w‖ ^ 2 * ‖w‖ ^ (2 ^ k + 2 ^ k) := by ring
      _ ≤ ‖(S ^ (2 ^ k + 2 ^ k)) w‖ * ‖w‖ * ‖w‖ ^ (2 ^ k + 2 ^ k) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ‖(S ^ (2 ^ k + 2 ^ k)) w‖ * ‖w‖ ^ (2 ^ k + 2 ^ k) * ‖w‖ := by ring

/-- **A symmetric operator contracts a vector at the rate of the decay of its powers.** If `S` is
symmetric and `‖(S ^ n) w‖ ≤ K * r ^ n * ‖w‖` for every `n`, with `0 ≤ r`, then
`‖S w‖ ≤ r * ‖w‖`, whatever the constant `K`. -/
theorem norm_apply_le_of_norm_pow_apply_le (hS : S.IsSymmetric) {w : E} {K r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n : ℕ, ‖(S ^ n) w‖ ≤ K * r ^ n * ‖w‖) : ‖S w‖ ≤ r * ‖w‖ := by
  by_contra hlt
  push Not at hlt
  have hw : 0 < ‖w‖ := by
    refine (norm_nonneg w).lt_of_ne fun hw ↦ ?_
    rw [← hw, mul_zero, norm_eq_zero.mp hw.symm, map_zero, norm_zero] at hlt
    exact hlt.false
  have ha : 0 < ‖S w‖ := (by positivity : 0 ≤ r * ‖w‖).trans_lt hlt
  have hq0 : 0 ≤ r * ‖w‖ / ‖S w‖ := by positivity
  have hq1 : r * ‖w‖ / ‖S w‖ < 1 := (div_lt_one ha).mpr hlt
  -- Along the powers `N = 2 ^ k`, `‖S w‖ ^ N ≤ K * (r * ‖w‖) ^ N`.
  have hk (k : ℕ) : 1 ≤ K * (r * ‖w‖ / ‖S w‖) ^ 2 ^ k := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    refine le_of_mul_le_mul_right ?_ hw
    calc ‖S w‖ ^ 2 ^ k * ‖w‖ ≤ ‖(S ^ 2 ^ k) w‖ * ‖w‖ ^ 2 ^ k :=
          hS.norm_apply_pow_two_pow_mul_le w k
      _ ≤ K * r ^ 2 ^ k * ‖w‖ * ‖w‖ ^ 2 ^ k := mul_le_mul_of_nonneg_right (h _) (by positivity)
      _ = K * (r * ‖w‖) ^ 2 ^ k * ‖w‖ := by ring
  have hlim : Tendsto (fun k : ℕ ↦ K * (r * ‖w‖ / ‖S w‖) ^ 2 ^ k) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul K
  linarith [ge_of_tendsto' hlim hk]

end RCLike

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E}

/-- **The exponential of a symmetric operator contracts at the rate of its decay.** If `A` is
symmetric and `‖exp (n • A) w‖ ≤ K * Real.exp (-α * n) * ‖w‖` for every natural number `n`, then
`‖exp A w‖ ≤ Real.exp (-α) * ‖w‖`. -/
theorem norm_exp_apply_le_of_norm_exp_smul_apply_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    {K α : ℝ} {w : E} (h : ∀ n : ℕ, ‖exp ((n : ℝ) • A) w‖ ≤ K * Real.exp (-α * n) * ‖w‖) :
    ‖exp A w‖ ≤ Real.exp (-α) * ‖w‖ := by
  have hS : ((exp A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := hA.isSelfAdjoint.exp.isSymmetric
  refine hS.norm_apply_le_of_norm_pow_apply_le (K := K) (Real.exp_pos _).le fun n ↦ ?_
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  rw [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe, ← exp_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Real.exp_natCast_mul, mul_comm (n : ℝ)]
  exact h n

variable {P : E →L[ℝ] E} {K α : ℝ}

/-- **Contraction on the stable subspace of an exponential dichotomy.** Let `A` be symmetric and
`P` idempotent, with `‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖` for `t ≥ 0`. Then
`‖exp A (P v)‖ ≤ Real.exp (-α) * ‖P v‖` for every `v`: on the range of `P`, `exp A` is a
contraction by the factor `Real.exp (-α)`, which is below `1` when `0 < α`. -/
theorem norm_exp_apply_projection_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (hP : IsIdempotentElem P)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (v : E) : ‖exp A (P v)‖ ≤ Real.exp (-α) * ‖P v‖ :=
  hA.norm_exp_apply_le_of_norm_exp_smul_apply_le fun n ↦ by
    simpa only [← mul_apply_eq_comp, hP.eq] using hs n n.cast_nonneg (P v)

/-- **Contraction on the unstable subspace of an exponential dichotomy.** Let `A` be symmetric and
`P` idempotent, with `‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖` for `t ≤ 0`. Then
`‖exp (-A) (v - P v)‖ ≤ Real.exp (-α) * ‖v - P v‖` for every `v`: on the kernel of `P`,
`exp (-A)` is a contraction by the factor `Real.exp (-α)`, which is below `1` when `0 < α`. -/
theorem norm_exp_neg_apply_sub_projection_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hP : IsIdempotentElem P)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (v : E) : ‖exp (-A) (v - P v)‖ ≤ Real.exp (-α) * ‖v - P v‖ := by
  have hw : P (v - P v) = 0 := by
    rw [map_sub, ← mul_apply_eq_comp, hP.eq, sub_self]
  refine hA.isSelfAdjoint.neg.isSymmetric.norm_exp_apply_le_of_norm_exp_smul_apply_le (K := K)
    fun n ↦ ?_
  have h := hu (-n) (neg_nonpos.mpr n.cast_nonneg) (v - P v)
  rwa [hw, sub_zero, neg_smul, ← smul_neg, mul_neg, ← neg_mul] at h

end Real


end LinearMap.IsSymmetric

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E ≃ₗ[ℝ] F) {A P : E →L[ℝ] E} {K α : ℝ}

/-- **Contraction on the stable subspace for an inner product transported to `E`.** Let `L` be a
linear equivalence of a finite-dimensional normed space `E` with an inner product space `F`, and
let `A` be symmetric for the inner product `⟪L u, L v⟫` on `E`. If `P` is idempotent with
`‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖` for `t ≥ 0`, for the norm of `E`, then
`‖L (exp A (P v))‖ ≤ Real.exp (-α) * ‖L (P v)‖`: for the norm `‖L ·‖`, the bound at time `1`
holds with constant `1`. -/
theorem norm_linearEquiv_exp_apply_projection_le
    (hA : ∀ u v, ⟪L (A u), L v⟫_ℝ = ⟪L u, L (A v)⟫_ℝ) (hP : IsIdempotentElem P)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (v : E) : ‖L (exp A (P v))‖ ≤ Real.exp (-α) * ‖L (P v)‖ := by
  have := L.finiteDimensional
  let e := L.toContinuousLinearEquiv
  let c := e.conjContinuousAlgEquiv
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have hc (B : E →L[ℝ] E) (w : F) : c B w = L (B (L.symm w)) := by
    simp [c, e]
  have hexp (B : E →L[ℝ] E) : exp (c B) = c (exp B) := (map_exp c c.continuous B).symm
  have hcA : ((c A : F →L[ℝ] F) : F →ₗ[ℝ] F).IsSymmetric := fun x y ↦ by
    simpa only [coe_coe, hc, L.apply_symm_apply] using hA (L.symm x) (L.symm y)
  -- The bounds pass to the conjugates by `L`, with the constant `‖e‖ * max K 0 * ‖e.symm‖`.
  have hcs (t : ℝ) (ht : 0 ≤ t) (w : F) : ‖exp (t • c A) (c P w)‖ ≤
      ‖(e : E →L[ℝ] F)‖ * max K 0 * ‖(e.symm : F →L[ℝ] E)‖ * Real.exp (-α * t) * ‖w‖ := by
    rw [← map_smul, hexp, hc, hc P, L.symm_apply_apply]
    calc ‖L (exp (t • A) (P (L.symm w)))‖ = ‖e (exp (t • A) (P (e.symm w)))‖ := by simp [e]
      _ ≤ ‖(e : E →L[ℝ] F)‖ * ‖exp (t • A) (P (e.symm w))‖ := (e : E →L[ℝ] F).le_opNorm _
      _ ≤ ‖(e : E →L[ℝ] F)‖ *
          (max K 0 * Real.exp (-α * t) * (‖(e.symm : F →L[ℝ] E)‖ * ‖w‖)) := by
        gcongr
        refine (hs t ht _).trans ?_
        gcongr
        · exact le_max_left _ _
        · exact (e.symm : F →L[ℝ] E).le_opNorm w
      _ = _ := by ring
  simpa only [hexp, hc, L.symm_apply_apply] using
    hcA.norm_exp_apply_projection_le (hP.map c) hcs (L v)

/-- **Contraction on the unstable subspace for an inner product transported to `E`.** Let `L` be
a linear equivalence of a finite-dimensional normed space `E` with an inner product space `F`, and
let `A` be symmetric for the inner product `⟪L u, L v⟫` on `E`. If `P` is idempotent with
`‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖` for `t ≤ 0`, for the norm of `E`, then
`‖L (exp (-A) (v - P v))‖ ≤ Real.exp (-α) * ‖L (v - P v)‖`: for the norm `‖L ·‖`, the bound at
time `-1` holds with constant `1`. -/
theorem norm_linearEquiv_exp_neg_apply_sub_projection_le
    (hA : ∀ u v, ⟪L (A u), L v⟫_ℝ = ⟪L u, L (A v)⟫_ℝ) (hP : IsIdempotentElem P)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (v : E) : ‖L (exp (-A) (v - P v))‖ ≤ Real.exp (-α) * ‖L (v - P v)‖ := by
  -- This is the stable case for `-A` and the complementary projection `1 - P`.
  have hA' (u w : E) : ⟪L ((-A) u), L w⟫_ℝ = ⟪L u, L ((-A) w)⟫_ℝ := by
    simpa only [neg_apply, map_neg, inner_neg_left, inner_neg_right, neg_inj] using hA u w
  refine norm_linearEquiv_exp_apply_projection_le L hA' hP.one_sub (K := K) (fun t ht w ↦ ?_) v
  simpa only [smul_neg, ← neg_smul, sub_apply, one_apply_eq_self, neg_mul, mul_neg] using
    hu (-t) (neg_nonpos.mpr ht) w

end ContinuousLinearMap
