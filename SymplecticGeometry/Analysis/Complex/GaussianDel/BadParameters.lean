/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The equations of bad parameters

For `w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)`, with linear coefficients `b = w ∘ .inl` and holomorphic
Hessian `A = quadraticPerturbationMatrix w`, this file writes out the map
`W_w = gaussianDel c (quadraticPerturbation w)` and its real derivative, whose values at a point
`z` are the two sides of the equations that make a parameter `w` bad at `z` in the local step of
Giroux's Lemma 14 [Giroux2017, Section B]. Both are complex linear in `w`. In `b`, the value
`W_w z` is the rank-one update `b ↦ b - c (∑ⱼ bⱼ zⱼ) z̄` of the identity, plus terms in `A`;
this map is invertible when `c ‖z‖ ^ 2 ≠ 1`, with an explicit inverse (the Sherman–Morrison
formula), so the first equation determines `b` from `A`.

## Main definitions

* `SymplecticGeometry.conjOuterUpdate a z`: the complex linear map `b ↦ b + a (∑ⱼ bⱼ zⱼ) z̄`
  of `EuclideanSpace ℂ σ`, that is the matrix `1 + a z̄ zᵀ`.

## Main results

* `SymplecticGeometry.gaussianDel_quadraticPerturbation_apply`:
  `W_w z i = bᵢ + ∑ⱼ Aᵢⱼ zⱼ - c z̄ᵢ Q_w(z)`, with `Q_w = quadraticPerturbation w`.
* `SymplecticGeometry.gaussianDel_quadraticPerturbation_apply_eq_conjOuterUpdate`: the same with
  the terms in `b` collected as `conjOuterUpdate (-c) z b`.
* `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_apply` and
  `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_apply_eq_add`: the real
  derivative `DW_w(z) v`, and its splitting into a part that is complex linear in `v` and the
  antilinear part `-c v̄ᵢ Q_w(z)`.
* `SymplecticGeometry.gaussianDel_quadraticPerturbation_add`, `…_smul`,
  `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_add`, `…_smul`: both are complex
  linear in `w`.
* `SymplecticGeometry.conjOuterUpdate_comp_conjOuterUpdate`: the composition law
  `(1 + a z̄ zᵀ) (1 + a' z̄ zᵀ) = 1 + (a + a' + a a' ‖z‖ ^ 2) z̄ zᵀ`.
* `SymplecticGeometry.conjOuterUpdate_comp_conjOuterUpdate_div` and
  `SymplecticGeometry.conjOuterUpdate_div_comp_conjOuterUpdate`: for `a ‖z‖ ^ 2 ≠ 1`, the inverse
  of `conjOuterUpdate (-a) z` is `conjOuterUpdate (a / (1 - a ‖z‖ ^ 2)) z`.
* `SymplecticGeometry.norm_conjOuterUpdate_div_apply_le` and
  `SymplecticGeometry.norm_conjOuterUpdate_div_apply_le_two_mul`: the inverse multiplies norms
  by at most `1 + ‖a‖ ‖z‖ ^ 2 / ‖1 - a ‖z‖ ^ 2‖`, and by at most `2` when `‖a‖ ‖z‖ ^ 2 ≤ 1 / 2`.

## Implementation notes

Mathlib's Woodbury identity `Matrix.add_mul_mul_inv_eq_sub` is stated for matrices and assumes
the invertibility of the matrices involved; the rank-one case here is checked directly from the
composition law, which needs no invertibility hypothesis.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### The rank-one update `1 + a z̄ zᵀ` -/

section ConjOuterUpdate

omit [DecidableEq σ]

/-- The complex linear map `b ↦ b + a (∑ⱼ bⱼ zⱼ) z̄` of `EuclideanSpace ℂ σ`, the rank-one update
`1 + a z̄ zᵀ` of the identity. For `a = -c` it is the part of `gaussianDel c` of a polynomial
`∑ⱼ bⱼ zⱼ + …` that comes from the linear coefficients `b`. -/
noncomputable def conjOuterUpdate (a : ℂ) (z : EuclideanSpace ℂ σ) :
    EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ :=
  LinearMap.toContinuousLinearMap
    { toFun b := WithLp.toLp 2 fun i ↦ b i + a * conj (z i) * ∑ j, b j * z j
      map_add' b b' := by
        ext i
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' r b := by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
        ring }

@[simp]
theorem conjOuterUpdate_apply (a : ℂ) (z b : EuclideanSpace ℂ σ) (i : σ) :
    conjOuterUpdate a z b i = b i + a * conj (z i) * ∑ j, b j * z j :=
  (rfl)

@[simp]
theorem conjOuterUpdate_zero_left (z : EuclideanSpace ℂ σ) :
    conjOuterUpdate 0 z = ContinuousLinearMap.id ℂ _ := by
  ext b i
  simp [conjOuterUpdate_apply]

/-- `∑ⱼ z̄ⱼ zⱼ = ‖z‖ ^ 2` on `EuclideanSpace ℂ σ`. -/
theorem _root_.EuclideanSpace.sum_conj_mul_self_eq_norm_sq (z : EuclideanSpace ℂ σ) :
    ∑ j, conj (z j) * z j = (‖z‖ ^ 2 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- The composition law of the rank-one updates:
`(1 + a z̄ zᵀ) (1 + a' z̄ zᵀ) = 1 + (a + a' + a a' ‖z‖ ^ 2) z̄ zᵀ`. -/
theorem conjOuterUpdate_comp_conjOuterUpdate (a a' : ℂ) (z : EuclideanSpace ℂ σ) :
    (conjOuterUpdate a z).comp (conjOuterUpdate a' z) =
      conjOuterUpdate (a + a' + a * a' * (‖z‖ ^ 2 : ℝ)) z := by
  ext b i
  simp only [ContinuousLinearMap.comp_apply, conjOuterUpdate_apply, add_mul,
    Finset.sum_add_distrib]
  have h : ∑ j, a' * conj (z j) * (∑ k, b k * z k) * z j =
      a' * (‖z‖ ^ 2 : ℝ) * ∑ k, b k * z k := by
    calc ∑ j, a' * conj (z j) * (∑ k, b k * z k) * z j =
          (∑ j, conj (z j) * z j) * (a' * ∑ k, b k * z k) := by
          rw [Finset.sum_mul]
          exact Fintype.sum_congr _ _ fun j ↦ by ring
      _ = _ := by rw [EuclideanSpace.sum_conj_mul_self_eq_norm_sq]; ring
  rw [h]
  ring

/-- Two rank-one updates `1 + a z̄ zᵀ` and `1 + a' z̄ zᵀ` along the same `z` commute. -/
theorem conjOuterUpdate_comp_comm (a a' : ℂ) (z : EuclideanSpace ℂ σ) :
    (conjOuterUpdate a z).comp (conjOuterUpdate a' z) =
      (conjOuterUpdate a' z).comp (conjOuterUpdate a z) := by
  rw [conjOuterUpdate_comp_conjOuterUpdate, conjOuterUpdate_comp_conjOuterUpdate]
  congr 1
  ring

/-- For `a ‖z‖ ^ 2 ≠ 1`, `conjOuterUpdate (a / (1 - a ‖z‖ ^ 2)) z` is a right inverse of
`conjOuterUpdate (-a) z` (the Sherman–Morrison formula). -/
theorem conjOuterUpdate_comp_conjOuterUpdate_div {a : ℂ} {z : EuclideanSpace ℂ σ}
    (h : a * (‖z‖ ^ 2 : ℝ) ≠ 1) :
    (conjOuterUpdate (-a) z).comp (conjOuterUpdate (a / (1 - a * (‖z‖ ^ 2 : ℝ))) z) =
      ContinuousLinearMap.id ℂ _ := by
  have h' : 1 - a * (‖z‖ ^ 2 : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h0 : -a + a / (1 - a * (‖z‖ ^ 2 : ℝ)) +
      -a * (a / (1 - a * (‖z‖ ^ 2 : ℝ))) * (‖z‖ ^ 2 : ℝ) = 0 := by
    field_simp
    ring
  rw [conjOuterUpdate_comp_conjOuterUpdate, h0, conjOuterUpdate_zero_left]

/-- For `a ‖z‖ ^ 2 ≠ 1`, `conjOuterUpdate (a / (1 - a ‖z‖ ^ 2)) z` is a left inverse of
`conjOuterUpdate (-a) z` (the Sherman–Morrison formula). -/
theorem conjOuterUpdate_div_comp_conjOuterUpdate {a : ℂ} {z : EuclideanSpace ℂ σ}
    (h : a * (‖z‖ ^ 2 : ℝ) ≠ 1) :
    (conjOuterUpdate (a / (1 - a * (‖z‖ ^ 2 : ℝ))) z).comp (conjOuterUpdate (-a) z) =
      ContinuousLinearMap.id ℂ _ := by
  rw [conjOuterUpdate_comp_comm, conjOuterUpdate_comp_conjOuterUpdate_div h]

/-- `‖(1 + a z̄ zᵀ) y‖ ≤ (1 + ‖a‖ ‖z‖ ^ 2) ‖y‖`. -/
theorem norm_conjOuterUpdate_apply_le (a : ℂ) (z y : EuclideanSpace ℂ σ) :
    ‖conjOuterUpdate a z y‖ ≤ (1 + ‖a‖ * ‖z‖ ^ 2) * ‖y‖ := by
  set zc : EuclideanSpace ℂ σ := WithLp.toLp 2 fun i ↦ conj (z i)
  have hzc : ‖zc‖ = ‖z‖ := by
    simp only [EuclideanSpace.norm_eq, zc, Complex.norm_conj]
  have hsum : ∑ j, y j * z j = inner ℂ zc y := by
    simp only [PiLp.inner_apply, zc, RCLike.inner_apply, Complex.conj_conj]
  have heq : conjOuterUpdate a z y = y + (a * ∑ j, y j * z j) • zc := by
    ext i
    simp only [conjOuterUpdate_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zc]
    ring
  rw [heq]
  calc ‖y + (a * ∑ j, y j * z j) • zc‖ ≤ ‖y‖ + ‖a‖ * (‖z‖ * ‖y‖) * ‖z‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, norm_mul, hsum, ← hzc]
        gcongr
        exact norm_inner_le_norm _ _
    _ = (1 + ‖a‖ * ‖z‖ ^ 2) * ‖y‖ := by ring

/-- The map `conjOuterUpdate (a / (1 - a ‖z‖ ^ 2)) z`, which is the inverse of
`conjOuterUpdate (-a) z` when `a ‖z‖ ^ 2 ≠ 1`, multiplies norms by at most
`1 + ‖a‖ ‖z‖ ^ 2 / ‖1 - a ‖z‖ ^ 2‖`. -/
theorem norm_conjOuterUpdate_div_apply_le (a : ℂ) (z y : EuclideanSpace ℂ σ) :
    ‖conjOuterUpdate (a / (1 - a * (‖z‖ ^ 2 : ℝ))) z y‖ ≤
      (1 + ‖a‖ * ‖z‖ ^ 2 / ‖1 - a * (‖z‖ ^ 2 : ℝ)‖) * ‖y‖ := by
  refine (norm_conjOuterUpdate_apply_le _ z y).trans_eq ?_
  rw [norm_div, div_mul_eq_mul_div]

/-- For `‖a‖ ‖z‖ ^ 2 ≤ 1 / 2`, the inverse `conjOuterUpdate (a / (1 - a ‖z‖ ^ 2)) z` of
`conjOuterUpdate (-a) z` multiplies norms by at most `2`. -/
theorem norm_conjOuterUpdate_div_apply_le_two_mul {a : ℂ} {z : EuclideanSpace ℂ σ}
    (h : ‖a‖ * ‖z‖ ^ 2 ≤ 1 / 2) (y : EuclideanSpace ℂ σ) :
    ‖conjOuterUpdate (a / (1 - a * (‖z‖ ^ 2 : ℝ))) z y‖ ≤ 2 * ‖y‖ := by
  have h1 : 1 / 2 ≤ ‖1 - a * (‖z‖ ^ 2 : ℝ)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a * (‖z‖ ^ 2 : ℝ))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith
  refine (norm_conjOuterUpdate_div_apply_le a z y).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
  have : ‖a‖ * ‖z‖ ^ 2 / ‖1 - a * (‖z‖ ^ 2 : ℝ)‖ ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

end ConjOuterUpdate

/-! ### The value of `gaussianDel` of a quadratic perturbation -/

/-- The value of `W_w = gaussianDel c (quadraticPerturbation w)`:
`W_w z i = w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ - c z̄ᵢ Q_w(z)`, with `A = quadraticPerturbationMatrix w` and
`Q_w = quadraticPerturbation w`. -/
theorem gaussianDel_quadraticPerturbation_apply (c : ℝ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) (i : σ) :
    gaussianDel c (quadraticPerturbation w) z i =
      w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j -
        c * conj (z i) * quadraticPerturbation w z := by
  rw [gaussianDel_apply, wirtingerDeriv_quadraticPerturbation_apply_single]

/-- The value of `W_w = gaussianDel c (quadraticPerturbation w)` with the terms in the linear
coefficients `b = w ∘ .inl` collected: `W_w z i` is the `i`-th component of
`conjOuterUpdate (-c) z b`, plus `∑ⱼ Aᵢⱼ zⱼ - c z̄ᵢ ½ ∑ⱼₖ Aⱼₖ zⱼ zₖ`, with
`A = quadraticPerturbationMatrix w`. -/
theorem gaussianDel_quadraticPerturbation_apply_eq_conjOuterUpdate (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) (i : σ) :
    gaussianDel c (quadraticPerturbation w) z i =
      conjOuterUpdate (-c) z (WithLp.toLp 2 fun j ↦ w (.inl j)) i +
        (∑ j, quadraticPerturbationMatrix w i j * z j - c * conj (z i) *
          (2⁻¹ * ∑ j, ∑ k, quadraticPerturbationMatrix w j k * z j * z k)) := by
  rw [gaussianDel_quadraticPerturbation_apply,
    quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix, conjOuterUpdate_apply]
  ring

/-! ### The real derivative of `gaussianDel` of a quadratic perturbation -/

/-- The real derivative of `W_w = gaussianDel c (quadraticPerturbation w)`:
`DW_w(z) v i = ∑ⱼ Aᵢⱼ vⱼ - c (v̄ᵢ Q_w(z) + z̄ᵢ ∑ⱼ (w (.inl j) + ∑ₗ Aⱼₗ zₗ) vⱼ)`, with
`A = quadraticPerturbationMatrix w` and `Q_w = quadraticPerturbation w`. -/
theorem fderiv_gaussianDel_quadraticPerturbation_apply (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z v : EuclideanSpace ℂ σ) (i : σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z v i =
      ∑ j, quadraticPerturbationMatrix w i j * v j -
        c * (conj (v i) * quadraticPerturbation w z + conj (z i) *
          ∑ j, (w (.inl j) + ∑ l, quadraticPerturbationMatrix w j l * z l) * v j) := by
  rw [fderiv_gaussianDel_apply c
    ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt,
    wirtingerDeriv_quadraticPerturbation_apply_single_eq,
    ((hasFDerivAt_quadraticPerturbation w z).restrictScalars ℝ).fderiv]
  have hL : HasFDerivAt (fun y : EuclideanSpace ℂ σ ↦
      w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * y j)
      ((∑ j, quadraticPerturbationMatrix w i j • EuclideanSpace.proj j :
        EuclideanSpace ℂ σ →L[ℂ] ℂ).restrictScalars ℝ) z :=
    ((HasFDerivAt.fun_sum fun j _ ↦
      (PiLp.hasFDerivAt_apply 2 z j).const_mul _).const_add _).restrictScalars ℝ
  rw [hL.fderiv]
  simp [smul_eq_mul]

/-- The real derivative of `W_w = gaussianDel c (quadraticPerturbation w)`, split into the part
`∑ⱼ Aᵢⱼ vⱼ - c z̄ᵢ ∑ⱼ (w (.inl j) + ∑ₗ Aⱼₗ zₗ) vⱼ`, which is complex linear in `v`, and the
antilinear part `-c v̄ᵢ Q_w(z)`. -/
theorem fderiv_gaussianDel_quadraticPerturbation_apply_eq_add (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z v : EuclideanSpace ℂ σ) (i : σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z v i =
      (∑ j, quadraticPerturbationMatrix w i j * v j - c * conj (z i) *
          ∑ j, (w (.inl j) + ∑ l, quadraticPerturbationMatrix w j l * z l) * v j) +
        -(c * conj (v i) * quadraticPerturbation w z) := by
  rw [fderiv_gaussianDel_quadraticPerturbation_apply]
  ring

/-! ### Linearity in the parameter -/

theorem gaussianDel_quadraticPerturbation_add (c : ℝ) (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    gaussianDel c (quadraticPerturbation (w + w')) =
      gaussianDel c (quadraticPerturbation w) + gaussianDel c (quadraticPerturbation w') := by
  funext z
  rw [quadraticPerturbation_add, Pi.add_apply,
    gaussianDel_add c ((differentiable_quadraticPerturbation w z).restrictScalars ℝ)
      ((differentiable_quadraticPerturbation w' z).restrictScalars ℝ)]

theorem gaussianDel_quadraticPerturbation_smul (c : ℝ) (a : ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    gaussianDel c (quadraticPerturbation (a • w)) =
      a • gaussianDel c (quadraticPerturbation w) := by
  funext z
  rw [quadraticPerturbation_smul, Pi.smul_apply, gaussianDel_smul]

theorem differentiable_gaussianDel_quadraticPerturbation (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    Differentiable ℝ (gaussianDel c (quadraticPerturbation w)) := fun _ ↦
  (contDiffAt_gaussianDel c (n := 1)
    ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt)
    |>.differentiableAt one_ne_zero

theorem fderiv_gaussianDel_quadraticPerturbation_add (c : ℝ)
    (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation (w + w'))) z =
      fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z +
        fderiv ℝ (gaussianDel c (quadraticPerturbation w')) z := by
  rw [gaussianDel_quadraticPerturbation_add,
    fderiv_add (differentiable_gaussianDel_quadraticPerturbation c w z)
      (differentiable_gaussianDel_quadraticPerturbation c w' z)]

theorem fderiv_gaussianDel_quadraticPerturbation_smul (c : ℝ) (a : ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation (a • w))) z =
      a • fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z := by
  rw [gaussianDel_quadraticPerturbation_smul,
    fderiv_const_smul (differentiable_gaussianDel_quadraticPerturbation c w z)]

end SymplecticGeometry

end
