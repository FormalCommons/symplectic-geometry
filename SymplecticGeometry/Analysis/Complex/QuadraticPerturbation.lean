/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Normed.Lp.PiLp

/-!
# Holomorphic quadratic polynomials parametrized by their coefficients

For `w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)`, `quadraticPerturbation w` is the holomorphic polynomial
`z ↦ ∑ i, w (.inl i) * z i + ∑ e, w (.inr e) * zᵢ zⱼ` on `EuclideanSpace ℂ σ`, with `e = s(i, j)`
running over the unordered pairs. It is the family of perturbations of degree at most two, with
no constant term, in Donaldson's and Giroux's quantitative transversality arguments
[Donaldson1996], [Giroux2017, Section B].

The quadratic part is `½ ∑ᵢⱼ Aᵢⱼ zᵢ zⱼ` for the symmetric matrix `A = quadraticPerturbationMatrix w`
with `A i i = 2 * w (.inr s(i, i))` and `A i j = w (.inr s(i, j))` for `i ≠ j`: `A` is the
holomorphic Hessian of `quadraticPerturbation w`. So `w ↦ (b, A)`, with `b = w ∘ .inl`, is not an
isometry, and the file compares the two sizes in both directions.

## Main definitions

* `SymplecticGeometry.quadraticPerturbation`: the polynomial above.
* `SymplecticGeometry.quadraticPerturbationMatrix`: its holomorphic Hessian `A`.
* `SymplecticGeometry.quadraticPerturbationMatrixErase`: `A` with its `k`-th row and column
  replaced by zero.

## Main results

* `SymplecticGeometry.quadraticPerturbation_add`, `quadraticPerturbation_smul`,
  `quadraticPerturbationMatrix_add`, `quadraticPerturbationMatrix_smul`: both are ℂ-linear in
  `w`.
* `SymplecticGeometry.quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix`:
  `quadraticPerturbation w z = ∑ᵢ w (.inl i) zᵢ + ½ ∑ᵢⱼ Aᵢⱼ zᵢ zⱼ`.
* `SymplecticGeometry.contDiff_quadraticPerturbation`: it is complex smooth in `z`.
* `SymplecticGeometry.exists_jetNormAt_quadraticPerturbation_le`: its `2`-jet on the closed unit
  ball is at most a constant times `‖w‖`.
* `SymplecticGeometry.conjWirtingerDeriv_quadraticPerturbation`: `∂̄` of it vanishes.
* `SymplecticGeometry.hasFDerivAt_quadraticPerturbation`,
  `SymplecticGeometry.wirtingerDeriv_quadraticPerturbation_apply`: its complex derivative, which
  is its `∂`, at `z` is `v ↦ ∑ᵢ (w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ) vᵢ`.
* `SymplecticGeometry.wirtingerDeriv_quadraticPerturbation_apply_single`:
  `∂ᵢ (quadraticPerturbation w) z = w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ`.
* `SymplecticGeometry.wirtingerDeriv_wirtingerDeriv_quadraticPerturbation_apply_single`:
  `∂ⱼ ∂ᵢ (quadraticPerturbation w) = Aᵢⱼ`.
* `SymplecticGeometry.norm_quadraticPerturbationMatrix_apply_le` and
  `SymplecticGeometry.norm_le_of_forall_norm_quadraticPerturbationMatrix_apply_le`: the entries of
  `A` are at most `2 * ‖w‖`, and `‖w‖` is at most `card (σ ⊕ Sym2 σ)` times a common bound on the
  entries of `b` and `A`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open TauCeti

namespace SymplecticGeometry

variable {σ : Type*}

section Fintype

variable [Fintype σ]

/-- The holomorphic polynomial `z ↦ ∑ i, w (.inl i) * z i + ∑ e, w (.inr e) * zᵢ zⱼ` on
`EuclideanSpace ℂ σ`, where `e = s(i, j)` runs over the unordered pairs of indices: the linear
part has coefficients `w (.inl i)` and the quadratic part coefficients `w (.inr e)`. -/
noncomputable def quadraticPerturbation (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) : ℂ :=
  ∑ i, w (.inl i) * z i +
    ∑ e, w (.inr e) * Sym2.lift ⟨fun i j ↦ z i * z j, fun _ _ ↦ mul_comm _ _⟩ e

theorem quadraticPerturbation_def (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbation w = fun z ↦ ∑ i, w (.inl i) * z i +
      ∑ e, w (.inr e) * Sym2.lift ⟨fun i j ↦ z i * z j, fun _ _ ↦ mul_comm _ _⟩ e := (rfl)

/-- The value of `quadraticPerturbation w` at `z`, with the product `zᵢ zⱼ` over `e = s(i, j)`
written as `Sym2.mul`. -/
theorem quadraticPerturbation_apply (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) :
    quadraticPerturbation w z =
      ∑ i, w (.inl i) * z i + ∑ e, w (.inr e) * (e.map (z : σ → ℂ)).mul := by
  simp only [quadraticPerturbation_def, add_right_inj]
  refine Fintype.sum_congr _ _ fun e ↦ ?_
  induction e using Sym2.ind with
  | h i j => simp [Sym2.mul_mk]

/-! ### Linearity in the coefficients -/

@[simp]
theorem quadraticPerturbation_zero :
    quadraticPerturbation (0 : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) = 0 := by
  funext z
  simp [quadraticPerturbation_apply]

/-- `quadraticPerturbation w` has no constant term. -/
@[simp]
theorem quadraticPerturbation_apply_zero (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbation w 0 = 0 := by
  simp only [quadraticPerturbation_def, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with
  | h i j => simp

theorem quadraticPerturbation_add (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbation (w + w') = quadraticPerturbation w + quadraticPerturbation w' := by
  funext z
  simp only [quadraticPerturbation_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib,
    Pi.add_apply]
  ring

theorem quadraticPerturbation_smul (c : ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbation (c • w) = c • quadraticPerturbation w := by
  funext z
  simp only [quadraticPerturbation_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, Pi.smul_apply, mul_add]

theorem quadraticPerturbation_neg (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbation (-w) = -quadraticPerturbation w := by
  simpa using quadraticPerturbation_smul (-1) w

theorem quadraticPerturbation_sub (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbation (w - w') = quadraticPerturbation w - quadraticPerturbation w' := by
  rw [sub_eq_add_neg, quadraticPerturbation_add, quadraticPerturbation_neg, sub_eq_add_neg]

end Fintype

/-! ### The holomorphic Hessian -/

section DecidableEq

variable [DecidableEq σ]

/-- The holomorphic Hessian of `quadraticPerturbation w`: the symmetric matrix `A` with
`A i i = 2 * w (.inr s(i, i))` and `A i j = w (.inr s(i, j))` for `i ≠ j`, so that the quadratic
part of `quadraticPerturbation w` is `½ ∑ᵢⱼ Aᵢⱼ zᵢ zⱼ`. -/
noncomputable def quadraticPerturbationMatrix (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    Matrix σ σ ℂ :=
  Matrix.of fun i j ↦ (if i = j then 2 else 1) * w (.inr s(i, j))

theorem quadraticPerturbationMatrix_apply (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i j : σ) :
    quadraticPerturbationMatrix w i j = (if i = j then 2 else 1) * w (.inr s(i, j)) := (rfl)

@[simp]
theorem quadraticPerturbationMatrix_apply_self (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i : σ) :
    quadraticPerturbationMatrix w i i = 2 * w (.inr s(i, i)) := by
  simp [quadraticPerturbationMatrix_apply]

theorem quadraticPerturbationMatrix_apply_of_ne (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) {i j : σ}
    (h : i ≠ j) : quadraticPerturbationMatrix w i j = w (.inr s(i, j)) := by
  simp [quadraticPerturbationMatrix_apply, h]

theorem isSymm_quadraticPerturbationMatrix (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    (quadraticPerturbationMatrix w).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [quadraticPerturbationMatrix_apply, eq_comm (a := j), Sym2.eq_swap]

@[simp]
theorem quadraticPerturbationMatrix_zero :
    quadraticPerturbationMatrix (0 : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) = 0 := by
  ext i j
  simp [quadraticPerturbationMatrix_apply]

theorem quadraticPerturbationMatrix_add (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbationMatrix (w + w') =
      quadraticPerturbationMatrix w + quadraticPerturbationMatrix w' := by
  ext i j
  simp [quadraticPerturbationMatrix_apply, mul_add]

theorem quadraticPerturbationMatrix_smul (c : ℂ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbationMatrix (c • w) = c • quadraticPerturbationMatrix w := by
  ext i j
  simp only [quadraticPerturbationMatrix_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

theorem quadraticPerturbationMatrix_neg (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbationMatrix (-w) = -quadraticPerturbationMatrix w := by
  simpa using quadraticPerturbationMatrix_smul (-1) w

theorem quadraticPerturbationMatrix_sub (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quadraticPerturbationMatrix (w - w') =
      quadraticPerturbationMatrix w - quadraticPerturbationMatrix w' := by
  rw [sub_eq_add_neg, quadraticPerturbationMatrix_add, quadraticPerturbationMatrix_neg,
    sub_eq_add_neg]

/-- The holomorphic Hessian `quadraticPerturbationMatrix w` with its `k`-th row and column
replaced by zero. -/
noncomputable def quadraticPerturbationMatrixErase (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (k : σ) :
    Matrix σ σ ℂ :=
  Matrix.of fun i j ↦ if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j

theorem quadraticPerturbationMatrixErase_apply (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (k i j : σ) :
    quadraticPerturbationMatrixErase w k i j =
      if i = k ∨ j = k then 0 else quadraticPerturbationMatrix w i j := (rfl)

@[simp]
theorem quadraticPerturbationMatrixErase_zero (k : σ) :
    quadraticPerturbationMatrixErase (0 : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) k = 0 := by
  ext i j
  simp [quadraticPerturbationMatrixErase_apply]

/-- The holomorphic Hessian with its `k`-th row and column replaced by zero depends only on the
coordinates `w (.inr e)` with `k ∉ e`. -/
theorem quadraticPerturbationMatrixErase_congr {v w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)} {k : σ}
    (h : ∀ e, k ∉ e → v (.inr e) = w (.inr e)) :
    quadraticPerturbationMatrixErase v k = quadraticPerturbationMatrixErase w k := by
  ext i j
  rw [quadraticPerturbationMatrixErase_apply, quadraticPerturbationMatrixErase_apply]
  split_ifs with hij
  · rfl
  · push Not at hij
    rw [quadraticPerturbationMatrix_apply, quadraticPerturbationMatrix_apply,
      h _ (by simp [Sym2.mem_iff, Ne.symm hij.1, Ne.symm hij.2])]

/-- The entries of the holomorphic Hessian `A` of `quadraticPerturbation w` are those of
`quadraticPerturbationMatrixErase w k`, plus `xᵢ` in the `k`-th column and `xⱼ` in the `k`-th
row, where `xⱼ = w (.inr s(k, j))`. -/
theorem quadraticPerturbationMatrix_apply_eq_ite_add (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (k i j : σ) :
    quadraticPerturbationMatrix w i j = quadraticPerturbationMatrixErase w k i j +
      ((if j = k then w (.inr s(k, i)) else 0) + (if i = k then w (.inr s(k, j)) else 0)) := by
  rw [quadraticPerturbationMatrixErase_apply]
  rcases eq_or_ne i k with rfl | hi <;> rcases eq_or_ne j i with rfl | hj
  · simp; ring
  · simp [hj, quadraticPerturbationMatrix_apply_of_ne w (Ne.symm hj)]
  · simp [hi]
  · rcases eq_or_ne j k with rfl | hjk
    · simp [hi, quadraticPerturbationMatrix_apply_of_ne w hi, Sym2.eq_swap]
    · simp [hi, hjk]

variable [Fintype σ]

/-- `quadraticPerturbation w` in terms of its holomorphic Hessian `A`: its value at `z` is
`∑ᵢ w (.inl i) zᵢ + ½ ∑ᵢⱼ Aᵢⱼ zᵢ zⱼ`. -/
theorem quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) :
    quadraticPerturbation w z = ∑ i, w (.inl i) * z i +
      2⁻¹ * ∑ i, ∑ j, quadraticPerturbationMatrix w i j * z i * z j := by
  rw [quadraticPerturbation_def, add_right_inj]
  set g : Sym2 σ → ℂ :=
    fun e ↦ w (.inr e) * Sym2.lift ⟨fun i j ↦ z i * z j, fun _ _ ↦ mul_comm _ _⟩ e
  have h (i j : σ) : quadraticPerturbationMatrix w i j * z i * z j =
      (if i = j then 2 else 1) * g s(i, j) := by
    simp only [g, quadraticPerturbationMatrix_apply, Sym2.lift_mk]; ring
  simp_rw [h]
  -- sum over the ordered pairs `(k, l)` fibre by fibre of `(k, l) ↦ s(k, l)`
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ (if i = j then (2 : ℂ) else 1) * g s(i, j)),
    ← Finset.sum_fiberwise Finset.univ (fun p : σ × σ ↦ s(p.1, p.2))
      (fun p ↦ (if p.1 = p.2 then (2 : ℂ) else 1) * g s(p.1, p.2)), Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun e ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2], ← Finset.sum_mul]
  induction e using Sym2.ind with
  | h k l =>
    by_cases hkl : k = l
    · subst hkl
      have : ({p ∈ Finset.univ | s(p.1, p.2) = s(k, k)} : Finset (σ × σ)) = {(k, k)} := by
        ext ⟨a, b⟩; simp
      rw [this]
      simp [g]
    · have : ({p ∈ Finset.univ | s(p.1, p.2) = s(k, l)} : Finset (σ × σ)) =
          {(k, l), (l, k)} := by
        ext ⟨a, b⟩; simp
      rw [this, Finset.sum_pair (by simp [hkl])]
      simp [g, hkl, Ne.symm hkl]
      ring

/-- Each entry of the holomorphic Hessian of `quadraticPerturbation w` has norm at most
`2 * ‖w‖`. -/
theorem norm_quadraticPerturbationMatrix_apply_le (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i j : σ) :
    ‖quadraticPerturbationMatrix w i j‖ ≤ 2 * ‖w‖ := by
  rw [quadraticPerturbationMatrix_apply, norm_mul]
  refine mul_le_mul ?_ (PiLp.norm_apply_le w _) (norm_nonneg _) zero_le_two
  split_ifs <;> norm_num

/-- If the linear coefficients `w (.inl i)` and the entries of the holomorphic Hessian of
`quadraticPerturbation w` all have norm at most `a`, then `‖w‖ ≤ card (σ ⊕ Sym2 σ) * a`. -/
theorem norm_le_of_forall_norm_quadraticPerturbationMatrix_apply_le
    {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)} {a : ℝ} (hb : ∀ i, ‖w (.inl i)‖ ≤ a)
    (hA : ∀ i j, ‖quadraticPerturbationMatrix w i j‖ ≤ a) :
    ‖w‖ ≤ Fintype.card (σ ⊕ Sym2 σ) * a := by
  have hw : ∀ k, ‖w k‖ ≤ a := by
    rintro (i | e)
    · exact hb i
    · induction e using Sym2.ind with
      | h i j =>
        refine le_trans ?_ (hA i j)
        rw [quadraticPerturbationMatrix_apply, norm_mul]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        split_ifs <;> norm_num
  exact PiLp.norm_le_card_mul_of_norm_apply_le hw

end DecidableEq

/-! ### Smoothness and Wirtinger derivatives -/

section Fintype

variable [Fintype σ]

theorem contDiff_quadraticPerturbation (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) {n : WithTop ℕ∞} :
    ContDiff ℂ n (quadraticPerturbation w) := by
  rw [quadraticPerturbation_def]
  refine (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_piLp_apply 2)).add
    (ContDiff.sum fun e _ ↦ contDiff_const.mul ?_)
  induction e using Sym2.ind with
  | h i j => exact (contDiff_piLp_apply 2).mul (contDiff_piLp_apply 2)

theorem differentiable_quadraticPerturbation (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    Differentiable ℂ (quadraticPerturbation w) :=
  (contDiff_quadraticPerturbation w (n := 1)).differentiable one_ne_zero

variable (σ) in
/-- The `2`-jet of `quadraticPerturbation w` on the closed unit ball is at most a constant times
`‖w‖`. -/
theorem exists_jetNormAt_quadraticPerturbation_le :
    ∃ K, 0 ≤ K ∧ ∀ (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (y : EuclideanSpace ℂ σ), ‖y‖ ≤ 1 →
      jetNormAt ℝ 2 (quadraticPerturbation w) y ≤ K * ‖w‖ := by
  classical
  choose K hK0 hK using fun a : σ ⊕ Sym2 σ ↦ exists_jetNormAt_le_of_isCompact (𝕜 := ℝ) (r := 2)
    ((contDiff_quadraticPerturbation (EuclideanSpace.single a (1 : ℂ))).restrict_scalars ℝ)
    (isCompact_closedBall (0 : EuclideanSpace ℂ σ) 1)
  refine ⟨∑ a, K a, Finset.sum_nonneg fun a _ ↦ hK0 a, fun w y hy ↦ ?_⟩
  have hw : quadraticPerturbation w =
      ∑ a, w a • quadraticPerturbation (EuclideanSpace.single a (1 : ℂ)) := by
    let φ : EuclideanSpace ℂ (σ ⊕ Sym2 σ) →+ (EuclideanSpace ℂ σ → ℂ) :=
      AddMonoidHom.mk' quadraticPerturbation quadraticPerturbation_add
    have h := map_sum φ (fun a ↦ w a • EuclideanSpace.single a (1 : ℂ)) Finset.univ
    simp only [φ, AddMonoidHom.mk'_apply, quadraticPerturbation_smul] at h
    rw [← h]
    congr 1
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (σ ⊕ Sym2 σ) ℂ).sum_repr w).symm
  rw [hw]
  refine (jetNormAt_sum_le (𝕜 := ℝ) (t := Finset.univ) fun a _ ↦
    (((contDiff_quadraticPerturbation _).restrict_scalars ℝ).const_smul (w a)).contDiffAt).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := jetNormAt_smul (𝕜 := ℝ) 2 (quadraticPerturbation (EuclideanSpace.single a 1)) y (w a)
  rw [Pi.smul_def] at h
  rw [h, mul_comm (K a)]
  exact mul_le_mul (PiLp.norm_apply_le w a) (hK a y (mem_closedBall_zero_iff.2 hy))
    (jetNormAt_nonneg _ _ _) (norm_nonneg _)


/-- `quadraticPerturbation w` is holomorphic: its `∂̄` vanishes. -/
@[simp]
theorem conjWirtingerDeriv_quadraticPerturbation (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) : conjWirtingerDeriv (quadraticPerturbation w) z = 0 :=
  (differentiable_quadraticPerturbation w z).conjWirtingerDeriv_eq_zero

end Fintype

variable [Fintype σ] [DecidableEq σ]

/-- The complex derivative of `quadraticPerturbation w` at `z` is the linear form
`v ↦ ∑ᵢ (w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ) vᵢ`, with `A` its holomorphic Hessian. -/
theorem hasFDerivAt_quadraticPerturbation (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) :
    HasFDerivAt (quadraticPerturbation w)
      (∑ i, (w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j) •
        EuclideanSpace.proj i : EuclideanSpace ℂ σ →L[ℂ] ℂ) z := by
  -- the complex derivative of one quadratic monomial `zₖ zₗ`, `e = s(k, l)`
  have hq (e : Sym2 σ) : HasFDerivAt (fun y : EuclideanSpace ℂ σ ↦
      Sym2.lift ⟨fun k l ↦ y k * y l, fun _ _ ↦ mul_comm _ _⟩ e)
      (Sym2.lift ⟨fun k l ↦ z k • EuclideanSpace.proj l + z l • EuclideanSpace.proj k,
        fun _ _ ↦ add_comm _ _⟩ e : EuclideanSpace ℂ σ →L[ℂ] ℂ) z := by
    induction e using Sym2.ind with
    | h k l => exact (PiLp.hasFDerivAt_apply 2 z k).mul (PiLp.hasFDerivAt_apply 2 z l)
  have hD : HasFDerivAt (quadraticPerturbation w)
      (∑ k, w (.inl k) • EuclideanSpace.proj k + ∑ e, w (.inr e) •
        (Sym2.lift ⟨fun k l ↦ z k • EuclideanSpace.proj l + z l • EuclideanSpace.proj k,
          fun _ _ ↦ add_comm _ _⟩ e : EuclideanSpace ℂ σ →L[ℂ] ℂ)) z := by
    rw [quadraticPerturbation_def]
    exact (HasFDerivAt.fun_sum fun k _ ↦ (PiLp.hasFDerivAt_apply 2 z k).const_mul _).add
      (HasFDerivAt.fun_sum fun e _ ↦ (hq e).const_mul _)
  convert hD using 1
  -- the two linear forms agree on the standard basis
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun σ ℂ).toBasis.ext fun i ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, add_apply, sum_apply, smul_apply, PiLp.proj_apply,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, add_right_inj]
  refine Finset.sum_of_injOn (fun j ↦ s(i, j)) (fun j _ j' _ h ↦ Sym2.congr_right.1 h)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
  · intro e _ he
    induction e using Sym2.ind with
    | h k l =>
      have hk : k ≠ i := fun hk ↦ he ⟨l, by simp [hk]⟩
      have hl : l ≠ i := fun hl ↦ he ⟨k, by simp [hl, Sym2.eq_swap]⟩
      simp [hk, hl]
  · intro j _
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · simp [quadraticPerturbationMatrix_apply_of_ne w hij, Ne.symm hij]

theorem fderiv_quadraticPerturbation (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) :
    fderiv ℂ (quadraticPerturbation w) z =
      ∑ i, (w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j) •
        EuclideanSpace.proj i :=
  (hasFDerivAt_quadraticPerturbation w z).fderiv

/-- The Wirtinger derivative `∂` of `quadraticPerturbation w` at `z` is its complex derivative,
the linear form `v ↦ ∑ᵢ (w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ) vᵢ`, with `A` its holomorphic Hessian. -/
theorem wirtingerDeriv_quadraticPerturbation (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) :
    wirtingerDeriv (quadraticPerturbation w) z =
      ∑ i, (w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j) •
        EuclideanSpace.proj i := by
  rw [(differentiable_quadraticPerturbation w z).wirtingerDeriv_eq_fderiv,
    fderiv_quadraticPerturbation]

/-- The Wirtinger derivative of `quadraticPerturbation w` at `z` in the direction `v` is
`∑ᵢ (w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ) vᵢ`, with `A` its holomorphic Hessian. -/
theorem wirtingerDeriv_quadraticPerturbation_apply (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z v : EuclideanSpace ℂ σ) :
    wirtingerDeriv (quadraticPerturbation w) z v =
      ∑ i, (w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j) * v i := by
  simp [wirtingerDeriv_quadraticPerturbation]

/-- The Wirtinger derivative `∂ᵢ` of `quadraticPerturbation w` at `z` is
`w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ`, with `A` its holomorphic Hessian. -/
theorem wirtingerDeriv_quadraticPerturbation_apply_single (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) (i : σ) :
    wirtingerDeriv (quadraticPerturbation w) z (EuclideanSpace.single i 1) =
      w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j := by
  simp [wirtingerDeriv_quadraticPerturbation_apply, PiLp.single_apply]

/-- The function `∂ᵢ (quadraticPerturbation w)` is the affine function
`z ↦ w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ`. -/
theorem wirtingerDeriv_quadraticPerturbation_apply_single_eq (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (i : σ) :
    (fun z ↦ wirtingerDeriv (quadraticPerturbation w) z (EuclideanSpace.single i 1)) =
      fun z ↦ w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j :=
  funext fun z ↦ wirtingerDeriv_quadraticPerturbation_apply_single w z i

/-- The second Wirtinger derivative `∂ⱼ ∂ᵢ` of `quadraticPerturbation w` is the entry `Aᵢⱼ` of
its holomorphic Hessian, at every point. -/
theorem wirtingerDeriv_wirtingerDeriv_quadraticPerturbation_apply_single
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) (i j : σ) :
    wirtingerDeriv (fun y ↦ wirtingerDeriv (quadraticPerturbation w) y
      (EuclideanSpace.single i 1)) z (EuclideanSpace.single j 1) =
      quadraticPerturbationMatrix w i j := by
  rw [wirtingerDeriv_quadraticPerturbation_apply_single_eq, wirtingerDeriv_const_add_sum_mul]
  simp [PiLp.single_apply]

/-- The function `∂ᵢ (quadraticPerturbation w)` is holomorphic: its `∂̄` vanishes. -/
@[simp]
theorem conjWirtingerDeriv_wirtingerDeriv_quadraticPerturbation_apply_single
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) (i : σ) :
    conjWirtingerDeriv (fun y ↦ wirtingerDeriv (quadraticPerturbation w) y
      (EuclideanSpace.single i 1)) z = 0 := by
  rw [wirtingerDeriv_quadraticPerturbation_apply_single_eq]
  exact conjWirtingerDeriv_const_add_sum_mul _ _ z

end SymplecticGeometry

end
