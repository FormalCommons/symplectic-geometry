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
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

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

## Main results

* `SymplecticGeometry.quadraticPerturbation_add`, `quadraticPerturbation_smul`: it is ℂ-linear in
  `w`.
* `SymplecticGeometry.contDiff_quadraticPerturbation`: it is complex smooth in `z`.
* `SymplecticGeometry.conjWirtingerDeriv_quadraticPerturbation`: `∂̄` of it vanishes.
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

variable [Fintype σ]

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
  calc ‖w‖ ≤ ∑ k, ‖w k‖ := PiLp.norm_le_sum_norm w
    _ ≤ ∑ _k : σ ⊕ Sym2 σ, a := Finset.sum_le_sum fun k _ ↦ hw k
    _ = _ := by simp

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

/-- `quadraticPerturbation w` is holomorphic: its `∂̄` vanishes. -/
@[simp]
theorem conjWirtingerDeriv_quadraticPerturbation (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) : conjWirtingerDeriv (quadraticPerturbation w) z = 0 :=
  (differentiable_quadraticPerturbation w z).conjWirtingerDeriv_eq_zero

end Fintype

variable [Fintype σ] [DecidableEq σ]

/-- The Wirtinger derivative `∂ᵢ` of `quadraticPerturbation w` at `z` is
`w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ`, with `A` its holomorphic Hessian. -/
theorem wirtingerDeriv_quadraticPerturbation_apply_single (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (z : EuclideanSpace ℂ σ) (i : σ) :
    wirtingerDeriv (quadraticPerturbation w) z (EuclideanSpace.single i 1) =
      w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j := by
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
  rw [(differentiable_quadraticPerturbation w z).wirtingerDeriv_eq_fderiv, hD.fderiv]
  simp only [add_apply, sum_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_right_inj]
  symm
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
      simp [quadraticPerturbationMatrix_apply]
      ring
    · simp [quadraticPerturbationMatrix_apply, hij, Ne.symm hij]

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
  set L : EuclideanSpace ℂ σ →L[ℂ] ℂ :=
    ∑ k, quadraticPerturbationMatrix w i k • EuclideanSpace.proj k
  have hL : (fun y ↦ wirtingerDeriv (quadraticPerturbation w) y (EuclideanSpace.single i 1)) =
      fun y ↦ w (.inl i) + L y := by
    rw [wirtingerDeriv_quadraticPerturbation_apply_single_eq]
    simp [L]
  have hh : DifferentiableAt ℂ (fun y ↦ w (.inl i) + L y) z :=
    (differentiableAt_const _).add L.differentiableAt
  rw [hL, hh.wirtingerDeriv_eq_fderiv, fderiv_const_add, L.fderiv]
  simp [L, PiLp.single_apply]

/-- The function `∂ᵢ (quadraticPerturbation w)` is holomorphic: its `∂̄` vanishes. -/
@[simp]
theorem conjWirtingerDeriv_wirtingerDeriv_quadraticPerturbation_apply_single
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) (i : σ) :
    conjWirtingerDeriv (fun y ↦ wirtingerDeriv (quadraticPerturbation w) y
        (EuclideanSpace.single i 1)) z = 0 := by
  rw [wirtingerDeriv_quadraticPerturbation_apply_single_eq]
  refine DifferentiableAt.conjWirtingerDeriv_eq_zero ?_
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_const _).mul
      (PiLp.hasFDerivAt_apply 2 z j).differentiableAt)

end SymplecticGeometry

end
