/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The equations of bad parameters

For `w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)`, with linear coefficients `b = w ∘ .inl` and holomorphic
Hessian `A = quadraticPerturbationMatrix w`, this file writes out the map
`W_w = gaussianDel c (quadraticPerturbation w)` and its real derivative, whose values at a point
`z` are the two sides of the equations that make a parameter `w` bad at `z` in the local step of
Giroux's Lemma 14 [Giroux2017, Section B]. Both are complex linear in `w`. In `b`, the value
`W_w z` is the rank-one update `1 - c • rankOne ℂ z̄ z̄` of the identity applied to `b`, plus
terms in `A`, where `z̄` is the vector of the conjugates of the coordinates of `z`.

Since `⟪z̄, z̄⟫ = ‖z‖ ^ 2` (`inner_self_eq_norm_sq_to_K`), the Sherman–Morrison lemmas
`InnerProductSpace.one_sub_smul_rankOne_mul_one_add_smul_rankOne_div` and
`InnerProductSpace.one_add_smul_rankOne_div_mul_one_sub_smul_rankOne`, and the norm bounds that
follow them in `SymplecticGeometry/Analysis/InnerProductSpace/LinearMap.lean`, then show that
this update is invertible when `c ‖z‖ ^ 2 ≠ 1`, with the inverse
`1 + (c / (1 - c ‖z‖ ^ 2)) • rankOne ℂ z̄ z̄`, so that the first equation determines `b` from `A`.

## Main results

* `SymplecticGeometry.gaussianDel_quadraticPerturbation_apply`:
  `W_w z i = bᵢ + ∑ⱼ Aᵢⱼ zⱼ - c z̄ᵢ Q_w(z)`, with `Q_w = quadraticPerturbation w`.
* `SymplecticGeometry.gaussianDel_quadraticPerturbation_apply_eq_rankOne`: the same with the
  terms in `b` collected as `(1 - c • rankOne ℂ z̄ z̄) b`.
* `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_apply` and
  `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_apply_eq_add`: the real
  derivative `DW_w(z) v`, and its splitting into a part that is complex linear in `v` and the
  antilinear part `-c v̄ᵢ Q_w(z)`.
* `SymplecticGeometry.gaussianDel_quadraticPerturbation_add`, `…_smul`,
  `SymplecticGeometry.fderiv_gaussianDel_quadraticPerturbation_add`, `…_smul`: both are complex
  linear in `w`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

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
coefficients `b = w ∘ .inl` collected: `W_w z i` is the `i`-th coordinate of
`(1 - c • rankOne ℂ z̄ z̄) b`, where `z̄` has the coordinates `conj (z j)`, plus
`∑ⱼ Aᵢⱼ zⱼ - c z̄ᵢ ½ ∑ⱼₖ Aⱼₖ zⱼ zₖ`, with `A = quadraticPerturbationMatrix w`. -/
theorem gaussianDel_quadraticPerturbation_apply_eq_rankOne (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) (i : σ) :
    gaussianDel c (quadraticPerturbation w) z i =
      (1 - (c : ℂ) • InnerProductSpace.rankOne ℂ (WithLp.toLp 2 fun j ↦ conj (z j))
          (WithLp.toLp 2 fun j ↦ conj (z j))) (WithLp.toLp 2 fun j ↦ w (.inl j)) i +
        (∑ j, quadraticPerturbationMatrix w i j * z j - c * conj (z i) *
          (2⁻¹ * ∑ j, ∑ k, quadraticPerturbationMatrix w j k * z j * z k)) := by
  rw [gaussianDel_quadraticPerturbation_apply,
    quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix]
  simp [PiLp.inner_apply, mul_comm]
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

/-- The map `w ↦ gaussianDel c (quadraticPerturbation w)` is additive. -/
theorem gaussianDel_quadraticPerturbation_add (c : ℝ) (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    gaussianDel c (quadraticPerturbation (w + w')) =
      gaussianDel c (quadraticPerturbation w) + gaussianDel c (quadraticPerturbation w') := by
  funext z
  rw [quadraticPerturbation_add, Pi.add_apply,
    gaussianDel_add c ((differentiable_quadraticPerturbation w z).restrictScalars ℝ)
      ((differentiable_quadraticPerturbation w' z).restrictScalars ℝ)]

/-- The map `w ↦ gaussianDel c (quadraticPerturbation w)` commutes with multiplication by a
complex scalar. -/
theorem gaussianDel_quadraticPerturbation_smul (c : ℝ) (a : ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    gaussianDel c (quadraticPerturbation (a • w)) =
      a • gaussianDel c (quadraticPerturbation w) := by
  funext z
  rw [quadraticPerturbation_smul, Pi.smul_apply, gaussianDel_smul]

/-- `gaussianDel c (quadraticPerturbation w)` is real differentiable. -/
theorem differentiable_gaussianDel_quadraticPerturbation (c : ℝ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    Differentiable ℝ (gaussianDel c (quadraticPerturbation w)) := fun _ ↦
  (contDiffAt_gaussianDel c (n := 1)
    ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt)
    |>.differentiableAt one_ne_zero

/-- The real derivative of `gaussianDel c (quadraticPerturbation w)` at `z` is additive in `w`. -/
theorem fderiv_gaussianDel_quadraticPerturbation_add (c : ℝ)
    (w w' : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation (w + w'))) z =
      fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z +
        fderiv ℝ (gaussianDel c (quadraticPerturbation w')) z := by
  rw [gaussianDel_quadraticPerturbation_add,
    fderiv_add (differentiable_gaussianDel_quadraticPerturbation c w z)
      (differentiable_gaussianDel_quadraticPerturbation c w' z)]

/-- The real derivative of `gaussianDel c (quadraticPerturbation w)` at `z` commutes with
multiplication of `w` by a complex scalar. -/
theorem fderiv_gaussianDel_quadraticPerturbation_smul (c : ℝ) (a : ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (z : EuclideanSpace ℂ σ) :
    fderiv ℝ (gaussianDel c (quadraticPerturbation (a • w))) z =
      a • fderiv ℝ (gaussianDel c (quadraticPerturbation w)) z := by
  rw [gaussianDel_quadraticPerturbation_smul,
    fderiv_const_smul (differentiable_gaussianDel_quadraticPerturbation c w z)]

end SymplecticGeometry

end
