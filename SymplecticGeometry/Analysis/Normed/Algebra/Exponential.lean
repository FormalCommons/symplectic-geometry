/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# One-parameter families with a derivative at zero are exponentials

Let `R` be a complete normed `ℝ`-algebra and `F : ℝ → R` a family with `F (s + u) = F s * F u`
and `F 0 = 1`. If `F` has derivative `x` at `0`, then `F t = exp (t • x)` for every `t`. The
values of `F` are not assumed to be units: the group law shifts the derivative at `0` to every
time, `F' u = x * F u`, and `F` and `u ↦ exp (u • x)` are then two solutions of the same linear
equation with the same value at `0`, so they agree by uniqueness of solutions.

The proof follows that of Tau Ceti's `continuousMonoidHom_eq_expUnitHom_of_hasDerivAt`
(`TauCeti/Geometry/Lie/Exponential/OneParameter.lean`), which states the result for a continuous
homomorphism into the units `Rˣ`.

The file also bounds `‖exp x‖` in a complete normed `ℚ`-algebra whose unit need not have norm
`1`, and bounds `‖exp (t • x) - 1‖` linearly in `t ∈ [0, 1]`.

## Main results

* `eq_exp_smul_of_map_add_of_hasDerivAt`: a family `F : ℝ → R` with `F (s + u) = F s * F u`,
  `F 0 = 1` and derivative `x` at `0` is `fun t ↦ exp (t • x)`.
* `norm_exp_le_norm_one_add_exp_norm_sub_one`: `‖exp x‖ ≤ ‖1‖ + (Real.exp ‖x‖ - 1)`.
* `norm_exp_smul_sub_one_le`: `‖exp (t • x) - 1‖ ≤ t * (Real.exp ‖x‖ - 1)` for `t ∈ [0, 1]`.
-/

public section

open NormedSpace

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- A family `F : ℝ → R` in a complete normed `ℝ`-algebra with `F (s + u) = F s * F u` and
`F 0 = 1`, which has derivative `x` at `0`, is the exponential `fun t ↦ exp (t • x)`. The values
of `F` need not be units. -/
theorem eq_exp_smul_of_map_add_of_hasDerivAt {F : ℝ → R} {x : R}
    (hadd : ∀ s u, F (s + u) = F s * F u) (h0 : F 0 = 1) (hF : HasDerivAt F x 0) :
    F = fun t ↦ exp (t • x) := by
  have hderiv (u : ℝ) : HasDerivAt F (x * F u) u := by
    have h := (HasDerivAt.comp_sub_const u u (by simpa using hF)).mul_const (F u)
    rwa [show (fun s ↦ F (s - u) * F u) = F from funext fun s ↦ by rw [← hadd, sub_add_cancel]]
      at h
  exact ODE_solution_unique_univ (v := fun _ L ↦ x * L) (s := fun _ ↦ Set.univ) (t₀ := 0)
    (fun _ ↦ (ContinuousLinearMap.mul ℝ R x).lipschitzWith.lipschitzOnWith)
    (fun u ↦ ⟨hderiv u, Set.mem_univ _⟩)
    (fun u ↦ ⟨hasDerivAt_exp_smul_const' x u, Set.mem_univ _⟩)
    (by rw [h0, zero_smul, exp_zero])

/-- In a complete normed `ℚ`-algebra, `‖exp x‖ ≤ ‖1‖ + (Real.exp ‖x‖ - 1)`. Unlike Tau Ceti's
`TauCeti.norm_exp_le_exp_norm`, this does not assume `‖1‖ = 1`. -/
theorem norm_exp_le_norm_one_add_exp_norm_sub_one {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    ‖exp x‖ ≤ ‖(1 : 𝔸)‖ + (Real.exp ‖x‖ - 1) := by
  have := TauCeti.norm_exp_sub_one_le x
  linarith [norm_le_norm_add_norm_sub' (exp x) 1]

/-- In a complete normed `ℝ`-algebra, `‖exp (t • x) - 1‖ ≤ t * (Real.exp ‖x‖ - 1)` for
`t ∈ [0, 1]`. -/
theorem norm_exp_smul_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖exp (t • x) - 1‖ ≤ t * (Real.exp ‖x‖ - 1) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hconv := convexOn_exp.2 (Set.mem_univ ‖x‖) (Set.mem_univ 0) ht.1 (sub_nonneg.2 ht.2)
    (add_sub_cancel t 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  calc ‖exp (t • x) - 1‖ ≤ Real.exp ‖t • x‖ - 1 := TauCeti.norm_exp_sub_one_le _
    _ ≤ Real.exp (t * ‖x‖) - 1 := by
        gcongr
        exact (norm_smul_le t x).trans_eq (by rw [Real.norm_of_nonneg ht.1])
    _ ≤ t * (Real.exp ‖x‖ - 1) := by linarith

end
