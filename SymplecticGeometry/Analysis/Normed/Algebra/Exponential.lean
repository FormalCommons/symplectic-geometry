/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential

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

## Main results

* `eq_exp_smul_of_map_add_of_hasDerivAt`: a family `F : ℝ → R` with `F (s + u) = F s * F u`,
  `F 0 = 1` and derivative `x` at `0` is `fun t ↦ exp (t • x)`.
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

end
