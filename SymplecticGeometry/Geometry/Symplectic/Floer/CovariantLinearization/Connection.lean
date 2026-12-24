/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization

/-!
# The perturbed covariant linearization does not depend on the connection

Let `P` be a vector field on `M`, differentiable at `u z`, and suppose that `u` solves the
perturbed Floer equation `F(u) + P(u) = 0` at `z`, with `F` Tau Ceti's Floer operator
`TauCeti.SmoothTwoForm.floerOperator`. Then for torsion-free connections `∇` the sum
`D_u ξ + ∇_ξ P` of Tau Ceti's covariant linearization `TauCeti.SmoothTwoForm.floerLinearization`
and the covariant derivative of `P` does not depend on `∇`
(`TauCeti.SmoothTwoForm.floerLinearization_add_eq_of_floerOperator_add_eq_zero`).

## Proof

Let `Δ` be the difference tensor of two torsion-free connections. Changing the connection adds
`Δ(ξ, F(u))` to `D_u ξ` (`TauCeti.SmoothTwoForm.floerLinearization_sub_floerLinearization`) and
`Δ(P(u), ξ)` to `∇_ξ P` (`CovariantDerivative.difference_apply`). The tensor is symmetric
(`CovariantDerivative.IsTorsionFree.difference_apply_comm`), so the two changes add up to
`Δ(ξ, F(u) + P(u)) = 0`. This adapts the proof of Tau Ceti's
`TauCeti.SmoothTwoForm.floerLinearization_eq_of_floerOperator_eq_zero`, the case `P = 0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open Bundle CovariantDerivative
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- **The perturbed covariant linearization does not depend on the connection.** Let `P` be a
vector field differentiable at `u z`, and suppose that the Floer operator of `u` plus `P` vanishes
at `z`. Then for any two torsion-free connections `cov` and `cov'`, the covariant linearization of
the Floer operator on `ξ` plus the covariant derivative of `P` in the direction `ξ z` is the same
for `cov` and for `cov'`. -/
theorem floerLinearization_add_eq_of_floerOperator_add_eq_zero (ω : SmoothTwoForm I M)
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (htor : cov.IsTorsionFree) (htor' : cov'.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M} (ξ : ∀ z, TangentSpace I (u z)) {z : ℝ × ℝ}
    {P : ∀ x : M, TangentSpace I x}
    (hus : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ u (s, z.2)) z.1)
    (hut : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t ↦ u (z.1, t)) z.2)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u z))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u z))
    (hP : MDiffAt (T% P) (u z)) (hF : ω.floerOperator J Ks Kt u z + P (u z) = 0) :
    ω.floerLinearization cov J Ks Kt u ξ z + cov P (u z) (ξ z) =
      ω.floerLinearization cov' J Ks Kt u ξ z + cov' P (u z) (ξ z) := by
  have hD := ω.floerLinearization_sub_floerLinearization htor htor' J Ks Kt ξ hus hut hJ hKs hKt
  have hZ : cov P (u z) (ξ z) - cov' P (u z) (ξ z) =
      cov.difference cov' (u z) (ξ z) (P (u z)) := by
    rw [htor.difference_apply_comm htor', cov.difference_apply cov' hP,
      sub_apply]
  rw [← sub_eq_zero, add_sub_add_comm, hD, hZ, ← map_add, hF, map_zero]

end TauCeti.SmoothTwoForm

end
