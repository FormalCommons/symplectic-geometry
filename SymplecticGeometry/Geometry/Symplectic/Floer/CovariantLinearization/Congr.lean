/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization

/-!
# The covariant linearization depends on the Floer data only at the point

Tau Ceti's covariant linearization `TauCeti.SmoothTwoForm.floerLinearization` of the Floer
operator, at a point `z` of the domain, uses the almost complex structures `J` and the
Hamiltonians `Ks`, `Kt` only through their values `J z`, `Ks z`, `Kt z` at `z`, as fields on the
target. So it does not change when the data are replaced by data that agree with them at `z`
(`TauCeti.SmoothTwoForm.floerLinearization_congr_data`). This is the covariant counterpart of Tau
Ceti's `TauCeti.SymplecticForm.floerLinearization_congr_data`, whose proof it adapts.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator
  of a Floer cylinder).
-/

public section

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- **The covariant linearization at `z` sees the Floer data only at `z`.** If the endomorphism
fields `J`, `J'` and the Hamiltonians `Ks`, `Ks'` and `Kt`, `Kt'` agree at the point `z` of the
domain, then the covariant linearizations of the Floer operator for the two sets of data agree at
`z`, for every map `u` and field `ξ` along it. -/
theorem floerLinearization_congr_data (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {J J' : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {Ks Ks' Kt Kt' : ℝ × ℝ → M → ℝ} (u : ℝ × ℝ → M) (ξ : ∀ z, TangentSpace I (u z))
    {z : ℝ × ℝ} (hJ : J z = J' z) (hKs : Ks z = Ks' z) (hKt : Kt z = Kt' z) :
    ω.floerLinearization cov J Ks Kt u ξ z = ω.floerLinearization cov J' Ks' Kt' u ξ z := by
  rw [floerLinearization_def, floerLinearization_def, hJ, hKs, hKt]

end TauCeti.SmoothTwoForm

end
