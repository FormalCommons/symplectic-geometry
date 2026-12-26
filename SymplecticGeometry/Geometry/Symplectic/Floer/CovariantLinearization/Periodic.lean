/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Translate

/-!
# Periodicity of the covariant linearization of the Floer operator

Tau Ceti's covariant linearization `TauCeti.SmoothTwoForm.floerLinearization` of the Floer
operator, at a point `(s, t)`, has period `T` in `t` when the map, the field along it, the
endomorphism field and the two Hamiltonians have period `T` in `t`
(`TauCeti.SmoothTwoForm.floerLinearization_mk_add_period`). This is how the linearized operator of
a Floer cylinder, written on `ℝ × ℝ`, descends to the cylinder `ℝ × ℝ/ℤ`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator
  of a Floer cylinder).
-/

public section

open CovariantDerivative

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)} {T : ℝ}

/-- **The covariant linearization is periodic in `t`.** If the map `u`, the field `ξ` along it,
the endomorphism field `J` and the Hamiltonians `Ks` and `Kt` have period `T` in the second
coordinate, then so does the covariant linearization of the Floer operator on `ξ`. -/
theorem floerLinearization_mk_add_period (hu : ∀ s t, u (s, t + T) = u (s, t))
    (hξ : ∀ s t, ξ (s, t + T) = ξ (s, t)) (hJ : ∀ s t, J (s, t + T) = J (s, t))
    (hKs : ∀ s t, Ks (s, t + T) = Ks (s, t)) (hKt : ∀ s t, Kt (s, t + T) = Kt (s, t))
    (s t : ℝ) :
    ω.floerLinearization cov J Ks Kt u ξ (s, t + T) =
      ω.floerLinearization cov J Ks Kt u ξ (s, t) := by
  have hus : (fun r ↦ u (r, t + T)) = fun r ↦ u (r, t) := funext fun r ↦ hu r t
  have hξs : (fun r ↦ ξ (r, t + T)) = fun r ↦ ξ (r, t) := funext fun r ↦ hξ r t
  have hut : (fun r ↦ u (s, r + T)) = fun r ↦ u (s, r) := funext fun r ↦ hu s r
  have hξt : (fun r ↦ ξ (s, r + T)) = fun r ↦ ξ (s, r) := funext fun r ↦ hξ s r
  rw [floerLinearization_def, floerLinearization_def]
  dsimp only
  rw [← alongCurve_comp_add_const cov (fun r ↦ u (s, r)) (fun r ↦ ξ (s, r)) T t,
    ← Manifold.curveVelocity_comp_add_right I (fun r ↦ u (s, r)) t T, hus, hξs, hut, hξt, hJ,
    hKs, hKt, hu s t, hξ s t]

end TauCeti.SmoothTwoForm

end
