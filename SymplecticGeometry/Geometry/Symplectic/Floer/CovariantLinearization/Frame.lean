/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization

/-!
# The covariant linearization on a frame applied to a fixed vector

Let `Φ w : F →L[ℝ] T_{u w} M` be a family of linear maps along a map `u : ℝ × ℝ → M`, such as a
frame of `u^* TM`. Applying Tau Ceti's covariant linearization
`TauCeti.SmoothTwoForm.floerLinearization` of the Floer operator to the field `w ↦ Φ w a` along
`u` gives, at a point `z`, a map `a ↦ D (w ↦ Φ w a) z` from `F` to `T_{u z} M`. This file shows
that it is `ℝ`-linear when the coordinate readings of the fields `w ↦ Φ w a` are differentiable
along the two coordinate lines through `z`
(`TauCeti.SmoothTwoForm.isLinearMap_floerLinearization_apply`). When `Φ z` is invertible,
composing this map with `(Φ z)⁻¹` gives the zeroth-order term `S` of the linearized operator
read in the frame, as in Tau Ceti's `TauCeti.SmoothTwoForm.floerLinearization_apply_apply`; the
linearity shown here is what makes such a zeroth-order term a linear map.

The proof applies Tau Ceti's `TauCeti.SmoothTwoForm.floerLinearization_add` and
`TauCeti.SmoothTwoForm.floerLinearization_smul` to the fields `w ↦ Φ w a`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator
  in a trivialization along a Floer cylinder).
-/

public section

open TauCeti.Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
  (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M} {z : ℝ × ℝ}

/-- **The covariant linearization on a frame is linear in the vector.** For a family of linear
maps `Φ w : F →L[ℝ] T_{u w} M` whose fields `w ↦ Φ w a` have coordinate readings differentiable
along the two coordinate lines through `z`, the map `a ↦ D (w ↦ Φ w a) z`, with `D` the
covariant linearization of the Floer operator at `u`, is `ℝ`-linear. -/
theorem isLinearMap_floerLinearization_apply (Φ : ∀ w, F →L[ℝ] TangentSpace I (u w))
    (hΦs : ∀ a, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ u (s, z.2)) (fun s ↦ Φ (s, z.2) a) (u z)) z.1)
    (hΦt : ∀ a, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun t ↦ u (z.1, t)) (fun t ↦ Φ (z.1, t) a) (u z)) z.2) :
    IsLinearMap ℝ fun a ↦ ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w a) z where
  map_add a b := by
    simp_rw [map_add]
    exact ω.floerLinearization_add cov J Ks Kt u (fun w ↦ Φ w a) (fun w ↦ Φ w b) z
      (hΦs a) (hΦs b) (hΦt a) (hΦt b)
  map_smul r a := by
    simp_rw [map_smul]
    exact ω.floerLinearization_smul cov J Ks Kt u (fun w ↦ Φ w a) z r

end TauCeti.SmoothTwoForm

end
