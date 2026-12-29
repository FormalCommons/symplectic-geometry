/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.AcrossNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.GluedNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.SameComponent

/-!
# Equal cross ratios of the regluing with an extra point give proportional vectors

Let `C` be a stable tree of spheres, with invertible matrices `Z e` of Möbius coordinates at the
branches of its nodes, and `y` homogeneous coordinates of its special points such that two special
points of one component with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`.
Write `x₀ j = y (inr (inr j))`, and `T v v'` for the transition matrix from `v'` to `v` of the
branch matrices of the moved coordinate matrices `Z e * !![1, σ e; 0, 1]` and of `τ`.

For `((σ, τ), x)` near `((0, 0), x₀)`, uniformly in the points, if the cross ratios of the
regluing with an extra point at `w` on `v` and at `w'` on `v'` are equal, then
`T v v' *ᵥ w'` and `w` are linearly dependent
(`TreeCurve.eventually_det_transitionMatrix_mulVec_eq_zero_of_reglueMoveCrossRatios_eq`).

The proof combines three results. If a node on the path from `v` to `v'` stays, the cross ratios
differ (`TreeCurve.eventually_reglueMoveCrossRatios_ne_of_crosses_of_ne_zero`). Otherwise every
node on the path is glued, and the extra point at `w'` on `v'` gives the same cross ratios as the
extra point at `T v v' *ᵥ w'` on `v` (`TreeCurve.reglueMoveCrossRatios_eq_transitionMatrix_mulVec`).
Then either that vector is zero, or the case of one component applies
(`TreeCurve.eventually_det_eq_zero_of_reglueMoveCrossRatios_eq`).

## Main results

* `TreeCurve.eventually_det_transitionMatrix_mulVec_eq_zero_of_reglueMoveCrossRatios_eq`:
  near `((0, 0), x₀)`, equal cross ratios of the regluing with an extra point at `w` on `v` and
  at `w'` on `v'` give `(Matrix.of ![T v v' *ᵥ w', w]).det = 0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology Matrix TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `((0, 0), x₀)`, equal cross ratios of the regluing with an extra point give
proportional transported vectors.** Let `C` be stable, let every `Z e` be invertible, and let `y`
be homogeneous coordinates of the special points such that two special points of one component
with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. For `((σ, τ), x)` near
`((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`: for components `v` and `v'`, points `z` of `v` and
`z'` of `v'` that are not special, and any `w` and `w'`, if the cross ratios of the regluing
with the extra point at `w` on `v` and at `w'` on `v'` are equal, then `T *ᵥ w'` and `w` are
linearly dependent, where `T` is the transition matrix from `v'` to `v` of the branch matrices of
`Z e * !![1, σ e; 0, 1]` and `τ`. The neighbourhood does not depend on `v`, `v'`, `z`, `z'`, `w`
or `w'`. -/
theorem eventually_det_transitionMatrix_mulVec_eq_zero_of_reglueMoveCrossRatios_eq [Fintype K]
    [Fintype M] (hC : C.IsStable) (hZdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ {v v' : C.V} {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
        (hz' : z' ∉ C.marking.specialPoints v') {w w' : Fin 2 → ℂ},
        C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w =
          C.reglueMoveCrossRatios hz' y Z p.1.1 p.1.2 p.2 w' →
        (Matrix.of ![C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1])
          p.1.2) v v' *ᵥ w', w]).det = 0 := by
  filter_upwards [C.eventually_det_eq_zero_of_reglueMoveCrossRatios_eq y hy hZ hC,
    C.eventually_reglueMoveCrossRatios_ne_of_crosses_of_ne_zero y hy hZ hC hZdet]
    with p hsame hstay v v' z z' hz hz' w w' h
  -- If `w = 0`, the second row vanishes.
  rcases eq_or_ne w 0 with rfl | hw
  · simp [det_fin_two]
  -- A node on the path from `v` to `v'` that stays makes the cross ratios differ.
  by_cases hτ : ∀ e, (serreGraph C.data).Crosses v v' e → p.1.2 e.1 ≠ 0
  swap
  · push Not at hτ
    obtain ⟨e, he, hτe⟩ := hτ
    exact absurd h (hstay he hτe hz hz' w' hw)
  -- Otherwise the extra point moves to `v` by the transition matrix.
  rw [C.reglueMoveCrossRatios_eq_transitionMatrix_mulVec hz hz' y Z p.1.1 p.1.2 p.2 hZdet hτ]
    at h
  by_cases h0 : C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2)
    v v' *ᵥ w' = 0
  · simp [h0, det_fin_two]
  · exact hsame v hz hz hw h0 h

end TreeCurve

end SymplecticGeometry.StableCurve

end
