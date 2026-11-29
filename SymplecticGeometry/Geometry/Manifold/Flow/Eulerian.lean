/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Eulerian

/-!
# Reparametrizations of the Eulerian field

Two rules for Tau Ceti's Eulerian velocity field `X_t = (∂_t φ_t) ∘ φ_t⁻¹` of a family `φ` of
bijections of a manifold (`TauCeti.eulerianField`), beside those of Tau Ceti's
`TauCeti/Geometry/Manifold/Flow/Eulerian.lean`.

## Main results

* `TauCeti.eulerianField_const_trans`: composing every map of the family on the right with a fixed
  bijection `g` does not change the Eulerian field: `X_(φ ∘ g) = X_φ`.
* `TauCeti.eulerianField_comp_apply`: the chain rule for a change of time. For a curve `g` of
  times with derivative `w` at `s`, the Eulerian field of `u ↦ φ_(g u)` at time `s` is `w` times
  the Eulerian field of `φ` at time `g s`.

The proof of `eulerianField_const_trans` is the step `hright` of Tau Ceti's proof of
`Equiv.eulerianField_conj`. The proof of `eulerianField_comp_apply` reads both fields as
differentials of the uncurried family, as Tau Ceti's
`TauCeti.eulerianField_apply_eq_mfderiv_apply_mk_zero` does.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.1.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {φ : ℝ → M ≃ M}

/-- Composing every map of a family `φ` on the right with a fixed bijection `g` does not change
its Eulerian field: the family `u ↦ φ_u ∘ g` has the Eulerian field of `φ`. -/
@[simp]
theorem eulerianField_const_trans (g : M ≃ M) :
    eulerianField I (fun u ↦ g.trans (φ u)) = eulerianField I φ := by
  funext t y
  simp only [eulerianField_def, Equiv.trans_apply, Equiv.symm_trans_apply]
  rw [g.apply_symm_apply]

/-- **The Eulerian field under a change of time.** Let `g` be a curve of times with derivative `w`
at `s`, and let the family `(t, x) ↦ φ_t x` be differentiable at `(g s, φ_(g s)⁻¹ y)`. Then the
Eulerian field of the reparametrized family `u ↦ φ_(g u)` at time `s` and at `y` is `w` times the
Eulerian field of `φ` at time `g s` and at `y`. -/
theorem eulerianField_comp_apply {g : ℝ → ℝ} {w s : ℝ} {y : M}
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ φ p.1 p.2)
      (g s, (φ (g s)).symm y))
    (hg : HasDerivAt g w s) :
    eulerianField I (fun u ↦ φ (g u)) s y = w • eulerianField I φ (g s) y := by
  rw [eulerianField_def, eulerianField_def,
    hφ.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero (f := fun q x ↦ φ q x) hg,
    hφ.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero (f := fun q x ↦ φ q x) (g := fun u ↦ u)
      (hasDerivAt_id' (g s))]
  have hv : ((w, 0) : ℝ × E) = w • ((1, 0) : ℝ × E) := by simp
  exact (congrArg _ hv).trans (map_smul _ w _)

end TauCeti

end
