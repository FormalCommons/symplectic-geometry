/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Hom.Set
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Smooth increasing bijections of the real line

A `Cⁿ` function `f : ℝ → ℝ`, `n ≠ 0`, with positive derivative everywhere, that tends to `-∞` at
`-∞` and to `∞` at `∞`, is an order isomorphism of `ℝ` whose inverse is again `Cⁿ`
(`ContDiff.exists_orderIso_eq_contDiff_symm`). It is strictly increasing by the mean value
theorem and onto by the intermediate value theorem, so `StrictMono.orderIsoOfSurjective` makes it
an order isomorphism, and the inverse function theorem `Homeomorph.contDiff_symm_deriv` makes its
inverse `Cⁿ`.

The proof adapts that of the private lemma `exists_orderIso_speed_eq_div` of Tau Ceti, in
`TauCeti/Geometry/Manifold/Riemannian/PositiveScalarCurvature/Bending/Reparametrization.lean`,
and the statement has the shape of the private lemma `exists_orderIso_straightenReal` of Tau Ceti,
in `TauCeti/Geometry/Diffeomorphism/Interval.lean`.

The inverse of an order isomorphism `e` of `ℝ` has derivative `f'⁻¹` at `y` wherever `e` has a
nonzero derivative `f'` at `e.symm y` (`OrderIso.hasDerivAt_symm`), so it has positive derivative
at `y` wherever `e` has positive derivative at `e.symm y` (`OrderIso.deriv_symm_pos`).
-/

public section

open Filter

/-- A `Cⁿ` function `f : ℝ → ℝ`, `n ≠ 0`, with positive derivative everywhere, that tends to `-∞`
at `-∞` and to `∞` at `∞`, is an order isomorphism of `ℝ` with `Cⁿ` inverse. -/
theorem ContDiff.exists_orderIso_eq_contDiff_symm {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hn : n ≠ 0) (hf' : ∀ x, 0 < deriv f x)
    (hbot : Tendsto f atBot atBot) (htop : Tendsto f atTop atTop) :
    ∃ e : ℝ ≃o ℝ, ⇑e = f ∧ ContDiff ℝ n e.symm := by
  have hd := hf.differentiable hn
  set e := (strictMono_of_deriv_pos hf').orderIsoOfSurjective f
    (hf.continuous.surjective htop hbot)
  have he : ⇑e.toHomeomorph = f := by
    rw [OrderIso.coe_toHomeomorph, StrictMono.coe_orderIsoOfSurjective]
  refine ⟨e, StrictMono.coe_orderIsoOfSurjective _ _ _, ?_⟩
  rw [← OrderIso.coe_toHomeomorph_symm]
  exact e.toHomeomorph.contDiff_symm_deriv (fun x ↦ (hf' x).ne')
    (fun x ↦ he ▸ (hd x).hasDerivAt) (he ▸ hf)

/-- If an order isomorphism `e` of `ℝ` has derivative `f' ≠ 0` at `e.symm y`, then its inverse
has derivative `f'⁻¹` at `y`. -/
theorem OrderIso.hasDerivAt_symm (e : ℝ ≃o ℝ) {y f' : ℝ} (hf : HasDerivAt e f' (e.symm y))
    (hf' : f' ≠ 0) : HasDerivAt e.symm f'⁻¹ y :=
  HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt hf hf'
    (Eventually.of_forall e.apply_symm_apply)

/-- If an order isomorphism `e` of `ℝ` is differentiable at `e.symm y` with positive derivative
there, then its inverse has positive derivative at `y`. -/
theorem OrderIso.deriv_symm_pos (e : ℝ ≃o ℝ) {y : ℝ} (he : DifferentiableAt ℝ e (e.symm y))
    (he' : 0 < deriv e (e.symm y)) : 0 < deriv e.symm y := by
  rw [(e.hasDerivAt_symm he.hasDerivAt he'.ne').deriv]
  exact inv_pos.2 he'

end
