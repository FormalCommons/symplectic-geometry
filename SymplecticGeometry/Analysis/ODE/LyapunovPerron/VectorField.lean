/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovPerron.Local
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# The radii of the local invariant graphs of a vector field

This file is a part of Tau Ceti's file `TauCeti/Analysis/ODE/LyapunovPerron/VectorField.lean`, as
of the commit `9417c6f053b8` of Tau Ceti, the version that this library is pinned to. It contains
the step of that file that chooses the radii of the local stable and unstable graphs of a vector
field at a hyperbolic zero, and not the graph theorems themselves, which the library takes from
Tau Ceti:

* `TauCeti.exists_pos_two_mul_mul_lt`: a positive Lipschitz constant small enough for the cut-off
  Lyapunov–Perron construction;
* `TauCeti.exists_vectorField_remainder_data`: the radii for the remainder `z ↦ V (x + z) - A z`
  of a `C^n` vector field at a point where its derivative is `A`.

Tau Ceti's file says where its construction comes from, and this holds for the radii step kept
here: "This is the vector-field form of the localization argument used for gradients in
`TauCeti.Analysis.Calculus.Morse.LocalInvariantManifold`." There the same step is a part of the
`private` declaration `TauCeti.IsNondegenerateCriticalPoint.exists_lyapunovPerronData`.

The two declarations are stated under their Tau Ceti names and namespace, with Tau Ceti's
statements, proofs and docstrings. The one change is that they are public, where Tau Ceti's are
`private`, since `SymplecticGeometry/Analysis/ODE/LyapunovPerron/ParameterDerivative.lean` uses
them; the imports are those of Tau Ceti's file that these declarations need. Because of it, a
move of Tau Ceti past this commit keeps this file: it can be deleted only once Tau Ceti makes
these declarations public.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, second edition,
  Springer, 2006, §4.3 (the stable-manifold theorem and the dependence of invariant manifolds
  on the vector field).
* W. A. Coppel, *Dichotomies in Stability Theory*, Springer, 1978, Chapter 5
  (the Lyapunov–Perron construction).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : E → E} {x : E} {n : ℕ} {A : E →L[ℝ] E} {K α : ℝ≥0}

/-- A positive Lipschitz constant small enough for the cut-off Lyapunov--Perron construction with
dichotomy constants `K` and `α`. -/
theorem exists_pos_two_mul_mul_lt (hα : 0 < α) :
    ∃ ε : ℝ≥0, 0 < ε ∧ 2 * K * (ε * 2) < α := by
  refine ⟨α / (8 * (K + 1)), by positivity, ?_⟩
  have hαR : (0 : ℝ) < α := hα
  apply NNReal.coe_lt_coe.1
  push_cast
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg α.coe_nonneg K.coe_nonneg]

/-- Local regularity makes the nonlinear remainder small on a ball, of radius at most a given
`R > 0`, and uniformly smooth there; the smaller graph-parameter ball stays strictly inside that
ball. -/
theorem exists_vectorField_remainder_data (hn : 1 ≤ n) (hV : ContDiffAt ℝ n V x)
    (hA : HasFDerivAt V A x) (hα : 0 < α) {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℝ≥0, ∃ r > 0, r ≤ R ∧ ∃ ρ > 0,
      LipschitzOnWith ε (fun z ↦ V (x + z) - A z) (closedBall 0 r) ∧
      HasFDerivAt (fun z ↦ V (x + z) - A z) (0 : E →L[ℝ] E) 0 ∧
      2 * K * (ε * 2) < α ∧
      UniformContDiffOn ℝ n (fun z ↦ V (x + z) - A z) (ball 0 r) ∧
      (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ρ < r ∧
      (∀ z ∈ closedBall (0 : E) ρ,
        (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖z‖ < r) := by
  let N : E → E := fun z ↦ V (x + z) - A z
  have hN : ContDiffAt ℝ n N 0 := by
    have hVx : ContDiffAt ℝ n V (x + 0) := by simpa using hV
    exact (hVx.comp 0 (contDiffAt_const.add contDiffAt_id)).sub A.contDiff.contDiffAt
  have hN' : HasFDerivAt N (0 : E →L[ℝ] E) 0 := hA.hasFDerivAt_comp_add_sub_zero
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_two_mul_mul_lt (K := K) hα
  have hN1 : ContDiffAt ℝ 1 N 0 := hN.of_le (by exact_mod_cast hn)
  obtain ⟨s, hs, hNs⟩ := (hN1.hasStrictFDerivAt hN' one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt
    ε (by simpa using hε)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨r₂, hr₂, hNn⟩ := hN.exists_uniformContDiffOn_closedBall
  let r := min (min (r₁ / 2) r₂) R
  have hr : 0 < r := lt_min (lt_min (by positivity) hr₂) hR
  obtain ⟨ρ, hρ, hρr, hball⟩ := exists_pos_lyapunovPerronBound_mul_lt (E := E) hsmall hr
  refine ⟨ε, r, hr, min_le_right _ _, ρ, hρ, hNs.mono ?_, hN', hsmall, hNn.mono ?_, hρr, hball⟩
  · exact (closedBall_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans_lt
      (by linarith))).trans hr₁s
  · exact ball_subset_closedBall.trans (closedBall_subset_closedBall
      ((min_le_left _ _).trans (min_le_right _ _)))

end TauCeti

end
