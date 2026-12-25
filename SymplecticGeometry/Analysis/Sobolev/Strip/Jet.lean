/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet

/-!
# Norm bounds for jets on the strip

Bounds on the norm of the jet `TauCeti.StripSobolev.jet` of a map `ℝ × ℝ → V`.

## Main results

* `TauCeti.StripSobolev.norm_jet_smul_fst_le`: if `β` has derivative `β'` at `z.1` and `ξ` is
  differentiable at `z`, then the jet of `w ↦ β w.1 • ξ w` at `z` has norm at most
  `(|β z.1| + |β'|) ‖jet ξ z‖`.

## Proof

By `TauCeti.StripSobolev.jet_smul_fst`, the jet of `β(s) ξ` is `β(s) jet ξ` plus `β' ξ` placed in
the `s`-derivative slot, and the value `ξ z` has norm at most `‖jet ξ z‖`
(`TauCeti.StripSobolev.norm_le_norm_jet`). This is the argument of the private lemma
`norm_apply_jet_smul_fst_le` of Tau Ceti's `TauCeti/Analysis/Sobolev/Cylinder/Regularity.lean`,
without the operator applied to the jet and without the hypothesis `0 ≤ β ≤ 1`.

The argument is standard and follows no particular published source.
-/

public section

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The jet of a section multiplied by a function of `s`.** If `β` has derivative `β'` at
`z.1` and `ξ` is differentiable at `z`, then the jet of `w ↦ β w.1 • ξ w` at `z` has norm at most
`(|β z.1| + |β'|) ‖jet ξ z‖`. -/
theorem norm_jet_smul_fst_le {β : ℝ → ℝ} {β' : ℝ} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hβ : HasDerivAt β β' z.1) (hξ : DifferentiableAt ℝ ξ z) :
    ‖jet (fun w ↦ β w.1 • ξ w) z‖ ≤ (|β z.1| + |β'|) * ‖jet ξ z‖ := by
  have hs : ‖((0 : V), β' • ξ z, (0 : V))‖ ≤ |β'| * ‖jet ξ z‖ := by
    calc ‖((0 : V), β' • ξ z, (0 : V))‖ ≤ ‖β' • ξ z‖ := by simp [Prod.norm_def]
      _ = |β'| * ‖ξ z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |β'| * ‖jet ξ z‖ := by gcongr; exact norm_le_norm_jet ξ z
  rw [jet_smul_fst hβ hξ, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hs)
  rw [norm_smul, Real.norm_eq_abs]

end TauCeti.StripSobolev

end
