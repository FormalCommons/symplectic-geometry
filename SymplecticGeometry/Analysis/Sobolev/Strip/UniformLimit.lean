/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Sobolev.Strip.Jet

/-!
# Uniform limits at the ends of the strip

Let `f` be a function on `ℝ × ℝ` that tends, as `s → -∞` and as `s → +∞`, to functions of `t`
alone, uniformly for `t ∈ [0, 1]`. This file reads these limits on Tau Ceti's measure
`TauCeti.StripSobolev.stripMeasure` of the strip `ℝ × [0, 1]`, in the form that Tau Ceti's
cylinder parametrix takes them
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`).

## Main results

* `SymplecticGeometry.exists_ae_norm_sub_le_of_tendstoUniformlyOn_atBot`,
  `SymplecticGeometry.exists_ae_norm_sub_le_of_tendstoUniformlyOn_atTop`: for every `ε > 0`,
  `‖f z - g z.2‖ ≤ ε` for almost every point `z` of the strip far enough out on the end.
-/

public section

open Filter MeasureTheory Set TauCeti.StripSobolev

namespace SymplecticGeometry

variable {X : Type*} [NormedAddCommGroup X] {f : ℝ × ℝ → X} {g : ℝ → X}

/-- A function that tends uniformly on `[0, 1]` to `g` as `s → -∞` is, for every `ε > 0`, within
`ε` of `g z.2` at almost every point `z` of the strip with `z.1 < -R`, for some `R`. -/
theorem exists_ae_norm_sub_le_of_tendstoUniformlyOn_atBot
    (h : TendstoUniformlyOn (fun s t ↦ f (s, t)) g atBot (Icc 0 1)) :
    ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖f z - g z.2‖ ≤ ε := by
  intro ε hε
  obtain ⟨a, ha⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 h ε hε)
  refine ⟨-a, ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc) ?_⟩
  rintro ⟨s, t⟩ ⟨-, ht⟩ hs
  rw [← dist_eq_norm, dist_comm]
  exact (ha s (by simpa using hs.le) t ht).le

/-- A function that tends uniformly on `[0, 1]` to `g` as `s → +∞` is, for every `ε > 0`, within
`ε` of `g z.2` at almost every point `z` of the strip with `R < z.1`, for some `R`. -/
theorem exists_ae_norm_sub_le_of_tendstoUniformlyOn_atTop
    (h : TendstoUniformlyOn (fun s t ↦ f (s, t)) g atTop (Icc 0 1)) :
    ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖f z - g z.2‖ ≤ ε := by
  intro ε hε
  obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 h ε hε)
  refine ⟨a, ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc) ?_⟩
  rintro ⟨s, t⟩ ⟨-, ht⟩ hs
  rw [← dist_eq_norm, dist_comm]
  exact (ha s hs.le t ht).le

end SymplecticGeometry

end
