/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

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
* `SymplecticGeometry.memLp_top_of_continuousOn_of_tendstoUniformlyOn`: a function continuous on
  the strip, with such limits at both ends, is essentially bounded on it.

The proof of the last result takes the steps that Tau Ceti's
`TauCeti.SymplecticForm.memLp_floerJetCoeff_const` takes inline: Tau Ceti's bound
`TauCeti.exists_forall_norm_le_of_tendstoUniformlyOn` on the strip, then the bound in `L^∞`.
-/

public section

open Filter MeasureTheory Set TauCeti.StripSobolev

namespace SymplecticGeometry

variable {X : Type*} [SeminormedAddCommGroup X] {f : ℝ × ℝ → X} {g : ℝ → X}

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

/-- A function continuous on the strip `ℝ × [0, 1]` that tends uniformly on `[0, 1]` to some
function of `t` both as `s → -∞` and as `s → +∞` is essentially bounded on the strip. -/
theorem memLp_top_of_continuousOn_of_tendstoUniformlyOn {gm gp : ℝ → X}
    (hf : ContinuousOn f (univ ×ˢ Icc 0 1))
    (hm : TendstoUniformlyOn (fun s t ↦ f (s, t)) gm atBot (Icc 0 1))
    (hp : TendstoUniformlyOn (fun s t ↦ f (s, t)) gp atTop (Icc 0 1)) :
    MemLp f ⊤ stripMeasure := by
  obtain ⟨C, hC⟩ := TauCeti.exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc hf hm hp
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ.prod measurableSet_Icc
  refine memLp_top_of_bound_eNorm (hf.aestronglyMeasurable hS) C.toNNReal
    (ae_restrict_of_forall_mem hS fun z hz ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC z.1 z.2 hz.2)

end SymplecticGeometry

end
