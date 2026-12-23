/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Topology.Homotopy.AddCircle
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence

/-!
# Integrals along the loops of a cylinder converging to a circle map

Let `w : ℝ × ℝ → X` be continuous, and let `w (s, t')` tend to `x.toLoop t` as `s` tends along a
filter `l` and `t'` to `t` together, for every `t ∈ [0, 1]`, where `x : C(AddCircle 1, X)`. Then
for a continuous time-dependent function `H` on `X` with values in a real normed space, the
integrals `∫₀¹ H t (w (s, t)) dt` converge along `l` to `∫₀¹ H t (x t) dt`
(`SymplecticGeometry.tendsto_intervalIntegral_of_tendsto_toLoop`).

This is the form in which the ends of a cylinder are given to
`SymplecticGeometry.CylinderClass.ofAsymptotic`, so the lemma gives the Hamiltonian terms at the
two ends of a Floer cylinder.

The statement and the opening of the proof follow Tau Ceti's
`TauCeti.tendsto_intervalIntegral_of_tendsto_cylinderLoops`, which takes convergence of the loops
in `C(I, X)` and real-valued `H`; both rest on Tau Ceti's
`TauCeti.tendsto_intervalIntegral_comp_of_tendsto_prod`.
-/

public section

open Set Function Filter Topology

namespace SymplecticGeometry

/-- **The integrals along the loops of a cylinder converging to a circle map.** Let `w` be a
continuous cylinder whose values converge, near every `t ∈ [0, 1]` and along a countably
generated filter `l` in `s`, to the loop `x : C(AddCircle 1, X)` at `t`. Then for a continuous
time-dependent function `H`, the integrals `∫₀¹ H t (w (s, t)) dt` converge along `l` to
`∫₀¹ H t (x t) dt`. -/
theorem tendsto_intervalIntegral_of_tendsto_toLoop {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : ℝ → X → F} (hH : Continuous (uncurry H))
    {w : ℝ × ℝ → X} (hw : Continuous w) {l : Filter ℝ} [l.IsCountablyGenerated]
    {x : C(AddCircle (1 : ℝ), X)}
    (h : ∀ t : unitInterval, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))) :
    Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H t (w (s, t))) l
      (𝓝 (∫ t in (0 : ℝ)..1, H t (x t))) := by
  refine TauCeti.tendsto_intervalIntegral_comp_of_tendsto_prod (γ := fun s t ↦ w (s, t)) hH
    (Eventually.of_forall fun s ↦ (by fun_prop : Continuous fun t : ℝ ↦ w (s, t)).continuousOn)
    fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simpa using (h ⟨t, ht⟩).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

end SymplecticGeometry

end
