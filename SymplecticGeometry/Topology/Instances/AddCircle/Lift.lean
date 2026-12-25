/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lifting converging sequences from `AddCircle` to the real line

A family of points of `AddCircle p` that converges to the class of a real number `t₀` has lifts to
`ℝ` that converge to `t₀`. They are its images under `AddCircle.equivIco p (t₀ - p / 2)`, which is
continuous off its cut point (`AddCircle.continuousAt_equivIco`), and the cut point lies half a
period away from `t₀`.

## Main results

* `AddCircle.exists_coe_eq_tendsto_of_tendsto`: such lifts exist, along any filter.
-/

public section

open Filter Set Topology

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)]

/-- **Lifting a converging family from the circle.** If `t` tends to the class of `t₀` in
`AddCircle p` along a filter `l`, then `t` has lifts `t'` to `ℝ`, with `t' i` a representative of
`t i` for every `i`, that tend to `t₀` along `l`. -/
theorem exists_coe_eq_tendsto_of_tendsto {α : Type*} {l : Filter α} {t : α → AddCircle p}
    {t₀ : ℝ} (ht : Tendsto t l (𝓝 (t₀ : AddCircle p))) :
    ∃ t' : α → ℝ, (∀ i, (t' i : AddCircle p) = t i) ∧ Tendsto t' l (𝓝 t₀) := by
  have hp : 0 < p := Fact.out
  -- Cut the circle half a period away from `t₀`.
  set a : ℝ := t₀ - p / 2
  have hmem : t₀ ∈ Ico a (a + p) := ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  have hne : (t₀ : AddCircle p) ≠ (a : AddCircle p) := by
    rw [Ne, coe_eq_coe_iff_of_mem_Ico hmem (by simp [hp])]
    simp only [a]
    intro h
    linarith
  refine ⟨fun i ↦ equivIco p a (t i), fun i ↦ coe_equivIco, ?_⟩
  have h :=
    (continuous_subtypeVal.continuousAt.comp (continuousAt_equivIco p a hne)).tendsto.comp ht
  rwa [Function.comp_apply, equivIco_coe_of_mem hmem] at h

end AddCircle

end
