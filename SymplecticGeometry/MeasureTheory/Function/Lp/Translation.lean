/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Translation invariance of the `Lᵖ` seminorm on a set

This file is a part of Tau Ceti's `TauCeti/MeasureTheory/Function/Lp/Translation.lean`, copied
from commit `a17319a4c1f6022213dfc56dc59702ef76c313ac`, which the pinned version of Tau Ceti
does not have. It holds `MeasureTheory.eLpNorm_comp_add_right_restrict_preimage`: for a
right-invariant measure, the `Lᵖ` seminorm of `f (· + h)` on the preimage of a set `t` under
`x ↦ x + h` is that of `f` on `t`.

Changes from Tau Ceti's file: only this declaration is taken, so the module docstring is this
one and the imports are the Mathlib modules that it uses. Its statement, proof and docstring are
unchanged.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Proposition 9.3; L. C. Evans, *Partial Differential Equations*, Chapter 5.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

namespace MeasureTheory

/-- For a right-invariant measure, translation preserves the `Lᵖ` seminorm on a set: the seminorm
of `f (· + h)` on the preimage of `t` is that of `f` on `t`. -/
theorem eLpNorm_comp_add_right_restrict_preimage {E ε : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] {mu : Measure E} [mu.IsAddRightInvariant] [TopologicalSpace ε]
    [ContinuousENorm ε] {p : ℝ≥0∞} (f : E → ε) (h : E) (t : Set E) :
    eLpNorm (fun x ↦ f (x + h)) p (mu.restrict ((· + h) ⁻¹' t)) = eLpNorm f p (mu.restrict t) := by
  have hmap := (measurableEmbedding_addRight h).eLpNorm_map_measure (g := f) (p := p)
    (μ := mu.restrict ((· + h) ⁻¹' t))
  rw [((measurePreserving_add_right mu h).restrict_preimage_emb
    (measurableEmbedding_addRight h) t).map_eq] at hmap
  exact hmap.symm

end MeasureTheory

end

end
