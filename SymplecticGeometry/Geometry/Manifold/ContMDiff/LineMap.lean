/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smoothness along a segment

A map from a real normed space to a manifold that is `C^n` on a set containing a segment is `C^n`
along the segment. The smoothness of `x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (g x)` for maps on a
manifold is Tau Ceti's `ContMDiff.lineMap`.

## Main results

* `ContMDiffOn.comp_lineMap`: for `g : W → M` that is `C^n` on a set containing the segment from
  `p` to `q`, the curve `t ↦ g (AffineMap.lineMap p q t)` is `C^n` on `[0, 1]`. For the inverse
  of a chart, smooth on the chart's target, this is the preimage of a segment of the target.
-/

public section

open scoped Manifold

section Segment

variable {n : WithTop ℕ∞}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map `g` from a real normed space `W` to a manifold that is `C^n` on a set `s` containing
the segment from `p` to `q` is `C^n` along it: the curve `t ↦ g (AffineMap.lineMap p q t)`, that
is `t ↦ g (p + t • (q - p))`, is `C^n` on `[0, 1]`. -/
theorem ContMDiffOn.comp_lineMap {g : W → M'} {s : Set W} (hg : ContMDiffOn 𝓘(ℝ, W) I' n g s)
    {p q : W} (hpq : segment ℝ p q ⊆ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I' n (fun t : ℝ ↦ g (AffineMap.lineMap p q t)) (Set.Icc 0 1) :=
  hg.comp (AffineMap.contDiff_lineMap p q).contMDiff.contMDiffOn
    fun _ ht ↦ hpq (lineMap_mem_segment ℝ p q ht)

end Segment

end
