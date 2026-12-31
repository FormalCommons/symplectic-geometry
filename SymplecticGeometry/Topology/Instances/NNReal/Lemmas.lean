/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The positive reals of `ℝ≥0` as an open subset of `ℝ`

The coercion `ℝ≥0 → ℝ` is not an open map, since its range is the closed half-line, but on the
open set `Set.Ioi 0` of positive elements it is a homeomorphism onto the open set `Set.Ioi 0` of
`ℝ`, with inverse `Real.toNNReal`. `NNReal.coeOpenPartialHomeomorph` is this chart, with its
value, inverse, source and target as `simp` and `mfld_simps` lemmas. It is the chart of `ℝ≥0`
near a positive point, where the half-line looks like the line.
-/

public section

open Set

namespace NNReal

/-- The coercion `ℝ≥0 → ℝ` as an open partial homeomorphism between the positive elements of
`ℝ≥0` and the positive reals, with inverse `Real.toNNReal`. -/
def coeOpenPartialHomeomorph : OpenPartialHomeomorph ℝ≥0 ℝ where
  toFun y := y
  invFun := Real.toNNReal
  source := Ioi 0
  target := Ioi 0
  map_source' _ hy := NNReal.coe_pos.2 hy
  map_target' _ ht := Real.toNNReal_pos.2 ht
  left_inv' _ _ := Real.toNNReal_coe
  right_inv' _ ht := Real.coe_toNNReal _ (le_of_lt ht)
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := NNReal.continuous_coe.continuousOn
  continuousOn_invFun := continuous_real_toNNReal.continuousOn

@[simp, mfld_simps]
theorem coe_coeOpenPartialHomeomorph : ⇑coeOpenPartialHomeomorph = ((↑) : ℝ≥0 → ℝ) :=
  (rfl)

@[simp, mfld_simps]
theorem coe_coeOpenPartialHomeomorph_symm :
    ⇑coeOpenPartialHomeomorph.symm = Real.toNNReal :=
  (rfl)

@[simp, mfld_simps]
theorem coeOpenPartialHomeomorph_source : coeOpenPartialHomeomorph.source = Ioi 0 :=
  (rfl)

@[simp, mfld_simps]
theorem coeOpenPartialHomeomorph_target : coeOpenPartialHomeomorph.target = Ioi 0 :=
  (rfl)

end NNReal

end
