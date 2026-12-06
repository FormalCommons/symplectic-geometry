/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Domination by a finite multiple in `ℝ≥0∞`

`ENNReal.tendsto_nhds_zero_of_le_const_mul`: if `f ≤ C * g` eventually along a filter, with a
finite constant `C`, and `g` tends to `0`, then so does `f`. This is the extended nonnegative
real form of the squeeze `squeeze_zero'`.

`ENNReal.tendsto_nhds_zero_iff_of_le_const_mul`: if each of `f` and `g` is eventually at most a
finite multiple of the other, then `f` tends to `0` if and only if `g` does. Two-sided bounds of
this kind compare two norms that are equivalent up to constants.
-/

public section

open Filter Topology

namespace ENNReal

variable {α : Type*} {l : Filter α} {f g : α → ℝ≥0∞} {C : ℝ≥0∞}

/-- If `f` is eventually bounded by a finite constant `C` times `g`, and `g` tends to `0`, then
`f` tends to `0`. -/
theorem tendsto_nhds_zero_of_le_const_mul (hC : C ≠ ∞) (hfg : ∀ᶠ x in l, f x ≤ C * g x)
    (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  tendsto_nhds_bot_mono (by simpa using ENNReal.Tendsto.const_mul hg (.inr hC)) hfg

/-- If each of `f` and `g` is eventually bounded by a finite constant times the other, then `f`
tends to `0` if and only if `g` does. -/
theorem tendsto_nhds_zero_iff_of_le_const_mul {C' : ℝ≥0∞} (hC : C ≠ ∞) (hC' : C' ≠ ∞)
    (hfg : ∀ᶠ x in l, f x ≤ C * g x) (hgf : ∀ᶠ x in l, g x ≤ C' * f x) :
    Tendsto f l (𝓝 0) ↔ Tendsto g l (𝓝 0) :=
  ⟨tendsto_nhds_zero_of_le_const_mul hC' hgf, tendsto_nhds_zero_of_le_const_mul hC hfg⟩

end ENNReal

end
