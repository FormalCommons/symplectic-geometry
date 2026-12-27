/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.BarTent

/-!
# Scaling the tent function of an interval

Tau Ceti's tent function `TauCeti.barTent p t = max 0 (min (t - p.1) (p.2 - t))` is positively
homogeneous: scaling the bar and the time by `c ≥ 0` scales the value by `c`
(`TauCeti.barTent_smul`).
-/

public section

namespace TauCeti

/-- Scaling the bar `p` and the time `t` by `c ≥ 0` scales the tent value by `c`. -/
theorem barTent_smul {c : ℝ} (hc : 0 ≤ c) (p : ℝ × ℝ) (t : ℝ) :
    barTent (c • p) (c * t) = c * barTent p t := by
  rw [barTent_def, barTent_def, mul_max_of_nonneg _ _ hc, mul_zero, mul_min_of_nonneg _ _ hc]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_sub]

end TauCeti

end
