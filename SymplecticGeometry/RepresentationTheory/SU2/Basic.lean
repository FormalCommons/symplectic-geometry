/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Basic

/-!
# The torus element of `SU(2)` at angle `π`

Facts about Tau Ceti's maximal torus of `SU(2)`, `TauCeti.SU2.torusExp θ = diag(e^{iθ}, e^{-iθ})`,
at the angles `π` and `-π`.

## Main results

* `TauCeti.SU2.torusExp_pi_ne_one` and `TauCeti.SU2.torusExp_neg_pi_ne_one`: the torus elements
  at `π` and at `-π` are not the identity.
-/

public section

open Real

namespace TauCeti.SU2

/-- The torus element `diag(e^{iπ}, e^{-iπ})` of `SU(2)` is not the identity. -/
theorem torusExp_pi_ne_one : torusExp π ≠ 1 := by
  intro h
  have h' := coe_torusExp_pi
  rw [h, OneMemClass.coe_one] at h'
  have h₀ : (1 : ℂ) = -1 := by simpa using congrFun₂ h' 0 0
  norm_num at h₀

/-- The torus element `diag(e^{-iπ}, e^{iπ})` of `SU(2)` is not the identity. -/
theorem torusExp_neg_pi_ne_one : torusExp (-π) ≠ 1 := by
  rw [torusExp_neg, inv_ne_one]
  exact torusExp_pi_ne_one

end TauCeti.SU2

end
