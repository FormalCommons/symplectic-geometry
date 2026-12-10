/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Constant rescaling of compatible and Kähler forms

Tau Ceti's `TauCeti/Geometry/Symplectic/Manifold/Rescale.lean` shows that a nonzero constant
multiple of a nondegenerate or symplectic smooth two-form is again one
(`TauCeti.SmoothTwoForm.IsSymplectic.smul`). It also shows that a positive constant
multiple of a form compatible with a smooth almost complex structure `J` is compatible with `J`
(`TauCeti.SmoothTwoForm.Compatible.smul`). This file adds that a positive constant multiple of a
form Kähler for `J` is again Kähler for `J`, and the converse for compatibility. Positivity
is needed, since `-σ` tames `-J` and not `J`.

## Main results

* `TauCeti.SmoothTwoForm.compatible_smul_iff`: for `c > 0`, `c • σ` is compatible with `J` if
  and only if `σ` is.
* `TauCeti.SmoothTwoForm.IsKahler.smul`: `c • σ` is Kähler for `J` for `c > 0`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017]
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- For `c > 0`, `c • σ` is compatible with `J` if and only if `σ` is. -/
@[simp]
theorem compatible_smul_iff (c : ℝ) (hc : 0 < c) : (c • σ).Compatible J ↔ σ.Compatible J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h.smul (inv_pos.2 hc)

/-- A positive constant multiple of a Kähler form for `J` is a Kähler form for `J`. -/
theorem IsKahler.smul [FiniteDimensional ℝ E] (h : σ.IsKahler J) (c : ℝ) (hc : 0 < c) :
    (c • σ).IsKahler J :=
  ⟨h.isClosed.smul c, h.compatible.smul hc, h.nijenhuis_eq_zero⟩

end SmoothTwoForm

end TauCeti

end
