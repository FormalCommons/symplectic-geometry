/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.BirthDeath.Point

/-!
# Birth–death points from a kernel vector

Tau Ceti's `TauCeti.IsBirthDeathPoint F u` asks that `F` be `C³` at a critical point `u`, that
the kernel of the Hessian `D²F(u)` have dimension one, and that the cubic term `D³F(u)(v, v, v)`
be nonzero for every nonzero `v` in that kernel. Tau Ceti derives from the predicate that the
kernel is spanned by any of its nonzero vectors (`TauCeti.IsBirthDeathPoint.ker_eq_span_singleton`).
This file goes the other way: when one vector `e` spans the kernel, it is enough to check the cubic
term on `e`.

## Main results

* `TauCeti.IsBirthDeathPoint.of_ker_eq_span_singleton`: a `C³` critical point whose Hessian has
  the kernel `ℝ ∙ e`, with `D³F(u)(e, e, e) ≠ 0`, is a birth–death point.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS 39 (1970), 5–173.
-/

public section

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Birth–death points from a kernel vector.** If `F` is `C³` at a critical point `u`, the
kernel of the Hessian `D²F(u)` is the line spanned by `e`, and `D³F(u)(e, e, e) ≠ 0`, then `u` is a
birth–death point of `F`. -/
theorem TauCeti.IsBirthDeathPoint.of_ker_eq_span_singleton {F : E → ℝ} {u e : E}
    (hF : ContDiffAt ℝ 3 F u) (hc : fderiv ℝ F u = 0)
    (hker : (fderiv ℝ (fderiv ℝ F) u).ker = ℝ ∙ e)
    (h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ F)) u e e e ≠ 0) : TauCeti.IsBirthDeathPoint F u := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at h3
  refine ⟨hF, hc, by rw [hker, finrank_span_singleton he], fun v hv h0 ↦ ?_⟩
  have hvK : v ∈ (fderiv ℝ (fderiv ℝ F) u).ker := LinearMap.mem_ker.2 hv
  rw [hker] at hvK
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvK
  simp [h3] at h0
  simp [h0]

end
