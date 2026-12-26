/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The distance to the kernel through a nonlinear right inverse

Banach's open mapping theorem gives a surjective continuous linear map between Banach spaces a
controlled, possibly nonlinear, right inverse (Mathlib's
`ContinuousLinearMap.NonlinearRightInverse`). This file shows that such a right inverse `fsymm` of
`f` bounds the distance of a vector `v` to the kernel of `f` by `fsymm.nnNorm * ‖f v‖`, since
`v - fsymm (f v)` lies in the kernel.

## Main results

* `ContinuousLinearMap.NonlinearRightInverse.infDist_ker_le`: the distance of `v` to `ker f` is
  at most `fsymm.nnNorm * ‖f v‖`.
-/

public section

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {σ : 𝕜 →+* 𝕜'} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜' F]

/-- If a continuous semilinear map `f` has a controlled right inverse `fsymm`, then the distance
of any vector `v` to the kernel of `f` is at most `fsymm.nnNorm * ‖f v‖`. -/
theorem ContinuousLinearMap.NonlinearRightInverse.infDist_ker_le {f : E →SL[σ] F}
    (fsymm : ContinuousLinearMap.NonlinearRightInverse f) (v : E) :
    Metric.infDist v (f.ker : Set E) ≤ fsymm.nnNorm * ‖f v‖ := by
  have hmem : v - fsymm (f v) ∈ f.ker := by
    simp [LinearMap.mem_ker, fsymm.right_inv]
  calc Metric.infDist v (f.ker : Set E) ≤ dist v (v - fsymm (f v)) :=
        Metric.infDist_le_dist_of_mem hmem
    _ = ‖fsymm (f v)‖ := by rw [dist_eq_norm, sub_sub_cancel]
    _ ≤ fsymm.nnNorm * ‖f v‖ := fsymm.bound _
