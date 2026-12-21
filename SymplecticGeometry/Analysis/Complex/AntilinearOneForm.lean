/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Analysis.Complex.OperatorNorm

/-!
# Antilinear one-forms on `ℂ` for a real endomorphism

For a real endomorphism `T` of a real normed space `V` and a vector `e : V`, this file defines
the real-linear map `antilinearOneForm T e : ℂ →L[ℝ] V`, `a + b i ↦ a • e - b • T e`, which sends
`1` to `e` and `i` to `-T e`. When `T` is a complex structure (`T ∘ T = -1`), it anticommutes
with multiplication by `i` (`SymplecticGeometry.antilinearOneForm_I_mul`): it is the complex
antilinear map with value `e` at `1`. For the complex structure given by multiplication by `i`
on a complex space it is Tau Ceti's `ContinuousLinearMap.antilinearOfOneL`
(`SymplecticGeometry.antilinearOneForm_lsmul_I`). Unlike that map, `antilinearOneForm` asks for
no complex structure on `V`, so it applies to a complex structure `T` that varies, such as an
almost complex structure read in a chart.

## Main definitions

* `SymplecticGeometry.antilinearOneForm`: the real-linear map `ℂ → V` with value `e` at `1` and
  `-T e` at `i`.

## Main results

* `SymplecticGeometry.antilinearOneForm_I_mul`: for `T ∘ T = -1`, the map anticommutes with `i`.
* `SymplecticGeometry.antilinearOneForm_lsmul_I`: for `T` multiplication by `i`, it is
  `ContinuousLinearMap.antilinearOfOneL`.
-/

public section

namespace SymplecticGeometry

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real-linear map `ℂ → V` that sends `1` to `e` and `i` to `-T e`:
`a + b i ↦ a • e - b • T e`. When `T` is a complex structure, it is the complex antilinear map
with value `e` at `1` (`antilinearOneForm_I_mul`). -/
noncomputable def antilinearOneForm (T : V →L[ℝ] V) (e : V) : ℂ →L[ℝ] V :=
  Complex.reCLM.smulRight e - Complex.imCLM.smulRight (T e)

/-- The definition of `antilinearOneForm`. -/
theorem antilinearOneForm_def (T : V →L[ℝ] V) (e : V) :
    antilinearOneForm T e = Complex.reCLM.smulRight e - Complex.imCLM.smulRight (T e) :=
  (rfl)

/-- Evaluation of `antilinearOneForm`. -/
@[simp]
theorem antilinearOneForm_apply (T : V →L[ℝ] V) (e : V) (w : ℂ) :
    antilinearOneForm T e w = w.re • e - w.im • T e := by
  simp [antilinearOneForm_def]

/-- `antilinearOneForm T e` sends `1` to `e`. -/
theorem antilinearOneForm_one (T : V →L[ℝ] V) (e : V) : antilinearOneForm T e 1 = e := by
  simp

/-- `antilinearOneForm T e` sends `i` to `-T e`. -/
theorem antilinearOneForm_I (T : V →L[ℝ] V) (e : V) :
    antilinearOneForm T e Complex.I = -T e := by
  simp

/-- `antilinearOneForm T 0` vanishes. -/
@[simp]
theorem antilinearOneForm_zero (T : V →L[ℝ] V) : antilinearOneForm T 0 = 0 := by
  ext w
  simp

/-- **Antilinearity.** For a complex structure `T`, `antilinearOneForm T e` anticommutes with
multiplication by `i`: its value at `i w` is `-T` of its value at `w`. -/
theorem antilinearOneForm_I_mul {T : V →L[ℝ] V} (hT : T ∘L T = -1) (e : V) (w : ℂ) :
    antilinearOneForm T e (Complex.I * w) = -T (antilinearOneForm T e w) := by
  have h : T (T e) = -e := by simpa using congr($hT e)
  simp only [antilinearOneForm_apply, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, Complex.mul_im, zero_add, map_sub, map_smul, h, neg_smul, smul_neg]
  module

/-- For multiplication by `i` on a complex space, `antilinearOneForm` is Tau Ceti's antilinear
map `ContinuousLinearMap.antilinearOfOneL` with value `e` at `1`, `w ↦ conj w • e`. -/
theorem antilinearOneForm_lsmul_I {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : W) :
    antilinearOneForm ((lsmul ℝ ℂ Complex.I : W →L[ℝ] W)) e = antilinearOfOneL W e := by
  ext w
  have hw : (starRingEnd ℂ) w = (w.re : ℂ) - w.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [antilinearOneForm_apply, antilinearOfOneL_apply_apply, lsmul_apply, hw, sub_smul, mul_smul,
    Complex.coe_smul, Complex.coe_smul]

end SymplecticGeometry

end
