/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Analysis.Complex.OperatorNorm
public import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# Antilinear one-forms on `ℂ` for a real endomorphism

For a real endomorphism `T` of a real normed space `V` and a vector `e : V`, this file defines
the real-linear map `antilinearOneForm T e : ℂ →L[ℝ] V`, `a + b i ↦ a • e - b • T e`, which sends
`1` to `e` and `i` to `-T e`. When `T` is a complex structure (`T ∘ T = -1`), it is complex
antilinear from multiplication by `i` to `T`, in the sense of Tau Ceti's
`TauCeti.IsComplexAntilinear` (`SymplecticGeometry.isComplexAntilinear_antilinearOneForm`).
Every real-linear map `F : ℂ → V` that is antilinear in this sense is `antilinearOneForm T (F 1)`
(`SymplecticGeometry.eq_antilinearOneForm`), so it is the complex antilinear map with value `e`
at `1`. For the complex structure given by multiplication by `i`
on a complex space it is Tau Ceti's `ContinuousLinearMap.antilinearOfOneL`
(`SymplecticGeometry.antilinearOneForm_lsmul_I`). Unlike that map, `antilinearOneForm` asks for
no complex structure on `V`, so it applies to a complex structure `T` that varies, such as an
almost complex structure read in a chart.

## Main definitions

* `SymplecticGeometry.antilinearOneForm`: the real-linear map `ℂ → V` with value `e` at `1` and
  `-T e` at `i`.

## Main results

* `SymplecticGeometry.isComplexAntilinear_antilinearOneForm`: for `T ∘ T = -1`, the map is
  complex antilinear from multiplication by `i` to `T`.
* `SymplecticGeometry.eq_antilinearOneForm`: a real-linear map `F : ℂ → V` that is complex
  antilinear from multiplication by `i` to `T` is `antilinearOneForm T (F 1)`.
* `SymplecticGeometry.antilinearOneForm_add` and `SymplecticGeometry.antilinearOneForm_smul`:
  the map is real linear in the vector `e`.
* `SymplecticGeometry.comp_antilinearOneForm` and
  `SymplecticGeometry.antilinearOneForm_comp_lsmul`: composition on the left with a map that
  intertwines the endomorphisms, and on the right with a complex multiplication of `ℂ`.
* `SymplecticGeometry.antilinearOneForm_lsmul_I`: for `T` multiplication by `i`, it is
  `ContinuousLinearMap.antilinearOfOneL`.
* `ContDiffAt.antilinearOneForm`: it is `Cⁿ` in `T` and `e` jointly.
-/

public section

namespace SymplecticGeometry

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real-linear map `ℂ → V` that sends `1` to `e` and `i` to `-T e`:
`a + b i ↦ a • e - b • T e`. When `T` is a complex structure, it is the complex antilinear map
with value `e` at `1` (`isComplexAntilinear_antilinearOneForm`, `eq_antilinearOneForm`). -/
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

/-- `antilinearOneForm T` is additive in the vector. -/
@[simp]
theorem antilinearOneForm_add (T : V →L[ℝ] V) (e e' : V) :
    antilinearOneForm T (e + e') = antilinearOneForm T e + antilinearOneForm T e' := by
  ext w
  simp only [antilinearOneForm_apply, map_add, add_apply]
  module

/-- `antilinearOneForm T` commutes with real scalar multiplication of the vector. -/
@[simp]
theorem antilinearOneForm_smul (T : V →L[ℝ] V) (c : ℝ) (e : V) :
    antilinearOneForm T (c • e) = c • antilinearOneForm T e := by
  ext w
  simp only [antilinearOneForm_apply, map_smul, smul_apply]
  module

/-- **Antilinearity.** For a complex structure `T`, `antilinearOneForm T e` is complex
antilinear from multiplication by `i` on `ℂ` to `T`: its value at `i w` is `-T` of its value at
`w`. -/
theorem isComplexAntilinear_antilinearOneForm {T : V →L[ℝ] V} (hT : T ∘L T = -1) (e : V) :
    TauCeti.IsComplexAntilinear (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ).toLinearMap T.toLinearMap
      (antilinearOneForm T e).toLinearMap := by
  have h : T (T e) = -e := by simpa using congr($hT e)
  refine TauCeti.isComplexAntilinear_of_apply fun w => ?_
  simp only [ContinuousLinearMap.coe_coe, lsmul_apply, smul_eq_mul, antilinearOneForm_apply,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.mul_im,
    zero_add, map_sub, map_smul, h, neg_smul, smul_neg]
  module

/-- **Uniqueness.** A real-linear map `F : ℂ → V` that is complex antilinear from multiplication
by `i` on `ℂ` to `T` is `antilinearOneForm T (F 1)`. No condition on `T` is needed. -/
theorem eq_antilinearOneForm {T : V →L[ℝ] V} {F : ℂ →L[ℝ] V}
    (hF : TauCeti.IsComplexAntilinear (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ).toLinearMap
      T.toLinearMap F.toLinearMap) : F = antilinearOneForm T (F 1) := by
  ext w
  have hI : F Complex.I = -T (F 1) := by simpa using hF.apply 1
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, hI, antilinearOneForm_apply]
  module

/-- A real-linear map `L` that intertwines `T` and `T'` carries `antilinearOneForm T e` to
`antilinearOneForm T' (L e)`. -/
theorem comp_antilinearOneForm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : V →L[ℝ] V} {T' : W →L[ℝ] W} {L : V →L[ℝ] W} (h : L ∘L T = T' ∘L L) (e : V) :
    L ∘L antilinearOneForm T e = antilinearOneForm T' (L e) := by
  ext w
  have hT : L (T e) = T' (L e) := congr($h e)
  simp [hT]

/-- **Precomposition with a complex multiplication.** For a complex structure `T`,
`antilinearOneForm T e` composed with multiplication by `c = a + b i` on `ℂ` is
`antilinearOneForm T (a • e - b • T e)`. -/
theorem antilinearOneForm_comp_lsmul {T : V →L[ℝ] V} (hT : T ∘L T = -1) (e : V) (c : ℂ) :
    antilinearOneForm T e ∘L (lsmul ℝ ℂ c : ℂ →L[ℝ] ℂ) =
      antilinearOneForm T (c.re • e - c.im • T e) := by
  have h : T (T e) = -e := by simpa using congr($hT e)
  ext w
  simp only [comp_apply, lsmul_apply, smul_eq_mul, antilinearOneForm_apply, Complex.mul_re,
    Complex.mul_im, map_sub, map_smul, h]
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

/-- If a field `T` of endomorphisms and a vector field `e` are `Cⁿ` at `x`, then so is
`y ↦ antilinearOneForm (T y) (e y)`. -/
theorem _root_.ContDiffAt.antilinearOneForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T : P → V →L[ℝ] V} {e : P → V} {x : P} {n : WithTop ℕ∞} (hT : ContDiffAt ℝ n T x)
    (he : ContDiffAt ℝ n e x) : ContDiffAt ℝ n (fun y ↦ antilinearOneForm (T y) (e y)) x := by
  simp only [antilinearOneForm_def]
  exact ((contDiffAt_const (c := Complex.reCLM)).smulRight he).sub
    ((contDiffAt_const (c := Complex.imCLM)).smulRight (hT.clm_apply he))

end SymplecticGeometry

end
