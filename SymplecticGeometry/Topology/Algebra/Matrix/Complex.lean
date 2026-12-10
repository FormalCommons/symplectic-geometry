/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real and imaginary parts of complex matrices and the real inclusion, as continuous linear maps

The entrywise real and imaginary parts `A ↦ A.map Complex.re` and `A ↦ A.map Complex.im` of a
complex matrix, and the entrywise inclusion `Y ↦ Y.map Complex.ofReal` of real matrices
into complex ones, are `ℝ`-linear maps between finite-dimensional real vector spaces, so they are
continuous for every topology on the matrices that makes them topological real vector spaces. This
file bundles them as continuous linear maps, `Matrix.reCLM`, `Matrix.imCLM` and
`Matrix.ofRealCLM`, for any such topologies. In particular `ContinuousLinearMap.contDiff` makes
them smooth for any norms on the matrices, such as the entrywise norms `Matrix.Norms.Elementwise`
and the operator norms `Matrix.Norms.Operator` and `Matrix.Norms.L2Operator`.

## Main definitions

* `Matrix.reCLM`: the entrywise real part of complex matrices, as a continuous `ℝ`-linear map.
* `Matrix.imCLM`: the entrywise imaginary part of complex matrices, as a continuous `ℝ`-linear
  map.
* `Matrix.ofRealCLM`: the entrywise inclusion of real matrices into complex matrices, as a
  continuous `ℝ`-linear map.

## References

This is basic linear algebra; the file follows no source beyond Mathlib's API.
-/

public section

namespace Matrix

variable {m n : Type*} [Finite m] [Finite n]
  [TopologicalSpace (Matrix m n ℂ)] [IsTopologicalAddGroup (Matrix m n ℂ)]
  [ContinuousSMul ℝ (Matrix m n ℂ)]
  [TopologicalSpace (Matrix m n ℝ)] [IsTopologicalAddGroup (Matrix m n ℝ)]
  [ContinuousSMul ℝ (Matrix m n ℝ)]

section reIm

variable [T2Space (Matrix m n ℂ)]

/-- The entrywise real part `A ↦ A.map Complex.re` of complex matrices, as a continuous
`ℝ`-linear map, for any topologies that make the matrices topological real vector spaces. -/
noncomputable def reCLM : Matrix m n ℂ →L[ℝ] Matrix m n ℝ :=
  LinearMap.toContinuousLinearMap Complex.reLm.mapMatrix

/-- The entrywise imaginary part `A ↦ A.map Complex.im` of complex matrices, as a continuous
`ℝ`-linear map, for any topologies that make the matrices topological real vector spaces. -/
noncomputable def imCLM : Matrix m n ℂ →L[ℝ] Matrix m n ℝ :=
  LinearMap.toContinuousLinearMap Complex.imLm.mapMatrix

/-- `Matrix.reCLM` applied to `A` is the entrywise real part of `A`. -/
@[simp]
theorem reCLM_apply (A : Matrix m n ℂ) : reCLM A = A.map Complex.re := by
  simp [reCLM]

/-- `Matrix.imCLM` applied to `A` is the entrywise imaginary part of `A`. -/
@[simp]
theorem imCLM_apply (A : Matrix m n ℂ) : imCLM A = A.map Complex.im := by
  simp [imCLM]

/-- As a function, `Matrix.reCLM` is the entrywise real part. -/
theorem coe_reCLM : ⇑(reCLM : Matrix m n ℂ →L[ℝ] Matrix m n ℝ) = fun A ↦ A.map Complex.re :=
  funext reCLM_apply

/-- As a function, `Matrix.imCLM` is the entrywise imaginary part. -/
theorem coe_imCLM : ⇑(imCLM : Matrix m n ℂ →L[ℝ] Matrix m n ℝ) = fun A ↦ A.map Complex.im :=
  funext imCLM_apply

end reIm

section ofReal

variable [T2Space (Matrix m n ℝ)]

/-- The entrywise inclusion `Y ↦ Y.map Complex.ofReal` of real matrices into complex matrices,
as a continuous `ℝ`-linear map, for any topologies that make the matrices topological real vector
spaces. -/
noncomputable def ofRealCLM : Matrix m n ℝ →L[ℝ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap Complex.ofRealAm.toLinearMap.mapMatrix

/-- `Matrix.ofRealCLM` applied to `Y` is `Y` read entrywise as a complex matrix. -/
@[simp]
theorem ofRealCLM_apply (Y : Matrix m n ℝ) : ofRealCLM Y = Y.map Complex.ofReal := by
  simp [ofRealCLM]

/-- As a function, `Matrix.ofRealCLM` is the entrywise inclusion of real into complex
matrices. -/
theorem coe_ofRealCLM :
    ⇑(ofRealCLM : Matrix m n ℝ →L[ℝ] Matrix m n ℂ) = fun Y ↦ Y.map Complex.ofReal :=
  funext ofRealCLM_apply

end ofReal

end Matrix

end
