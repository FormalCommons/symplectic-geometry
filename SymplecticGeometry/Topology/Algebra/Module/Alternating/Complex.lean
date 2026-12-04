/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Real and imaginary parts of complex-valued continuous alternating maps

A real continuous alternating map `ω : M [⋀^ι]→L[ℝ] ℂ` has a real part
`Complex.reCLM.compContinuousAlternatingMap ω` and an imaginary part
`Complex.imCLM.compContinuousAlternatingMap ω`, both real-valued. This file says how these parts
behave under the action of `ℂ` on the values (`Complex.reCLM_compContinuousAlternatingMap_smul`,
`Complex.imCLM_compContinuousAlternatingMap_smul`), what they are for a real-valued map pushed
through `Complex.ofRealCLM`, and that a map is determined by its two parts
(`Complex.continuousAlternatingMap_ext`).

The space of such maps from a finite-dimensional real space to a finite-dimensional complex
space is finite-dimensional over `ℂ` (`ContinuousAlternatingMap.instFiniteDimensionalComplex`),
as Tau Ceti's `ContinuousAlternatingMap.instModuleFinite` gives it over `ℝ`.
-/

public section

namespace Complex

variable {M ι : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]

/-- The real part of `c • ω` is `c.re • Re ω - c.im • Im ω`. -/
@[simp]
theorem reCLM_compContinuousAlternatingMap_smul (c : ℂ) (ω : M [⋀^ι]→L[ℝ] ℂ) :
    reCLM.compContinuousAlternatingMap (c • ω) =
      c.re • reCLM.compContinuousAlternatingMap ω -
        c.im • imCLM.compContinuousAlternatingMap ω := by
  ext; simp

/-- The imaginary part of `c • ω` is `c.re • Im ω + c.im • Re ω`. -/
@[simp]
theorem imCLM_compContinuousAlternatingMap_smul (c : ℂ) (ω : M [⋀^ι]→L[ℝ] ℂ) :
    imCLM.compContinuousAlternatingMap (c • ω) =
      c.re • imCLM.compContinuousAlternatingMap ω +
        c.im • reCLM.compContinuousAlternatingMap ω := by
  ext; simp

/-- The real part of a real-valued map, viewed as complex-valued, is that map. -/
@[simp]
theorem reCLM_compContinuousAlternatingMap_ofRealCLM (α : M [⋀^ι]→L[ℝ] ℝ) :
    reCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap α) = α := by
  ext; simp

/-- The imaginary part of a real-valued map, viewed as complex-valued, is zero. -/
@[simp]
theorem imCLM_compContinuousAlternatingMap_ofRealCLM (α : M [⋀^ι]→L[ℝ] ℝ) :
    imCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap α) = 0 := by
  ext; simp

/-- Two complex-valued continuous alternating maps with the same real and imaginary parts are
equal. -/
theorem continuousAlternatingMap_ext {ω η : M [⋀^ι]→L[ℝ] ℂ}
    (hre : reCLM.compContinuousAlternatingMap ω = reCLM.compContinuousAlternatingMap η)
    (him : imCLM.compContinuousAlternatingMap ω = imCLM.compContinuousAlternatingMap η) :
    ω = η := by
  ext v : 1
  apply Complex.ext
  · simpa using congr($hre v)
  · simpa using congr($him v)

end Complex

namespace ContinuousAlternatingMap

variable {M ι : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]

/-- Continuous real alternating maps from a finite-dimensional real space to a
finite-dimensional complex normed space form a finite-dimensional complex space. -/
instance instFiniteDimensionalComplex {N : Type*} [Finite ι] [FiniteDimensional ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N] :
    FiniteDimensional ℂ (M [⋀^ι]→L[ℝ] N) :=
  .of_restrictScalars_finite ℝ ℂ _

end ContinuousAlternatingMap

end
