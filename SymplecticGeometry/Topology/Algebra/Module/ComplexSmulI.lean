/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Multiplication by `i` and the almost complex structure of a complex module

On a complex module with a compatible real structure, Tau Ceti gives multiplication by `i` in two
forms: as a continuous real-linear equivalence, `Complex.smulIEquiv X`, and as the endomorphism of
the almost complex structure `TauCeti.AlmostComplexStructure.ofComplexModule X`. This file shows
that the two have the same underlying real-linear map
(`Complex.toLinearMap_smulIEquiv_eq_ofComplexModule`), so that results stated for one apply to the
other. In finite dimension, where `LinearMap.toContinuousLinearMap` turns that endomorphism into a
continuous real-linear map, the result is `Complex.smulIEquiv X`
(`Complex.toContinuousLinearMap_ofComplexModule_eq_smulIEquiv`), that is,
`Complex.I • ContinuousLinearMap.id ℝ X`
(`Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id`). Finally, `Complex.smulIEquiv X`
squares to `-1` (`Complex.smulIEquiv_comp_smulIEquiv`).
-/

public section

/-- As a real-linear map, multiplication by `i` as a continuous real-linear equivalence,
`Complex.smulIEquiv X`, is the endomorphism of Tau Ceti's almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule X`. -/
theorem Complex.toLinearMap_smulIEquiv_eq_ofComplexModule (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [Module ℝ X] [Module ℂ X] [IsScalarTower ℝ ℂ X] [ContinuousConstSMul ℂ X] :
    ((Complex.smulIEquiv X : X →L[ℝ] X) : X →ₗ[ℝ] X) =
      (TauCeti.AlmostComplexStructure.ofComplexModule X).toLinearMap := by
  ext x
  simp [TauCeti.AlmostComplexStructure.ofComplexModule_apply]

/-- On a finite-dimensional space, the endomorphism of Tau Ceti's almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule X`, as a continuous real-linear map by
`LinearMap.toContinuousLinearMap`, is multiplication by `i`, `Complex.smulIEquiv X`. -/
theorem Complex.toContinuousLinearMap_ofComplexModule_eq_smulIEquiv (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X] [Module ℝ X] [ContinuousSMul ℝ X]
    [FiniteDimensional ℝ X] [Module ℂ X] [IsScalarTower ℝ ℂ X] [ContinuousConstSMul ℂ X] :
    LinearMap.toContinuousLinearMap (TauCeti.AlmostComplexStructure.ofComplexModule X).toLinearMap =
      (Complex.smulIEquiv X : X →L[ℝ] X) :=
  ContinuousLinearMap.coe_injective <| by
    rw [LinearMap.coe_toContinuousLinearMap, Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

/-- On a finite-dimensional space, the endomorphism of Tau Ceti's almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule X`, as a continuous real-linear map by
`LinearMap.toContinuousLinearMap`, is `Complex.I • ContinuousLinearMap.id ℝ X`. -/
theorem Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X] [Module ℝ X] [ContinuousSMul ℝ X]
    [FiniteDimensional ℝ X] [Module ℂ X] [IsScalarTower ℝ ℂ X] [ContinuousConstSMul ℂ X] :
    LinearMap.toContinuousLinearMap (TauCeti.AlmostComplexStructure.ofComplexModule X).toLinearMap =
      Complex.I • ContinuousLinearMap.id ℝ X := by
  rw [Complex.toContinuousLinearMap_ofComplexModule_eq_smulIEquiv]
  ext x
  simp

/-- Multiplication by `i`, as a continuous real-linear map `Complex.smulIEquiv X`, squares to
`-1`. -/
theorem Complex.smulIEquiv_comp_smulIEquiv (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [Module ℝ X] [Module ℂ X] [IsScalarTower ℝ ℂ X]
    [ContinuousConstSMul ℂ X] :
    (Complex.smulIEquiv X : X →L[ℝ] X) ∘L (Complex.smulIEquiv X : X →L[ℝ] X) = -1 := by
  ext x
  simp [smul_smul]

end
