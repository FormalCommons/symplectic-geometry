/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Associated.Circle.Power
public import SymplecticGeometry.Topology.VectorBundle.Complex.FirstChernClass

/-!
# The first Chern numbers of the powers of a Hermitian line bundle

For a complex line bundle `V` with a smooth Hermitian metric over a compact oriented surface, and
`P` its principal `Circle`-bundle of unitary frames, the power `SymplecticGeometry.PowerBundle P k`
of `Topology/VectorBundle/Associated/Circle/Power.lean` has first Chern number `k` times that of
`V` (`SymplecticGeometry.PowerBundle.chernNumber_power`). This follows from the identity of Euler
classes `SymplecticGeometry.PowerBundle.zsmul_complexEulerClass_eq_of_metric` of
`Geometry/Manifold/VectorBundle/Associated/Circle/Power.lean`, since the first Chern class of a
line bundle is its Euler class
(`SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass`).

## Main results

* `SymplecticGeometry.PowerBundle.chernNumber_power`: `c₁(PowerBundle P k) = k * c₁(V)`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (the powers of a Hermitian line bundle).
-/

public section

open Bundle Module
open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti SymplecticGeometry.Bundle OrthonormalFrameBundle
open scoped ContMDiffHermitianMetric VectorBundle.ComplexToReal

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] (o : HomologicalOrientation M EM 2) (hn : finrank ℝ EM = 2)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ F V]

/-- **The first Chern number of a power of a Hermitian line bundle.** For a complex line bundle
`V` with a smooth Hermitian metric over a compact surface, and `P` its principal `Circle`-bundle
of unitary frames, the bundle `PowerBundle P k` of weight `k` has first Chern number `k` times
that of `V`. -/
theorem PowerBundle.chernNumber_power (k : ℤ) :
    chernNumber o hn (𝕃 k) (PowerBundle (Fiber ℂ F V ℂ) k) =
      k * chernNumber o hn F V := by
  rw [chernNumber_def, chernNumber_def,
    firstChernClass_eq_complexEulerClass _ (CharacterLine.finrank_eq_one _),
    firstChernClass_eq_complexEulerClass _ (Fact.out : finrank ℂ F = 1),
    ← PowerBundle.zsmul_complexEulerClass_eq_of_metric ContMDiffHermitianMetric.metric
      ContMDiffHermitianMetric.inner_I_smul k, map_zsmul, ULift.smul_down, smul_eq_mul]

end SymplecticGeometry

end
