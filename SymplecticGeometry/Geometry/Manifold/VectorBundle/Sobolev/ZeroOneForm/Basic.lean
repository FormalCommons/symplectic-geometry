/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic

/-!
# Sobolev `(0,1)`-forms: module and topological structure

Shortcut instances for Tau Ceti's space `TauCeti.zeroOneSobolevSections` of Sobolev
`(0,1)`-forms: its real module structure, and that it is a topological group on which real scalar
multiplication is continuous. Each is the one that its normed-space structure
`TauCeti.zeroOneSobolevSections.instNormedSpace` gives. Found through that structure, they are
slow to find for a family of such spaces indexed by a type, such as the spaces of forms on the
components of a nodal curve, and statements about topological vector spaces applied to the product
of the family then run out of time.

## Main results

* `TauCeti.zeroOneSobolevSections.instModule`
* `TauCeti.zeroOneSobolevSections.instIsTopologicalAddGroup`
* `TauCeti.zeroOneSobolevSections.instContinuousSMul`
-/

public section

open MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal VectorBundle.ComplexToReal

namespace TauCeti

namespace zeroOneSobolevSections

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {A : FiniteBundleAtlas ℂ M F V} {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ}

/-- The Sobolev `(0,1)`-forms are a real module, through their normed-space structure. -/
noncomputable instance instModule : Module ℝ (zeroOneSobolevSections A μ p k) :=
  NormedSpace.toModule

/-- The Sobolev `(0,1)`-forms are a topological group, through their norm. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (zeroOneSobolevSections A μ p k) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

/-- Real scalar multiplication on the Sobolev `(0,1)`-forms is continuous, as it is bounded. -/
instance instContinuousSMul : ContinuousSMul ℝ (zeroOneSobolevSections A μ p k) :=
  NormedSpace.toIsBoundedSMul.continuousSMul

end zeroOneSobolevSections

end TauCeti

end
