/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic

/-!
# Sobolev `(0,1)`-forms: group, module and topological structure

Shortcut instances for Tau Ceti's space `TauCeti.zeroOneSobolevSections` of Sobolev
`(0,1)`-forms: its additive group structure with negation and subtraction, its real scalar
multiplication and module structure, and that it is a topological group on which real scalar
multiplication is continuous. Each is the one that its submodule or normed-space structure
`TauCeti.zeroOneSobolevSections.instNormedSpace` gives. For a family of such spaces indexed by a
type, such as the spaces of forms on the components of a nodal curve, a search such as
`AddGroup (∀ i, X i)` reduces to `∀ i, AddGroup (X i)`, and Lean tries the ring and field classes
for the factor before the path through the group or normed structure; under the binder `i` that
exploration runs out of time. An instance stated for the class itself is tried first.

## Main results

* `TauCeti.zeroOneSobolevSections.instAddGroup`, `instNeg`, `instSub`, `instSMul`
* `TauCeti.zeroOneSobolevSections.instModule`
* `TauCeti.zeroOneSobolevSections.instIsTopologicalAddGroup`
* `TauCeti.zeroOneSobolevSections.instContinuousSMul`
-/

public section

open MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal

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

/-- The additive group structure of the Sobolev `(0,1)`-forms, given directly. -/
noncomputable instance instAddGroup : AddGroup (zeroOneSobolevSections A μ p k) :=
  AddCommGroup.toAddGroup

/-- Negation on the Sobolev `(0,1)`-forms, given directly. -/
noncomputable instance instNeg : Neg (zeroOneSobolevSections A μ p k) :=
  SubNegMonoid.toNeg

/-- Subtraction on the Sobolev `(0,1)`-forms, given directly. -/
noncomputable instance instSub : Sub (zeroOneSobolevSections A μ p k) :=
  SubNegMonoid.toSub

/-- Real scalar multiplication on the Sobolev `(0,1)`-forms, given directly. -/
noncomputable instance instSMul : SMul ℝ (zeroOneSobolevSections A μ p k) :=
  Submodule.smul _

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
