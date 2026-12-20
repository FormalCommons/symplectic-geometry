/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Algebra.Group.Pi
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic

/-!
# Sobolev sections of chart data: group structure and norms

The additive group structure of `TauCeti.SectionChartData.sobolevSections`, the space of chart
data of Sobolev sections of a vector bundle, and basic facts about its norm, the maximum over the
charts of the `W^{k,p}` norms of the chart parts.

## Main results

* `TauCeti.SectionChartData.sobolevSections.instAddCommGroup`: the additive group structure of
  the Sobolev sections of chart data, given directly as `Submodule.addCommGroup`. Found through
  `Submodule.addCommGroup`, it needs the group structure of the ambient space of tuples of chart
  parts, a nested product; under a further product over an index type, such as the families of
  Sobolev sections of bundles over the components of a nodal curve, that search runs out of time.
* Shortcut instances `sobolevSections.instAddGroup`, `instAddZeroClass`, `instAdd`, `instZero`,
  `instAddMonoid`, `instAddCommMonoid`, `instAddCommMagma`, `instNeg`, `instSub`, `instSMul`,
  `instModule`, `instDistribMulAction`, `instMulAction`, `instSMulZeroClass`, `instDistribSMul`,
  `instIsTopologicalAddGroup`, `instContinuousAdd`, `instContinuousNeg`, `instContinuousSub`,
  `instT2Space` and `instContinuousSMul`. For a family of these spaces
  indexed by a type, a search such as `AddGroup (∀ i, X i)` reduces to `∀ i, AddGroup (X i)`, and
  Lean tries the ring and field classes for the factor before the path through `AddCommGroup`;
  under the binder `i` that exploration runs out of time. Even for a single space, the instances
  for subtypes and submodules, such as `AddSubmonoidClass.toAddZeroClass` and
  `instTopologicalSpaceSubtype`, are tried first, and they send the search to the nested product
  of chart parts, where the same exploration repeats. An instance stated for the class itself is
  tried first, so these searches end at once. The file imports `Pi.continuousSub`, without
  which `ContinuousSub` on such a family is searched through `IndiscreteTopology` on each factor
  first.
* `TauCeti.SectionChartData.norm_coe_apply_le`: the chart-`i` part of an element of the Sobolev
  sections of chart data has norm at most that of the element. Tau Ceti's
  `TauCeti.SectionChartData.norm_component_le` is the same bound for a single coordinate of the
  chart-`i` part.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u

namespace TauCeti

namespace SectionChartData

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {S : Type*} [AddCommGroup S] [Module ℝ S] {C : SectionChartData E F S}
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- The Sobolev sections of chart data form an additive group, as a submodule of the tuples of
chart parts. -/
noncomputable instance sobolevSections.instAddCommGroup : AddCommGroup (C.sobolevSections μ p k) :=
  Submodule.addCommGroup _

/-- The additive group structure of the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instAddGroup : AddGroup (C.sobolevSections μ p k) :=
  AddCommGroup.toAddGroup

/-- The additive structure with zero of the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instAddZeroClass : AddZeroClass (C.sobolevSections μ p k) :=
  AddMonoid.toAddZeroClass

/-- Addition on the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instAdd : Add (C.sobolevSections μ p k) :=
  AddZeroClass.toAdd

/-- The zero of the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instZero : Zero (C.sobolevSections μ p k) :=
  AddZeroClass.toZero

/-- The additive monoid structure of the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instAddMonoid : AddMonoid (C.sobolevSections μ p k) :=
  SubNegMonoid.toAddMonoid

/-- The additive commutative monoid structure of the Sobolev sections of chart data, given
directly. -/
noncomputable instance sobolevSections.instAddCommMonoid :
    AddCommMonoid (C.sobolevSections μ p k) :=
  AddCommGroup.toAddCommMonoid

/-- Addition on the Sobolev sections of chart data is commutative, given directly. -/
noncomputable instance sobolevSections.instAddCommMagma : AddCommMagma (C.sobolevSections μ p k) :=
  AddCommSemigroup.toAddCommMagma

/-- Negation on the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instNeg : Neg (C.sobolevSections μ p k) :=
  SubNegMonoid.toNeg

/-- Subtraction on the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instSub : Sub (C.sobolevSections μ p k) :=
  SubNegMonoid.toSub

/-- Real scalar multiplication on the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instSMul : SMul ℝ (C.sobolevSections μ p k) :=
  Submodule.smul _

/-- Real scalar multiplication on the Sobolev sections of chart data distributes over addition. -/
noncomputable instance sobolevSections.instDistribSMul : DistribSMul ℝ (C.sobolevSections μ p k) :=
  inferInstance

/-- The real module structure of the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instModule : Module ℝ (C.sobolevSections μ p k) :=
  Submodule.module _

/-- The real distributive action on the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instDistribMulAction :
    DistribMulAction ℝ (C.sobolevSections μ p k) :=
  (Submodule.module _).toDistribMulAction

/-- The real multiplicative action on the Sobolev sections of chart data, given directly. -/
noncomputable instance sobolevSections.instMulAction : MulAction ℝ (C.sobolevSections μ p k) :=
  DistribMulAction.toMulAction

/-- Real scalar multiplication on the Sobolev sections of chart data fixes zero, given
directly. -/
noncomputable instance sobolevSections.instSMulZeroClass :
    SMulZeroClass ℝ (C.sobolevSections μ p k) :=
  DistribSMul.toSMulZeroClass

/-- The Sobolev sections of chart data are a topological group, as a submodule of a topological
group. -/
instance sobolevSections.instIsTopologicalAddGroup :
    IsTopologicalAddGroup (C.sobolevSections μ p k) :=
  Submodule.isTopologicalAddGroup _

/-- Addition on the Sobolev sections of chart data is continuous. -/
instance sobolevSections.instContinuousAdd : ContinuousAdd (C.sobolevSections μ p k) :=
  IsTopologicalAddGroup.toContinuousAdd

/-- Negation on the Sobolev sections of chart data is continuous. -/
instance sobolevSections.instContinuousNeg : ContinuousNeg (C.sobolevSections μ p k) :=
  IsTopologicalAddGroup.toContinuousNeg

/-- Subtraction on the Sobolev sections of chart data is continuous. -/
instance sobolevSections.instContinuousSub : ContinuousSub (C.sobolevSections μ p k) :=
  IsTopologicalAddGroup.to_continuousSub

/-- The Sobolev sections of chart data are a Hausdorff space, as a subspace of a Hausdorff
space. -/
instance sobolevSections.instT2Space : T2Space (C.sobolevSections μ p k) :=
  inferInstance

/-- Real scalar multiplication on the Sobolev sections of chart data is continuous. -/
instance sobolevSections.instContinuousSMul : ContinuousSMul ℝ (C.sobolevSections μ p k) :=
  inferInstance

/-- The chart-`i` part of an element of the Sobolev sections has norm at most the norm of the
element, the maximum over the charts. -/
theorem norm_coe_apply_le (w : C.sobolevSections μ p k) (i : Fin C.n) :
    ‖(w : C.SobolevData μ p k) i‖ ≤ ‖w‖ :=
  norm_le_pi_norm _ i

end SectionChartData

end TauCeti

end
