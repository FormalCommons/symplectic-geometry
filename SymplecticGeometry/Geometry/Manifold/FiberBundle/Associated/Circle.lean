/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Basic
public import SymplecticGeometry.Topology.FiberBundle.Pullback

/-!
# Associated bundles of principal circle bundles

For a `C^n` principal `Circle`-bundle `P` and a `C^n` action of the circle on a manifold `F`, the
associated bundle `P ×_{S¹} F` is a `C^n` fibre bundle with fibre `F`. Tau Ceti proves this for an
arbitrary Lie group as `TauCeti.AssociatedBundle.contMDiffFiberBundle`, which takes the model of
the group as an explicit argument and so cannot be an instance. For the circle the model is
always `𝓡 1`, and this file makes the statement an instance, as Tau Ceti does for unitary groups
with `instContMDiffFiberBundleAssociatedBundle`.

## Main results

* `TauCeti.AssociatedBundle.instContMDiffFiberBundleCircle`: the associated bundle of a `C^n`
  principal circle bundle and a `C^n` circle action is a `C^n` fibre bundle.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.AssociatedBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [MulAction Circle F] [ContinuousSMul Circle F] {n : ℕ∞ω}
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]

/-- The bundle associated with a `C^n` principal `Circle`-bundle and a `C^n` action of the circle
is a `C^n` fibre bundle. Unlike `TauCeti.AssociatedBundle.contMDiffFiberBundle` for an abstract
group, this is an instance, since the model `𝓡 1` of the circle is fixed. -/
instance instContMDiffFiberBundleCircle [ContMDiffSMul (𝓡 1) IF n Circle F]
    [ContMDiffFiberBundle n Circle P IB (𝓡 1)] :
    ContMDiffFiberBundle n F (AssociatedBundle Circle P F) IB IF :=
  contMDiffFiberBundle (𝓡 1)

end TauCeti.AssociatedBundle

end
