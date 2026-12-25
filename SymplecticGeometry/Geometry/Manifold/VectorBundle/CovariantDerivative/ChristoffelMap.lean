/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Continuity of the Christoffel map of a continuous connection

For a covariant derivative `cov` on the tangent bundle of a smooth real manifold, a
trivialization `e` of `TM` and a basis `b` of the model space, Tau Ceti's
`TauCeti.Manifold.christoffelMap` reads `cov` in the local frame of `e` and `b`. This file shows
that this map is continuous on the base set of `e` when `cov` is of class `C⁰` in the sense of
`ContMDiffCovariantDerivative`. It is the case `n = 0` of Tau Ceti's
`TauCeti.Manifold.contMDiffOn_christoffelMap`, whose hypothesis that `cov` is `C⁰` on the base set
comes from Tau Ceti's `CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen`.

## Main results

* `CovariantDerivative.continuousOn_christoffelMap`: the Christoffel map of a `C⁰` covariant
  derivative is continuous on the base set of the trivialization.
* `CovariantDerivative.continuousAt_christoffelMap`: hence it is continuous at each point of the
  base set.
-/

public section

open Bundle TauCeti.Manifold
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 0]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
  (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]

/-- The Christoffel map of a `C⁰` covariant derivative on `TM`, in the local frame given by a
trivialization `e` of `TM` and a basis `b` of the model space, is continuous on the base set
of `e`. -/
theorem continuousOn_christoffelMap :
    ContinuousOn (christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet))) e.baseSet := by
  have : ContMDiffCovariantDerivativeOn E 0 cov.toFun e.baseSet :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    rw [zero_add]; infer_instance
  exact (contMDiffOn_christoffelMap b _ (n := 0)).continuousOn

/-- The Christoffel map of a `C⁰` covariant derivative on `TM`, in the local frame given by a
trivialization `e` of `TM` and a basis `b` of the model space, is continuous at each point of
the base set of `e`. -/
theorem continuousAt_christoffelMap {x : M} (hx : x ∈ e.baseSet) :
    ContinuousAt (christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet))) x :=
  (cov.continuousOn_christoffelMap b e).continuousAt (e.open_baseSet.mem_nhds hx)

end CovariantDerivative

end
