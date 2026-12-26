/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Regularity of the Christoffel map of a connection

For a covariant derivative `cov` on a vector bundle `V` over a smooth real manifold, a
trivialization `e` of `V`, a trivialization `eT` of `TM` and a basis `b` of the fibre, Tau Ceti's
`TauCeti.Manifold.bundleChristoffelMap` reads `cov` in the local frame of `e` and `b`, with
tangent directions in the coordinates of `eT`. This file shows that this map is `C^n` on
`e.baseSet ∩ eT.baseSet` when `cov` is of class `C^n` in the sense of
`ContMDiffCovariantDerivative` on a `C^(n+1)` bundle, for any `n ≤ ∞`, and in particular that it
is continuous when `cov` is `C⁰`. This is Tau Ceti's
`TauCeti.Manifold.contMDiffOn_bundleChristoffelMap`, whose hypothesis that `cov` is `C^n` on the
base set comes from Tau Ceti's `CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen`;
Tau Ceti's `CovariantDerivative.contMDiffOn_bundleChristoffelMap` states only the case `n = ∞`.
On the tangent bundle, Tau Ceti's `TauCeti.Manifold.christoffelMap` is the case `eT = e`, so it
is continuous on the base set of `e`.

## Main results

* `CovariantDerivative.contMDiffOn_bundleChristoffelMap_of_leInfty`: the Christoffel map of a
  `C^n` covariant derivative on a `C^(n+1)` vector bundle is `C^n` on `e.baseSet ∩ eT.baseSet`.
* `CovariantDerivative.contMDiffAt_bundleChristoffelMap_of_leInfty`: hence it is `C^n` at each
  point of that set.
* `CovariantDerivative.continuousOn_bundleChristoffelMap`: the Christoffel map of a `C⁰`
  covariant derivative on a vector bundle is continuous on `e.baseSet ∩ eT.baseSet`.
* `CovariantDerivative.continuousAt_bundleChristoffelMap`: hence it is continuous at each point
  of that set.
* `CovariantDerivative.continuousOn_christoffelMap`,
  `CovariantDerivative.continuousAt_christoffelMap`: the same for a covariant derivative on the
  tangent bundle, on the base set of `e`.
-/

public section

open Bundle TauCeti.Manifold
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι]

section Bundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V) (b : Module.Basis ι ℝ F)
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
  (eT : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas eT]

section Smooth

variable {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle (n + 1) F V I]
  [ContMDiffCovariantDerivative cov n]

/-- The Christoffel map of a `C^n` covariant derivative on a `C^(n+1)` vector bundle `V`, for
`n ≤ ∞`, in the local frame given by a trivialization `e` of `V` and a basis `b` of the fibre,
with tangent directions in the coordinates of a trivialization `eT` of `TM`, is `C^n` on
`e.baseSet ∩ eT.baseSet`. -/
theorem contMDiffOn_bundleChristoffelMap_of_leInfty :
    ContMDiffOn I 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F) n
      (bundleChristoffelMap b eT (cov.isCovariantDerivativeOn (s := e.baseSet)))
      (e.baseSet ∩ eT.baseSet) := by
  have : ContMDiffCovariantDerivativeOn F n cov.toFun e.baseSet :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  have : IsManifold I (n + 1) M := .of_le (n := ∞) (by
    rw [show (∞ : ℕ∞ω) = ∞ + 1 by simp]
    gcongr
    exact ENat.LEInfty.out)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact TauCeti.Manifold.contMDiffOn_bundleChristoffelMap b eT _

/-- The Christoffel map of a `C^n` covariant derivative on a `C^(n+1)` vector bundle `V`, for
`n ≤ ∞`, in the local frame given by a trivialization `e` of `V` and a basis `b` of the fibre,
with tangent directions in the coordinates of a trivialization `eT` of `TM`, is `C^n` at each
point of `e.baseSet ∩ eT.baseSet`. -/
theorem contMDiffAt_bundleChristoffelMap_of_leInfty {x : M} (hx : x ∈ e.baseSet)
    (hxT : x ∈ eT.baseSet) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F) n
      (bundleChristoffelMap b eT (cov.isCovariantDerivativeOn (s := e.baseSet))) x :=
  (cov.contMDiffOn_bundleChristoffelMap_of_leInfty b e eT).contMDiffAt
    ((e.open_baseSet.inter eT.open_baseSet).mem_nhds ⟨hx, hxT⟩)

end Smooth

variable [ContMDiffCovariantDerivative cov 0]

/-- The Christoffel map of a `C⁰` covariant derivative on a vector bundle `V`, in the local frame
given by a trivialization `e` of `V` and a basis `b` of the fibre, with tangent directions in the
coordinates of a trivialization `eT` of `TM`, is continuous on `e.baseSet ∩ eT.baseSet`. -/
theorem continuousOn_bundleChristoffelMap :
    ContinuousOn (bundleChristoffelMap b eT (cov.isCovariantDerivativeOn (s := e.baseSet)))
      (e.baseSet ∩ eT.baseSet) := by
  have : ContMDiffVectorBundle (0 + 1) F V I := by rwa [zero_add]
  exact (cov.contMDiffOn_bundleChristoffelMap_of_leInfty b e eT (n := 0)).continuousOn

/-- The Christoffel map of a `C⁰` covariant derivative on a vector bundle `V`, in the local frame
given by a trivialization `e` of `V` and a basis `b` of the fibre, with tangent directions in the
coordinates of a trivialization `eT` of `TM`, is continuous at each point of
`e.baseSet ∩ eT.baseSet`. -/
theorem continuousAt_bundleChristoffelMap {x : M} (hx : x ∈ e.baseSet) (hxT : x ∈ eT.baseSet) :
    ContinuousAt (bundleChristoffelMap b eT (cov.isCovariantDerivativeOn (s := e.baseSet))) x :=
  (cov.continuousOn_bundleChristoffelMap b e eT).continuousAt
    ((e.open_baseSet.inter eT.open_baseSet).mem_nhds ⟨hx, hxT⟩)

end Bundle

section Tangent

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 0] (b : Module.Basis ι ℝ E)
  (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]

/-- The Christoffel map of a `C⁰` covariant derivative on `TM`, in the local frame given by a
trivialization `e` of `TM` and a basis `b` of the model space, is continuous on the base set
of `e`. -/
theorem continuousOn_christoffelMap :
    ContinuousOn (christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet))) e.baseSet := by
  rw [christoffelMap_eq_bundleChristoffelMap]
  exact (cov.continuousOn_bundleChristoffelMap b e e).mono fun _ hx ↦ ⟨hx, hx⟩

/-- The Christoffel map of a `C⁰` covariant derivative on `TM`, in the local frame given by a
trivialization `e` of `TM` and a basis `b` of the model space, is continuous at each point of
the base set of `e`. -/
theorem continuousAt_christoffelMap {x : M} (hx : x ∈ e.baseSet) :
    ContinuousAt (christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet))) x :=
  (cov.continuousOn_christoffelMap b e).continuousAt (e.open_baseSet.mem_nhds hx)

end Tangent

end CovariantDerivative

end
