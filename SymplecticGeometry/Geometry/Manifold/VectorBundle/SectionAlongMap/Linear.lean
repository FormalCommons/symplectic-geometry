/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Families of linear maps into the fibres along a map, read jointly

Let `b : X → B` be a map into the base of a vector bundle `V` and let `φ x : W →L[𝕜] V (b x)` be
linear maps from a fixed finite-dimensional space `W`. If, for each vector `v`, the section
`x ↦ φ x v` along `b` is `C^n` as a map into the total space, then so is `(x, v) ↦ φ x v` as a map
from `X × W` (`Bundle.contMDiff_totalSpace_mk_uncurry_of_forall`). In particular it is jointly
continuous, as Tau Ceti's `TauCeti.SmoothTwoForm.IsSymplecticFrame` asks of a frame.

The proof writes `φ x v` as `∑ k, c k v • φ x (e k)` in a basis `e` of `W`, with Tau Ceti's
`ContMDiffAt.sum_sectionAlong` and `ContMDiffAt.smul_totalSpace`.
-/

public section

open Bundle
open scoped Manifold

namespace Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
  {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {n : WithTop ℕ∞}

/-- **A family of linear maps that is `C^n` on each vector is `C^n` jointly.** For linear maps
`φ x : W → V (b x)` from a finite-dimensional space `W` into the fibres along a map `b`, if each
section `x ↦ φ x v` along `b` is `C^n` into the total space, then `(x, v) ↦ φ x v` is `C^n` from
`X × W` into the total space. -/
theorem contMDiff_totalSpace_mk_uncurry_of_forall {b : X → B} {φ : ∀ x, W →ₗ[𝕜] V (b x)}
    (hφ : ∀ v, ContMDiff IX (IB.prod 𝓘(𝕜, F)) n fun x ↦ TotalSpace.mk' F (b x) (φ x v)) :
    ContMDiff (IX.prod 𝓘(𝕜, W)) (IB.prod 𝓘(𝕜, F)) n
      fun p : X × W ↦ TotalSpace.mk' F (b p.1) (φ p.1 p.2) := by
  let e := Module.finBasis 𝕜 W
  intro p₀
  have hb : ContMDiffAt (IX.prod 𝓘(𝕜, W)) IB n (fun p : X × W ↦ b p.1) p₀ :=
    ((contMDiffAt_totalSpace_iff.1 (hφ 0 p₀.1)).1).comp p₀ contMDiffAt_fst
  refine (ContMDiffAt.sum_sectionAlong Finset.univ
    (fun k (p : X × W) ↦ e.repr p.2 k • φ p.1 (e k)) hb fun k _ ↦ ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ ?_)
  · have hc : ContMDiffAt (IX.prod 𝓘(𝕜, W)) 𝓘(𝕜, 𝕜) n (fun p : X × W ↦ e.repr p.2 k) p₀ :=
      ((LinearMap.toContinuousLinearMap (e.coord k)).contMDiff.comp contMDiff_snd).contMDiffAt
    exact hc.smul_totalSpace ((hφ (e k)).contMDiffAt.comp p₀ contMDiffAt_fst)
  · have h := congrArg (φ p.1) (e.sum_repr p.2)
    simp only [map_sum, map_smul] at h
    exact congrArg (TotalSpace.mk (b p.1)) h.symm

end Bundle

end
