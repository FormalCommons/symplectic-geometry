/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Smooth fibrewise sums of maps into a vector bundle

Two `C^n` maps `y ↦ (b y, s y)` and `y ↦ (b y, t y)` into the total space of a vector bundle, over
a common base map `b` that may vary, have a `C^n` fibrewise sum `y ↦ (b y, s y + t y)`. Mathlib's
`ContMDiff.add_section` is the case where `b` is the identity; this is the smooth counterpart of
Tau Ceti's `Continuous.add_totalSpace`, and its proof follows that of Tau Ceti's
`ContMDiffWithinAt.smul_totalSpace`.

It is used to show that a family `X + t • Z` of vector fields is jointly smooth in the parameter
and the point.

## Main results

* `ContMDiffWithinAt.add_totalSpace`, `ContMDiffAt.add_totalSpace`, `ContMDiff.add_totalSpace`.
-/

public section

open Bundle Filter Topology
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : WithTop ℕ∞}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {s t : ∀ y, V (b y)} {u : Set M} {y₀ : M}

/-- The fibrewise sum of two maps into a vector bundle over a common, possibly varying, base map,
both `C^n` within a set at a point, is `C^n` there. -/
theorem ContMDiffWithinAt.add_totalSpace
    (hs : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (b y) (s y)) u y₀)
    (ht : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (b y) (t y)) u y₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (s y + t y)) u y₀ := by
  rw [contMDiffWithinAt_totalSpace_iff] at hs ht ⊢
  refine ⟨hs.1, (hs.2.add ht.2).congr_of_eventuallyEq ?_ ?_⟩
  · have he : ∀ᶠ y in 𝓝[u] y₀, b y ∈ (trivializationAt F V (b y₀)).baseSet :=
      hs.1.continuousWithinAt.preimage_mem_nhdsWithin
        ((trivializationAt F V (b y₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F V (b y₀)))
    filter_upwards [he] with y hy
    exact ((trivializationAt F V (b y₀)).linear 𝕜 hy).map_add (s y) (t y)
  · exact ((trivializationAt F V (b y₀)).linear 𝕜
      (mem_baseSet_trivializationAt F V (b y₀))).map_add (s y₀) (t y₀)

/-- The fibrewise sum of two maps into a vector bundle over a common, possibly varying, base map,
both `C^n` at a point, is `C^n` there. -/
theorem ContMDiffAt.add_totalSpace
    (hs : ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (b y) (s y)) y₀)
    (ht : ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (b y) (t y)) y₀) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (b y) (s y + t y)) y₀ := by
  rw [← contMDiffWithinAt_univ] at hs ht ⊢
  exact hs.add_totalSpace ht

/-- The fibrewise sum of two `C^n` maps into a vector bundle over a common, possibly varying, base
map is `C^n`. -/
theorem ContMDiff.add_totalSpace
    (hs : ContMDiff IM (IB.prod 𝓘(𝕜, F)) n fun y ↦ TotalSpace.mk' F (b y) (s y))
    (ht : ContMDiff IM (IB.prod 𝓘(𝕜, F)) n fun y ↦ TotalSpace.mk' F (b y) (t y)) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F)) n fun y ↦ TotalSpace.mk' F (b y) (s y + t y) :=
  fun y ↦ (hs y).add_totalSpace (ht y)

end
