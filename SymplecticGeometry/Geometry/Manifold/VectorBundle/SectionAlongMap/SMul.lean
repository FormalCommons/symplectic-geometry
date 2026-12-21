/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Constant multiples of sections along a map

A section of a vector bundle `V → B` along a map `b : N → B` is a family `s x ∈ V (b x)`; it is
`C^n` when `x ↦ ⟨b x, s x⟩` is a `C^n` map into the total space. Tau Ceti's
`TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity` shows that sums and
differences of such sections are `C^n`; this file adds constant multiples:

* `ContMDiffAt.const_smul_sectionAlong`, `ContMDiff.const_smul_sectionAlong`: if `s` is `C^n`
  along `b`, so is `c • s` for every scalar `c`.

They generalize Mathlib's `ContMDiffAt.const_smul_section`, the case of a section over the
identity of `B`. The proof reads the section in the trivialization at `b x₀`, which is linear on
the fibres over its base set (`Bundle.contMDiffAt_totalSpace_iff`).
-/

public section

open Bundle
open scoped Manifold

section SectionAlong

variable {𝕜 B N F EB HB EN HN : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} {b : N → B} {s : ∀ x, V (b x)}

/-- A constant multiple of a `C^n` section along a map is `C^n` at a point. -/
theorem ContMDiffAt.const_smul_sectionAlong {x₀ : N}
    (hs : ContMDiffAt IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (b x) (s x)) x₀) (c : 𝕜) :
    ContMDiffAt IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (b x) (c • s x)) x₀ := by
  rw [contMDiffAt_totalSpace_iff] at hs ⊢
  refine ⟨hs.1, ((c • ContinuousLinearMap.id 𝕜 F).contMDiff.contMDiffAt.comp x₀ hs.2)
    |>.congr_of_eventuallyEq ?_⟩
  filter_upwards [hs.1.continuousAt.preimage_mem_nhds
    ((trivializationAt F V (b x₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (b x₀)))] with x hx
  exact ((trivializationAt F V (b x₀)).linear 𝕜 hx).map_smul c (s x)

/-- A constant multiple of a `C^n` section along a map is `C^n`. -/
theorem ContMDiff.const_smul_sectionAlong
    (hs : ContMDiff IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (b x) (s x))) (c : 𝕜) :
    ContMDiff IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (b x) (c • s x)) :=
  fun x ↦ ContMDiffAt.const_smul_sectionAlong (hs x) c

end SectionAlong

end
