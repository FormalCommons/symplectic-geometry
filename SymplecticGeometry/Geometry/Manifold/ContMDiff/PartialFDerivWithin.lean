/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Regularity of a partial derivative within a set, with a parameter in a manifold

Let `F : V → N → F'` be a function of a point `z` of a normed space `V` and a point of a manifold
`N`, that is `Cⁿ` with `1 ≤ n` on `S ×ˢ K` for a set `S ⊆ V` of unique differentiability and any
set `K ⊆ N`. Then the partial derivative within `S` in the first variable,
`(z, y) ↦ fderivWithin 𝕜 (F · y) S z`, is continuous on `S ×ˢ K`
(`ContMDiffOn.continuousOn_fderivWithin_fst`). This is the case `m = 0`
of Mathlib's `ContMDiffWithinAt.mfderivWithin`, applied to `(q, z) ↦ F z q.2` along
`Prod.fst`, where between normed spaces the manifold derivative is `fderivWithin`. The proof
adapts Tau Ceti's `ContMDiffAt.fderiv_right`, the same argument for `fderiv` and
`ContMDiffAt.mfderiv`, to a derivative within a set. Tau Ceti's
`ContMDiffOn.continuousOn_derivWithin_fst` is the case `V = 𝕜 = F' = ℝ`, read through
`derivWithin`, and has the same proof.

Also, if `F : (V × E) → X → F'` is `Cⁿ` with `m + 1 ≤ n` on
`(univ ×ˢ (extChartAt I α).target) ×ˢ S`, the derivative within `S` in the last variable at a
point of `S` where `S` has unique derivatives, with a chart coordinate of a point of `N` in the
slot of `E`, is `Cᵐ` on `univ ×ˢ (extChartAt I α).source`
(`ContDiffOn.contMDiffOn_fderivWithin_extChartAt`), by Mathlib's
`ContDiffWithinAt.fderivWithin''` in the chart.
-/

public section

open Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- If `F : V → N → F'` is `Cⁿ` with `1 ≤ n` on `S ×ˢ K`, for a set `S` of unique
differentiability and any set `K`, then its derivative within `S` in the first variable,
`(z, y) ↦ fderivWithin 𝕜 (F · y) S z`, is continuous on `S ×ˢ K`. -/
theorem ContMDiffOn.continuousOn_fderivWithin_fst {S : Set V} (hS : UniqueDiffOn 𝕜 S)
    {K : Set N} {F : V → N → F'} {n : WithTop ℕ∞}
    (hF : ContMDiffOn (𝓘(𝕜, V).prod I) 𝓘(𝕜, F') n (Function.uncurry F) (S ×ˢ K))
    (hn : 1 ≤ n) :
    ContinuousOn (fun p : V × N ↦ fderivWithin 𝕜 (fun z ↦ F z p.2) S p.1) (S ×ˢ K) := by
  intro p hp
  have hf : ContMDiffWithinAt ((𝓘(𝕜, V).prod I).prod 𝓘(𝕜, V)) 𝓘(𝕜, F') n
      (Function.uncurry fun (q : V × N) (z : V) ↦ F z q.2) ((S ×ˢ K) ×ˢ S) (p, p.1) :=
    hF.comp (f := fun q : (V × N) × V ↦ (q.2, q.1.2))
      (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffOn
      (fun q (hq : q ∈ (S ×ˢ K) ×ˢ S) ↦ ⟨hq.2, hq.1.2⟩) _ ⟨hp, hp.1⟩
  have h := ContMDiffWithinAt.mfderivWithin (m := 0) hf contMDiffWithinAt_fst hp
    (fun q hq ↦ hq.1) (by simpa using hn) hS.uniqueMDiffOn
  -- `mfderivWithin` uses the normed-space instances on tangent fibres, whereas the model-space
  -- lemma uses those on `V` and `F'`. `erw` unfolds these fibre instances; `rw` cannot match them.
  erw [inTangentCoordinates_model_space (I := 𝓘(𝕜, V)) (I' := 𝓘(𝕜, F'))] at h
  refine h.continuousWithinAt.congr (fun _ _ ↦ ?_) ?_ <;>
    exact (mfderivWithin_eq_fderivWithin' (fun z ↦ F z _) S _).symm

omit [IsManifold I 1 N] in
/-- **Smoothness of a partial derivative within a set, read in a chart.** Let
`F : (V × E) → X → F'` be `Cⁿ` on `(univ ×ˢ (extChartAt I α).target) ×ˢ S`, for a set `S`, a
point `z₀` of `S` at which `S` has unique derivatives, and a point `α` of `N`. Then the derivative
within `S` in the last variable at `z₀`, with the chart coordinate of a point `y` of `N` in the
slot of `E`, `(v, y) ↦ fderivWithin 𝕜 (F (v, extChartAt I α y)) S z₀`, is `Cᵐ` on
`univ ×ˢ (extChartAt I α).source` for `m + 1 ≤ n`. -/
theorem ContDiffOn.contMDiffOn_fderivWithin_extChartAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {S : Set X} {z₀ : X} (hS : UniqueDiffWithinAt 𝕜 S z₀) (hz₀ : z₀ ∈ S) {α : N}
    {F : V × E → X → F'} {m n : WithTop ℕ∞} [IsManifold I m N]
    (hF : ContDiffOn 𝕜 n (Function.uncurry F) ((univ ×ˢ (extChartAt I α).target) ×ˢ S))
    (hmn : m + 1 ≤ n) :
    ContMDiffOn (𝓘(𝕜, V).prod I) 𝓘(𝕜, X →L[𝕜] F') m
      (fun p : V × N ↦ fderivWithin 𝕜 (F (p.1, extChartAt I α p.2)) S z₀)
      (univ ×ˢ (extChartAt I α).source) := by
  -- In the chart, the derivative is `Cᵐ` on `univ ×ˢ (extChartAt I α).target`.
  have hD : ContDiffOn 𝕜 m (fun x : V × E ↦ fderivWithin 𝕜 (F x) S z₀)
      (univ ×ˢ (extChartAt I α).target) := fun x hx ↦
    ContDiffWithinAt.fderivWithin'' (g := fun _ ↦ z₀)
      (by rw [insert_eq_of_mem hx]; exact hF _ ⟨hx, hz₀⟩) contDiffWithinAt_const
      (Filter.Eventually.of_forall fun _ ↦ hS) hmn
      (Filter.mem_of_superset self_mem_nhdsWithin (image_subset_iff.2 fun _ _ ↦ hz₀))
  -- The parameter and the chart at `α`, as a map of `V × N` to `V × E`.
  have hφ : ContMDiffOn (𝓘(𝕜, V).prod I) 𝓘(𝕜, V × E) m
      (fun p : V × N ↦ (p.1, extChartAt I α p.2)) (univ ×ˢ (extChartAt I α).source) :=
    contMDiffOn_fst.prodMk_space (contMDiffOn_extChartAt.comp contMDiffOn_snd
      fun _ (hp : _ ∈ univ ×ˢ _) ↦ by rw [← extChartAt_source I]; exact hp.2)
  exact hD.contMDiffOn.comp hφ fun p (hp : p ∈ univ ×ˢ _) ↦
    mk_mem_prod (mem_univ p.1) ((extChartAt I α).map_source hp.2)
