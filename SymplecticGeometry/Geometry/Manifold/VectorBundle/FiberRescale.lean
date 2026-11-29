/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import SymplecticGeometry.Analysis.Calculus.FiberRescale

/-!
# Rescaling a map into a vector bundle that vanishes on a slice, read in a trivialization

Let `V → B` be a smooth real vector bundle with model fibre `F`, `s : M → V` a map from a
manifold into its total space, `e` a trivialization of `V` in its atlas, and `κ` a map from a
normed space into `M`, such as the inverse of a chart. The fibre coordinate of `s ∘ κ` in `e`,
`y ↦ (e (s (κ y))).2`, is defined on the set of `y` with `s (κ y)` in the domain of `e`.

* `Bundle.Trivialization.contDiffOn_snd_comp`: if `κ` and `s` are `C^n`, so is this reading,
  on the set where it is defined.
* `Bundle.Trivialization.contDiffAt_fiberRescale_snd_comp`: if `κ` is defined on an open subset
  of a product `E × G`, `κ` and `s` are `C^(n+1)` on open sets, and `s ∘ κ` lands in the zero
  section along the slice `G = 0`, then the rescaling `fiberRescale` of the reading in the
  variable of `G` is `C^n` at every point of that slice, by Hadamard's lemma with parameters
  (`contDiffAt_fiberRescale_zero`, `Analysis/Calculus/FiberRescale.lean`).

These are the chart computations behind the smoothness of the rescaled family of a map near the
zero section (`SymplecticGeometry.contMDiffOn_vectorBundleRescaledFamily`, where `κ` is the inverse
of a chart of the total space) and of the Hadamard quotient of a section along a map
(`SymplecticGeometry.contMDiffOn_hadamardQuotient`, where `κ` is the inverse of a chart of the
first factor of `X × ℝ`).

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 4, §5.
-/

public section

open Set Bundle
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {EB HB B F EM HM M E : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {s : M → TotalSpace F V} {W : Set M}

/-- Let `s` be a `C^n` map on `W` into the total space of a `C^n` vector bundle and `κ` a `C^n`
map on `O` from a normed space into the source of `s`. Then the fibre coordinate of `s ∘ κ` in a
trivialization `e` is `C^n` on the set of points of `O` that `κ` sends into `W` and `s ∘ κ` into
the domain of `e`. -/
theorem contDiffOn_snd_comp {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V IB] {κ : E → M}
    {O : Set E} (hκ : ContMDiffOn 𝓘(ℝ, E) IM n κ O)
    (hs : ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) n s W) :
    ContDiffOn ℝ n (fun y ↦ (e (s (κ y))).2) (O ∩ κ ⁻¹' (W ∩ s ⁻¹' e.source)) :=
  ((e.contMDiffOn_iff (f := s ∘ κ) (s := O ∩ κ ⁻¹' (W ∩ s ⁻¹' e.source))
    fun _ hy ↦ hy.2.2).1
    ((hs.mono inter_subset_left).comp (hκ.mono inter_subset_left) fun _ hy ↦ hy.2)).2.contDiffOn

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {κ : E × G → M} {O : Set (E × G)}

/-- **Rescaling a reading that vanishes on a slice.** Let `κ` be a `C^(n+1)` map on an open set
`O ⊆ E × G` into `M`, and `s` a `C^(n+1)` map on an open set `W ⊆ M` into the total space of a
`C^(n+1)` vector bundle with complete model fibre, such that `s (κ (y, 0))` is a zero vector
whenever `(y, 0) ∈ O` and `κ (y, 0) ∈ W`. If `(p, 0) ∈ O`, `κ (p, 0) ∈ W` and the base point of
`s (κ (p, 0))` lies in the base set of `e`, then the rescaling `fiberRescale`, in the variable of
`G`, of the fibre coordinate of `s ∘ κ` in `e` is `C^n` at `((p, v), 0)`, for every `v : G`. -/
theorem contDiffAt_fiberRescale_snd_comp [CompleteSpace F] {n : ℕ∞}
    [ContMDiffVectorBundle (n + 1) F V IB] (hO : IsOpen O)
    (hκ : ContMDiffOn 𝓘(ℝ, E × G) IM (n + 1) κ O) (hW : IsOpen W)
    (hs : ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) (n + 1) s W)
    (hs0 : ∀ y, (y, (0 : G)) ∈ O → κ (y, 0) ∈ W → (s (κ (y, 0))).snd = 0) {q : E × G}
    (hqO : (q.1, (0 : G)) ∈ O) (hqW : κ (q.1, 0) ∈ W) (hqe : (s (κ (q.1, 0))).proj ∈ e.baseSet) :
    ContDiffAt ℝ n (fiberRescale fun y ↦ (e (s (κ y))).2) (q, 0) := by
  refine contDiffAt_fiberRescale_zero
    (hκ.continuousOn.isOpen_inter_preimage hO (hs.continuousOn.isOpen_inter_preimage hW
      e.open_source)) (e.contDiffOn_snd_comp hκ hs) (fun y hy ↦ ?_)
    ⟨hqO, hqW, e.mem_source.2 hqe⟩
  have h := hs0 y hy.1 hy.2.1
  calc (e (s (κ (y, 0)))).2 = (e ⟨(s (κ (y, 0))).proj, (s (κ (y, 0))).snd⟩).2 := rfl
    _ = 0 := by
      rw [h]
      exact (e.linear ℝ (e.mem_source.1 hy.2.2)).map_zero

end Bundle.Trivialization

end
