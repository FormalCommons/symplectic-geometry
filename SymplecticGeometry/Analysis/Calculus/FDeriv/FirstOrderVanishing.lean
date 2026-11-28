/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Functions vanishing to first order on a set

Let `D : E → G` be `C²` on an open set `U` of a finite-dimensional real normed space, and let
`D` and its derivative vanish at the points of a set `Z` that lie in `U`. Near a compact set
`K ⊆ Z` with `K ⊆ U`, the function is then quadratically small and its derivative linearly
small in the distance to `Z`: there is `A` with
`‖D x‖ ≤ A * infDist x Z ^ 2` and `‖fderiv ℝ D x‖ ≤ A * infDist x Z` for `x` near `K`
(`IsCompact.exists_eventually_norm_le_mul_infDist_sq_and_norm_fderiv_le_mul_infDist`).
The zero-order version: if `D` is only `C¹` on `U` and vanishes at the points of `Z` in `U`,
then `‖D x‖ ≤ A * infDist x Z` for `x` near `K` (`IsCompact.exists_eventually_norm_le_mul_infDist`).

The proofs compare `x` with a nearest point `z` of `closure Z`
(`Metric.exists_mem_closure_dist_eq_infDist_of_mem_thickening`), at which `D` and its derivative
vanish by continuity. The linear bound on `D x` for `C¹` functions is the Lipschitz bound of `D`
at `z`, and the quadratic one the second-order Taylor estimate at `z`, both uniform over the
compact set of such `z` near `K`; they are Tau Ceti's `IsCompact.exists_pos_forall_norm_sub_le_mul`
and `IsCompact.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul`, applied to a constant family.
The bound on `fderiv ℝ D x` is the linear bound for the `C¹` function `fderiv ℝ D`.

This is the calculus behind the Taylor bounds near a totally real submanifold in the proof of
Proposition 3.26 of Cieliebak–Eliashberg, where `Z` is the image of the submanifold in a chart.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.26
-/

public section

open Filter Metric Set
open scoped Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Near a set `K ⊆ Z`, a point `x` has a nearest point `z` of `closure Z` that is close to `K`:
if `x` lies within `δ` of `K`, then `dist x z = infDist x Z < δ` and `z` lies within `2 * δ`
of `K`. -/
theorem Metric.exists_mem_closure_dist_eq_infDist_of_mem_thickening {α : Type*}
    [MetricSpace α] [ProperSpace α] {Z K : Set α} (hKZ : K ⊆ Z) {δ : ℝ} {x : α}
    (hx : x ∈ thickening δ K) :
    ∃ z ∈ closure Z, dist x z = infDist x Z ∧ dist x z < δ ∧ z ∈ thickening (2 * δ) K := by
  obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hx
  obtain ⟨z, hzZ, hxz⟩ :=
    isClosed_closure.exists_infDist_eq_dist ⟨k, subset_closure (hKZ hk)⟩ x
  rw [infDist_closure] at hxz
  have hd : dist x z < δ := hxz ▸ (infDist_le_dist_of_mem (hKZ hk)).trans_lt hxk
  refine ⟨z, hzZ, hxz.symm, hd, mem_thickening_iff.2 ⟨k, hk, ?_⟩⟩
  linarith [dist_triangle z x k, dist_comm x z]

/-- Two functions continuous on an open set `U` that agree at the points of `s` in `U` agree at
the points of `closure s` in `U`. -/
theorem IsOpen.eqOn_closure_inter {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s U : Set X} {f g : X → Y} (hU : IsOpen U) (h : EqOn f g (s ∩ U))
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) : EqOn f g (closure s ∩ U) := fun _ hz =>
  Set.EqOn.of_subset_closure (s := U ∩ s) (fun _ hy => h ⟨hy.2, hy.1⟩)
    (hf.mono inter_subset_left) (hg.mono inter_subset_left)
    (inter_subset_inter_right U subset_closure) hU.inter_closure ⟨hz.2, hz.1⟩

/-- **A `C¹` function vanishing on a set is linearly small near it.** Let `D` be `C¹` on an
open set `U` of a finite-dimensional real normed space, with `D z = 0` at every `z ∈ Z ∩ U`. If
`K ⊆ Z` is compact and `K ⊆ U`, there is `A` such that `‖D x‖ ≤ A * infDist x Z` for all `x`
near `K`. -/
theorem IsCompact.exists_eventually_norm_le_mul_infDist
    {D : E → G} {Z K U : Set E} (hK : IsCompact K) (hKZ : K ⊆ Z) (hU : IsOpen U) (hKU : K ⊆ U)
    (hD : ContDiffOn ℝ 1 D U) (hD0 : ∀ z ∈ Z ∩ U, D z = 0) :
    ∃ A, ∀ᶠ x in 𝓝ˢ K, ‖D x‖ ≤ A * infDist x Z := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  -- The base points: the points of `closure Z` near `K`, a compact subset of `U`.
  set S := closure Z ∩ cthickening r K
  have hS : IsCompact S := (hK.cthickening (r := r)).inter_left isClosed_closure
  have hSU : S ⊆ U := inter_subset_right.trans hrU
  -- The uniform Lipschitz bound of `D` at the points of `S`.
  obtain ⟨δ, hδ, L, h⟩ := hS.exists_pos_forall_norm_sub_le_mul (F := fun _ => D) (x := id)
    (fun z hz => (hD.contDiffAt (hU.mem_nhds (hSU hz))).comp (z, z) contDiffAt_snd)
    continuousOn_id
  set ε := min δ (r / 2)
  simp only [id] at h
  refine ⟨L, eventually_of_mem (thickening_mem_nhdsSet K (by positivity : 0 < ε)) fun x hx => ?_⟩
  obtain ⟨z, hzZ, hxz, hdε, hzK⟩ :=
    Metric.exists_mem_closure_dist_eq_infDist_of_mem_thickening hKZ hx
  have hzS : z ∈ S := ⟨hzZ, thickening_subset_cthickening_of_le
    (by linarith [min_le_right δ (r / 2)]) K hzK⟩
  have h := h z hzS x (by rw [← dist_eq_norm]; linarith [min_le_left δ (r / 2)])
  have hDz : D z = 0 := hU.eqOn_closure_inter (fun y hy => hD0 y hy) hD.continuousOn
    continuousOn_const ⟨hzZ, hSU hzS⟩
  rwa [hDz, sub_zero, ← dist_eq_norm, hxz] at h

/-- **A function vanishing to first order on a set is quadratically small near it.** Let `D` be
`C²` on an open set `U` of a finite-dimensional real normed space, with `D z = 0` and
`fderiv ℝ D z = 0` at every `z ∈ Z ∩ U`. If `K ⊆ Z` is compact and `K ⊆ U`, there is `A` such
that `‖D x‖ ≤ A * infDist x Z ^ 2` and `‖fderiv ℝ D x‖ ≤ A * infDist x Z` for all `x` near
`K`. -/
theorem IsCompact.exists_eventually_norm_le_mul_infDist_sq_and_norm_fderiv_le_mul_infDist
    {D : E → G} {Z K U : Set E} (hK : IsCompact K) (hKZ : K ⊆ Z) (hU : IsOpen U) (hKU : K ⊆ U)
    (hD : ContDiffOn ℝ 2 D U) (hD0 : ∀ z ∈ Z ∩ U, D z = 0)
    (hD1 : ∀ z ∈ Z ∩ U, fderiv ℝ D z = 0) :
    ∃ A, ∀ᶠ x in 𝓝ˢ K,
      ‖D x‖ ≤ A * infDist x Z ^ 2 ∧ ‖fderiv ℝ D x‖ ≤ A * infDist x Z := by
  -- The bound on the derivative is the linear bound for the `C¹` function `fderiv ℝ D`.
  obtain ⟨L₂, h₂⟩ := hK.exists_eventually_norm_le_mul_infDist hKZ hU hKU
    (hD.fderiv_of_isOpen hU (by norm_num)) hD1
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  -- The base points: the points of `closure Z` near `K`, a compact subset of `U`.
  set S := closure Z ∩ cthickening r K
  have hS : IsCompact S := (hK.cthickening (r := r)).inter_left isClosed_closure
  have hSU : S ⊆ U := inter_subset_right.trans hrU
  -- The uniform second-order remainder of `D` at the points of `S`.
  obtain ⟨δ, hδ, L₁, h₁⟩ := hS.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    (F := fun _ => D) (x := id)
    (fun z hz => (hD.contDiffAt (hU.mem_nhds (hSU hz))).comp (z, z) contDiffAt_snd)
    continuousOn_id
  set ε := min δ (r / 2)
  refine ⟨max L₁ L₂, (h₂.and (thickening_mem_nhdsSet K (by positivity : 0 < ε))).mono
    fun x ⟨hx₂, hx⟩ => ⟨?_, hx₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      infDist_nonneg)⟩⟩
  obtain ⟨z, hzZ, hxz, hdε, hzK⟩ :=
    Metric.exists_mem_closure_dist_eq_infDist_of_mem_thickening hKZ hx
  have hzS : z ∈ S := ⟨hzZ, thickening_subset_cthickening_of_le
    (by linarith [min_le_right δ (r / 2)]) K hzK⟩
  have hDz0 : D z = 0 := hU.eqOn_closure_inter (fun y hy => hD0 y hy) hD.continuousOn
    continuousOn_const ⟨hzZ, hSU hzS⟩
  have hDz1 : fderiv ℝ D z = 0 := hU.eqOn_closure_inter (fun y hy => hD1 y hy)
    (hD.continuousOn_fderiv_of_isOpen hU (by norm_num)) continuousOn_const ⟨hzZ, hSU hzS⟩
  have hd : ‖x - z‖ = infDist x Z := by rw [← dist_eq_norm, hxz]
  have h := h₁ z hzS (x - z) 0 (by rw [← dist_eq_norm]; linarith [min_le_left δ (r / 2)])
    (by simpa using hδ.le)
  simp only [id, add_sub_cancel, add_zero, sub_zero, hDz0, hDz1, norm_zero,
    zero_apply, max_eq_left (norm_nonneg _)] at h
  rw [← hd, sq, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _))
