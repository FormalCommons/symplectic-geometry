/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic
import SymplecticGeometry.Topology.Order.Compact
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Handles around the model disc

On the model `V = EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)` of
`SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic`, with shape
coordinates `(s, t) = shape p`, the sets `{t ≤ γ², s ≤ (1 + γ)²}` are the handles of width `γ`
around `ι₀ (closedBall 0 1)`.

* `SymplecticGeometry.isCompact_setOfPred_shape_le`: the sets `{t ≤ a, s ≤ b}` are compact;
* `SymplecticGeometry.setOfPred_shape_le_subset_setOfPred_shape_le`: the handles grow with `γ`;
* `SymplecticGeometry.iInter_setOfPred_shape_le_eq`: the intersection of the handles for
  `0 < γ < 1` is the model disc `ι₀ (closedBall 0 1)`.

The shells `{t ≤ ε², (1 - ε)² ≤ s ≤ (1 + ε)²}` play the same part for the boundary sphere
`ι₀ (sphere 0 1)`:

* `SymplecticGeometry.isCompact_setOfPred_shape_shell`: the shells are compact;
* `SymplecticGeometry.setOfPred_shape_shell_subset_setOfPred_shape_shell`: they grow with
  `ε ∈ [0, 1]`;
* `SymplecticGeometry.iInter_setOfPred_shape_shell_eq`: their intersection for `0 < ε < 1` is
  `ι₀ (sphere 0 1)`.

Since these families of compact sets decrease to the disc and to its boundary sphere, an open
neighbourhood of either contains a member of arbitrarily small width
(`exists_mem_Ioo_subset_of_monotoneOn`, which applies `exists_subset_nhds_of_isCompact`):

* `SymplecticGeometry.exists_setOfPred_shape_shell_subset`: a shell inside an open set around
  `ι₀ (sphere 0 1)`;
* `SymplecticGeometry.exists_setOfPred_shape_le_inter_subset`: the part of a handle in a closed
  set `C` inside an open set around the part of `ι₀ (closedBall 0 1)` in `C`;
* `SymplecticGeometry.exists_setOfPred_shape_le_inter_setOfPred_shape_le_subset`: the part
  `{s ≤ r²}` of a handle inside an open set around `ι₀ (closedBall 0 r)`;
* `SymplecticGeometry.exists_setOfPred_shape_le_subset`: a handle inside an open set around
  `ι₀ (closedBall 0 1)`.

A smooth cutoff between two handles:

* `SymplecticGeometry.exists_contDiff_eq_one_setOfPred_shape_le`: for `0 ≤ a < b`, a smooth
  function with values in `[0, 1]`, equal to `1` on the handle of width `a` and vanishing
  off the open handle `{t < b², s < (1 + b)²}`.

These are the choices of small constants by compactness in the proof of Theorem 8.5 of
[CieliebakEliashberg2012] (its Step 5).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 4 (shapes of `i`-convex hypersurfaces) and Theorem 8.5.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace SymplecticGeometry

open TauCeti

variable {k m : ℕ}

section Handle

open Filter Metric Set

/-- The sets `{p | t p ≤ a ∧ s p ≤ b}` of the shape coordinates `(s, t) = shape p` are compact. -/
theorem isCompact_setOfPred_shape_le (a b : ℝ) :
    IsCompact {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
      (shape p).2 ≤ a ∧ (shape p).1 ≤ b} := by
  have hc := continuous_shape (k := k) (m := m)
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le (continuous_snd.comp hc) continuous_const).inter
      (isClosed_le (continuous_fst.comp hc) continuous_const))
    ((isBounded_closedBall (x := 0) (r := √(|a| + |b|))).subset fun p hp ↦ ?_)
  obtain ⟨ha, hb⟩ := hp
  have hn := shape_fst_add_shape_snd p
  have hs := shape_fst_nonneg p
  have ht : ‖p.2‖ ^ 2 ≤ (shape p).2 := by
    rw [shape_snd]
    exact le_add_of_nonneg_left (by positivity)
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor <;> refine Real.le_sqrt_of_sq_le ?_
  · linarith [sq_nonneg ‖p.2‖, le_abs_self a, le_abs_self b]
  · linarith [le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b]

/-- The handles `{p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}` grow with `γ ≥ 0`. -/
theorem setOfPred_shape_le_subset_setOfPred_shape_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
      (shape p).2 ≤ a ^ 2 ∧ (shape p).1 ≤ (1 + a) ^ 2} ⊆
      {p | (shape p).2 ≤ b ^ 2 ∧ (shape p).1 ≤ (1 + b) ^ 2} :=
  fun _ hp ↦ ⟨hp.1.trans (by gcongr), hp.2.trans (by gcongr)⟩

/-- The handles `{p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}` for `0 < γ < 1` have the model disc
`ι₀ (closedBall 0 1)` as their intersection. -/
theorem iInter_setOfPred_shape_le_eq :
    ⋂ γ : Ioo (0 : ℝ) 1, {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
      (shape p).2 ≤ (γ : ℝ) ^ 2 ∧ (shape p).1 ≤ (1 + (γ : ℝ)) ^ 2} =
      modelDisc k m '' closedBall 0 1 := by
  -- A lower bound for a continuous `f` on `(0, 1)` is one for `f 0`.
  have hlim {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (h : ∀ γ ∈ Ioo (0 : ℝ) 1, x ≤ f γ) :
      x ≤ f 0 :=
    haveI := left_nhdsWithin_Ioo_neBot (zero_lt_one' ℝ)
    ge_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall h)
  ext p
  simp only [mem_iInter, mem_ofPred_eq, Subtype.forall]
  constructor
  · intro hp
    have ht : (shape p).2 ≤ 0 := by
      simpa using hlim (f := fun γ ↦ γ ^ 2) (by fun_prop) fun γ hγ ↦ (hp γ hγ).1
    have hs : (shape p).1 ≤ 1 := by
      simpa using hlim (f := fun γ ↦ (1 + γ) ^ 2) (by fun_prop) fun γ hγ ↦ (hp γ hγ).2
    rw [shape_snd] at ht
    have him : ∀ j, (p.1 j).im = 0 := fun j ↦ by
      have : (p.1 j).im ^ 2 ≤ ∑ i, (p.1 i).im ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (p.1 i).im ^ 2) (fun _ _ ↦ by positivity)
          (Finset.mem_univ j)
      have : 0 ≤ ‖p.2‖ ^ 2 := by positivity
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by nlinarith [sq_nonneg (p.1 j).im])
    have h2 : p.2 = 0 := by
      have : 0 ≤ ∑ i, (p.1 i).im ^ 2 := by positivity
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        (le_antisymm (by linarith) (by positivity)))
    refine ⟨modelDiscProj k m p, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.norm_sq_eq]
      simpa [shape_fst] using hs
    · ext j
      · exact Complex.ext (by simp) (by simp [him j])
      · simp [h2]
  · rintro ⟨x, hx, rfl⟩ γ hγ
    rw [mem_closedBall, dist_zero_right] at hx
    refine ⟨by simpa using sq_nonneg (γ : ℝ), ?_⟩
    simp only [shape_modelDisc]
    nlinarith [hγ.1, norm_nonneg x]

/-- The shells `{p | t p ≤ a ∧ b ≤ s p ∧ s p ≤ c}` of the shape coordinates
`(s, t) = shape p` are compact. -/
theorem isCompact_setOfPred_shape_shell (a b c : ℝ) :
    IsCompact {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
      (shape p).2 ≤ a ∧ b ≤ (shape p).1 ∧ (shape p).1 ≤ c} := by
  refine (isCompact_setOfPred_shape_le a c).of_isClosed_subset ?_ fun p hp ↦ ⟨hp.1, hp.2.2⟩
  have hc := continuous_shape (k := k) (m := m)
  exact (isClosed_le (continuous_snd.comp hc) continuous_const).inter
    ((isClosed_le continuous_const (continuous_fst.comp hc)).inter
      (isClosed_le (continuous_fst.comp hc) continuous_const))

/-- The shells `{p | t p ≤ ε ^ 2 ∧ (1 - ε) ^ 2 ≤ s p ∧ s p ≤ (1 + ε) ^ 2}` grow with
`ε ∈ [0, 1]`. -/
theorem setOfPred_shape_shell_subset_setOfPred_shape_shell {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
      (shape p).2 ≤ a ^ 2 ∧ (1 - a) ^ 2 ≤ (shape p).1 ∧ (shape p).1 ≤ (1 + a) ^ 2} ⊆
      {p | (shape p).2 ≤ b ^ 2 ∧ (1 - b) ^ 2 ≤ (shape p).1 ∧ (shape p).1 ≤ (1 + b) ^ 2} :=
  fun _ hp ↦ ⟨hp.1.trans (by gcongr),
    (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans hp.2.1, hp.2.2.trans (by gcongr)⟩

/-- The shells `{p | t p ≤ ε ^ 2 ∧ (1 - ε) ^ 2 ≤ s p ∧ s p ≤ (1 + ε) ^ 2}` for `0 < ε < 1`
have the boundary sphere `ι₀ (sphere 0 1)` of the model disc as their intersection. -/
theorem iInter_setOfPred_shape_shell_eq :
    ⋂ ε : Ioo (0 : ℝ) 1, {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
      (shape p).2 ≤ (ε : ℝ) ^ 2 ∧ (1 - (ε : ℝ)) ^ 2 ≤ (shape p).1 ∧
        (shape p).1 ≤ (1 + (ε : ℝ)) ^ 2} =
      modelDisc k m '' sphere 0 1 := by
  ext p
  constructor
  · intro hp
    have hd : p ∈ modelDisc k m '' closedBall 0 1 := iInter_setOfPred_shape_le_eq.subset <|
      mem_iInter.2 fun ε ↦ ⟨(mem_iInter.1 hp ε).1, (mem_iInter.1 hp ε).2.2⟩
    obtain ⟨x, hx, rfl⟩ := hd
    -- The lower bounds `(1 - ε) ^ 2 ≤ ‖x‖ ^ 2` give `1 ≤ ‖x‖ ^ 2` as `ε → 0`.
    have h1 : (1 - (0 : ℝ)) ^ 2 ≤ ‖x‖ ^ 2 :=
      ContinuousWithinAt.closure_le (f := fun ε : ℝ ↦ (1 - ε) ^ 2) (g := fun _ ↦ ‖x‖ ^ 2)
        (s := Ioo 0 1) (by rw [closure_Ioo zero_ne_one]; simp) (by fun_prop)
        continuousWithinAt_const fun ε hε ↦ by simpa using (mem_iInter.1 hp ⟨ε, hε⟩).2.1
    rw [mem_closedBall, dist_zero_right] at hx
    refine ⟨x, ?_, rfl⟩
    rw [mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg x]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sphere, dist_zero_right] at hx
    refine mem_iInter.2 fun ε ↦ ?_
    simp only [mem_ofPred_eq, shape_modelDisc, hx]
    exact ⟨by positivity, by nlinarith [ε.property.1, ε.property.2], by nlinarith [ε.property.1]⟩

/-- An open set `O` around the boundary sphere `ι₀ (sphere 0 1)` of the model disc contains the
shell `{p | t p ≤ ε ^ 2 ∧ (1 - ε) ^ 2 ≤ s p ∧ s p ≤ (1 + ε) ^ 2}` for some `ε ∈ (0, ε₀)`. -/
theorem exists_setOfPred_shape_shell_subset
    {O : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))} (hO : IsOpen O)
    (hSO : modelDisc k m '' sphere 0 1 ⊆ O) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioo 0 ε₀, {p | (shape p).2 ≤ ε ^ 2 ∧ (1 - ε) ^ 2 ≤ (shape p).1 ∧
      (shape p).1 ≤ (1 + ε) ^ 2} ⊆ O :=
  exists_mem_Ioo_subset_of_monotoneOn
    (fun _ ha _ hb hab ↦ setOfPred_shape_shell_subset_setOfPred_shape_shell ha.1.le hab hb.2.le)
    (fun _ _ ↦ isCompact_setOfPred_shape_shell _ _ _)
    (hO.mem_nhdsSet.2 (iInter_setOfPred_shape_shell_eq.subset.trans hSO)) hε₀

/-- For a closed set `C`, an open set `O` around the part in `C` of the model disc
`ι₀ (closedBall 0 1)` contains the part in `C` of the handle
`{p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}` for some `γ ∈ (0, γ₀)`. -/
theorem exists_setOfPred_shape_le_inter_subset
    {C O : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))} (hC : IsClosed C)
    (hO : IsOpen O) (hCO : modelDisc k m '' closedBall 0 1 ∩ C ⊆ O) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∃ γ ∈ Ioo 0 γ₀, {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ∩ C ⊆ O :=
  exists_mem_Ioo_subset_of_monotoneOn (b := 1)
    (fun _ ha _ _ hab ↦ inter_subset_inter_left C <|
      setOfPred_shape_le_subset_setOfPred_shape_le ha.1.le hab)
    (fun _ _ ↦ (isCompact_setOfPred_shape_le _ _).inter_right hC)
    (hO.mem_nhdsSet.2 (by
      have := nonempty_Ioo_subtype (zero_lt_one' ℝ)
      rwa [← iInter_inter, iInter_setOfPred_shape_le_eq])) hγ₀

/-- An open set `O` around the model disc `ι₀ (closedBall 0 r)` of radius `r ≥ 0` contains the
part `{p | s p ≤ r ^ 2}` of the handle `{p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}` for some
`γ ∈ (0, γ₀)`. -/
theorem exists_setOfPred_shape_le_inter_setOfPred_shape_le_subset
    {O : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))} (hO : IsOpen O) {r : ℝ}
    (hr : 0 ≤ r) (hrO : modelDisc k m '' closedBall 0 r ⊆ O) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∃ γ ∈ Ioo 0 γ₀, {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ∩
      {p | (shape p).1 ≤ r ^ 2} ⊆ O := by
  refine exists_setOfPred_shape_le_inter_subset
    (isClosed_le (continuous_fst.comp continuous_shape) continuous_const) hO ?_ hγ₀
  rintro _ ⟨⟨x, -, rfl⟩, hx⟩
  refine hrO ⟨x, ?_, rfl⟩
  simp only [mem_ofPred_eq, Function.comp_apply, shape_modelDisc] at hx
  rw [mem_closedBall, dist_zero_right]
  exact (pow_le_pow_iff_left₀ (norm_nonneg x) hr two_ne_zero).1 hx

/-- An open set `O` around the model disc `ι₀ (closedBall 0 1)` contains the handle
`{p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}` for some `γ ∈ (0, γ₀)`. -/
theorem exists_setOfPred_shape_le_subset
    {O : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))} (hO : IsOpen O)
    (hDO : modelDisc k m '' closedBall 0 1 ⊆ O) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∃ γ ∈ Ioo 0 γ₀, {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ O := by
  simpa using exists_setOfPred_shape_le_inter_subset isClosed_univ hO (by simpa using hDO) hγ₀

/-- For `0 ≤ a < b` there is a smooth `β` with values in `[0, 1]`, equal to `1` on the handle
`{p | t p ≤ a ^ 2 ∧ s p ≤ (1 + a) ^ 2}` and vanishing off the open handle
`{p | t p < b ^ 2 ∧ s p < (1 + b) ^ 2}`. -/
theorem exists_contDiff_eq_one_setOfPred_shape_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ β : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ, ContDiff ℝ ∞ β ∧
      (∀ p, β p ∈ Icc 0 1) ∧
      (∀ p, (shape p).2 ≤ a ^ 2 → (shape p).1 ≤ (1 + a) ^ 2 → β p = 1) ∧
      ∀ p, β p ≠ 0 → (shape p).2 < b ^ 2 ∧ (shape p).1 < (1 + b) ^ 2 := by
  have hc := continuous_shape (k := k) (m := m)
  obtain ⟨β, hβ, hβr, hβs, hβ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := {p | (shape p).2 < b ^ 2 ∧ (shape p).1 < (1 + b) ^ 2})
    (t := {p | (shape p).2 ≤ a ^ 2 ∧ (shape p).1 ≤ (1 + a) ^ 2})
    ((isOpen_lt (continuous_snd.comp hc) continuous_const).inter
      (isOpen_lt (continuous_fst.comp hc) continuous_const))
    ((isClosed_le (continuous_snd.comp hc) continuous_const).inter
      (isClosed_le (continuous_fst.comp hc) continuous_const))
    (fun p hp ↦ ⟨hp.1.trans_lt (pow_lt_pow_left₀ hab ha two_ne_zero),
      hp.2.trans_lt (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)⟩)
  refine ⟨β, hβ, fun p ↦ hβr (mem_range_self p), fun p ht hs ↦ (hβ1 p).1 ⟨ht, hs⟩,
    fun p hp ↦ ?_⟩
  have : p ∈ Function.support β := hp
  rwa [hβs] at this

end Handle

end SymplecticGeometry

end
