/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic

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

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 4 (shapes of `i`-convex hypersurfaces).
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

end Handle

end SymplecticGeometry

end
