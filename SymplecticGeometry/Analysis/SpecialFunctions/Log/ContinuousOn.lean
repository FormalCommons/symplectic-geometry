/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Compactifying a half-line of times by `τ = e ^ (-t)`

The change of variables `τ = e ^ (-t)`, that is `t = -log τ`, sends the half-line `[T, ∞)` onto
`(0, e ^ (-T)]`, and infinite time to `τ = 0`. A map `G` continuous on `[T, ∞) × A` whose values
tend to a continuous `b` as `t → ∞` therefore gives a map continuous on `[0, e ^ (-T)] × A`,
equal to `b` at `τ = 0` and to `G (-log τ, ·)` elsewhere (`ContinuousOn.ite_neg_log`). The proof
glues the two pieces with Mathlib's `ContinuousOn.if'`.

## Main results

* `Real.le_neg_log_of_le_exp_neg`: a time `τ ∈ (0, e ^ (-T)]` corresponds to `-log τ ≥ T`.
* `ContinuousOn.ite_neg_log`: the continuity of the map in terms of `τ`.
-/

public section

open Filter Set Topology

/-- If `0 < τ ≤ exp (-T)`, then `T ≤ -log τ`. -/
theorem Real.le_neg_log_of_le_exp_neg {T τ : ℝ} (hτ : 0 < τ) (h : τ ≤ Real.exp (-T)) :
    T ≤ -Real.log τ :=
  le_neg.2 ((Real.log_le_iff_le_exp hτ).2 h)

/-- **Compactifying a half-line of times by `τ = e ^ (-t)`.** Let `G` be continuous on
`[T, ∞) × A`, and for every `p ∈ A` let `G (t, p')` tend to `b p` as `t → ∞` and `p' → p` in `A`,
with `b` continuous on `A`. Then the map equal to `b p` at `(0, p)` and to `G (-log τ, p)` at
`(τ, p)` for `τ ≠ 0` is continuous on `[0, e ^ (-T)] × A`. -/
theorem ContinuousOn.ite_neg_log {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {A : Set P} {T : ℝ} {G : ℝ × P → X} {b : P → X} (hG : ContinuousOn G (Ici T ×ˢ A))
    (hb : ContinuousOn b A) (hGb : ∀ p ∈ A, Tendsto G (atTop ×ˢ 𝓝[A] p) (𝓝 (b p))) :
    ContinuousOn (fun q : ℝ × P ↦ if q.1 = 0 then b q.2 else G (-Real.log q.1, q.2))
      (Icc 0 (Real.exp (-T)) ×ˢ A) := by
  set S := Icc 0 (Real.exp (-T)) ×ˢ A
  -- The frontier of `{q | q.1 = 0}` lies in it.
  have hfr : ∀ q : ℝ × P, q ∈ frontier {q : ℝ × P | q.1 = 0} → q.1 = 0 := fun q hq ↦
    (isClosed_eq continuous_fst continuous_const).frontier_subset hq
  have hbc : ContinuousOn (fun q : ℝ × P ↦ b q.2) S :=
    hb.comp continuousOn_snd fun q (hq : q ∈ S) ↦ hq.2
  refine ContinuousOn.if' (fun q hq ↦ ?_) (fun q hq ↦ ?_) (hbc.mono inter_subset_left) ?_
  · rw [ite_eq_left (hfr q hq.2)]
    exact (hbc q hq.1).mono inter_subset_left
  · -- As `τ → 0⁺`, `-log τ` tends to infinity.
    obtain ⟨q₁, q₂⟩ := q
    obtain rfl : q₁ = 0 := hfr _ hq.2
    rw [ite_eq_left rfl]
    have hfst : Tendsto (fun q : ℝ × P ↦ q.1) (𝓝[S ∩ {q | ¬q.1 = 0}] (0, q₂)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun q (hq : q ∈ S ∩ _) ↦ hq.1.1.1.lt_of_ne' hq.2⟩
    have hsnd : Tendsto (fun q : ℝ × P ↦ q.2) (𝓝[S ∩ {q | ¬q.1 = 0}] (0, q₂)) (𝓝[A] q₂) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun q (hq : q ∈ S ∩ _) ↦ hq.1.2⟩
    exact (hGb q₂ hq.1.2).comp ((tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hfst)).prodMk hsnd)
  · refine hG.comp ((Real.continuousOn_log.comp continuousOn_fst
      fun q (hq : q ∈ S ∩ _) ↦ hq.2).neg.prodMk continuousOn_snd) fun q hq ↦ ⟨?_, hq.1.2⟩
    exact Real.le_neg_log_of_le_exp_neg (hq.1.1.1.lt_of_ne' hq.2) hq.1.1.2

end
