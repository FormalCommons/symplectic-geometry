/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
import all TauCeti.Dynamics.Flow.LevelCrossing

/-!
# The crossing time on an orbit that meets a level once

Let `φ` be a flow of `ℝ` on a topological space, `f` a real function on it and `c` a value. If
the orbit of `x` lies on the level `{f = c}` at exactly one time `t`, then Tau Ceti's crossing
time `Flow.levelCrossingTime φ f c x` is `t` (`Flow.levelCrossingTime_eq_of_subsingleton`): the
crossing time is a time on the level (`Flow.apply_flow_levelCrossingTime`), and there is only one.

The crossing time depends only on the times at which the orbit lies on the level: two orbits, of
two flows, that lie on their levels at the same times have the same crossing time
(`Flow.levelCrossingTime_congr`).

The proof is that of Tau Ceti's `Flow.eq_levelCrossingTime_iff`
(`TauCeti/Dynamics/Flow/LevelCrossing.lean`), which gets the uniqueness from `f` being strictly
decreasing along the orbit; here the uniqueness is the hypothesis.

On such an orbit, a point of the level has crossing time `0`
(`Flow.levelCrossingTime_eq_zero_of_subsingleton`), flowing for the time `t` lowers the crossing
time by `t` (`Flow.levelCrossingTime_flow_of_subsingleton`), and so every point of the orbit reaches
the level at the same point (`Flow.flow_levelCrossingTime_flow_of_subsingleton`). These adapt the
proofs of Tau Ceti's `Flow.levelCrossingTime_flow` and `Flow.flow_levelCrossingTime_flow`, again
with the uniqueness as the hypothesis in place of strict monotonicity. The points whose orbits meet
a level form an invariant set (`Flow.isInvariant_setOfPred_exists_apply_eq`).

If instead `f` is monotone along the orbit of `x` and `f x < c`, the crossing time is
nonnegative (`Flow.levelCrossingTime_nonneg_of_monotone`): the orbit lies below the level at
every negative time, and the convention gives `0` when it never meets the level.

More generally than for levels, if every orbit of an invariant set `W` meets a set `S'` at exactly
one time and a set `S` at most once, then following the flow from `S'` to `S` is a bijection of
`W ∩ S'` onto `W ∩ S` (`Flow.bijOn_inter_of_existsUnique`). For two levels of one function
along which it strictly decreases, this is Tau Ceti's `Flow.bijOn_flow_levelCrossingTime`.

## Main results

* `Flow.levelCrossingTime_eq_of_subsingleton`: on an orbit that meets the level at most once,
  the crossing time is the time at which it meets it.
* `Flow.levelCrossingTime_eq_zero_of_subsingleton`,
  `Flow.levelCrossingTime_flow_of_subsingleton`,
  `Flow.flow_levelCrossingTime_flow_of_subsingleton`: on such an orbit a point of the level has
  crossing time `0`, the crossing time decreases at unit speed, and the crossing point is
  constant.
* `Flow.isInvariant_setOfPred_exists_apply_eq`: the orbits that meet a level form an invariant set.
* `Flow.levelCrossingTime_congr`: orbits that lie on their levels at the same times have the
  same crossing time.
* `Flow.levelCrossingTime_nonneg_of_monotone`: a level above a point is crossed in the future.
* `Flow.bijOn_inter_of_existsUnique`: the flow moves bijectively between a set that every orbit
  of an invariant set meets once and a set that it meets at most once.
-/

public section

namespace Flow

/-- **The crossing time on an orbit that meets the level once.** If the orbit of `x` under the
flow `φ` lies on the level `{f = c}` at the time `t`, and at no other time, then
`Flow.levelCrossingTime φ f c x = t`. Unlike `Flow.eq_levelCrossingTime_iff`, this does not ask
`f` to be strictly decreasing along the orbit. -/
theorem levelCrossingTime_eq_of_subsingleton {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X}
    {f : X → ℝ} {c t : ℝ} {x : X} (hsub : {s | f (φ s x) = c}.Subsingleton)
    (ht : f (φ t x) = c) : levelCrossingTime φ f c x = t :=
  hsub (apply_flow_levelCrossingTime ⟨t, ht⟩) ht

/-- **A point on a level met once has crossing time zero.** If `f x = c` and the orbit of `x`
under `φ` lies on the level `{f = c}` at no other time, then `Flow.levelCrossingTime φ f c x = 0`.
-/
theorem levelCrossingTime_eq_zero_of_subsingleton {X : Type*} [TopologicalSpace X]
    {φ : Flow ℝ X} {f : X → ℝ} {c : ℝ} {x : X} (hsub : {s | f (φ s x) = c}.Subsingleton)
    (hx : f x = c) : levelCrossingTime φ f c x = 0 :=
  levelCrossingTime_eq_of_subsingleton hsub (by rwa [map_zero_apply])

/-- **The points whose orbits meet a level form an invariant set.** -/
theorem isInvariant_setOfPred_exists_apply_eq {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)
    (f : X → ℝ) (c : ℝ) : IsInvariant φ {x | ∃ t, f (φ t x) = c} := fun t _ ⟨s, hs⟩ ↦
  ⟨s - t, by rwa [← φ.map_add, sub_add_cancel]⟩

/-- **Flowing lowers the crossing time by the time flowed, on an orbit met once.** If the orbit
of `x` under `φ` meets the level `{f = c}`, and at only one time, then
`Flow.levelCrossingTime φ f c (φ t x) = Flow.levelCrossingTime φ f c x - t`. Unlike
`Flow.levelCrossingTime_flow`, this does not ask `f` to be strictly decreasing along the orbit. -/
theorem levelCrossingTime_flow_of_subsingleton {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X}
    {f : X → ℝ} {c : ℝ} {x : X} (hsub : {s | f (φ s x) = c}.Subsingleton)
    (h : ∃ t, f (φ t x) = c) (t : ℝ) :
    levelCrossingTime φ f c (φ t x) = levelCrossingTime φ f c x - t := by
  have hsub' : {s | f (φ s (φ t x)) = c}.Subsingleton := fun a ha b hb ↦ by
    simp only [Set.mem_ofPred_eq, ← φ.map_add] at ha hb
    simpa using hsub ha hb
  refine levelCrossingTime_eq_of_subsingleton hsub' ?_
  rw [← φ.map_add, sub_add_cancel]
  exact apply_flow_levelCrossingTime h

/-- **The crossing point is constant along an orbit met once.** If the orbit of `x` under `φ`
meets the level `{f = c}`, and at only one time, then every point `φ t x` of that orbit reaches
the level at the same point as `x`. Unlike `Flow.flow_levelCrossingTime_flow`, this does not ask
`f` to be strictly decreasing along the orbit. -/
theorem flow_levelCrossingTime_flow_of_subsingleton {X : Type*} [TopologicalSpace X]
    {φ : Flow ℝ X} {f : X → ℝ} {c : ℝ} {x : X} (hsub : {s | f (φ s x) = c}.Subsingleton)
    (h : ∃ t, f (φ t x) = c) (t : ℝ) :
    φ (levelCrossingTime φ f c (φ t x)) (φ t x) = φ (levelCrossingTime φ f c x) x := by
  rw [levelCrossingTime_flow_of_subsingleton hsub h, ← φ.map_add, sub_add_cancel]

/-- **Crossing times depend only on the times spent on the level.** If the orbit of `y` under `ψ`
lies on the level `{g = d}` exactly at the times at which the orbit of `x` under `φ` lies on the
level `{f = c}`, the two crossing times are equal. -/
theorem levelCrossingTime_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : Flow ℝ X} {ψ : Flow ℝ Y} {f : X → ℝ} {g : Y → ℝ} {c d : ℝ} {x : X} {y : Y}
    (h : ∀ t, g (ψ t y) = d ↔ f (φ t x) = c) :
    levelCrossingTime ψ g d y = levelCrossingTime φ f c x := by
  have hp : (fun t ↦ g (ψ t y) = d) = fun t ↦ f (φ t x) = c := funext fun t ↦ propext (h t)
  unfold levelCrossingTime
  split_ifs with h₁ h₂ h₂
  · -- The two times are chosen for the same predicate.
    revert h₁ h₂
    rw [hp]
    exact fun _ _ ↦ rfl
  · exact absurd (h₁.imp fun t ↦ (h t).1) h₂
  · exact absurd (h₂.imp fun t ↦ (h t).2) h₁
  · rfl

/-- **A level above the point is crossed in the future.** If `f` is monotone along the orbit of
`x` under the flow `φ` and `f x < c`, then `0 ≤ Flow.levelCrossingTime φ f c x`. -/
theorem levelCrossingTime_nonneg_of_monotone {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X}
    {f : X → ℝ} {c : ℝ} {x : X} (hmono : Monotone fun t ↦ f (φ t x)) (hx : f x < c) :
    0 ≤ levelCrossingTime φ f c x := by
  by_cases h : ∃ t, f (φ t x) = c
  · by_contra hneg
    have hle := hmono (not_le.1 hneg).le
    simp only [map_zero_apply, apply_flow_levelCrossingTime h] at hle
    exact hle.not_gt hx
  · exact (levelCrossingTime_of_forall_ne (not_exists.1 h)).ge

/-- **Moving between two sets that every orbit meets once.** Let `W` be an invariant set of the
flow `φ`, `S'` a set that the orbit of every point of `W` meets at exactly one time, and `S` a set
that it meets at most once. If `τ` sends each point `x` of `W ∩ S'` to a time at which its orbit
lies in `S`, then `x ↦ φ (τ x) x` is a bijection from `W ∩ S'` onto `W ∩ S`. -/
theorem bijOn_inter_of_existsUnique {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X}
    {W S S' : Set X} (hW : IsInvariant φ W) (hS : ∀ x ∈ W, {t | φ t x ∈ S}.Subsingleton)
    (hS' : ∀ x ∈ W, ∃! t, φ t x ∈ S') {τ : X → ℝ} (hτ : ∀ x ∈ W ∩ S', φ (τ x) x ∈ S) :
    Set.BijOn (fun x ↦ φ (τ x) x) (W ∩ S') (W ∩ S) := by
  refine ⟨fun x hx ↦ ⟨hW _ hx.1, hτ x hx⟩, fun x hx y hy hxy ↦ ?_, fun z hz ↦ ?_⟩
  · -- `y` lies on the orbit of `x`, at a time when that orbit is in `S'`, as at the time `0`.
    have hyx : y = φ (τ x - τ y) x := by
      rw [sub_eq_neg_add, φ.map_add, show φ (τ x) x = φ (τ y) y from hxy, ← φ.map_add,
        neg_add_cancel, map_zero_apply]
    have h0 : τ x - τ y = 0 :=
      (hS' x hx.1).unique (hyx ▸ hy.2) (by rw [map_zero_apply]; exact hx.2)
    rw [hyx, h0, map_zero_apply]
  · obtain ⟨s, hs, -⟩ := hS' z hz.1
    have hy : φ s z ∈ W ∩ S' := ⟨hW s hz.1, hs⟩
    have hτs : τ (φ s z) + s = 0 := hS z hz.1
      (by rw [Set.mem_ofPred_eq, φ.map_add]; exact hτ _ hy)
      (by rw [Set.mem_ofPred_eq, map_zero_apply]; exact hz.2)
    exact ⟨φ s z, hy, by dsimp only; rw [← φ.map_add, hτs, map_zero_apply]⟩

end Flow

end
