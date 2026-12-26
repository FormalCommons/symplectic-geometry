/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Field.Periodic
import TauCeti.Topology.Instances.Real.Periodic
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Topology.MetricSpace.Tube

/-!
# Compact range of a family that is periodic in a real parameter

A family `f t x`, periodic in `t ∈ ℝ` with a nonzero period and jointly continuous in `(t, x)`
with `x` in a compact space, has compact range
(`Function.Periodic.isCompact_range_uncurry`): its values are already taken for `t` in one
period. This is the parametrised version of Mathlib's `Function.Periodic.compact_of_continuous`,
whose proof it adapts; Tau Ceti's `Function.Periodic.exists_bound_of_continuous_uncurry` gives
only a bound on the norm.

That Tau Ceti bound, applied on a compact subspace, bounds a map `g` on `ℝ × V` that is
continuous on `univ ×ˢ K` for a compact `K` and periodic in its first variable
(`IsCompact.exists_forall_norm_le_of_continuousOn_of_periodic`), and so, with the factors
swapped, is a map on `V × ℝ` continuous on `K ×ˢ univ` and periodic in its second variable
(`IsCompact.exists_forall_norm_le_of_continuousOn_of_periodic_snd`). Hence a map on `ℝ × ℝ` that
is continuous on a band `[s₁, s₂] × ℝ` and periodic in its second variable is bounded there by a
nonnegative multiple of `exp (l * s)`, for every rate `l`, since that exponential is bounded
below on `[s₁, s₂]` (`ContinuousOn.exists_forall_norm_le_mul_exp_of_periodic`).

A family `f t`, periodic in `t ∈ ℝ`, whose values satisfy a property near `(t, x₀)` for every
`t` satisfies it on one ball about `x₀` for every `t`
(`Function.Periodic.exists_ball_forall_of_eventually`), by the tube lemma over one period. So a
jointly continuous such family that sends `x₀` into an open set `U` for every `t` sends one ball
about `x₀` into `U` for every `t` (`Function.Periodic.exists_ball_mapsTo`).
-/

public section

open Set

namespace Function

/-- A family `f t x`, periodic in `t ∈ ℝ` with a nonzero period and jointly continuous in
`(t, x)` with `x` in a compact space, has compact range. -/
theorem Periodic.isCompact_range_uncurry {X α : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace α] {f : ℝ → X → α} {c : ℝ} (hp : Periodic f c) (hc : c ≠ 0)
    (hf : Continuous (uncurry f)) : IsCompact (range (uncurry f)) := by
  have himage := hp.image_uIcc hc 0
  rw [zero_add] at himage
  have : range (uncurry f) = uncurry f '' (uIcc 0 c ×ˢ univ) := by
    refine (image_subset_range _ _).antisymm' ?_
    rintro _ ⟨⟨t, x⟩, rfl⟩
    obtain ⟨t', ht', hft⟩ : f t ∈ f '' uIcc 0 c := himage.symm ▸ mem_range_self t
    exact ⟨(t', x), ⟨ht', mem_univ x⟩, by simp [hft]⟩
  rw [this]
  exact (isCompact_uIcc.prod isCompact_univ).image hf

/-- A family `f t x`, periodic in `t ∈ ℝ` with a nonzero period, whose values satisfy a property
`P` near `(t, x₀)` for every `t`, satisfies it on one ball about `x₀` for every `t`. -/
theorem Periodic.exists_ball_forall_of_eventually {X Y : Type*} [PseudoMetricSpace X]
    {f : ℝ → X → Y} {c : ℝ} (hp : Periodic f c) (hc : c ≠ 0) {P : Y → Prop} {x₀ : X}
    (h : ∀ t, ∀ᶠ q in nhds (t, x₀), P (f q.1 q.2)) :
    ∃ ρ > 0, ∀ t, ∀ x ∈ Metric.ball x₀ ρ, P (f t x) := by
  obtain ⟨ρ, hρ, hρU⟩ := (isCompact_uIcc (a := 0) (b := c)).exists_prod_ball_subset (y := x₀)
    isOpen_interior fun ⟨t, x⟩ ⟨_, (hx : x = x₀)⟩ ↦ mem_interior_iff_mem_nhds.2 (hx ▸ h t)
  refine ⟨ρ, hρ, fun t x hx ↦ ?_⟩
  have himage := hp.image_uIcc hc 0
  rw [zero_add] at himage
  obtain ⟨t', ht', hft⟩ : f t ∈ f '' uIcc 0 c := himage.symm ▸ mem_range_self t
  rw [← hft]
  exact interior_subset (s := {q : ℝ × X | P (f q.1 q.2)}) (hρU (mk_mem_prod ht' hx))

/-- A family `f t x`, periodic in `t ∈ ℝ` with a nonzero period and jointly continuous in
`(t, x)`, that sends `x₀` into an open set `U` for every `t`, sends one ball about `x₀` into `U`
for every `t`. -/
theorem Periodic.exists_ball_mapsTo {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {f : ℝ → X → Y} {c : ℝ} (hp : Periodic f c) (hc : c ≠ 0) (hf : Continuous (uncurry f))
    {U : Set Y} (hU : IsOpen U) {x₀ : X} (h0 : ∀ t, f t x₀ ∈ U) :
    ∃ ρ > 0, ∀ t, MapsTo (f t) (Metric.ball x₀ ρ) U :=
  hp.exists_ball_forall_of_eventually hc fun t ↦
    hf.continuousAt.eventually (hU.mem_nhds (h0 t))

end Function

/-- A map `g` on `ℝ × V`, continuous on `univ ×ˢ K` for a compact `K` and periodic in its first
variable with a nonzero period, is bounded in norm on `univ ×ˢ K`. This is Tau Ceti's
`Function.Periodic.exists_bound_of_continuous_uncurry` applied on the compact space `K`. -/
theorem IsCompact.exists_forall_norm_le_of_continuousOn_of_periodic {V E : Type*}
    [TopologicalSpace V] [SeminormedAddGroup E] {g : ℝ × V → E} {K : Set V} (hK : IsCompact K)
    {c : ℝ} (hc : c ≠ 0) (hg : ContinuousOn g (univ ×ˢ K))
    (hper : ∀ t x, g (t + c, x) = g (t, x)) :
    ∃ M, 0 ≤ M ∧ ∀ t, ∀ x ∈ K, ‖g (t, x)‖ ≤ M := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨B, hB⟩ := Function.Periodic.exists_bound_of_continuous_uncurry
    (f := fun t (x : K) ↦ g (t, x)) (fun t ↦ funext fun x ↦ hper t x) hc
    (hg.comp_continuous (by fun_prop) fun p ↦ ⟨mem_univ _, p.2.property⟩)
  exact ⟨max B 0, le_max_right _ _, fun t x hx ↦ (hB t ⟨x, hx⟩).trans (le_max_left _ _)⟩

/-- A map `f` on `V × ℝ`, continuous on `K ×ˢ univ` for a compact `K` and periodic in its second
variable with a nonzero period, is bounded in norm on `K ×ˢ univ`. This is
`IsCompact.exists_forall_norm_le_of_continuousOn_of_periodic` with the factors swapped. -/
theorem IsCompact.exists_forall_norm_le_of_continuousOn_of_periodic_snd {V E : Type*}
    [TopologicalSpace V] [SeminormedAddGroup E] {f : V × ℝ → E} {K : Set V} (hK : IsCompact K)
    {c : ℝ} (hc : c ≠ 0) (hf : ContinuousOn f (K ×ˢ univ))
    (hper : ∀ x t, f (x, t + c) = f (x, t)) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ∀ t, ‖f (x, t)‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hK.exists_forall_norm_le_of_continuousOn_of_periodic (g := f ∘ Prod.swap)
    hc (hf.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, mem_univ _⟩) fun t x ↦ hper x t
  exact ⟨M, hM0, fun x hx t ↦ hM t x hx⟩

/-- A map `f` on `ℝ × ℝ`, continuous on the band `[s₁, s₂] × ℝ` and periodic in its second
variable with a nonzero period, is bounded on that band by a nonnegative multiple of
`exp (l * s)`, for every `l`. -/
theorem ContinuousOn.exists_forall_norm_le_mul_exp_of_periodic {E : Type*}
    [SeminormedAddGroup E] {f : ℝ × ℝ → E} {s₁ s₂ c : ℝ}
    (hf : ContinuousOn f (Icc s₁ s₂ ×ˢ univ)) (hc : c ≠ 0)
    (hper : ∀ s t, f (s, t + c) = f (s, t)) (l : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℝ × ℝ, z.1 ∈ Icc s₁ s₂ → ‖f z‖ ≤ C * Real.exp (l * z.1) := by
  obtain ⟨M, hM0, hM⟩ :=
    isCompact_Icc.exists_forall_norm_le_of_continuousOn_of_periodic_snd hc hf hper
  refine ⟨M * Real.exp (|l| * max |s₁| |s₂|), by positivity, fun ⟨s, t⟩ hs ↦ ?_⟩
  rw [mul_assoc]
  exact (hM s hs t).trans (le_mul_of_one_le_right hM0
    (Real.one_le_exp_mul_exp_of_abs_le (abs_le_max_abs_abs hs.1 hs.2)))
