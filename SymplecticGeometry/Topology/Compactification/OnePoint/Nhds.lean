/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Limits in the one-point compactification

Three facts about the convergence of families of points of a one-point compactification
`OnePoint X`, in addition to those of Tau Ceti's `TauCeti.Topology.Compactification.OnePoint.Nhds`.

## Main results

* `OnePoint.exists_tendsto_of_tendsto_coe`: a family converging to a point of `X` is eventually
  a family of points of `X`, converging in `X`.
* `OnePoint.tendsto_coe_of_tendsto_coe_of_tendsto_div`: over a proper normed field `𝕜`, if `r n`
  converges in `OnePoint 𝕜`, possibly to `∞`, and `s n / r n` tends to `1`, then `s n` has the
  same limit.
* `OnePoint.tendsto_coe_div_infty`: over a normed field, a quotient whose numerator has a nonzero
  limit and whose denominator tends to `0` without vanishing tends to `∞`.
-/

public section

open Filter Bornology Topology Asymptotics

namespace OnePoint

variable {ι : Type*} {l : Filter ι}

/-- A family of points of `OnePoint X` that converges to a finite point `v` is eventually given
by a family of points of `X` that converges to `v`. -/
theorem exists_tendsto_of_tendsto_coe {X : Type*} [TopologicalSpace X] {f : ι → OnePoint X}
    {v : X} (hf : Tendsto f l (𝓝 (v : OnePoint X))) :
    ∃ y : ι → X, (∀ᶠ n in l, f n = y n) ∧ Tendsto y l (𝓝 v) := by
  have hev : ∀ᶠ n in l, f n = (((f n).elim v id : X) : OnePoint X) := by
    filter_upwards [hf (isOpen_range_coe.mem_nhds ⟨v, rfl⟩)] with n ⟨y, hy⟩
    rw [← hy, elim_some, id]
  refine ⟨fun n ↦ (f n).elim v id, hev, ?_⟩
  exact isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 (hf.congr' hev)

variable {𝕜 : Type*} [NormedField 𝕜]

/-- If `r n` converges in `OnePoint 𝕜`, possibly to `∞`, and the quotient `s n / r n` tends to
`1`, then `s n` converges to the same limit. -/
theorem tendsto_coe_of_tendsto_coe_of_tendsto_div [ProperSpace 𝕜] {r s : ι → 𝕜}
    {u : OnePoint 𝕜} (hr : Tendsto (fun n ↦ (r n : OnePoint 𝕜)) l (𝓝 u))
    (hrs : Tendsto (fun n ↦ s n / r n) l (𝓝 1)) :
    Tendsto (fun n ↦ (s n : OnePoint 𝕜)) l (𝓝 u) := by
  have h : s ~[l] r := isEquivalent_of_tendsto_one hrs
  induction u using OnePoint.rec with
  | infty =>
    rw [TauCeti.tendsto_coe_infty_iff_tendsto_cobounded,
      ← tendsto_norm_atTop_iff_cobounded] at hr ⊢
    exact h.isBigO_symm.trans_tendsto_norm_atTop hr
  | coe v =>
    replace hr := isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 hr
    refine isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.1 ?_
    exact h.symm.tendsto_nhds hr

/-- If `N n` tends to a nonzero limit and `D n` tends to `0` without vanishing, then `N n / D n`
tends to `∞` in `OnePoint 𝕜`. -/
theorem tendsto_coe_div_infty {N D : ι → 𝕜} {ν : 𝕜} (hN : Tendsto N l (𝓝 ν)) (hν : ν ≠ 0)
    (hD : Tendsto D l (𝓝 0)) (hD0 : ∀ᶠ n in l, D n ≠ 0) :
    Tendsto (fun n ↦ ((N n / D n : 𝕜) : OnePoint 𝕜)) l (𝓝 ∞) := by
  refine TauCeti.tendsto_coe_infty_of_tendsto_cobounded ?_
  have h : Tendsto (fun n ↦ D n / N n) l (𝓝[≠] 0) := by
    have h0 := hD.div hN hν
    rw [zero_div] at h0
    refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
    filter_upwards [hD0, hN.eventually_ne hν] with n h₁ h₂
    exact div_ne_zero h₁ h₂
  refine (tendsto_inv₀_nhdsNE_zero.comp h).congr fun n ↦ ?_
  simp [inv_div]

end OnePoint

end
