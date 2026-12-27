/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BoxSemiflow
public import SymplecticGeometry.Dynamics.LambdaLemma.GraphTransform
import SymplecticGeometry.Algebra.Order.Archimedean.Basic
import SymplecticGeometry.Algebra.Order.Ring.Canonical
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# A uniform λ-lemma in continuous time

Let `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` be a flow, read on the box `‖x‖ ≤ r`, `‖y‖ ≤ r` around a
hyperbolic fixed point, whose time-one map `Φ 1` satisfies the hypotheses of Tau Ceti's λ-lemma
`TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`, and whose time-`s`
maps, `0 < s ≤ 1`, keep both axes, do not expand the stable coordinate and strictly expand the
unstable one, in the same sense. This file proves the λ-lemma for `Φ` at all real times, uniformly
over the discs that are graphs of `S`-Lipschitz maps over a ball of `Eᵤ`, with the orbit segment
of every point used kept in the box, and the same for the reversed flow. That `Φ` is a semiflow
on the box is `SymplecticGeometry.IsBoxSemiflow` (`SymplecticGeometry.Dynamics.Flow.BoxSemiflow`).

## Main definitions

* `SymplecticGeometry.boxSegmentPairs Φ r ρ₀ I g X`: the pairs of an entrance point `(g w, w)`
  and its image along an orbit segment in the box with transit time in `I` and exit in `X`.
* `SymplecticGeometry.boxExits Φ r ρ₀ t g`: the exits of the entrance disc `{(g w, w)}` after the
  transit time `t`, that is, the points `Φ t (g w, w)` whose orbit segment over `[0, t]` stays in
  the box.

## Main results

* `SymplecticGeometry.IsBoxSemiflow.flow_mem_boxExits`,
  `SymplecticGeometry.IsBoxSemiflow.exists_mem_boxExits_and_flow_eq`: for a semiflow on the box
  and an entrance disc in the box, an exit after time `s` whose orbit stays in the box over
  `[0, t]` is carried by `Φ t` to an exit after time `t + s`, and every exit after time `t + s`
  arises so.
* `SymplecticGeometry.FlowConeEstimates`, `SymplecticGeometry.FlowBoxEstimates`: the time-`s` maps,
  `0 < s ≤ 1`, satisfy the box estimates `SymplecticGeometry.BoxEstimates` with a common slope
  bound `S`; the first asks only what keeps the unstable cone, the second also what the λ-lemma
  needs. `SymplecticGeometry.FlowConeEstimates.mono`, `SymplecticGeometry.FlowBoxEstimates.mono`:
  these hold on every smaller box.
* `SymplecticGeometry.FlowSlabEstimates`: the box estimates of the time-`s` maps and the slab
  estimates of the time-one map, with constants `κ < 1 < θ`, `ε`, `L` and a slope bound `S`
  that satisfy two inequalities; `SymplecticGeometry.FlowSlabEstimates.mono`,
  `SymplecticGeometry.FlowSlabEstimates.congr`: they hold on every smaller box and depend only on
  the time maps on the box. `SymplecticGeometry.FlowSlabEstimates.flowConeEstimates`,
  `SymplecticGeometry.FlowSlabEstimates.boxEstimates`,
  `SymplecticGeometry.FlowSlabEstimates.add_le`: the cone estimates of the time-`s` maps, the box
  estimates of the time-one map and the bound `θ + ε ≤ ‖L⁻¹‖₊⁻¹` that these estimates give.
* `SymplecticGeometry.forall_mem_box_of_mem_box`: an orbit segment of length at most one whose
  two ends lie in the box lies in the box, when `t ↦ Φ t q` is continuous on `[0, 1]`, `Φ` is a
  semiflow on the box, and the time-`s` maps, `0 < s ≤ 1`, send points of the box into the slab
  `‖x‖ ≤ r`, keep the stable axis `y = 0` and strictly increase the norm of a nonzero unstable
  coordinate.
* `SymplecticGeometry.norm_fst_flow_natCast_add_le`, `SymplecticGeometry.pow_mul_norm_snd_flow_le`:
  along an orbit segment in the box, `n` steps of the time-one map multiply the stable coordinate
  by at most `k ^ n` and the unstable one by at least `m ^ n`.
* `SymplecticGeometry.eventually_norm_snd_le_of_forall_flow_mem`,
  `SymplecticGeometry.eventually_norm_fst_flow_le_of_forall_flow_mem`: an orbit segment over
  `[0, t]` in the box starts with a small unstable coordinate and ends with a small stable one,
  uniformly in the segment, as `t → ∞`.
* `SymplecticGeometry.forall_flow_neg_mem_of_fst_eq_zero`,
  `SymplecticGeometry.exists_forall_flow_mem_and_flow_eq_of_norm_le`: for a flow on the box
  over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), the backward orbit of a point
  `(0, y)` with `‖y‖ ≤ r` stays in the box on the unstable axis, so `(0, y)` is the end of an
  orbit segment of every length `t ≥ 0` in the box that starts on the unstable axis.
* `SymplecticGeometry.eq_zero_of_flow_eq_self`: the only periodic orbit in the box is the fixed
  point, since a periodic orbit in the box is an orbit segment in the box of every length.
  Hence `SymplecticGeometry.flow_eq_zero_of_flow_eq_flow`: two orbit segments in the box from one
  point, of different lengths, can end at the same point only at the fixed point.
* `SymplecticGeometry.norm_fst_flow_sub_le_and_norm_snd_sub_le`: along two orbit segments in
  the box of a semiflow whose time-`s` maps, `0 < s ≤ 1`, satisfy the box estimates, the unstable
  cone `‖Δx‖ ≤ S ‖Δy‖` is kept and the unstable part of the difference does not shrink.
* `SymplecticGeometry.norm_fst_flow_sub_le_and_pow_mul_norm_snd_sub_le`: if moreover the time-one
  map expands by `m`, the unstable part of the difference grows by at least `m ^ n` in time `n + b`.
* `SymplecticGeometry.norm_flow_natCast_add_sub_le`: if the time-one map is `L`-Lipschitz on the
  box, `n` units of time multiply the distance of two points along orbit segments in the box by at
  most `L ^ n`.
* `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`: the λ-lemma in continuous time,
  uniform in the disc. For every `τ > 0` there is `T` such that, for every entrance disc that is
  the graph of an `S`-Lipschitz map `g₀` over the ball of radius `ρ₀` with values in the ball of
  radius `r`, and every real `t ≥ T`, the points of the disc whose orbit segment over `[0, t]`
  stays in the box are carried by `Φ t` onto a set that contains the graph of a `τ`-Lipschitz map
  over the whole ball of radius `r` with sup norm at most `τ`.
* `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`: the same for the reversed flow
  `t ↦ Φ (-t)`, with exit discs that are graphs over `Eₛ`, under the hypotheses of the first
  theorem for its conjugate by `Prod.swap`.

## Implementation notes

For `t = n + s` with `n` a natural number and `0 < s ≤ 1`, the time-`t` image of a disc is the
`n`-th image under `Φ 1` of its time-`s` image. One step of Tau Ceti's graph transform
`TauCeti.graphTransform` for `Φ s` takes the disc to the graph of an `S`-Lipschitz map over a ball
at least as large, and the uniform λ-lemma at integer times
`SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith`, whose threshold does not depend on
the disc, finishes the proof. The orbit segments between integer times are kept in the box by
`SymplecticGeometry.forall_mem_box_of_mem_box`, a continuity argument on the first exit time.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Function Metric Set Topology TauCeti
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- The time-`s` maps of `Φ`, `0 < s ≤ 1`, satisfy the box estimates
`SymplecticGeometry.BoxEstimates` on the box `‖x‖, ‖y‖ ≤ r` with constants `k`, `m ≥ 1`, `ε` and
`B`, which may depend on `s`, such that `m + ε (1 + S) ≤ ‖B⁻¹‖₊⁻¹` and `k S + ε ≤ m S`. Under these
conditions each time-`s` map keeps the cone `‖Δx‖ ≤ S ‖Δy‖` of differences of points of the box
and does not decrease `‖Δy‖` on it. -/
structure FlowConeEstimates [NormedSpace ℝ Eᵤ] (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) (S : ℝ≥0) :
    Prop where
  /-- The box estimates of the time-`s` maps, with their constants. -/
  exists_boxEstimates : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k m ε : ℝ≥0) (B : Eᵤ ≃L[ℝ] Eᵤ), 1 ≤ m ∧
    m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k * S + ε ≤ m * S ∧
    BoxEstimates (Φ s) r k ε B

/-- The time-`s` maps of `Φ`, `0 < s ≤ 1`, satisfy the box estimates
`SymplecticGeometry.BoxEstimates` on the box `‖x‖, ‖y‖ ≤ r` with constants `k ≤ 1`, `m > 1`, `ε`
and `B`, which may depend on `s`, such that `m + ε (1 + S) ≤ ‖B⁻¹‖₊⁻¹` and `k S + ε ≤ m S`: the
conditions on the time-`s` maps of the continuous-time λ-lemma
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. -/
structure FlowBoxEstimates [NormedSpace ℝ Eᵤ] (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) (S : ℝ≥0) :
    Prop where
  /-- The box estimates of the time-`s` maps, with their constants. -/
  exists_boxEstimates : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k m ε : ℝ≥0) (B : Eᵤ ≃L[ℝ] Eᵤ), k ≤ 1 ∧ 1 < m ∧
    m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k * S + ε ≤ m * S ∧
    BoxEstimates (Φ s) r k ε B

/-- The conditions of `SymplecticGeometry.FlowBoxEstimates` imply those of
`SymplecticGeometry.FlowConeEstimates`. -/
theorem FlowBoxEstimates.flowConeEstimates [NormedSpace ℝ Eᵤ] {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S) : FlowConeEstimates Φ r S where
  exists_boxEstimates s hs := by
    obtain ⟨k, m, ε, B, -, hm, h⟩ := hΦs.exists_boxEstimates s hs
    exact ⟨k, m, ε, B, hm.le, h⟩

/-- The conditions of `SymplecticGeometry.FlowConeEstimates` on a box hold on every smaller box.
-/
theorem FlowConeEstimates.mono [NormedSpace ℝ Eᵤ] {S : ℝ≥0} {r' : ℝ}
    (hΦs : FlowConeEstimates Φ r S) (hr : r' ≤ r) : FlowConeEstimates Φ r' S where
  exists_boxEstimates s hs := by
    obtain ⟨k, m, ε, B, hm, hmS, hkS, hF⟩ := hΦs.exists_boxEstimates s hs
    exact ⟨k, m, ε, B, hm, hmS, hkS, hF.mono hr⟩

/-- The conditions of `SymplecticGeometry.FlowBoxEstimates` on a box hold on every smaller box. -/
theorem FlowBoxEstimates.mono [NormedSpace ℝ Eᵤ] {S : ℝ≥0} {r' : ℝ}
    (hΦs : FlowBoxEstimates Φ r S) (hr : r' ≤ r) : FlowBoxEstimates Φ r' S where
  exists_boxEstimates s hs := by
    obtain ⟨k, m, ε, B, hk, hm, hmS, hkS, hF⟩ := hΦs.exists_boxEstimates s hs
    exact ⟨k, m, ε, B, hk, hm, hmS, hkS, hF.mono hr⟩

/-- The conditions of `SymplecticGeometry.FlowBoxEstimates` depend only on the values of the
time maps on the box. -/
theorem FlowBoxEstimates.congr [NormedSpace ℝ Eᵤ] {S : ℝ≥0} {Ψ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ}
    (hΦs : FlowBoxEstimates Φ r S)
    (h : ∀ t, EqOn (Φ t) (Ψ t) (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :
    FlowBoxEstimates Ψ r S where
  exists_boxEstimates s hs := by
    obtain ⟨k, m, ε, B, hk, hm, hmS, hkS, hF⟩ := hΦs.exists_boxEstimates s hs
    exact ⟨k, m, ε, B, hk, hm, hmS, hkS, hF.congr (h s)⟩

/-- The estimates of a flow `Φ` on the box `‖x‖, ‖y‖ ≤ r` with fixed constants: `κ < 1 < θ`,
`θ + ε (1 + S) ≤ ‖L⁻¹‖₊⁻¹` and `κ S + ε ≤ θ S`, the time-`s` maps, `0 < s ≤ 1`, satisfy
`SymplecticGeometry.FlowBoxEstimates` with slope bound `S`, and the time-one map satisfies
`SymplecticGeometry.SlabBoxEstimates` with `κ`, `ε` and `L`. These are the hypotheses on the
flow of the continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. -/
structure FlowSlabEstimates [NormedSpace ℝ Eᵤ] (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ)
    (S κ θ ε : ℝ≥0) (L : Eᵤ ≃L[ℝ] Eᵤ) : Prop where
  /-- The constant `κ` of the stable coordinate is less than one. -/
  κ_lt_one : κ < 1
  /-- The constant `θ` of the unstable coordinate is greater than one. -/
  one_lt_θ : 1 < θ
  /-- The bound of `L⁻¹` leaves room for `θ` and the error `ε` on the cone of slope `S`. -/
  add_mul_le : θ + ε * (1 + S) ≤ ‖(L.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹
  /-- The constants keep the cone of slope `S`. -/
  mul_add_le : κ * S + ε ≤ θ * S
  /-- The box estimates of the time-`s` maps with slope bound `S`. -/
  flowBoxEstimates : FlowBoxEstimates Φ r S
  /-- The slab estimates of the time-one map. -/
  slabBoxEstimates : SlabBoxEstimates (Φ 1) r κ ε L

/-- The estimates of `SymplecticGeometry.FlowSlabEstimates` on a box hold on every smaller box. -/
theorem FlowSlabEstimates.mono [NormedSpace ℝ Eᵤ] {S κ θ ε : ℝ≥0} {L : Eᵤ ≃L[ℝ] Eᵤ} {r' : ℝ}
    (h : FlowSlabEstimates Φ r S κ θ ε L) (hr : r' ≤ r) : FlowSlabEstimates Φ r' S κ θ ε L :=
  { h with
    flowBoxEstimates := h.flowBoxEstimates.mono hr
    slabBoxEstimates := h.slabBoxEstimates.mono hr }

/-- The estimates of `SymplecticGeometry.FlowSlabEstimates` depend only on the values of the time
maps on the box. -/
theorem FlowSlabEstimates.congr [NormedSpace ℝ Eᵤ] {S κ θ ε : ℝ≥0} {L : Eᵤ ≃L[ℝ] Eᵤ}
    {Ψ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} (hΦ : FlowSlabEstimates Φ r S κ θ ε L)
    (h : ∀ t, EqOn (Φ t) (Ψ t) (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :
    FlowSlabEstimates Ψ r S κ θ ε L :=
  { hΦ with
    flowBoxEstimates := hΦ.flowBoxEstimates.congr h
    slabBoxEstimates := hΦ.slabBoxEstimates.congr (h 1) }

/-- Under `SymplecticGeometry.FlowSlabEstimates`, the time-`s` maps, `0 < s ≤ 1`, satisfy
`SymplecticGeometry.FlowConeEstimates` with the same slope bound `S`. -/
theorem FlowSlabEstimates.flowConeEstimates [NormedSpace ℝ Eᵤ] {S κ θ ε : ℝ≥0}
    {L : Eᵤ ≃L[ℝ] Eᵤ} (h : FlowSlabEstimates Φ r S κ θ ε L) : FlowConeEstimates Φ r S :=
  FlowBoxEstimates.flowConeEstimates h.flowBoxEstimates

/-- Under `SymplecticGeometry.FlowSlabEstimates`, the time-one map satisfies the box estimates
`SymplecticGeometry.BoxEstimates` with `κ`, `ε` and `L`. -/
theorem FlowSlabEstimates.boxEstimates [NormedSpace ℝ Eᵤ] {S κ θ ε : ℝ≥0} {L : Eᵤ ≃L[ℝ] Eᵤ}
    (h : FlowSlabEstimates Φ r S κ θ ε L) : BoxEstimates (Φ 1) r κ ε L :=
  SlabBoxEstimates.toBoxEstimates h.slabBoxEstimates

/-- Under `SymplecticGeometry.FlowSlabEstimates`, `θ + ε ≤ ‖L⁻¹‖₊⁻¹`. -/
theorem FlowSlabEstimates.add_le [NormedSpace ℝ Eᵤ] {S κ θ ε : ℝ≥0} {L : Eᵤ ≃L[ℝ] Eᵤ}
    (h : FlowSlabEstimates Φ r S κ θ ε L) : θ + ε ≤ ‖(L.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ :=
  add_le_of_add_mul_one_add_le (FlowSlabEstimates.add_mul_le h)

/-- Under `SymplecticGeometry.FlowConeEstimates`, the time-`v` maps, `0 < v ≤ 1`, keep the stable
axis `y = 0` on the box. -/
theorem FlowConeEstimates.snd_apply_eq_zero [NormedSpace ℝ Eᵤ] {S : ℝ≥0}
    (hΦs : FlowConeEstimates Φ r S) :
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.2 = 0 → (Φ v x).2 = 0 := fun v hv x hx hx0 ↦ by
  obtain ⟨_, _, _, _, -, -, -, hF⟩ := hΦs.exists_boxEstimates v hv
  rw [← Prod.mk.eta (p := x), hx0]
  exact hF.snd_apply_zero_right x.1 hx.1

/-- Under `SymplecticGeometry.FlowConeEstimates`, the time-`v` maps, `0 < v ≤ 1`, keep the
unstable axis `x = 0` on the box. -/
theorem FlowConeEstimates.fst_apply_eq_zero [NormedSpace ℝ Eᵤ] {S : ℝ≥0}
    (hΦs : FlowConeEstimates Φ r S) :
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.1 = 0 → (Φ v x).1 = 0 := fun v hv x hx hx0 ↦ by
  obtain ⟨_, _, _, _, -, -, -, hF⟩ := hΦs.exists_boxEstimates v hv
  rw [← Prod.mk.eta (p := x), hx0]
  exact hF.fst_apply_zero_left x.2 hx.2

/-- Under `SymplecticGeometry.FlowConeEstimates`, the time-`v` maps, `0 < v ≤ 1`, do not decrease
the norm of the unstable coordinate of a point of the box. -/
theorem FlowConeEstimates.norm_snd_le_norm_snd_apply [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    {S : ℝ≥0} (hΦs : FlowConeEstimates Φ r S) :
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖x.2‖ ≤ ‖(Φ v x).2‖ := fun v hv x hx ↦ by
  obtain ⟨_, m, ε, _, hm, hmS, -, hF⟩ := hΦs.exists_boxEstimates v hv
  have := mul_norm_snd_le_norm_snd_apply hF.snd_apply_zero_right hF.norm_snd_sub_sub_le
    (zero_lt_one.trans_le hm) (add_le_of_add_mul_one_add_le hmS) hx
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hm)).trans this

/-- Under `SymplecticGeometry.FlowBoxEstimates`, the time-`v` maps, `0 < v ≤ 1`, strictly
increase the norm of a nonzero unstable coordinate of a point of the box. -/
theorem FlowBoxEstimates.norm_snd_lt_norm_snd_apply [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    {S : ℝ≥0} (hΦs : FlowBoxEstimates Φ r S) :
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.2 ≠ 0 → ‖x.2‖ < ‖(Φ v x).2‖ := fun v hv x hx hx0 ↦ by
  obtain ⟨_, m, ε, _, -, hm, hmS, -, hF⟩ := hΦs.exists_boxEstimates v hv
  have := mul_norm_snd_le_norm_snd_apply hF.snd_apply_zero_right hF.norm_snd_sub_sub_le
    (zero_lt_one.trans hm) (add_le_of_add_mul_one_add_le hmS) hx
  exact (lt_mul_of_one_lt_left (norm_pos_iff.2 hx0) (by exact_mod_cast hm)).trans_le this

/-- Under `SymplecticGeometry.FlowBoxEstimates`, the time-`v` maps, `0 < v ≤ 1`, do not increase
the norm of the stable coordinate of a point of the box, since `k ≤ 1`; in particular they keep
the slab `‖x‖ ≤ r`. -/
theorem FlowBoxEstimates.norm_fst_apply_le [NormedSpace ℝ Eᵤ] {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S) :
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖(Φ v x).1‖ ≤ ‖x.1‖ := fun v hv x hx ↦ by
  obtain ⟨k, _, _, _, hk, -, -, -, hF⟩ := hΦs.exists_boxEstimates v hv
  exact (norm_fst_apply_le_mul_norm_fst hF.fst_apply_zero_left hF.norm_fst_sub_le hx).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hk))

/-- Under `SymplecticGeometry.FlowBoxEstimates`, the time-`v` maps, `0 < v ≤ 1`, send each point
of the box on the stable axis `y = 0` into the box: the stable coordinate does not grow, since
`k ≤ 1`, and the point stays on the axis. -/
theorem FlowBoxEstimates.apply_mem_of_snd_eq_zero [NormedSpace ℝ Eᵤ] {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S) :
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, x.2 = 0 →
      Φ v x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := fun v hv x hx hx0 ↦ by
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hx.1)
  refine ⟨mem_closedBall_zero_iff.2
    ((hΦs.norm_fst_apply_le v hv x hx).trans (mem_closedBall_zero_iff.1 hx.1)), ?_⟩
  rw [mem_closedBall_zero_iff, hΦs.flowConeEstimates.snd_apply_eq_zero v hv x hx hx0, norm_zero]
  exact hr

/-- An orbit segment of length `T ≤ 1` with both ends in the box `‖x‖, ‖y‖ ≤ r` lies in the box,
when `t ↦ Φ t q` is continuous on `[0, 1]`, `Φ` is a semiflow on the box, and the time-`v` maps,
`0 < v ≤ 1`, send points of the box into the slab `‖x‖ ≤ r`, keep the stable axis `y = 0` and
strictly increase the norm of a nonzero unstable coordinate. -/
theorem forall_mem_box_of_mem_box {q : Eₛ × Eᵤ}
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ContinuousOn (fun t ↦ Φ t q) (Icc 0 1))
    (hstab : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖(Φ v x).1‖ ≤ r)
    (hax : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.2 = 0 → (Φ v x).2 = 0)
    (hexp : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.2 ≠ 0 → ‖x.2‖ < ‖(Φ v x).2‖)
    {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1)
    (hqT : Φ T q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ∀ u ∈ Icc 0 T, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hK : IsClosed K := isClosed_closedBall.prod isClosed_closedBall
  have hTI : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hT.2
  have hcl : IsClosed ((fun t ↦ Φ t q) ⁻¹' K ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (hcont.mono hTI).preimage_isClosed_of_isClosed isClosed_Icc hK
  intro u hu
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin (by simpa [hΦ.map_zero q hq] using hq)
    (fun x ⟨hxK, hx0, hxT'⟩ ↦ ?_) hu
  -- From a point `x` of the segment that lies in the box, the segment stays in the box for a while.
  have hxK : Φ x q ∈ K := hxK
  by_contra hns
  have hfreq : ∃ᶠ v in 𝓝[Ioo x T] x, Φ v q ∉ K := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hxT']
    exact not_eventually.1 hns
  -- After `x`, a point of the segment out of the box has its unstable coordinate out of the ball.
  have hout : ∀ v ∈ Ioo x T, Φ v q ∉ K → r < ‖(Φ v q).2‖ ∧ Φ v q = Φ (v - x) (Φ x q) := by
    intro v hv hvK
    have hv' : v - x ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.2 hv.1, by linarith [hv.2, hT.2]⟩
    have heq : Φ v q = Φ (v - x) (Φ x q) := by
      rw [← hΦ.map_add _ hv'.1.le _ hx0 _ hq hxK, sub_add_cancel]
    refine ⟨?_, heq⟩
    by_contra hle
    exact hvK ⟨by simpa [heq] using hstab _ hv' _ hxK, by simpa using not_lt.1 hle⟩
  have hxT1 : T - x ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.2 hxT', by linarith [hT.2]⟩
  have hTeq : Φ T q = Φ (T - x) (Φ x q) := by
    rw [← hΦ.map_add _ hxT1.1.le _ hx0 _ hq hxK, sub_add_cancel]
  by_cases h0 : (Φ x q).2 = 0
  · -- On the stable axis, the flow keeps the unstable coordinate zero.
    obtain ⟨v, hvK, hv⟩ := (hfreq.and_eventually self_mem_nhdsWithin).exists
    obtain ⟨hlt, heq⟩ := hout v hv hvK
    have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hq.2)
    rw [heq, hax _ ⟨sub_pos.2 hv.1, by linarith [hv.2, hT.2]⟩ _ hxK h0, norm_zero] at hlt
    exact absurd hlt (not_lt.2 hr)
  · -- Off the stable axis, the unstable coordinate at `x` has norm at least `r`, and the flow
    -- strictly increases it up to time `T`.
    have hcw : ContinuousWithinAt (fun t ↦ ‖(Φ t q).2‖) (Ioo x T) x :=
      (continuous_norm.comp continuous_snd).continuousAt.comp_continuousWithinAt
        ((hcont x ⟨hx0, hxT'.le.trans hT.2⟩).mono
          fun v hv ↦ ⟨hx0.trans hv.1.le, hv.2.le.trans hT.2⟩)
    have hge : r ≤ ‖(Φ x q).2‖ :=
      isClosed_Ici.mem_of_frequently_of_tendsto
        ((hfreq.and_eventually self_mem_nhdsWithin).mono fun v h ↦ (hout v h.2 h.1).1.le) hcw
    have := hexp _ hxT1 _ hxK h0
    rw [← hTeq] at this
    exact absurd (mem_closedBall_zero_iff.1 hqT.2) (not_le.2 (hge.trans_lt this))

/-- Along a semiflow on the box, one more unit of time after the time `j + b` is one step of the
time-one map, as long as the point at the time `j + b` lies in the box. -/
theorem flow_natCast_succ_add_eq
    (hΦ : IsBoxSemiflow Φ r)
    {p : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {b : ℝ} (hb : 0 ≤ b)
    {j : ℕ} (hj : Φ (j + b) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    Φ ((j + 1 : ℕ) + b) p = Φ 1 (Φ (j + b) p) := by
  rw [Nat.cast_succ, add_comm (j : ℝ) 1, add_assoc,
    hΦ.map_add 1 zero_le_one _ (add_nonneg j.cast_nonneg hb) p hp hj]

/-- Along a semiflow on the box, the time-`(j + b)` map is the `j`-th iterate of the time-one map
after the time-`b` map, as long as the intermediate points `(Φ 1)^[j] (Φ b p)` stay in the box. -/
theorem flow_natCast_add_eq_iterate
    (hΦ : IsBoxSemiflow Φ r)
    {p : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {b : ℝ} (hb : 0 ≤ b)
    {n : ℕ} (h : ∀ j ≤ n, (Φ 1)^[j] (Φ b p) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ∀ j ≤ n, Φ (j + b) p = (Φ 1)^[j] (Φ b p) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hjb : Φ (j + b) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
      rw [ih (by omega)]; exact h j (by omega)
    rw [flow_natCast_succ_add_eq hΦ hp hb hjb, ih (by omega), iterate_succ_apply']

/-- Along an orbit segment of a semiflow on the box `‖x‖, ‖y‖ ≤ r` whose points at the times
`j + b`, `j ≤ n`, lie in the box, `n` steps of a time-one map that satisfies the box estimates
(`SymplecticGeometry.BoxEstimates`) multiply the norm of the stable coordinate by at most
`k ^ n`. -/
theorem norm_fst_flow_natCast_add_le [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B)
    {p : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {b : ℝ} (hb : 0 ≤ b)
    {n : ℕ} (h : ∀ j ≤ n, Φ (j + b) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ‖(Φ (n + b) p).1‖ ≤ k ^ n * ‖(Φ b p).1‖ := by
  simpa using le_geom (u := fun j : ℕ ↦ ‖(Φ (j + b) p).1‖) k.coe_nonneg n fun j hj ↦ by
    simpa only [flow_natCast_succ_add_eq hΦ hp hb (h j hj.le)] using
      norm_fst_apply_le_mul_norm_fst hΦ₁.fst_apply_zero_left hΦ₁.norm_fst_sub_le (h j hj.le)

/-- Along an orbit segment of a semiflow on the box `‖x‖, ‖y‖ ≤ r` whose points at the times
`j + b`, `j ≤ n`, lie in the box, `n` steps of a time-one map that satisfies the box estimates
(`SymplecticGeometry.BoxEstimates`) with `m + ε ≤ ‖B⁻¹‖⁻¹` multiply the norm of the unstable
coordinate by at least `m ^ n`. -/
theorem pow_mul_norm_snd_flow_le [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hm : 0 < m)
    (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹)
    {p : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {b : ℝ} (hb : 0 ≤ b)
    {n : ℕ} (h : ∀ j ≤ n, Φ (j + b) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    m ^ n * ‖(Φ b p).2‖ ≤ ‖(Φ (n + b) p).2‖ := by
  simpa using geom_le (u := fun j : ℕ ↦ ‖(Φ (j + b) p).2‖) m.coe_nonneg n fun j hj ↦ by
    simpa only [flow_natCast_succ_add_eq hΦ hp hb (h j hj.le)] using
      mul_norm_snd_le_norm_snd_apply hΦ₁.snd_apply_zero_right hΦ₁.norm_snd_sub_sub_le hm hmε
        (h j hj.le)

/-- **Orbit segments through the box start near the stable axis.** Let `Φ` be a semiflow on the
box `‖x‖, ‖y‖ ≤ r` whose time-one map satisfies the box estimates
(`SymplecticGeometry.BoxEstimates`) with `1 < m` and `m + ε ≤ ‖B⁻¹‖⁻¹`. Then for every `δ > 0`, for
all large enough `t`, every orbit segment over `[0, t]` that starts at a point of the box and lies
in the box starts at a point whose unstable coordinate has norm at most `δ`. -/
theorem eventually_norm_snd_le_of_forall_flow_mem [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) → ‖p.2‖ ≤ δ := by
  -- For all large `n`, `r ≤ m ^ n * δ`.
  have hmn : ∀ᶠ n : ℕ in atTop, r / δ ≤ (m : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hm)).eventually_ge_atTop _
  filter_upwards [tendsto_nat_floor_atTop.eventually hmn, eventually_ge_atTop 0]
    with t hmt ht p hp hseg
  set n := ⌊t⌋₊
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
  have hmpos : (0 : ℝ) < (m : ℝ) ^ n := pow_pos (zero_lt_one.trans (by exact_mod_cast hm)) n
  -- The unstable coordinate grows by `m` at each of the `n` integer times of the segment.
  have hseg₀ : ∀ j ≤ n, Φ (j + 0) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    fun j hj ↦ hseg _ ⟨by positivity, by rw [add_zero]; exact (Nat.cast_le.2 hj).trans hnt⟩
  have h₂ := pow_mul_norm_snd_flow_le hΦ hΦ₁ (zero_lt_one.trans hm) hmε hp le_rfl hseg₀
  rw [hΦ.map_zero p hp, add_zero] at h₂
  have hr : ‖(Φ n p).2‖ ≤ r := mem_closedBall_zero_iff.1 (hseg _ ⟨by positivity, hnt⟩).2
  rw [div_le_iff₀ hδ] at hmt
  exact le_of_mul_le_mul_left (by linarith) hmpos

/-- **Orbit segments through the box end near the unstable axis.** Let `Φ` be a semiflow on the
box `‖x‖, ‖y‖ ≤ r` whose time-one map satisfies the box estimates
(`SymplecticGeometry.BoxEstimates`) with `k < 1`. Then for every `δ > 0`, for all large enough
`t`, every orbit segment over `[0, t]` that starts at a point of the box and lies in the box ends
at a point whose stable coordinate has norm at most `δ`. -/
theorem eventually_norm_fst_flow_le_of_forall_flow_mem [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ‖(Φ t p).1‖ ≤ δ := by
  -- For all large `n`, `k ^ n * r < δ`.
  have hkn : ∀ᶠ n : ℕ in atTop, (k : ℝ) ^ n * r < δ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one k.coe_nonneg (by exact_mod_cast hk)).mul_const
      r).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [tendsto_nat_floor_atTop.eventually hkn, eventually_ge_atTop 0]
    with t hkt ht p hp hseg
  set n := ⌊t⌋₊
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
  -- The stable coordinate shrinks by `k` at each of the last `n` integer times.
  have hb : 0 ≤ t - n := sub_nonneg.2 hnt
  have hsegb : ∀ j ≤ n, Φ (j + (t - n)) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    fun j hj ↦ hseg _ ⟨by positivity, by linarith [(Nat.cast_le (α := ℝ)).2 hj]⟩
  have h₁ := norm_fst_flow_natCast_add_le hΦ hΦ₁ hp hb hsegb
  rw [add_sub_cancel] at h₁
  have hr : ‖(Φ (t - n) p).1‖ ≤ r :=
    mem_closedBall_zero_iff.1 (hseg _ ⟨hb, by linarith [n.cast_nonneg (α := ℝ)]⟩).1
  calc ‖(Φ t p).1‖ ≤ k ^ n * ‖(Φ (t - n) p).1‖ := h₁
    _ ≤ k ^ n * r := by gcongr
    _ ≤ δ := hkt.le

/-- One step of `SymplecticGeometry.forall_flow_neg_mem_of_fst_eq_zero` inside the open ball: the
backward orbit of a point of the unstable axis whose unstable coordinate has norm `< r` stays in
the box over `[0, 1]`, on the unstable axis, without increasing the norm of the unstable
coordinate. -/
private theorem forall_flow_neg_mem_Icc_one_of_fst_eq_zero_of_norm_lt
    (hΦ : IsBoxLocalFlow Φ r)
    (hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.1 = 0 → ‖x.2‖ ≤ ‖(Φ s x).2‖)
    {x : Eₛ × Eᵤ} (hx0 : x.1 = 0) (hxr : ‖x.2‖ < r) :
    ∀ s ∈ Icc (0 : ℝ) 1, Φ (-s) x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
      (Φ (-s) x).1 = 0 ∧ ‖(Φ (-s) x).2‖ ≤ ‖x.2‖ := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hr : 0 < r := (norm_nonneg _).trans_lt hxr
  have hx : x ∈ K := ⟨by simp [hx0, hr.le], mem_closedBall_zero_iff.2 hxr.le⟩
  -- A point of the backward orbit that lies in the box is on the unstable axis, and the forward
  -- flow carries it back to `x`, so its unstable coordinate is at most that of `x`.
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, Φ (-s) x ∈ K →
      (Φ (-s) x).1 = 0 ∧ ‖(Φ (-s) x).2‖ ≤ ‖x.2‖ := by
    intro s hs hsK
    rcases hs.1.eq_or_lt with h | h
    · subst h
      simp [hΦ.map_zero x hx, hx0]
    have hfst : (Φ (-s) x).1 = 0 := by
      rw [show x = (0, x.2) from Prod.ext hx0 rfl]
      exact hΦ.fst_apply_zero_left (-s) ⟨by linarith [hs.2], by linarith⟩ x.2 hx.2
    refine ⟨hfst, ?_⟩
    simpa [hΦ.apply_apply_neg s hx hsK] using hexp s ⟨h, hs.2⟩ _ hsK hfst
  -- A point of the backward orbit in the box lies in the open box, so the orbit stays in the box.
  have hall := hΦ.forall_apply_neg_mem_of_forall_mem_ball hx le_rfl fun s hs hsK ↦ by
    obtain ⟨h1, h2⟩ := hin s hs hsK
    exact ⟨by simp [h1, hr], mem_ball_zero_iff.2 (h2.trans_lt hxr)⟩
  exact fun s hs ↦ ⟨hall s hs, hin s hs (hall s hs)⟩

/-- One step of `SymplecticGeometry.forall_flow_neg_mem_of_fst_eq_zero`: the backward orbit of a
point `(0, y)` of the box stays in the box over `[0, 1]`, on the unstable axis, without
increasing the norm of the unstable coordinate. On the boundary `‖y‖ = r`, this follows from the
case of the open ball, whose closure is the closed ball (`closure_ball`), by continuity of
`Φ (-s)` on the box (`SymplecticGeometry.IsBoxLocalFlow.mapsTo_closure`). -/
private theorem forall_flow_neg_mem_Icc_one_of_fst_eq_zero [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxLocalFlow Φ r)
    (hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.1 = 0 → ‖x.2‖ ≤ ‖(Φ s x).2‖)
    {x : Eₛ × Eᵤ} (hx0 : x.1 = 0) (hxr : ‖x.2‖ ≤ r) :
    ∀ s ∈ Icc (0 : ℝ) 1, Φ (-s) x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
      (Φ (-s) x).1 = 0 ∧ ‖(Φ (-s) x).2‖ ≤ ‖x.2‖ := by
  rcases hxr.lt_or_eq with hlt | heq
  · exact forall_flow_neg_mem_Icc_one_of_fst_eq_zero_of_norm_lt hΦ hexp hx0 hlt
  intro s hs
  obtain ⟨x₁, y⟩ := x
  dsimp only at hx0 heq ⊢
  subst hx0
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hr : 0 ≤ r := heq ▸ norm_nonneg y
  have hs' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · -- The fixed point stays where it is, since the flow keeps both axes.
    have h : Φ (-s) (0, 0) = (0, 0) :=
      Prod.ext (hΦ.fst_apply_zero_left (-s) hs' 0 (mem_closedBall_self hr))
        (hΦ.snd_apply_zero_right (-s) hs' 0 (mem_closedBall_self hr))
    rw [h]
    exact ⟨⟨mem_closedBall_self hr, mem_closedBall_self hr⟩, rfl, le_rfl⟩
  -- The three properties hold on the open ball, hence on its closure, by continuity.
  have hr0 : r ≠ 0 := fun h ↦ hy0 (norm_eq_zero.1 (heq.trans h))
  have hC : IsClosed {p : Eₛ × Eᵤ | p ∈ K ∧ p.1 = 0 ∧ ‖p.2‖ ≤ r} :=
    (isClosed_closedBall.prod isClosed_closedBall).inter
      ((isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
  have hA : ({0} : Set Eₛ) ×ˢ ball (0 : Eᵤ) r ⊆ K :=
    prod_mono (singleton_subset_iff.2 (mem_closedBall_self hr)) ball_subset_closedBall
  have hin : MapsTo (Φ (-s)) (({0} : Set Eₛ) ×ˢ ball (0 : Eᵤ) r)
      {p : Eₛ × Eᵤ | p ∈ K ∧ p.1 = 0 ∧ ‖p.2‖ ≤ r} := by
    rintro ⟨x₁, y'⟩ ⟨hx₁, hy'⟩
    rw [mem_singleton_iff] at hx₁
    subst hx₁
    obtain ⟨h1, h2, h3⟩ := forall_flow_neg_mem_Icc_one_of_fst_eq_zero_of_norm_lt hΦ hexp
      (x := (0, y')) rfl (mem_ball_zero_iff.1 hy') s hs
    exact ⟨h1, h2, h3.trans (mem_ball_zero_iff.1 hy').le⟩
  have hy : ((0 : Eₛ), y) ∈ closure (({0} : Set Eₛ) ×ˢ ball (0 : Eᵤ) r) := by
    rw [closure_prod_eq, closure_singleton, closure_ball 0 hr0]
    exact ⟨rfl, mem_closedBall_zero_iff.2 heq.le⟩
  rw [heq]
  exact hΦ.mapsTo_closure hs' hA hC hin hy

/-- **Backward orbits from the unstable axis stay in the box.** Let `Φ` be a flow on the box
`‖x‖, ‖y‖ ≤ r` over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), as for a flow read
through a chart, and let its time-`s` maps, `0 < s ≤ 1`, not decrease the norm of the unstable
coordinate of a point of the box on the unstable axis `x = 0`. Then for a point of the box on the
unstable axis, its boundary included, and every `u ≥ 0`, `Φ (-u)` of it lies in the box, on the
unstable axis, with unstable coordinate of norm at most that of the point. -/
theorem forall_flow_neg_mem_of_fst_eq_zero [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxLocalFlow Φ r)
    (hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.1 = 0 → ‖x.2‖ ≤ ‖(Φ s x).2‖)
    {x : Eₛ × Eᵤ} (hx0 : x.1 = 0) (hxr : ‖x.2‖ ≤ r) :
    ∀ u, 0 ≤ u → Φ (-u) x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
      (Φ (-u) x).1 = 0 ∧ ‖(Φ (-u) x).2‖ ≤ ‖x.2‖ := by
  intro t ht
  have hx : x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨by simp [hx0, (norm_nonneg _).trans hxr], mem_closedBall_zero_iff.2 hxr⟩
  -- Join steps of length at most one over `[0, t]`.
  refine forall_mem_Icc_of_step (t := t) (P := fun u ↦ Φ (-u) x ∈ closedBall (0 : Eₛ) r ×ˢ
      closedBall (0 : Eᵤ) r ∧ (Φ (-u) x).1 = 0 ∧ ‖(Φ (-u) x).2‖ ≤ ‖x.2‖)
    one_pos (by simpa [hΦ.map_zero x hx, hx0] using hx) (fun u _ v hv _ ⟨huK, hu0, hur⟩ ↦ ?_) t
    ⟨ht, le_rfl⟩
  -- One more step of length `v ≤ 1` backward, from `Φ (-u) x`.
  obtain ⟨h1, h2, h3⟩ := forall_flow_neg_mem_Icc_one_of_fst_eq_zero hΦ hexp hu0
    (hur.trans hxr) v ⟨hv.1.le, hv.2⟩
  rw [neg_add, hΦ.map_add (-v) (-u) x hx huK]
  exact ⟨h1, h2, h3.trans hur⟩

/-- **A point of the unstable axis is reached along an orbit segment in the box from that axis.**
Under the hypotheses of `SymplecticGeometry.forall_flow_neg_mem_of_fst_eq_zero`, for `t ≥ 0` and
`‖y‖ ≤ r` there is `w` with `‖w‖ ≤ ‖y‖` such that the orbit segment of `(0, w)` over `[0, t]`
lies in the box and `Φ t (0, w) = (0, y)`. -/
theorem exists_forall_flow_mem_and_flow_eq_of_norm_le [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxLocalFlow Φ r)
    (hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.1 = 0 → ‖x.2‖ ≤ ‖(Φ s x).2‖)
    {y : Eᵤ} (hy : ‖y‖ ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    ∃ w : Eᵤ, ‖w‖ ≤ ‖y‖ ∧
      (∀ u ∈ Icc 0 t, Φ u (0, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ t (0, w) = (0, y) := by
  have hb := forall_flow_neg_mem_of_fst_eq_zero hΦ hexp (x := (0, y)) rfl hy
  obtain ⟨-, h0, hw⟩ := hb t ht
  have hp : ((0 : Eₛ), (Φ (-t) (0, y)).2) = Φ (-t) (0, y) :=
    Prod.ext h0.symm rfl
  have hy' : ((0 : Eₛ), y) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨by simp [(norm_nonneg _).trans hy], mem_closedBall_zero_iff.2 hy⟩
  -- The forward orbit of `Φ (-t) (0, y)` over `[0, t]` is its backward orbit, read in reverse.
  obtain ⟨hseg, hback⟩ :=
    hΦ.forall_apply_apply_neg_mem_and_apply_apply_neg hy' ht fun u hu ↦ (hb u hu.1).1
  exact ⟨_, hw, hp ▸ hseg, hp ▸ hback⟩

/-- **A periodic orbit in the box is the fixed point.** Let `Φ` be a semiflow on the box
`‖x‖, ‖y‖ ≤ r` whose time-one map satisfies the box estimates
(`SymplecticGeometry.BoxEstimates`) with `k < 1 < m` and `m + ε ≤ ‖B⁻¹‖⁻¹`. If `Φ s q = q` for
some `s > 0` and the orbit segment of `q` over `[0, s]` lies in the box, then `q = 0`. -/
theorem eq_zero_of_flow_eq_self [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹)
    {q : Eₛ × Eᵤ} {s : ℝ} (hs : 0 < s)
    (hseg : ∀ u ∈ Icc 0 s, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hq : Φ s q = q) : q = 0 := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hqK : q ∈ K := by simpa [hq] using hseg s ⟨hs.le, le_rfl⟩
  -- The orbit of `q` stays in the box for all times `n * s`, and returns to `q` at each of them.
  have hper : ∀ n : ℕ, Φ (n * s) q = q ∧ ∀ u ∈ Icc 0 (n * s), Φ u q ∈ K := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul]; exact ⟨hΦ.map_zero q hqK, fun u hu ↦
        by rw [le_antisymm hu.2 hu.1, hΦ.map_zero q hqK]; exact hqK⟩
    | succ n ih =>
      have hshift : ∀ a ≥ (0 : ℝ), Φ (a + s) q = Φ a q := fun a ha ↦ by
        rw [hΦ.map_add a ha s hs.le q hqK (by rw [hq]; exact hqK), hq]
      refine ⟨by rw [Nat.cast_succ, add_mul, one_mul, hshift _ (by positivity), ih.1],
        fun u hu ↦ ?_⟩
      rcases le_or_gt u s with hus | hsu
      · exact hseg u ⟨hu.1, hus⟩
      · rw [← sub_add_cancel u s, hshift _ (by linarith)]
        exact ih.2 _ ⟨by linarith, by rw [Nat.cast_succ, add_mul, one_mul] at hu; linarith [hu.2]⟩
  have hns : Tendsto (fun n : ℕ ↦ (n : ℝ) * s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hs
  -- Both coordinates of `q` are arbitrarily small.
  have hsmall : ∀ δ > 0, ‖q.1‖ ≤ δ ∧ ‖q.2‖ ≤ δ := fun δ hδ ↦ by
    obtain ⟨n, h₁, h₂⟩ := (hns.eventually
      ((eventually_norm_fst_flow_le_of_forall_flow_mem hΦ hΦ₁ hk hδ).and
        (eventually_norm_snd_le_of_forall_flow_mem hΦ hΦ₁ hm hmε hδ))).exists
    have h₁ := h₁ q hqK (hper n).2
    rw [(hper n).1] at h₁
    exact ⟨h₁, h₂ q hqK (hper n).2⟩
  exact Prod.ext
    (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using (hsmall δ hδ).1))
    (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using (hsmall δ hδ).2))

/-- **Orbit segments of different lengths in the box end apart from the fixed point.** Under the
hypotheses of `SymplecticGeometry.eq_zero_of_flow_eq_self`, let `x` be a point of the box whose
orbit segment over `[0, t']` lies in the box. If `Φ t x = Φ t' x` for some `0 ≤ t < t'`, then
`Φ t x = 0`. -/
theorem flow_eq_zero_of_flow_eq_flow [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹)
    {x : Eₛ × Eᵤ} (hx : x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {t t' : ℝ}
    (ht : 0 ≤ t) (htt' : t < t')
    (hseg : ∀ u ∈ Icc 0 t', Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (heq : Φ t x = Φ t' x) : Φ t x = 0 := by
  have hy := hseg t ⟨ht, htt'.le⟩
  -- The orbit of `Φ t x` over `[0, t' - t]` is the orbit of `x` over `[t, t']`.
  have hshift : ∀ u ≥ (0 : ℝ), Φ u (Φ t x) = Φ (u + t) x := fun u hu ↦
    (hΦ.map_add u hu t ht x hx hy).symm
  refine eq_zero_of_flow_eq_self hΦ hΦ₁ hk hm hmε (sub_pos.2 htt') (fun u hu ↦ ?_) ?_
  · rw [hshift u hu.1]
    exact hseg _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [hshift _ (sub_pos.2 htt').le, sub_add_cancel, heq]

/-- An orbit segment over `[0, n + b]`, `0 ≤ b ≤ 1`, lies in the box when it starts in the box and
its points at the times `j + b`, `j ≤ n`, lie in the box, under the hypotheses of
`SymplecticGeometry.forall_mem_box_of_mem_box` at every point of the box. -/
theorem forall_mem_box_of_iterate_mem_box
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    (hstab : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖(Φ v x).1‖ ≤ r)
    (hax : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.2 = 0 → (Φ v x).2 = 0)
    (hexp : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.2 ≠ 0 → ‖x.2‖ < ‖(Φ v x).2‖)
    {p : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) {n : ℕ}
    (h : ∀ j ≤ n, (Φ 1)^[j] (Φ b p) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ∀ u ∈ Icc 0 (n + b), Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  have hit := flow_natCast_add_eq_iterate hΦ hp hb.1 h
  have hseg : ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ T ∈ Icc (0 : ℝ) 1,
      Φ T q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
        ∀ u ∈ Icc 0 T, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    fun q hq _ hT hqT ↦ forall_mem_box_of_mem_box hq hΦ (hcont q hq) hstab hax hexp
      hT hqT
  rintro u ⟨hu0, hu⟩
  rcases le_or_gt u b with hub | hbu
  · exact hseg p hp b hb (by simpa using h 0 (Nat.zero_le _)) u ⟨hu0, hub⟩
  have hj : (⌊u - b⌋₊ : ℝ) ≤ u - b := Nat.floor_le (by linarith)
  have hj' : u - b < ⌊u - b⌋₊ + 1 := Nat.lt_floor_add_one _
  have hjn : ⌊u - b⌋₊ ≤ n := Nat.floor_le_of_le (by linarith)
  rcases hjn.lt_or_eq with hjn | hjn
  · -- Between the times `j + b` and `j + 1 + b`, with `j = ⌊u - b⌋₊ < n`.
    set j := ⌊u - b⌋₊
    have hjb : (0 : ℝ) ≤ j + b := add_nonneg j.cast_nonneg hb.1
    have hq : Φ (j + b) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
      rw [hit j hjn.le]; exact h j hjn.le
    have hq1 : Φ 1 (Φ (j + b) p) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
      rw [← hΦ.map_add 1 zero_le_one _ hjb p hp hq, ← add_assoc, add_comm 1 (j : ℝ),
        ← Nat.cast_succ, hit (j + 1) hjn]
      exact h (j + 1) hjn
    have := hseg _ hq 1 ⟨zero_le_one, le_rfl⟩ hq1 (u - (j + b)) ⟨by linarith, by linarith⟩
    rwa [← hΦ.map_add _ (by linarith) _ hjb p hp hq, sub_add_cancel] at this
  · -- At the end of the segment.
    have hun : u = n + b := by rw [hjn] at hj; linarith
    rw [hun, hit n le_rfl]
    exact h n le_rfl

/-- Along two orbit segments of a semiflow in the box whose time-`s` maps, `0 < s ≤ 1`, satisfy
the box estimates with a common slope bound `S`, the unstable cone `‖Δx‖ ≤ S ‖Δy‖` is kept, and
the norm of the unstable part of the difference does not decrease: if the starting points `p`,
`q` differ by a vector of that cone and both segments over `[0, t]` stay in the box, then
`Φ t p` and `Φ t q` also differ by a vector of that cone, and
`‖p.2 - q.2‖ ≤ ‖(Φ t p).2 - (Φ t q).2‖`. -/
theorem norm_fst_flow_sub_le_and_norm_snd_sub_le [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {S : ℝ≥0}
    (hΦs : FlowConeEstimates Φ r S)
    {p q : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hpq : ‖p.1 - q.1‖ ≤ S * ‖p.2 - q.2‖) {t : ℝ} (ht : 0 ≤ t)
    (hpt : ∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hqt : ∀ u ∈ Icc 0 t, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ‖(Φ t p).1 - (Φ t q).1‖ ≤ S * ‖(Φ t p).2 - (Φ t q).2‖ ∧
      ‖p.2 - q.2‖ ≤ ‖(Φ t p).2 - (Φ t q).2‖ := by
  -- Carry the cone and the monotonicity along both orbit segments, in steps of length at most
  -- one.
  refine hΦ.forall_mem_Icc_of_step (s := {p, q}) (pair_subset hp hq)
    (fun x hx ↦ by rcases hx with rfl | rfl; exacts [hpt, hqt])
    (P := fun u ↦ ‖(Φ u p).1 - (Φ u q).1‖ ≤ S * ‖(Φ u p).2 - (Φ u q).2‖ ∧
      ‖p.2 - q.2‖ ≤ ‖(Φ u p).2 - (Φ u q).2‖)
    (by simpa [hΦ.map_zero p hp, hΦ.map_zero q hq] using hpq)
    (fun u _ v hv _ horb ⟨hcone, hmono⟩ ↦ ?_) t ⟨ht, le_rfl⟩
  obtain ⟨hpu, hpe⟩ := horb p (mem_insert p _)
  obtain ⟨hqu, hqe⟩ := horb q (mem_insert_of_mem p (mem_singleton q))
  obtain ⟨_, m', _, _, hm', hmS', hS', hF⟩ := hΦs.exists_boxEstimates v hv
  obtain ⟨hy, hx⟩ := hF.mul_norm_snd_sub_le_and_norm_fst_sub_le hmS' hS' hpu hqu hcone
  have hm1 : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
  rw [hpe, hqe]
  exact ⟨hx, hmono.trans ((le_mul_of_one_le_left (norm_nonneg _) hm1).trans hy)⟩

/-- Along two orbit segments in the box of a semiflow whose time-`s` maps, `0 < s ≤ 1`, satisfy
the box estimates with a common slope bound `S`, and whose time-one map satisfies them with an
expansion constant `m`, the unstable part of the difference grows by a factor of at least `m` at
each unit of time: if the starting points `p`, `q` differ by a vector of the cone
`‖Δx‖ ≤ S ‖Δy‖` and both segments over `[0, n + b]` stay in the box, `b ≥ 0`, then
`Φ (n + b) p` and `Φ (n + b) q` differ by a vector of that cone, and
`m ^ n * ‖p.2 - q.2‖ ≤ ‖(Φ (n + b) p).2 - (Φ (n + b) q).2‖`. This is
`SymplecticGeometry.pow_mul_norm_snd_flow_le` for the difference of two orbit segments. -/
theorem norm_fst_flow_sub_le_and_pow_mul_norm_snd_sub_le [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r) {S : ℝ≥0} (hΦs : FlowConeEstimates Φ r S)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {p q : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hpq : ‖p.1 - q.1‖ ≤ S * ‖p.2 - q.2‖) {b : ℝ} (hb : 0 ≤ b) {n : ℕ}
    (hpt : ∀ u ∈ Icc 0 (n + b), Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hqt : ∀ u ∈ Icc 0 (n + b), Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ‖(Φ (n + b) p).1 - (Φ (n + b) q).1‖ ≤ S * ‖(Φ (n + b) p).2 - (Φ (n + b) q).2‖ ∧
      m ^ n * ‖p.2 - q.2‖ ≤ ‖(Φ (n + b) p).2 - (Φ (n + b) q).2‖ := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, one_mul] at hpt hqt ⊢
    exact norm_fst_flow_sub_le_and_norm_snd_sub_le hΦ hΦs hp hq hpq hb hpt hqt
  | succ n ih =>
    have hsub : Icc 0 ((n : ℝ) + b) ⊆ Icc 0 ((n + 1 : ℕ) + b) :=
      Icc_subset_Icc_right (by push_cast; linarith)
    have hmem : (n : ℝ) + b ∈ Icc 0 ((n + 1 : ℕ) + b) :=
      ⟨add_nonneg n.cast_nonneg hb, by push_cast; linarith⟩
    obtain ⟨hcone, hgrow⟩ := ih (fun u hu ↦ hpt u (hsub hu)) fun u hu ↦ hqt u (hsub hu)
    -- One more unit of time is one step of the time-one map.
    rw [flow_natCast_succ_add_eq hΦ hp hb (hpt _ hmem),
      flow_natCast_succ_add_eq hΦ hq hb (hqt _ hmem)]
    obtain ⟨hy, hx⟩ :=
      hΦ₁.mul_norm_snd_sub_le_and_norm_fst_sub_le hmS hS (hpt _ hmem) (hqt _ hmem) hcone
    refine ⟨hx, ?_⟩
    calc (m : ℝ) ^ (n + 1) * ‖p.2 - q.2‖ = m * (m ^ n * ‖p.2 - q.2‖) := by ring
      _ ≤ m * ‖(Φ (n + b) p).2 - (Φ (n + b) q).2‖ := by gcongr
      _ ≤ _ := hy

/-- Along two orbit segments in the box of a semiflow whose time-one map is `L`-Lipschitz on the
box, `n` more units of time after the time `b ≥ 0` multiply the distance of the two points by at
most `L ^ n`. -/
theorem norm_flow_natCast_add_sub_le (hΦ : IsBoxSemiflow Φ r) {L : ℝ≥0}
    (hΦ₁ : LipschitzOnWith L (Φ 1) (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r))
    {p q : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {b : ℝ} (hb : 0 ≤ b) {n : ℕ}
    (hpt : ∀ u ∈ Icc 0 (n + b), Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hqt : ∀ u ∈ Icc 0 (n + b), Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ‖Φ (n + b) p - Φ (n + b) q‖ ≤ (L : ℝ) ^ n * ‖Φ b p - Φ b q‖ := by
  have hmem : ∀ j < n, (j : ℝ) + b ∈ Icc 0 ((n : ℝ) + b) := fun j hj ↦
    ⟨add_nonneg j.cast_nonneg hb, by gcongr⟩
  simpa only [Nat.cast_zero, zero_add] using
    le_geom (u := fun j : ℕ ↦ ‖Φ (j + b) p - Φ (j + b) q‖) L.coe_nonneg n fun j hj ↦ by
      simpa only [flow_natCast_succ_add_eq hΦ hp hb (hpt _ (hmem j hj)),
        flow_natCast_succ_add_eq hΦ hq hb (hqt _ (hmem j hj)), dist_eq_norm] using
        hΦ₁.dist_le_mul _ (hpt _ (hmem j hj)) _ (hqt _ (hmem j hj))

/-- The orbit segments through the box with transit time in `I` and exit in `X`: the pairs
`((g w, w), Φ t (g w, w))` of a point of the entrance disc, `w` in the ball of radius `ρ₀` of
`Eᵤ`, and its image under `Φ t` for some `t ∈ I`, such that the orbit segment of `(g w, w)` over
`[0, t]` lies in the box `‖x‖, ‖y‖ ≤ r` and `Φ t (g w, w) ∈ X`.

Their exit points for `I = {t}` and `X = univ` are the exits `SymplecticGeometry.boxExits`. For
`t < 0` the condition on the orbit segment is empty. -/
def boxSegmentPairs (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r ρ₀ : ℝ) (I : Set ℝ) (g : Eᵤ → Eₛ)
    (X : Set (Eₛ × Eᵤ)) : Set ((Eₛ × Eᵤ) × (Eₛ × Eᵤ)) :=
  {q | ∃ t ∈ I, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
    (∀ u ∈ Icc 0 t, Φ u (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ t (g w, w) ∈ X ∧ q = ((g w, w), Φ t (g w, w))}

theorem boxSegmentPairs_def (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r ρ₀ : ℝ) (I : Set ℝ) (g : Eᵤ → Eₛ)
    (X : Set (Eₛ × Eᵤ)) :
    boxSegmentPairs Φ r ρ₀ I g X = {q | ∃ t ∈ I, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ u ∈ Icc 0 t, Φ u (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        Φ t (g w, w) ∈ X ∧ q = ((g w, w), Φ t (g w, w))} :=
  (rfl)

/-- The conditions defining the orbit segments through the box with exits in `X`. -/
@[simp]
theorem mem_boxSegmentPairs {ρ₀ : ℝ} {I : Set ℝ} {g : Eᵤ → Eₛ} {X : Set (Eₛ × Eᵤ)}
    {q : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)} :
    q ∈ boxSegmentPairs Φ r ρ₀ I g X ↔ ∃ t ∈ I, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ u ∈ Icc 0 t, Φ u (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        Φ t (g w, w) ∈ X ∧ q = ((g w, w), Φ t (g w, w)) := by
  rw [boxSegmentPairs_def, mem_ofPred_eq]

/-- The orbit segments through the box are monotone in the set of transit times and in the set of
exits. -/
theorem boxSegmentPairs_mono {ρ₀ : ℝ} {I J : Set ℝ} (hIJ : I ⊆ J) (g : Eᵤ → Eₛ)
    {X Y : Set (Eₛ × Eᵤ)} (hXY : X ⊆ Y) :
    boxSegmentPairs Φ r ρ₀ I g X ⊆ boxSegmentPairs Φ r ρ₀ J g Y := fun _ hq ↦ by
  obtain ⟨t, ht, w, hw, hseg, hX, hq⟩ := mem_boxSegmentPairs.1 hq
  exact mem_boxSegmentPairs.2 ⟨t, hIJ ht, w, hw, hseg, hXY hX, hq⟩

/-- The exits of an entrance disc through the box after the transit time `t`: the points
`Φ t (g w, w)`, `w` in the ball of radius `ρ₀` of `Eᵤ`, whose orbit segment over `[0, t]` lies in
the box `‖x‖, ‖y‖ ≤ r`; that is, the exit points of the orbit segments
`SymplecticGeometry.boxSegmentPairs` of transit time `t` with free exit.

For `t < 0` the condition on the orbit segment is empty; the results about these sets take
`t ≥ 0`. -/
def boxExits (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r ρ₀ t : ℝ) (g : Eᵤ → Eₛ) : Set (Eₛ × Eᵤ) :=
  Prod.snd '' boxSegmentPairs Φ r ρ₀ {t} g univ

theorem boxExits_def (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r ρ₀ t : ℝ) (g : Eᵤ → Eₛ) :
    boxExits Φ r ρ₀ t g = Prod.snd '' boxSegmentPairs Φ r ρ₀ {t} g univ :=
  (rfl)

/-- The conditions defining the exits of an entrance disc through the box. -/
@[simp]
theorem mem_boxExits {ρ₀ t : ℝ} {g : Eᵤ → Eₛ} {x : Eₛ × Eᵤ} :
    x ∈ boxExits Φ r ρ₀ t g ↔ ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ u ∈ Icc 0 t, Φ u (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        Φ t (g w, w) = x := by
  rw [boxExits_def]
  constructor
  · rintro ⟨_, hq, rfl⟩
    obtain ⟨_, rfl, w, hw, hseg, -, rfl⟩ := mem_boxSegmentPairs.1 hq
    exact ⟨w, hw, hseg, rfl⟩
  · rintro ⟨w, hw, hseg, rfl⟩
    exact ⟨_, mem_boxSegmentPairs.2 ⟨t, rfl, w, hw, hseg, mem_univ _, rfl⟩, rfl⟩

/-- The exit point of an orbit segment through the box with transit time in `I` and exit in `X`
is, for some transit time `t ∈ I`, an exit of the entrance disc after `t`, and lies in `X`. -/
theorem exists_snd_mem_boxExits_of_mem_boxSegmentPairs {ρ₀ : ℝ} {I : Set ℝ} {g : Eᵤ → Eₛ}
    {X : Set (Eₛ × Eᵤ)} {q : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)} (hq : q ∈ boxSegmentPairs Φ r ρ₀ I g X) :
    ∃ t ∈ I, q.2 ∈ boxExits Φ r ρ₀ t g ∧ q.2 ∈ X := by
  obtain ⟨t, ht, w, hw, hseg, hX, rfl⟩ := mem_boxSegmentPairs.1 hq
  exact ⟨t, ht, mem_boxExits.2 ⟨w, hw, hseg, rfl⟩, hX⟩

/-- For a nonnegative transit time, the exits of an entrance disc lie in the box. -/
theorem boxExits_subset {ρ₀ t : ℝ} (ht : 0 ≤ t) (g : Eᵤ → Eₛ) :
    boxExits Φ r ρ₀ t g ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  intro x hx
  obtain ⟨w, -, hseg, rfl⟩ := mem_boxExits.1 hx
  exact hseg t ⟨ht, le_rfl⟩

/-- **Exits are carried forward along the flow.** For a semiflow `Φ` on the box whose entrance
disc `{(g w, w)}` lies in the box, an exit `x` after the transit time `s ≥ 0` whose orbit segment
over `[0, t]`, `t ≥ 0`, lies in the box is carried by `Φ t` to an exit after the transit time
`t + s`. -/
theorem IsBoxSemiflow.flow_mem_boxExits (hΦ : IsBoxSemiflow Φ r) {ρ₀ s t : ℝ} {g : Eᵤ → Eₛ}
    (hg : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {x : Eₛ × Eᵤ} (hx : x ∈ boxExits Φ r ρ₀ s g)
    (hseg : ∀ u ∈ Icc 0 t, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    Φ t x ∈ boxExits Φ r ρ₀ (t + s) g := by
  obtain ⟨w, hw, hseg₀, rfl⟩ := mem_boxExits.1 hx
  have hs₀ := hseg₀ s ⟨hs, le_rfl⟩
  refine mem_boxExits.2 ⟨w, hw, fun u hu ↦ ?_, hΦ.map_add t ht s hs _ (hg w hw) hs₀⟩
  rcases le_total u s with hus | hus
  · exact hseg₀ u ⟨hu.1, hus⟩
  · rw [← sub_add_cancel u s, hΦ.map_add _ (sub_nonneg.2 hus) s hs _ (hg w hw) hs₀]
    exact hseg _ ⟨sub_nonneg.2 hus, by linarith [hu.2]⟩

/-- **Exits come from earlier exits along the flow.** For a semiflow `Φ` on the box whose
entrance disc `{(g w, w)}` lies in the box, every exit `x` after the transit time `t + s`, with
`s, t ≥ 0`, is the image under `Φ t` of an exit after the transit time `s` whose orbit segment over
`[0, t]` lies in the box. -/
theorem IsBoxSemiflow.exists_mem_boxExits_and_flow_eq (hΦ : IsBoxSemiflow Φ r) {ρ₀ s t : ℝ}
    {g : Eᵤ → Eₛ}
    (hg : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {x : Eₛ × Eᵤ} (hx : x ∈ boxExits Φ r ρ₀ (t + s) g) :
    ∃ y ∈ boxExits Φ r ρ₀ s g,
      (∀ u ∈ Icc 0 t, Φ u y ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧ Φ t y = x := by
  obtain ⟨w, hw, hseg₀, rfl⟩ := mem_boxExits.1 hx
  have hs₀ := hseg₀ s ⟨hs, by linarith⟩
  refine ⟨Φ s (g w, w), mem_boxExits.2 ⟨w, hw, fun u hu ↦ hseg₀ u ⟨hu.1, by linarith [hu.2]⟩,
    rfl⟩, fun u hu ↦ ?_, (hΦ.map_add t ht s hs _ (hg w hw) hs₀).symm⟩
  rw [← hΦ.map_add u hu.1 s hs _ (hg w hw) hs₀]
  exact hseg₀ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **The λ-lemma in continuous time, uniform in the disc.** Let `Φ` be a semiflow on the box
`‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ`, continuous in time, whose time-one map satisfies the hypotheses of
`SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith` (with `k < 1 < m` and a slope bound
`S`), and whose time-`s` maps, `0 < s ≤ 1`, satisfy the box estimates without the slab estimate
(`SymplecticGeometry.BoxEstimates`), with constants `k' ≤ 1 < m'` and `ε'` that may depend on
`s`, for the same `S`: together, `SymplecticGeometry.FlowSlabEstimates Φ r S k m ε B`. Then for
every `τ > 0` there is `T` such that, for every `S`-Lipschitz map `g₀` on the ball of radius
`ρ₀` with values in the ball of radius `r` and every real `t ≥ T`, there is a `τ`-Lipschitz map
`g` on the ball of radius `r`, with sup norm at most `τ`, each point `(g z, z)` of whose graph
lies in `SymplecticGeometry.boxExits Φ r ρ₀ t g₀`: it is `Φ t` of a point of the graph of `g₀` whose
orbit segment over `[0, t]` stays in the box.

Compared with Tau Ceti's λ-lemma
`TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`, which is about one
disc at integer times, the threshold here is uniform over the discs, the times are real, and the
orbit segments are kept in the box. -/
theorem exists_forall_flow_lipschitzOnWith [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    {S k m ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦe : FlowSlabEstimates Φ r S k m ε B)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ T : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ t ≥ T, ∃ g : Eᵤ → Eₛ,
        (∀ z ∈ closedBall (0 : Eᵤ) r, (g z, z) ∈ boxExits Φ r ρ₀ t g₀) ∧
        LipschitzOnWith τ g (closedBall 0 r) ∧ ∀ z ∈ closedBall (0 : Eᵤ) r, ‖g z‖ ≤ τ := by
  have hr : 0 ≤ r := hρ₀.le.trans hρ₀r
  have hΦs := hΦe.flowBoxEstimates
  obtain ⟨N, hN⟩ := exists_forall_graphIter_lipschitzOnWith hΦe.slabBoxEstimates hΦe.κ_lt_one
    hΦe.one_lt_θ hΦe.add_mul_le hΦe.mul_add_le hρ₀ hρ₀r hτ
  refine ⟨N + 1, fun g₀ hg₀ hg₀r t ht ↦ ?_⟩
  -- Write `t = n + s` with `n ≥ N` a natural number and `0 < s ≤ 1`.
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hceil : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have hle : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  have hNc : N + 1 ≤ ⌈t⌉₊ := by
    exact_mod_cast (show ((N + 1 : ℕ) : ℝ) ≤ ⌈t⌉₊ by push_cast; linarith)
  set n := ⌈t⌉₊ - 1 with hn_def
  have hn : (n : ℝ) = ⌈t⌉₊ - 1 := by rw [hn_def, Nat.cast_sub (by omega), Nat.cast_one]
  set s := t - n with hs_def
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hts : t = n + s := by rw [hs_def]; ring
  -- One step of the graph transform for the time-`s` map.
  obtain ⟨k', m', ε', B', hk', hm', hmS', hS', hF⟩ := hΦs.exists_boxEstimates s hs
  obtain ⟨h₁, h₂, h₃⟩ := graphTransform_spec (L := S) hF.fst_apply_zero_left
    hF.snd_apply_zero_right hr (fun p hp q hq _ _ ↦ hF.norm_fst_sub_le p hp q hq)
    hF.norm_snd_sub_sub_le (zero_lt_one.trans hm') hmS' hρ₀.le hρ₀r le_rfl
    le_rfl hg₀ hg₀ fun y hy ↦ mem_closedBall_zero_iff.1 (hg₀r hy)
  have hsub : closedBall (0 : Eᵤ) ρ₀ ⊆ closedBall 0 (m' * ρ₀) :=
    closedBall_subset_closedBall (le_mul_of_one_le_left hρ₀.le (by exact_mod_cast hm'.le))
  have hg₁ : LipschitzOnWith S (graphTransform (Φ s) ρ₀ g₀) (closedBall 0 ρ₀) := by
    refine (h₂.mono hsub).weaken ?_
    rw [div_le_iff₀ (zero_lt_one.trans hm'), mul_comm S]
    exact hS'
  have hg₁r : MapsTo (graphTransform (Φ s) ρ₀ g₀) (closedBall 0 ρ₀) (closedBall 0 r) :=
    fun z hz ↦ mem_closedBall_zero_iff.2 ((h₃ z (hsub hz)).trans
      (mul_le_of_le_one_left hr (by exact_mod_cast hk')))
  -- Then `n` steps of the time-one map.
  obtain ⟨horb, hlip, hsup⟩ := hN _ hg₁ hg₁r n (by omega)
  refine ⟨_, fun z hz ↦ ?_, hlip, hsup⟩
  obtain ⟨w₁, hw₁, hbox, heq⟩ := horb z hz
  obtain ⟨w, hw, hws⟩ := h₁ w₁ (hsub hw₁)
  have hp : (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨hg₀r hw, closedBall_subset_closedBall hρ₀r hw⟩
  have hbox' : ∀ j ≤ n, (Φ 1)^[j] (Φ s (g₀ w, w)) ∈
      closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by rwa [hws]
  refine mem_boxExits.2 ⟨w, hw, ?_, ?_⟩
  · rw [hts]
    exact forall_mem_box_of_iterate_mem_box hΦ hcont
      (fun v hv x hx ↦ (hΦs.norm_fst_apply_le v hv x hx).trans (mem_closedBall_zero_iff.1 hx.1))
      hΦs.flowConeEstimates.snd_apply_eq_zero hΦs.norm_snd_lt_norm_snd_apply hp
      ⟨hs.1.le, hs.2⟩ hbox'
  · rw [hts, flow_natCast_add_eq_iterate hΦ hp hs.1.le hbox' n le_rfl, hws, heq]

/-- **The λ-lemma in continuous time for the reversed flow, uniform in the disc.** This is
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith` for the flow `t ↦ Φ (-t)`, with the roles
of the two factors exchanged: its hypotheses say that the time-`(-s)` maps, `0 < s ≤ 1`, keep both
axes, do not expand the coordinate in `Eᵤ` and strictly expand the one in `Eₛ`, and that `Φ (-1)`
satisfies the hypotheses of the uniform λ-lemma at integer times in these roles. These estimates
are stated for the map `p ↦ (Φ (-s) p.swap).swap` of `Eᵤ × Eₛ`, the conjugate of `Φ (-s)` by
`Prod.swap`: as `SymplecticGeometry.FlowSlabEstimates` for the flow
`t ↦ fun p ↦ (Φ (-t) p.swap).swap`, whose time-one map is `p ↦ (Φ (-1) p.swap).swap`. Then for every
`τ > 0` there is `T` such that, for every exit disc that is the graph `{(w, h₀ w)}` of an
`S`-Lipschitz map `h₀` over the ball of radius `ρ₀` of `Eₛ`, with values in the ball of radius `r`,
and every real `t ≥ T`, there is a `τ`-Lipschitz map `g` on the ball of radius `r` of `Eₛ`, with
sup norm at most `τ`, each point `(z, g z)` of whose graph is `Φ (-t)` of a point of the disc whose
backward orbit segment over `[-t, 0]` stays in the box. It is proved by conjugating the reversed
flow with `Prod.swap`. -/
theorem exists_forall_flow_neg_lipschitzOnWith [NormedSpace ℝ Eₛ] [CompleteSpace Eₛ]
    (hΦ : IsBoxSemiflow (fun t ↦ Φ (-t)) r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ (-t) x) (Icc 0 1))
    {S k m ε : ℝ≥0} {B : Eₛ ≃L[ℝ] Eₛ}
    (hΦe : FlowSlabEstimates (fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) r S k m ε B)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ T : ℝ, ∀ h₀ : Eₛ → Eᵤ, LipschitzOnWith S h₀ (closedBall 0 ρ₀) →
      MapsTo h₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ t ≥ T, ∃ g : Eₛ → Eᵤ,
        (∀ z ∈ closedBall (0 : Eₛ) r, ∃ w ∈ closedBall (0 : Eₛ) ρ₀,
          (∀ u ∈ Icc 0 t, Φ (-u) (w, h₀ w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
            Φ (-t) (w, h₀ w) = (z, g z)) ∧
        LipschitzOnWith τ g (closedBall 0 r) ∧ ∀ z ∈ closedBall (0 : Eₛ) r, ‖g z‖ ≤ τ := by
  have hsw : ∀ {p : Eᵤ × Eₛ}, p ∈ closedBall (0 : Eᵤ) r ×ˢ closedBall (0 : Eₛ) r →
      p.swap ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := fun hp ↦ ⟨hp.2, hp.1⟩
  obtain ⟨T, hT⟩ := exists_forall_flow_lipschitzOnWith (Φ := fun t p ↦ (Φ (-t) p.swap).swap)
    hΦ.swap
    (fun x hx ↦ continuous_swap.comp_continuousOn (hcont x.swap (hsw hx))) hΦe hρ₀ hρ₀r hτ
  refine ⟨T, fun h₀ hh₀ hh₀r t ht ↦ ?_⟩
  obtain ⟨g, hg, hlip, hsup⟩ := hT h₀ hh₀ hh₀r t ht
  refine ⟨g, fun z hz ↦ ?_, hlip, hsup⟩
  obtain ⟨w, hw, hseg, heq⟩ := mem_boxExits.1 (hg z hz)
  refine ⟨w, hw, fun u hu ↦ ⟨(hseg u hu).2, (hseg u hu).1⟩, ?_⟩
  simpa using congrArg Prod.swap heq

end SymplecticGeometry

end
