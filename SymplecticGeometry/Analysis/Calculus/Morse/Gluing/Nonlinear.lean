/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
import SymplecticGeometry.Algebra.Order.Ring.Canonical
import SymplecticGeometry.Analysis.SpecialFunctions.Log.ContinuousOn
import SymplecticGeometry.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Ultrafilter

/-!
# Gluing through one box for a flow that is not linear

Let `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` be a semiflow on the box `‖x‖ ≤ r`, `‖y‖ ≤ r` around a hyperbolic
fixed point, whose time-`s` maps, `0 < s ≤ 1`, satisfy the box estimates of the λ-lemma
(`SymplecticGeometry.BoxEstimates`), as in the continuous-time λ-lemma
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. An entrance disc is the graph
`{(g₀ w, w)}` of an `S`-Lipschitz map over a part of `Eᵤ`, and an exit disc the graph
`{(z, h₀ z)}` of an `S'`-Lipschitz map over a part of `Eₛ`. This file is about the orbit segments
of `Φ` through the box from an entrance disc to an exit disc: for every long enough transit time
there is one, with a threshold uniform over the discs (existence), there is at most one
(uniqueness), and as the transit time tends to infinity they tend to the broken pair
`(g₀ 0, 0)`, `(0, h₀ 0)`, uniformly over the discs. For a family of pairs of discs depending
continuously on a parameter, these orbit segments then depend continuously on the transit time and
the parameter, and extend continuously by the broken pairs at infinite transit time. For a compact
family, the closure of the glued pairs adds exactly the broken pairs; when moreover distinct members
have disjoint entrance discs or disjoint exit discs, and no exit disc contains the fixed point, that
closure is homeomorphic to `[0, e ^ (-T)] × A`.

## Main results

* `SymplecticGeometry.eq_of_flow_eq_of_flow_eq`: when `S * S' < 1`, for every transit time
  `t ≥ 0`, at most one point of the entrance disc has its orbit segment over `[0, t]` in the box
  and its image under `Φ t` on the exit disc.
* `SymplecticGeometry.exists_forall_flow_mem_box_and_flow_mem_graph`: for every long enough `t`,
  some point of each entrance disc has its orbit segment over `[0, t]` in the box and `Φ t` of it
  on the exit disc.
* `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`: such points tend to `(g₀ 0, 0)` and
  their images to `(0, h₀ 0)` as `t → ∞`, uniformly over the discs.
* `SymplecticGeometry.continuousOn_of_forall_flow_mem_box_and_flow_mem_graph`: for a family of
  pairs of discs continuous in a parameter `p`, any choice of these orbit segments is continuous
  in the transit time and `p`.
* `SymplecticGeometry.tendsto_atTop_of_forall_flow_mem_box_and_flow_mem_graph`: as the transit
  time tends to infinity and `p` to `p₀`, they tend to the broken pair of `p₀`.
* `SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`: for a family of pairs
  of discs continuous in a parameter `p`, the entrance and exit points of the orbit segments,
  written in terms of `τ = e ^ (-t)`, form a map continuous on `[0, e ^ (-T)] × A` whose value at
  `τ = 0` is the broken pair.
* `SymplecticGeometry.boxSegmentPairs`: the pairs of an entrance point and its image along an
  orbit segment in the box with transit time in a given set and exit in a given set.
* `SymplecticGeometry.boxGluingPairs`: the pairs of an entrance and an exit point joined by an
  orbit segment in the box with transit time in a given set, the case of
  `SymplecticGeometry.boxSegmentPairs` with exits on a graph.
* `SymplecticGeometry.closure_biUnion_boxGluingPairs`: for a compact family, the closure of the
  glued pairs of transit time at least `T` adds exactly the broken pairs.
* `SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs`: if moreover distinct
  members have disjoint entrance or exit discs and the exit discs miss the fixed point, that
  closure is homeomorphic to `[0, e ^ (-T)] × A`, with the broken pairs at `τ = 0`.

## Implementation notes

The uniqueness is a cone argument. Two points of the entrance disc differ by a vector of the
unstable cone `‖Δx‖ ≤ S ‖Δy‖`; each time-`s` map keeps that cone and does not shrink `‖Δy‖`
(`SymplecticGeometry.BoxEstimates.mul_norm_snd_sub_le_and_norm_fst_sub_le`), and writing `t` as a
sum of steps of length at most one carries this to time `t`
(`SymplecticGeometry.norm_fst_flow_sub_le_and_norm_snd_sub_le`). Two points of the exit disc
differ by a vector of the stable cone `‖Δy‖ ≤ S' ‖Δx‖`, which meets the unstable cone only in `0`
when `S * S' < 1`. For the linear flow of a split box, Tau Ceti's
`TauCeti.exists_setOf_mem_splitPassage_source_graph_eq_image` is the corresponding result for the
passage map to the exit face: it describes all such orbits as one family indexed by the gluing
parameter.

For the existence, the λ-lemma gives a `τ`-Lipschitz map `g` over the whole ball of `Eᵤ` whose
graph lies in the time-`t` image of the entrance disc; a point of the exit disc on that graph is
a fixed point of `y ↦ h₀ (g y)`, a contraction once `S' * τ < 1`, so Banach's fixed point theorem
(`ContractingWith.exists_fixedPoint'`) provides it. This keeps the contraction of the proofs of
Tau Ceti's `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs` and
`TauCeti.exists_setOf_mem_splitPassage_source_graph_eq_image`, with the explicit
passage map `TauCeti.splitPassage_toLp_smul` of the linear box replaced by the λ-lemma.

The limit does not use the λ-lemma, which only describes a part of the time-`t` image of a disc:
it follows from `SymplecticGeometry.eventually_norm_snd_le_of_forall_flow_mem` and
`SymplecticGeometry.eventually_norm_fst_flow_le_of_forall_flow_mem`, which use the estimates of the
time-one map on the two axes of the box at the integer times of the segment.

The continuous parametrization follows the plan of the private
`TauCeti.exists_splitGluingPairs_family_parametrization` of Tau Ceti, which proves continuity in the
linear case from an explicit formula. Here the solution is chosen pointwise, and its continuity
for `τ > 0` comes from compactness of the ball of `Eᵤ` and uniqueness: every cluster value of
the solutions near `(τ₀, p₀)` is again a solution for `(τ₀, p₀)`, by continuity of the discs
(`IsCompact.tendsto_nhds_of_unique_mapClusterPt`). The flow is only asked to be continuous on
`[0, 1] × box`: along orbit segments in the box it passes to the limit step by step
(`SymplecticGeometry.IsBoxSemiflow.tendsto_flow_of_forall_flow_mem`). At `τ = 0`, continuity comes
from the uniform limit `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`, through the
change of variables `ContinuousOn.ite_neg_log` from `[T, ∞)` to
`(0, e ^ (-T)]`.

The closure and the homeomorphism follow the proofs of Tau Ceti's
`TauCeti.closure_biUnion_splitGluingPairs` and
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs`: the parametrization maps the compact
set `[0, e ^ (-T)] × A` onto the closure, and is a homeomorphism onto it once it is injective
(`Continuous.homeoOfEquivCompactToT2`). Tau Ceti reads the gluing parameter off a norm; here two
orbit segments of different lengths from the same point to the same point would put that point on
a periodic orbit in the box, which is the fixed point
(`SymplecticGeometry.eq_zero_of_flow_eq_self`),
and a glued pair is not a broken pair because orbit segments keep the stable axis
(`SymplecticGeometry.snd_flow_eq_zero_of_forall_flow_mem`). Both need an exit disc that misses
the fixed point.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **At most one orbit segment through the box from an entrance disc to an exit disc.** Let `Φ`
be a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` whose time-`s` maps, `0 < s ≤ 1`, satisfy
the box estimates of the λ-lemma with a slope bound `S` (as they do under the hypotheses of
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`). Let the entrance disc be the graph
`{(g₀ w, w)}` of an `S`-Lipschitz map `g₀` on a set `D ⊆ closedBall 0 r` of `Eᵤ`, with values in
the ball of radius `r`, and the exit disc the graph `{(z, h₀ z)}` of an `S'`-Lipschitz map `h₀`
on a set `D'` of `Eₛ`, with `S * S' < 1`. If for some `t ≥ 0` two points `(g₀ w, w)` and
`(g₀ w', w')` of the entrance disc have their orbit segments over `[0, t]` in the box and their
images under `Φ t` on the exit disc, then `w = w'`.

For the linear flow of a split box, the corresponding result is Tau Ceti's
`TauCeti.exists_setOf_mem_splitPassage_source_graph_eq_image`, about the passage map to the exit
face rather than a fixed transit time: it describes all such orbits as one family indexed by the
gluing parameter. -/
theorem eq_of_flow_eq_of_flow_eq
    (hΦ : IsBoxSemiflow Φ r)
    {S S' : ℝ≥0}
    (hΦs : FlowConeEstimates Φ r S)
    (hSS' : S * S' < 1) {D : Set Eᵤ} (hDr : D ⊆ closedBall 0 r) {g₀ : Eᵤ → Eₛ}
    (hg₀ : LipschitzOnWith S g₀ D) (hg₀r : MapsTo g₀ D (closedBall 0 r))
    {D' : Set Eₛ} {h₀ : Eₛ → Eᵤ} (hh₀ : LipschitzOnWith S' h₀ D') {t : ℝ} (ht : 0 ≤ t)
    {w w' : Eᵤ} (hw : w ∈ D) (hw' : w' ∈ D)
    (hwt : ∀ u ∈ Icc 0 t, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hwt' : ∀ u ∈ Icc 0 t, Φ u (g₀ w', w') ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    {z z' : Eₛ} (hz : z ∈ D') (hz' : z' ∈ D')
    (hwz : Φ t (g₀ w, w) = (z, h₀ z)) (hwz' : Φ t (g₀ w', w') = (z', h₀ z')) :
    w = w' := by
  have hp : (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := ⟨hg₀r hw, hDr hw⟩
  have hq : (g₀ w', w') ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := ⟨hg₀r hw', hDr hw'⟩
  obtain ⟨hcone, hmono⟩ := norm_fst_flow_sub_le_and_norm_snd_sub_le hΦ hΦs hp hq
    (lipschitzOnWith_iff_norm_sub_le.1 hg₀ hw hw') ht hwt hwt'
  rw [hwz, hwz'] at hcone hmono
  -- The difference of the two exit points lies in both cones, so it is zero.
  have hSS'r : (S : ℝ) * S' < 1 := by exact_mod_cast hSS'
  have hh : ‖h₀ z - h₀ z'‖ ≤ S' * ‖z - z'‖ := lipschitzOnWith_iff_norm_sub_le.1 hh₀ hz hz'
  have h0 : ‖h₀ z - h₀ z'‖ ≤ 0 := by
    have : ‖h₀ z - h₀ z'‖ ≤ (S * S' : ℝ) * ‖h₀ z - h₀ z'‖ := by
      calc ‖h₀ z - h₀ z'‖ ≤ S' * (S * ‖h₀ z - h₀ z'‖) := hh.trans (by gcongr)
        _ = (S * S' : ℝ) * ‖h₀ z - h₀ z'‖ := by ring
    nlinarith [norm_nonneg (h₀ z - h₀ z')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (hmono.trans h0))

/-- **Existence of orbit segments through the box for every long transit time.** Under the
hypotheses of the continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`,
for every `S' ≥ 0` and `ρ₀' > 0` there is `T` such that for every entrance disc, the graph
`{(g₀ w, w)}` of an `S`-Lipschitz map `g₀` over the ball of radius `ρ₀` of `Eᵤ` with values in the
ball of radius `r`, every exit disc, the graph `{(z, h₀ z)}` of an `S'`-Lipschitz map `h₀` over
the ball of radius `ρ₀'` of `Eₛ` with values in the ball of radius `r`, and every `t ≥ T`, some
point of the entrance disc has its orbit segment over `[0, t]` in the box and its image by `Φ t`
on the exit disc.

This is the existence part of Tau Ceti's
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs` for a flow that is not linear; the
transit time `t` stands for the gluing parameter `e ^ (-t)`. -/
theorem exists_forall_flow_mem_box_and_flow_mem_graph [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) (S' : ℝ≥0) {ρ₀' : ℝ} (hρ₀' : 0 < ρ₀') :
    ∃ T : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ h₀ : Eₛ → Eᵤ,
        LipschitzOnWith S' h₀ (closedBall 0 ρ₀') → MapsTo h₀ (closedBall 0 ρ₀') (closedBall 0 r) →
          ∀ t ≥ T, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
            (∀ u ∈ Icc 0 t, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
              ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ t (g₀ w, w) = (z, h₀ z) := by
  have hr : 0 ≤ r := hρ₀.le.trans hρ₀r
  -- A slope `τ ≤ ρ₀'` of the λ-lemma small enough that `S' * τ < 1`.
  set τ : ℝ≥0 := min ρ₀'.toNNReal (S' + 1)⁻¹
  have hτ : 0 < τ := lt_min (Real.toNNReal_pos.2 hρ₀') (by positivity)
  have hτρ : (τ : ℝ) ≤ ρ₀' := (NNReal.coe_le_coe.2 (min_le_left _ _)).trans_eq
    (Real.coe_toNNReal _ hρ₀'.le)
  have hS'τ : S' * τ < 1 :=
    calc S' * τ ≤ S' * (S' + 1)⁻¹ := by gcongr; exact min_le_right _ _
      _ < (S' + 1) * (S' + 1)⁻¹ := by gcongr; exact lt_add_one _
      _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨T, hT⟩ := exists_forall_flow_lipschitzOnWith hΦ hcont hΦs hΦ₁ hk hm hmS hS hρ₀
    hρ₀r hτ
  refine ⟨T, fun g₀ hg₀ hg₀r h₀ hh₀ hh₀r t ht ↦ ?_⟩
  obtain ⟨g, horb, hlip, hsup⟩ := hT g₀ hg₀ hg₀r t ht
  -- A point of the exit disc on the graph of `g` is a fixed point of the contraction `h₀ ∘ g`.
  have hgρ : MapsTo g (closedBall 0 r) (closedBall 0 ρ₀') := fun y hy ↦
    mem_closedBall_zero_iff.2 ((hsup y hy).trans hτρ)
  have hmaps : MapsTo (h₀ ∘ g) (closedBall 0 r) (closedBall 0 r) := hh₀r.comp hgρ
  have hcontr : ContractingWith (S' * τ) (hmaps.restrict _ _ _) :=
    ⟨hS'τ, (hh₀.comp hlip hgρ).mapsToRestrict hmaps⟩
  obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hr) (edist_ne_top _ _)
  obtain ⟨w, hw, hseg, heq⟩ := mem_boxExits.1 (horb y hy)
  refine ⟨w, hw, hseg, g y, hgρ hy, ?_⟩
  rw [heq, Prod.mk.injEq]
  exact ⟨rfl, (comp_apply ▸ hfix.eq).symm⟩

/-- **The orbit segments through the box tend to the broken pair.** Let `Φ` be a semiflow on the
box `‖x‖, ‖y‖ ≤ r` whose time-one map keeps both axes and satisfies the box estimates
(`SymplecticGeometry.BoxEstimates`) with `k < 1 < m` and `m + ε ≤ ‖B⁻¹‖⁻¹`. Then for every
`δ > 0`, for all large enough `t`, for every entrance disc, the graph `{(g₀ w, w)}` of an
`S`-Lipschitz map `g₀` over the ball of radius `ρ₀ ≤ r` of `Eᵤ` with values in the ball of
radius `r`, and every exit disc, the graph
`{(z, h₀ z)}` of an `S'`-Lipschitz map `h₀` over the ball of radius `ρ₀'` of `Eₛ`, each point
`(g₀ w, w)` of the entrance disc whose orbit segment over `[0, t]` lies in the box and ends at a
point `(z, h₀ z)` of the exit disc lies within `δ` of `(g₀ 0, 0)`, and that end point lies within
`δ` of `(0, h₀ 0)`. These are the two ends of the broken trajectory through the box. -/
theorem eventually_dist_le_of_flow_mem_graph [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (S S' : ℝ≥0) {ρ₀ : ℝ}
    (hρ₀r : ρ₀ ≤ r) (ρ₀' : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) →
        ∀ h₀ : Eₛ → Eᵤ, LipschitzOnWith S' h₀ (closedBall 0 ρ₀') →
        ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ∀ z ∈ closedBall (0 : Eₛ) ρ₀',
          (∀ u ∈ Icc 0 t, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
            Φ t (g₀ w, w) = (z, h₀ z) →
              dist (g₀ w, w) (g₀ 0, 0) ≤ δ ∧ dist (z, h₀ z) (0, h₀ 0) ≤ δ := by
  -- Both distances are at most `(S + S' + 1)` times `‖w‖` or `‖z‖`.
  set C : ℝ := S + S' + 1
  have hC : 0 < C := by positivity
  filter_upwards [eventually_norm_snd_le_of_forall_flow_mem hΦ hΦ₁ hm hmε (div_pos hδ hC),
    eventually_norm_fst_flow_le_of_forall_flow_mem hΦ hΦ₁ hk (div_pos hδ hC)]
    with t hst hun g₀ hg₀ hg₀r h₀ hh₀ w hw z hz hseg heq
  have hp : (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨hg₀r hw, closedBall_subset_closedBall hρ₀r hw⟩
  have hw' := hst _ hp hseg
  have hz' := hun _ hp hseg
  rw [heq] at hz'
  simp only at hw' hz'
  have hw0 : (0 : Eᵤ) ∈ closedBall 0 ρ₀ := mem_closedBall_self (nonneg_of_mem_closedBall hw)
  have hz0 : (0 : Eₛ) ∈ closedBall 0 ρ₀' := mem_closedBall_self (nonneg_of_mem_closedBall hz)
  have key : ∀ (L : ℝ≥0) (a : ℝ), 0 ≤ a → (L : ℝ) ≤ S + S' → a ≤ δ / C →
      max (L * a) a ≤ δ := fun L a ha hL haδ ↦ by
    rw [le_div_iff₀ hC] at haδ
    refine max_le ?_ ?_ <;> nlinarith [L.coe_nonneg, S.coe_nonneg, S'.coe_nonneg]
  constructor
  · rw [Prod.dist_eq, dist_zero_right]
    refine (max_le_max_right _ ((hg₀.dist_le_mul _ hw _ hw0).trans_eq ?_)).trans
      (key S _ (norm_nonneg _) (by simp) hw')
    rw [dist_zero_right]
  · have hh : dist (h₀ z) (h₀ 0) ≤ S' * ‖z‖ := by
      simpa using hh₀.dist_le_mul _ hz _ hz0
    rw [Prod.dist_eq, dist_zero_right, max_comm]
    exact (max_le_max_right _ hh).trans (key S' _ (norm_nonneg _) (by simp) hz')

omit [NormedSpace ℝ Eᵤ] in
/-- A limit of solutions of the gluing problem through the box, along a filter on which the
transit times, the parameters and the points of the entrance discs converge, is a solution. -/
private theorem flow_mem_box_and_flow_mem_graph_of_tendsto (hΦ : IsBoxSemiflow Φ r)
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S S' : ℝ≥0} {ρ₀ ρ₀' : ℝ} (hρ₀r : ρ₀ ≤ r) {P : Type*} [TopologicalSpace P] {A : Set P}
    {g : P → Eᵤ → Eₛ} {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A)
    {ι : Type*} {U : Filter ι} [U.NeBot] {σ : ι → ℝ} {p : ι → P} {w : ι → Eᵤ} {t₀ : ℝ} {p₀ : P}
    {w₀ : Eᵤ} (hp₀ : p₀ ∈ A) (hw₀ : w₀ ∈ closedBall 0 ρ₀)
    (hσ : Tendsto σ U (𝓝 t₀)) (hp : Tendsto p U (𝓝 p₀)) (hw : Tendsto w U (𝓝 w₀))
    (hsol : ∀ᶠ i in U, 0 ≤ σ i ∧ p i ∈ A ∧ w i ∈ closedBall 0 ρ₀ ∧
      (∀ u ∈ Icc 0 (σ i),
        Φ u (g (p i) (w i), w i) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ (σ i) (g (p i) (w i), w i) = (z, h (p i) z)) :
    (∀ u ∈ Icc 0 t₀, Φ u (g p₀ w₀, w₀) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ t₀ (g p₀ w₀, w₀) = (z, h p₀ z) := by
  -- The points of the entrance discs converge, and the flow passes to the limit along them.
  have hx : Tendsto (fun i ↦ (g (p i) (w i), w i)) U (𝓝 (g p₀ w₀, w₀)) :=
    (continuousOn_prodMk_of_continuousOn_lipschitzOnWith' hg hgc _ ⟨hp₀, hw₀⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hp.prodMk_nhds hw, hsol.mono fun i hi ↦ ⟨hi.2.1, hi.2.2.1⟩⟩)
  obtain ⟨hseg, h1⟩ := hΦ.tendsto_flow_of_forall_flow_mem hΦc hσ hx
    (hsol.mono fun i hi ↦ ⟨hgr _ hi.2.1 hi.2.2.1, closedBall_subset_closedBall hρ₀r hi.2.2.1⟩)
    (hsol.mono fun i hi ↦ ⟨hi.1, hi.2.2.2.1⟩)
  refine ⟨hseg, ?_⟩
  · have hz : ∀ᶠ i in U, (Φ (σ i) (g (p i) (w i), w i)).1 ∈ closedBall (0 : Eₛ) ρ₀' ∧
        (Φ (σ i) (g (p i) (w i), w i)).2 = h (p i) (Φ (σ i) (g (p i) (w i), w i)).1 :=
      hsol.mono fun i ⟨_, _, _, _, z, hz, heq⟩ ↦ by rw [heq]; exact ⟨hz, rfl⟩
    have hy := isClosed_closedBall.mem_of_tendsto h1.fst_nhds (hz.mono fun _ hi ↦ hi.1)
    have hhj : ContinuousOn (fun x : P × Eₛ ↦ h x.1 x.2) (A ×ˢ closedBall 0 ρ₀') :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun x : P × Eₛ ↦ h x.1 x.2) S' hh hhc
    refine ⟨_, hy, Prod.ext rfl (tendsto_nhds_unique h1.snd_nhds
      (((hhj _ ⟨hp₀, hy⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hp.prodMk_nhds h1.fst_nhds, (hsol.and hz).mono fun i hi ↦ ⟨hi.1.2.1, hi.2.1⟩⟩)).congr'
          (hz.mono fun i hi ↦ hi.2.symm)))⟩

/-- **The one-box gluing depends continuously on the transit time and the discs.** Under the
hypotheses of the uniqueness of orbit segments through the box
(`SymplecticGeometry.eq_of_flow_eq_of_flow_eq`), with closed balls of `Eᵤ` compact and
`(t, x) ↦ Φ t x` continuous on `[0, 1] × box`, let `g p` and `h p`, for `p` in a set `A` of a
topological space, be entrance discs over the ball of radius `ρ₀` of `Eᵤ` and exit discs over
the ball of radius `ρ₀'` of `Eₛ`, continuous in `p` on `A` at each point. If `W (t, p)`, for
`(t, p)` in a set `C ⊆ [0, ∞) × A`, is a point of the entrance disc of `p` whose orbit segment over
`[0, t]` lies in the box and whose image by `Φ t` lies on the exit disc of `p`, then `W` is
continuous on `C`. -/
theorem continuousOn_of_forall_flow_mem_box_and_flow_mem_graph [ProperSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S S' : ℝ≥0} (hΦs : FlowConeEstimates Φ r S) (hSS' : S * S' < 1) {ρ₀ ρ₀' : ℝ} (hρ₀r : ρ₀ ≤ r)
    {P : Type*} [TopologicalSpace P] {A : Set P} {g : P → Eᵤ → Eₛ} {h : P → Eₛ → Eᵤ}
    (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A)
    {C : Set (ℝ × P)} (hC : C ⊆ Ici 0 ×ˢ A) {W : ℝ × P → Eᵤ}
    (hW : ∀ q ∈ C, W q ∈ closedBall 0 ρ₀ ∧
      (∀ u ∈ Icc 0 q.1,
        Φ u (g q.2 (W q), W q) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ q.1 (g q.2 (W q), W q) = (z, h q.2 z)) :
    ContinuousOn W C := by
  intro q₀ hq₀
  -- Every cluster value of `W` at `q₀` is a solution for `q₀`, hence equal to `W q₀`.
  refine (isCompact_closedBall (0 : Eᵤ) ρ₀).tendsto_nhds_of_unique_mapClusterPt
    (eventually_nhdsWithin_of_forall fun q hq ↦ (hW q hq).1) fun w hw hcl ↦ ?_
  obtain ⟨U, hU, hWU⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hUq : Tendsto id (U : Filter (ℝ × P)) (𝓝 q₀) := hU.trans nhdsWithin_le_nhds
  obtain ⟨hseg, z, hz, heq⟩ := flow_mem_box_and_flow_mem_graph_of_tendsto hΦ hΦc hρ₀r hg hgr
    hh hgc hhc (hC hq₀).2 hw hUq.fst_nhds hUq.snd_nhds hWU
    (eventually_of_mem (hU self_mem_nhdsWithin) fun q hq ↦ ⟨(hC hq).1, (hC hq).2, hW q hq⟩)
  obtain ⟨hw₀, hseg₀, z₀, hz₀, heq₀⟩ := hW q₀ hq₀
  exact eq_of_flow_eq_of_flow_eq hΦ hΦs hSS' (closedBall_subset_closedBall hρ₀r)
    (hg _ (hC hq₀).2) (hgr _ (hC hq₀).2) (hh _ (hC hq₀).2) (hC hq₀).1 hw hw₀ hseg hseg₀ hz hz₀
    heq heq₀

/-- **The one-box gluing tends to the broken pair at infinite transit time.** Under the
hypotheses of `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`, let `g p` and `h p`, for
`p` in a set `A` of a topological space, be entrance discs over the ball of radius `ρ₀` of `Eᵤ`
and exit discs over the ball of radius `ρ₀'` of `Eₛ`, with `p ↦ g p 0` and `p ↦ h p 0`
continuous on `A`. If `W (t, p)`, for `t ≥ T` and `p ∈ A`, is a point of the entrance disc of
`p` whose orbit segment over `[0, t]` lies in the box and whose image by `Φ t` lies on the exit
disc of `p`, then the pair `((g p w, w), Φ t (g p w, w))`, with `w = W (t, p)`, tends to the
broken pair `((g p₀ 0, 0), (0, h p₀ 0))` as `t → ∞` and `p → p₀` in `A`. -/
theorem tendsto_atTop_of_forall_flow_mem_box_and_flow_mem_graph [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) {S S' : ℝ≥0} {ρ₀ ρ₀' : ℝ}
    (hρ₀r : ρ₀ ≤ r) {P : Type*} [TopologicalSpace P] {A : Set P} {g : P → Eᵤ → Eₛ}
    {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hg0 : ContinuousOn (fun p ↦ g p 0) A) (hh0 : ContinuousOn (fun p ↦ h p 0) A) {T : ℝ}
    {W : ℝ × P → Eᵤ}
    (hW : ∀ q ∈ Ici T ×ˢ A, W q ∈ closedBall 0 ρ₀ ∧
      (∀ u ∈ Icc 0 q.1,
        Φ u (g q.2 (W q), W q) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ q.1 (g q.2 (W q), W q) = (z, h q.2 z))
    {p₀ : P} (hp₀ : p₀ ∈ A) :
    Tendsto (fun q : ℝ × P ↦ ((g q.2 (W q), W q), Φ q.1 (g q.2 (W q), W q)))
      (atTop ×ˢ 𝓝[A] p₀) (𝓝 ((g p₀ 0, 0), (0, h p₀ 0))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (eventually_dist_le_of_flow_mem_graph hΦ hΦ₁ hk
    hm hmε S S' hρ₀r ρ₀' (half_pos (half_pos hδ)))
  have hbk : ContinuousWithinAt (fun p ↦ ((g p 0, (0 : Eᵤ)), ((0 : Eₛ), h p 0))) A p₀ :=
    ((hg0.prodMk continuousOn_const).prodMk (continuousOn_const.prodMk hh0)) p₀ hp₀
  filter_upwards [prod_mem_prod (Ici_mem_atTop (max T T₁))
    (inter_mem self_mem_nhdsWithin (Metric.tendsto_nhds.1 hbk _ (half_pos hδ)))]
    with q ⟨hq₁, hq₂, hq₃⟩
  obtain ⟨hw, hseg, z, hz, heq⟩ := hW q ⟨le_of_max_le_left hq₁, hq₂⟩
  obtain ⟨h₁, h₂⟩ := hT₁ q.1 (le_of_max_le_right hq₁) (g q.2) (hg _ hq₂) (hgr _ hq₂) (h q.2)
    (hh _ hq₂) _ hw z hz hseg heq
  refine (dist_triangle _ ((g q.2 0, (0 : Eᵤ)), ((0 : Eₛ), h q.2 0)) _).trans_lt ?_
  have : dist ((g q.2 (W q), W q), Φ q.1 (g q.2 (W q), W q))
      ((g q.2 0, (0 : Eᵤ)), ((0 : Eₛ), h q.2 0)) ≤ δ / 2 / 2 := by
    rw [heq, Prod.dist_eq]
    exact max_le h₁ h₂
  linarith [show dist _ _ < δ / 2 from hq₃]

/-- **Continuity of the one-box gluing in the transit time and the discs.** Under the hypotheses
of the existence and uniqueness of orbit segments through the box
(`SymplecticGeometry.exists_forall_flow_mem_box_and_flow_mem_graph` and
`SymplecticGeometry.eq_of_flow_eq_of_flow_eq`), with `Eᵤ` finite-dimensional and
`(t, x) ↦ Φ t x` continuous on `[0, 1] × box`, let `g p` and `h p`, for `p` in a set `A` of a
topological space, be entrance discs over the ball of radius `ρ₀` of `Eᵤ` and exit discs over
the ball of radius `ρ₀'` of `Eₛ`, with common Lipschitz constants `S` and `S'`, `S * S' < 1`,
continuous in `p` at each point. Then there are `T ≥ 0` and a map `F` continuous on
`[0, e ^ (-T)] × A` such that for `τ > 0`, `F (τ, p)` is a pair `((g p w, w), (z, h p z))` of a
point of the entrance disc of `p` whose orbit segment over `[0, -log τ]` lies in the box and of its
image by `Φ (-log τ)`, on the exit disc of `p`, and `F (0, p)` is the broken pair
`((g p 0, 0), (0, h p 0))`. By `SymplecticGeometry.eq_of_flow_eq_of_flow_eq`, `F (τ, p)` is the
only such pair.

This is the analogue, for a flow that is not linear, of the gluing parametrization in the proof of
Tau Ceti's `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs`, with `e ^ (-t)` in
place of its gluing parameter; unlike that one, it does not recover the parameter from a norm. -/
theorem exists_continuousOn_flow_mem_box_and_flow_mem_graph [FiniteDimensional ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {S' : ℝ≥0} (hSS' : S * S' < 1) {ρ₀' : ℝ}
    (hρ₀' : 0 < ρ₀') {P : Type*} [TopologicalSpace P] {A : Set P} {g : P → Eᵤ → Eₛ}
    {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hhr : ∀ p ∈ A, MapsTo (h p) (closedBall 0 ρ₀') (closedBall 0 r))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ F : ℝ × P → (Eₛ × Eᵤ) × (Eₛ × Eᵤ),
      ContinuousOn F (Icc 0 (Real.exp (-T)) ×ˢ A) ∧
      (∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
        (∀ u ∈ Icc 0 (-Real.log τ),
          Φ u (g p w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ (-Real.log τ) (g p w, w) = (z, h p z) ∧
          F (τ, p) = ((g p w, w), (z, h p z))) ∧
      ∀ p ∈ A, F (0, p) = ((g p 0, 0), (0, h p 0)) := by
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  obtain ⟨T₀, hT₀⟩ := exists_forall_flow_mem_box_and_flow_mem_graph hΦ
    (fun x hx ↦ hΦc.uncurry_right x hx)
    hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r S' hρ₀'
  set T := max T₀ 0
  -- The solution of the gluing problem of transit time `q.1` for the member `q.2`, chosen where it
  -- exists, and the pair of points it gives.
  let Sol : ℝ × P → Eᵤ → Prop := fun q w ↦ w ∈ closedBall (0 : Eᵤ) ρ₀ ∧
    (∀ u ∈ Icc 0 q.1, Φ u (g q.2 w, w) ∈ box) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ q.1 (g q.2 w, w) = (z, h q.2 z)
  classical
  let V : ℝ × P → Eᵤ := fun q ↦ if hq : ∃ w, Sol q w then hq.choose else 0
  have hV : ∀ q ∈ Ici T ×ˢ A, Sol q (V q) := fun q hq ↦ by
    have hq' : ∃ w, Sol q w := hT₀ (g q.2) (hg _ hq.2) (hgr _ hq.2) (h q.2) (hh _ hq.2)
      (hhr _ hq.2) q.1 (le_of_max_le_left hq.1)
    simpa only [V, hq', ↓reduceDIte] using hq'.choose_spec
  have hTA : Ici T ×ˢ A ⊆ Ici 0 ×ˢ A := prod_mono (Ici_subset_Ici.2 (le_max_right _ _)) le_rfl
  have hVc : ContinuousOn V (Ici T ×ˢ A) :=
    continuousOn_of_forall_flow_mem_box_and_flow_mem_graph hΦ hΦc
      hΦs.flowConeEstimates hSS' hρ₀r hg hgr hh hgc hhc hTA hV
  let G : ℝ × P → (Eₛ × Eᵤ) × (Eₛ × Eᵤ) := fun q ↦
    ((g q.2 (V q), V q), Φ q.1 (g q.2 (V q), V q))
  have hGc : ContinuousOn G (Ici T ×ˢ A) := by
    have hpw : MapsTo (fun q ↦ (q.2, V q)) (Ici T ×ˢ A) (A ×ˢ closedBall 0 ρ₀) :=
      fun q hq ↦ ⟨hq.2, (hV q hq).1⟩
    have hxc : ContinuousOn (fun q ↦ (g q.2 (V q), V q)) (Ici T ×ˢ A) :=
      (continuousOn_prodMk_of_continuousOn_lipschitzOnWith' hg hgc).comp
        (continuousOn_snd.prodMk hVc) hpw
    refine hxc.prodMk fun q hq ↦ ?_
    -- The flow passes to the limit along the orbit segments in the box.
    have : (𝓝[Ici T ×ˢ A] q).NeBot := nhdsWithin_neBot_of_mem hq
    exact (hΦ.tendsto_flow_of_forall_flow_mem hΦc
      ((continuous_fst.tendsto q).mono_left nhdsWithin_le_nhds) (hxc q hq).tendsto
      (eventually_nhdsWithin_of_forall fun q' hq' ↦
        ⟨hgr _ hq'.2 (hV q' hq').1, closedBall_subset_closedBall hρ₀r (hV q' hq').1⟩)
      (eventually_nhdsWithin_of_forall fun q' hq' ↦ ⟨(hTA hq').1, (hV q' hq').2.1⟩)).2
  have hg0 := hgc 0 (mem_closedBall_self hρ₀.le)
  have hh0 := hhc 0 (mem_closedBall_self hρ₀'.le)
  have hbk : ContinuousOn (fun p ↦ ((g p 0, (0 : Eᵤ)), ((0 : Eₛ), h p 0))) A :=
    (hg0.prodMk continuousOn_const).prodMk (continuousOn_const.prodMk hh0)
  refine ⟨T, le_max_right _ _, _, hGc.ite_neg_log hbk fun p hp ↦
    tendsto_atTop_of_forall_flow_mem_box_and_flow_mem_graph hΦ hΦ₁.toBoxEstimates hk hm
      (add_le_of_add_mul_one_add_le hmS) hρ₀r hg hgr hh
      hg0 hh0 hV hp,
    fun τ hτ p hp ↦ ?_, fun p _ ↦ by simp⟩
  obtain ⟨hw, hseg, z, hz, heq⟩ := hV (-Real.log τ, p)
    ⟨le_neg.2 ((Real.log_le_iff_le_exp hτ.1).2 hτ.2), hp⟩
  exact ⟨_, hw, hseg, z, hz, heq, by simp only [hτ.1.ne', ↓reduceIte, G, heq]⟩

omit [NormedSpace ℝ Eᵤ] in
/-- The orbit segments through the box with transit time in `I` and exit in `X`: the pairs
`((g w, w), Φ t (g w, w))` of a point of the entrance disc, `w` in the ball of radius `ρ₀` of
`Eᵤ`, and its image under `Φ t` for some `t ∈ I`, such that the orbit segment of `(g w, w)` over
`[0, t]` lies in the box `‖x‖, ‖y‖ ≤ r` and `Φ t (g w, w) ∈ X`.

For `X` the graph of `h` over the ball of radius `ρ₀'` these are the one-box glued pairs
`SymplecticGeometry.boxGluingPairs`. For `t < 0` the condition on the orbit segment is empty. -/
def boxSegmentPairs (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r ρ₀ : ℝ) (I : Set ℝ) (g : Eᵤ → Eₛ)
    (X : Set (Eₛ × Eᵤ)) : Set ((Eₛ × Eᵤ) × (Eₛ × Eᵤ)) :=
  {q | ∃ t ∈ I, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
    (∀ u ∈ Icc 0 t, Φ u (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ t (g w, w) ∈ X ∧ q = ((g w, w), Φ t (g w, w))}

omit [NormedSpace ℝ Eᵤ] in
/-- The conditions defining the orbit segments through the box with exits in `X`. -/
@[simp]
theorem mem_boxSegmentPairs {ρ₀ : ℝ} {I : Set ℝ} {g : Eᵤ → Eₛ} {X : Set (Eₛ × Eᵤ)}
    {q : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)} :
    q ∈ boxSegmentPairs Φ r ρ₀ I g X ↔ ∃ t ∈ I, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ u ∈ Icc 0 t, Φ u (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        Φ t (g w, w) ∈ X ∧ q = ((g w, w), Φ t (g w, w)) :=
  Iff.rfl

omit [NormedSpace ℝ Eᵤ] in
/-- The orbit segments through the box are monotone in the set of transit times and in the set of
exits. -/
theorem boxSegmentPairs_mono {ρ₀ : ℝ} {I J : Set ℝ} (hIJ : I ⊆ J) (g : Eᵤ → Eₛ)
    {X Y : Set (Eₛ × Eᵤ)} (hXY : X ⊆ Y) :
    boxSegmentPairs Φ r ρ₀ I g X ⊆ boxSegmentPairs Φ r ρ₀ J g Y :=
  fun _ ⟨t, ht, w, hw, hseg, hX, hq⟩ ↦ ⟨t, hIJ ht, w, hw, hseg, hXY hX, hq⟩

omit [NormedSpace ℝ Eᵤ] in
/-- The one-box glued pairs with transit time in `I`: the pairs of a point `(g w, w)` of the
entrance disc, `w` in the ball of radius `ρ₀` of `Eᵤ`, and a point `(z, h z)` of the exit disc,
`z` in the ball of radius `ρ₀'` of `Eₛ`, such that for some `t ∈ I` the orbit segment of
`(g w, w)` over `[0, t]` lies in the box `‖x‖, ‖y‖ ≤ r` and `Φ t (g w, w) = (z, h z)`. These
are the orbit segments `SymplecticGeometry.boxSegmentPairs` with exits on the graph of `h` over
the ball of radius `ρ₀'` (`SymplecticGeometry.boxGluingPairs_eq_boxSegmentPairs`).

For `t < 0` the condition on the orbit segment is empty and puts no condition on `Φ t`; the results
about these pairs take `I ⊆ Ici 0`. -/
def boxGluingPairs (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r ρ₀ ρ₀' : ℝ) (I : Set ℝ) (g : Eᵤ → Eₛ)
    (h : Eₛ → Eᵤ) : Set ((Eₛ × Eᵤ) × (Eₛ × Eᵤ)) :=
  {q | ∃ t ∈ I, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
    (∀ u ∈ Icc 0 t, Φ u (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ t (g w, w) = (z, h z) ∧ q = ((g w, w), (z, h z))}

omit [NormedSpace ℝ Eᵤ] in
/-- The conditions defining the one-box glued pairs. -/
@[simp]
theorem mem_boxGluingPairs {ρ₀ ρ₀' : ℝ} {I : Set ℝ} {g : Eᵤ → Eₛ} {h : Eₛ → Eᵤ}
    {q : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)} :
    q ∈ boxGluingPairs Φ r ρ₀ ρ₀' I g h ↔ ∃ t ∈ I, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ u ∈ Icc 0 t, Φ u (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ t (g w, w) = (z, h z) ∧ q = ((g w, w), (z, h z)) :=
  Iff.rfl

omit [NormedSpace ℝ Eᵤ] in
/-- The one-box glued pairs are the orbit segments through the box whose exit lies on the graph
of `h` over the ball of radius `ρ₀'`. -/
theorem boxGluingPairs_eq_boxSegmentPairs (ρ₀ ρ₀' : ℝ) (I : Set ℝ) (g : Eᵤ → Eₛ)
    (h : Eₛ → Eᵤ) :
    boxGluingPairs Φ r ρ₀ ρ₀' I g h =
      boxSegmentPairs Φ r ρ₀ I g ((closedBall 0 ρ₀').graphOn h) := by
  ext q
  rw [mem_boxGluingPairs, mem_boxSegmentPairs]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨z, hz, he, rfl⟩
    exact ⟨he ▸ mem_graphOn.2 ⟨hz, rfl⟩, by rw [he]⟩
  · rintro ⟨hX, rfl⟩
    obtain ⟨hz, hh⟩ := mem_graphOn.1 hX
    have he : Φ t (g w, w) = ((Φ t (g w, w)).1, h (Φ t (g w, w)).1) := Prod.ext rfl hh.symm
    exact ⟨_, hz, he, by rw [← he]⟩

omit [NormedSpace ℝ Eᵤ] in
/-- The exit point of a glued pair with transit time in `I` is an exit of the entrance disc for
some transit time in `I`. -/
theorem exists_snd_mem_boxExits_of_mem_boxGluingPairs {ρ₀ ρ₀' : ℝ} {I : Set ℝ} {g : Eᵤ → Eₛ}
    {h : Eₛ → Eᵤ} {q : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)} (hq : q ∈ boxGluingPairs Φ r ρ₀ ρ₀' I g h) :
    ∃ t ∈ I, q.2 ∈ boxExits Φ r ρ₀ t g := by
  obtain ⟨t, ht, w, hw, hseg, z, -, heq, rfl⟩ := mem_boxGluingPairs.1 hq
  exact ⟨t, ht, mem_boxExits.2 ⟨w, hw, hseg, heq⟩⟩

omit [NormedSpace ℝ Eᵤ] in
/-- The glued pairs with transit time in `I` are among those with transit time in `J ⊇ I`. -/
theorem boxGluingPairs_mono {ρ₀ ρ₀' : ℝ} {I J : Set ℝ} (hIJ : I ⊆ J) (g : Eᵤ → Eₛ)
    (h : Eₛ → Eᵤ) : boxGluingPairs Φ r ρ₀ ρ₀' I g h ⊆ boxGluingPairs Φ r ρ₀ ρ₀' J g h :=
  fun _ ⟨t, ht, hrest⟩ ↦ ⟨t, hIJ ht, hrest⟩

/-- **A glued pair is not a broken pair.** Let `Φ` be a semiflow on the box whose time-`v` maps,
`0 < v ≤ 1`, satisfy `SymplecticGeometry.FlowConeEstimates`, and suppose that the exit disc misses
the fixed point: `h 0 ≠ 0`. Then no glued pair of transit time `t ≥ 0` enters on the stable axis
and exits on the unstable axis. -/
theorem ne_of_mem_boxGluingPairs (hΦ : IsBoxSemiflow Φ r) {S : ℝ≥0}
    (hΦs : FlowConeEstimates Φ r S) {ρ₀ ρ₀' : ℝ} (hρ₀r : ρ₀ ≤ r) {I : Set ℝ} (hI : I ⊆ Ici 0)
    {g : Eᵤ → Eₛ} {h : Eₛ → Eᵤ} (hgr : MapsTo g (closedBall 0 ρ₀) (closedBall 0 r))
    (hh0 : h 0 ≠ 0) {q : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)} (hq : q ∈ boxGluingPairs Φ r ρ₀ ρ₀' I g h)
    (x : Eₛ) (y : Eᵤ) : q ≠ ((x, 0), (0, y)) := by
  rintro rfl
  obtain ⟨t, ht, w, hw, hseg, z, hz, heq, hq⟩ := hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨⟨-, rfl⟩, rfl, -⟩ := hq
  -- The entrance point `(g 0, 0)` lies on the stable axis, so the exit point `(0, h 0)` does.
  have hax := snd_flow_eq_zero_of_forall_flow_mem hΦ hΦs.snd_apply_eq_zero
    ⟨hgr hw, closedBall_subset_closedBall hρ₀r hw⟩ rfl (hI ht) hseg
  rw [heq] at hax
  exact hh0 hax

/-- **A glued pair has one transit time.** Let `Φ` be a semiflow on the box whose time-one map
satisfies the box estimates with `k < 1 < m` and `m + ε ≤ ‖B⁻¹‖⁻¹`, and suppose that the exit disc
misses the fixed point: `h 0 ≠ 0`. If a pair is glued both with transit time `t ≥ 0` and with
transit time `t' ≥ 0`, then `t = t'`. -/
theorem eq_of_mem_boxGluingPairs_singleton [CompleteSpace Eᵤ] (hΦ : IsBoxSemiflow Φ r)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) {ρ₀ ρ₀' : ℝ} (hρ₀r : ρ₀ ≤ r)
    {g : Eᵤ → Eₛ} {h : Eₛ → Eᵤ} (hgr : MapsTo g (closedBall 0 ρ₀) (closedBall 0 r))
    (hh0 : h 0 ≠ 0) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') {q : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)}
    (hq : q ∈ boxGluingPairs Φ r ρ₀ ρ₀' {t} g h) (hq' : q ∈ boxGluingPairs Φ r ρ₀ ρ₀' {t'} g h) :
    t = t' := by
  obtain ⟨t₀, ht₀, w, hw, hseg, z, hz, heq, rfl⟩ := hq
  obtain ⟨t₀', ht₀', w', -, hseg', z', -, heq', hq'⟩ := hq'
  rw [mem_singleton_iff.1 ht₀] at hseg heq
  rw [mem_singleton_iff.1 ht₀'] at hseg' heq'
  simp only [Prod.mk.injEq] at hq'
  obtain ⟨⟨-, rfl⟩, rfl, -⟩ := hq'
  have hx := (⟨hgr hw, closedBall_subset_closedBall hρ₀r hw⟩ :
    (g w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
  -- Otherwise the common exit point `(z, h z)` would be the fixed point, so `h 0 = 0`.
  have hne : Φ t (g w, w) ≠ 0 := by
    rw [heq]
    intro h0
    obtain ⟨rfl, h0⟩ := Prod.mk.injEq _ _ _ _ ▸ h0
    exact hh0 h0
  rcases lt_trichotomy t t' with hlt | rfl | hlt
  · exact absurd (flow_eq_zero_of_flow_eq_flow hΦ hΦ₁ hk hm hmε hx ht hlt hseg'
      (heq.trans heq'.symm)) hne
  · rfl
  · exact absurd ((heq.trans heq'.symm) ▸ flow_eq_zero_of_flow_eq_flow hΦ hΦ₁ hk hm hmε hx ht'
      hlt hseg (heq'.trans heq.symm)) hne

/-- The continuous parametrization of the one-box gluing
(`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`), for every threshold
`T ≥ T₀`: its image of `[0, e ^ (-T)] × A` is the
closure of the glued pairs of transit time at least `T`, which consists of these pairs and the
broken pairs. -/
private theorem exists_image_eq_closure_biUnion_boxGluingPairs [FiniteDimensional ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {S' : ℝ≥0} (hSS' : S * S' < 1) {ρ₀' : ℝ}
    (hρ₀' : 0 < ρ₀') {P : Type*} [TopologicalSpace P] {A : Set P} {g : P → Eᵤ → Eₛ}
    {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hhr : ∀ p ∈ A, MapsTo (h p) (closedBall 0 ρ₀') (closedBall 0 r))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A) (hA : IsCompact A) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, 0 ≤ T ∧ ∃ F : ℝ × P → (Eₛ × Eᵤ) × (Eₛ × Eᵤ),
      ContinuousOn F (Icc 0 (Real.exp (-T)) ×ˢ A) ∧
      F '' (Icc 0 (Real.exp (-T)) ×ˢ A) =
        closure (⋃ p ∈ A, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T) (g p) (h p)) ∧
      F '' (Icc 0 (Real.exp (-T)) ×ˢ A) =
        (⋃ p ∈ A, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T) (g p) (h p)) ∪
          (fun p ↦ ((g p 0, 0), (0, h p 0))) '' A ∧
      (∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A,
        F (τ, p) ∈ boxGluingPairs Φ r ρ₀ ρ₀' {-Real.log τ} (g p) (h p)) ∧
      ∀ p ∈ A, F (0, p) = ((g p 0, 0), (0, h p 0)) := by
  obtain ⟨T₀, hT₀, F, hFc, hFs, hF0⟩ := exists_continuousOn_flow_mem_box_and_flow_mem_graph hΦ
    hΦc hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hSS' hρ₀' hg hgr hh hhr hgc hhc
  refine ⟨T₀, fun T hT ↦ ⟨hT₀.trans hT, F, ?_⟩⟩
  have hTT : Real.exp (-T) ≤ Real.exp (-T₀) := Real.exp_le_exp.2 (neg_le_neg hT)
  have hc : ContinuousOn F (Icc 0 (Real.exp (-T)) ×ˢ A) :=
    hFc.mono (prod_mono (Icc_subset_Icc_right hTT) le_rfl)
  have hs : ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A,
      F (τ, p) ∈ boxGluingPairs Φ r ρ₀ ρ₀' {-Real.log τ} (g p) (h p) := fun τ hτ p hp ↦ by
    obtain ⟨w, hw, hseg, z, hz, heq, hF⟩ := hFs τ ⟨hτ.1, hτ.2.trans hTT⟩ p hp
    exact ⟨_, rfl, w, hw, hseg, z, hz, heq, hF⟩
  -- The image of `(0, e ^ (-T)] × A` is the set of glued pairs, by uniqueness of the gluing.
  have himage : F '' (Ioc 0 (Real.exp (-T)) ×ˢ A) =
      ⋃ p ∈ A, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T) (g p) (h p) := by
    ext q
    constructor
    · rintro ⟨⟨τ, p⟩, ⟨hτ, hp⟩, rfl⟩
      exact mem_biUnion hp (boxGluingPairs_mono (singleton_subset_iff.2
        (le_neg.2 ((Real.log_le_iff_le_exp hτ.1).2 hτ.2))) _ _ (hs τ hτ p hp))
    · intro hq
      obtain ⟨p, hp, t, ht, w, hw, hseg, z, hz, heq, rfl⟩ := mem_iUnion₂.1 hq
      have hτ : Real.exp (-t) ∈ Ioc 0 (Real.exp (-T)) :=
        ⟨Real.exp_pos _, Real.exp_le_exp.2 (neg_le_neg ht)⟩
      obtain ⟨_, rfl, w', hw', hseg', z', hz', heq', hF⟩ := hs _ hτ p hp
      rw [Real.log_exp, neg_neg] at hseg' heq'
      obtain rfl := eq_of_flow_eq_of_flow_eq hΦ hΦs.flowConeEstimates hSS'
        (closedBall_subset_closedBall hρ₀r) (hg p hp) (hgr p hp) (hh p hp)
        ((hT₀.trans hT).trans ht) hw' hw hseg' hseg hz' hz heq' heq
      obtain rfl : z' = z := congrArg Prod.fst (heq'.symm.trans heq)
      exact ⟨(Real.exp (-t), p), ⟨hτ, hp⟩, hF⟩
  have hsub : Ioc 0 (Real.exp (-T)) ×ˢ A ⊆ Icc 0 (Real.exp (-T)) ×ˢ A :=
    prod_mono Ioc_subset_Icc_self le_rfl
  have hcl : F '' (Icc 0 (Real.exp (-T)) ×ˢ A) =
      closure (⋃ p ∈ A, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T) (g p) (h p)) := by
    rw [← himage]
    refine subset_antisymm ?_ (closure_minimal (image_mono hsub)
      ((isCompact_Icc.prod hA).image_of_continuousOn hc).isClosed)
    -- Every point of `[0, e ^ (-T)] × A` is a limit of points of `(0, e ^ (-T)] × A`.
    rintro _ ⟨x, hx, rfl⟩
    refine ((hc x hx).mono hsub).mem_closure_image ?_
    rw [closure_prod_eq, closure_Ioc (Real.exp_pos _).ne]
    exact ⟨hx.1, subset_closure hx.2⟩
  refine ⟨hc, hcl, ?_, hs, hF0⟩
  rw [← insert_left_Ioc (Real.exp_pos _).le, insert_prod, image_union, image_image,
    union_comm, ← himage]
  exact congrArg _ (image_congr fun p hp ↦ hF0 p hp)

/-- **The closure of the one-box glued pairs of a family of discs.** Under the hypotheses of
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`, for a compact set `A`
of parameters, there is `T₀` such that for every `T ≥ T₀`, the closure of the glued pairs of
transit time at least `T` of all members `p ∈ A` of the family consists of these pairs and the
broken pairs `((g p 0, 0), (0, h p 0))`, `p ∈ A`.

This is the form of Tau Ceti's `TauCeti.closure_biUnion_splitGluingPairs` for a flow that is not
linear, with the transit time `t ≥ T` in place of the gluing parameter `e ^ (-t)`. -/
theorem closure_biUnion_boxGluingPairs [FiniteDimensional ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {S' : ℝ≥0} (hSS' : S * S' < 1) {ρ₀' : ℝ}
    (hρ₀' : 0 < ρ₀') {P : Type*} [TopologicalSpace P] {A : Set P} {g : P → Eᵤ → Eₛ}
    {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hhr : ∀ p ∈ A, MapsTo (h p) (closedBall 0 ρ₀') (closedBall 0 r))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A) (hA : IsCompact A) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      closure (⋃ p ∈ A, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T) (g p) (h p)) =
        (⋃ p ∈ A, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T) (g p) (h p)) ∪
          (fun p ↦ ((g p 0, 0), (0, h p 0))) '' A := by
  obtain ⟨T₀, hT₀⟩ := exists_image_eq_closure_biUnion_boxGluingPairs hΦ hΦc hΦs hΦ₁ hk hm hmS hS
    hρ₀ hρ₀r hSS' hρ₀' hg hgr hh hhr hgc hhc hA
  refine ⟨T₀, fun T hT ↦ ?_⟩
  obtain ⟨-, F, -, hcl, hun, -⟩ := hT₀ T hT
  rw [← hcl, hun]

/-- **The chart of the one-box gluing of a family of discs by `[0, e ^ (-T)] × A`.** Under the
hypotheses of `SymplecticGeometry.closure_biUnion_boxGluingPairs`, suppose that any two distinct
members of the family have disjoint entrance discs or disjoint exit discs, and that no exit disc
passes through the fixed point: `h p 0 ≠ 0`. Then there is `T₀` such that for every `T ≥ T₀`, the
closure of the glued pairs of transit time at least `T` of all members `p ∈ A` is homeomorphic to
`[0, e ^ (-T)] × A`, by a homeomorphism that sends `(τ, p)`, `τ > 0`, to a glued pair of `p` of
transit time `-log τ`, and `(0, p)` to the broken pair `((g p 0, 0), (0, h p 0))`.

This is the form of Tau Ceti's `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs` for a
flow that is not linear, with `e ^ (-t)` in place of its gluing parameter, and its proof follows
that one. Unlike Tau Ceti's theorem, it does not give the inverse by a formula, and it needs the
exit discs to miss the fixed point: if `g p 0 = 0 = h p 0`, the pair `(0, 0)` is glued for every
transit time. -/
theorem exists_homeomorph_closure_biUnion_boxGluingPairs [FiniteDimensional ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {S' : ℝ≥0} (hSS' : S * S' < 1) {ρ₀' : ℝ}
    (hρ₀' : 0 < ρ₀') {P : Type*} [TopologicalSpace P] {A : Set P} {g : P → Eᵤ → Eₛ}
    {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hhr : ∀ p ∈ A, MapsTo (h p) (closedBall 0 ρ₀') (closedBall 0 r))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A) (hA : IsCompact A)
    (hinj : ∀ p ∈ A, ∀ p' ∈ A, ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ∀ z ∈ closedBall (0 : Eₛ) ρ₀',
      g p w = g p' w → h p z = h p' z → p = p')
    (hh0 : ∀ p ∈ A, h p 0 ≠ 0) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ e : (Icc 0 (Real.exp (-T)) ×ˢ A : Set (ℝ × P)) ≃ₜ
        closure (⋃ p ∈ A, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T) (g p) (h p)),
      (∀ q : (Icc 0 (Real.exp (-T)) ×ˢ A : Set (ℝ × P)), 0 < (q : ℝ × P).1 →
        (e q).val ∈ boxGluingPairs Φ r ρ₀ ρ₀' {-Real.log (q : ℝ × P).1} (g (q : ℝ × P).2)
          (h (q : ℝ × P).2)) ∧
      ∀ p (hp : p ∈ A), (e ⟨(0, p), left_mem_Icc.2 (Real.exp_pos _).le, hp⟩).val =
        ((g p 0, 0), (0, h p 0)) := by
  obtain ⟨T₀, hT₀⟩ := exists_image_eq_closure_biUnion_boxGluingPairs hΦ hΦc hΦs hΦ₁ hk hm hmS hS
    hρ₀ hρ₀r hSS' hρ₀' hg hgr hh hhr hgc hhc hA
  refine ⟨T₀, fun T hT ↦ ?_⟩
  obtain ⟨hT0, F, hF, hcl, -, hs, hF0⟩ := hT₀ T hT
  set K := closure (⋃ p ∈ A, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T) (g p) (h p))
  set D := (Icc 0 (Real.exp (-T)) ×ˢ A : Set (ℝ × P))
  have hw0 : (0 : Eᵤ) ∈ closedBall 0 ρ₀ := mem_closedBall_self hρ₀.le
  have hz0 : (0 : Eₛ) ∈ closedBall 0 ρ₀' := mem_closedBall_self hρ₀'.le
  have hlog : ∀ τ ∈ Ioc 0 (Real.exp (-T)), 0 ≤ -Real.log τ := fun τ hτ ↦
    hT0.trans (le_neg.2 ((Real.log_le_iff_le_exp hτ.1).2 hτ.2))
  have hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ := add_le_of_add_mul_one_add_le hmS
  -- Two glued pairs that are equal come from the same parameter, by `hinj`, and then from the
  -- same transit time.
  have hgg : ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ τ' ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A, ∀ p' ∈ A,
      F (τ, p) = F (τ', p') → (τ, p) = (τ', p') := by
    intro τ hτ τ' hτ' p hp p' hp' hFq
    obtain ⟨_, rfl, w, hw, -, z, hz, -, hFτ⟩ := hs τ hτ p hp
    obtain ⟨_, rfl, w', -, -, z', -, -, hFτ'⟩ := hs τ' hτ' p' hp'
    have hFq' := hFq
    rw [hFτ, hFτ'] at hFq'
    simp only [Prod.mk.injEq] at hFq'
    obtain ⟨⟨hgw, rfl⟩, rfl, hhz⟩ := hFq'
    have hpp := hinj p hp p' hp' w hw z hz hgw hhz
    subst hpp
    have ht := eq_of_mem_boxGluingPairs_singleton hΦ hΦ₁.toBoxEstimates hk hm hmε hρ₀r (hgr p hp)
      (hh0 p hp) (hlog τ hτ) (hlog τ' hτ') (hs τ hτ p hp) (hFq ▸ hs τ' hτ' p hp)
    rw [Real.log_injOn_pos hτ.1 hτ'.1 (neg_inj.1 ht)]
  let f : D → K := fun q ↦ ⟨F q, hcl ▸ mem_image_of_mem F q.property⟩
  have hf : Continuous f := hF.domRestrict.codRestrict _
  have hfinj : Injective f := by
    rintro ⟨⟨τ, p⟩, hτ, hp⟩ ⟨⟨τ', p'⟩, hτ', hp'⟩ hqq'
    have hFq : F (τ, p) = F (τ', p') := congrArg Subtype.val hqq'
    refine Subtype.ext ?_
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0 <;> rcases eq_or_lt_of_le hτ'.1 with rfl | hτ0'
    · rw [hF0 p hp, hF0 p' hp'] at hFq
      simp only [Prod.mk.injEq] at hFq
      obtain rfl := hinj p hp p' hp' 0 hw0 0 hz0 hFq.1.1 hFq.2.2
      rfl
    · exact absurd (hFq.symm.trans (hF0 p hp)) (ne_of_mem_boxGluingPairs hΦ
        hΦs.flowConeEstimates hρ₀r (singleton_subset_iff.2 (hlog τ' ⟨hτ0', hτ'.2⟩)) (hgr p' hp')
        (hh0 p' hp') (hs τ' ⟨hτ0', hτ'.2⟩ p' hp') _ _)
    · exact absurd (hFq.trans (hF0 p' hp')) (ne_of_mem_boxGluingPairs hΦ
        hΦs.flowConeEstimates hρ₀r (singleton_subset_iff.2 (hlog τ ⟨hτ0, hτ.2⟩)) (hgr p hp)
        (hh0 p hp) (hs τ ⟨hτ0, hτ.2⟩ p hp) _ _)
    · exact hgg τ ⟨hτ0, hτ.2⟩ τ' ⟨hτ0', hτ'.2⟩ p hp p' hp' hFq
  have hfsurj : Surjective f := by
    rintro ⟨x, hx⟩
    rw [← hcl] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨⟨q, hq⟩, rfl⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_Icc.prod hA)
  -- `f` is a continuous bijection, its domain is compact and its target is Hausdorff.
  let e := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfinj, hfsurj⟩)
  -- Both `homeoOfEquivCompactToT2` and `Equiv.ofBijective` keep `f` as the forward map.
  have he (q : D) : (e q).val = F q := rfl
  refine ⟨e, fun q hq ↦ ?_, fun p hp ↦ (he _).trans (hF0 p hp)⟩
  rw [he]
  exact hs _ ⟨hq, q.property.1.2⟩ _ q.property.2

end SymplecticGeometry

end
