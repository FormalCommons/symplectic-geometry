/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import SymplecticGeometry.Analysis.Normed.Operator.LipschitzFamily
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.SpecialFunctions.Log.ContinuousOn

/-!
# The exits of a box as a continuous family of Lipschitz graphs

Let `Φ` be a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` with the hypotheses of the
continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, and let `γ p`,
for `p` in a set `Q` of a topological space, be entrance discs: `S`-Lipschitz maps over the ball of
radius `ρ₀` of `Eᵤ`, continuous in `p`. For a transit time `t`, the exits of the disc of `p` are the
points `Φ t (γ p w, w)` whose orbit segment over `[0, t]` stays in the box. This file shows that,
written with `τ = e ^ (-t)`, these exits form the graph `{(h p τ z, z)}` of a map `h p τ` over the
ball of radius `r` of `Eᵤ`, that `h p 0 = 0` describes the unstable factor at `t = ∞`, that the
Lipschitz constant and the sup norm of `h p τ` tend to zero with `τ`, uniformly in `p`, and that
`h p τ z` depends continuously on `(τ, p, z)`, at `τ = 0` included.

In the nonlinear case this replaces the explicit exit map `(r, w) ↦ (r • g (r • w), w)` of the
linear box of Tau Ceti's `Analysis/Calculus/Morse/Gluing/Corner.lean`, whose strict derivative
`TauCeti.hasStrictFDerivAt_toLp_smul_smul` gives the control used there: here Lipschitz bounds take
the place of that derivative.

## Main results

* `SymplecticGeometry.image_closedBall_eq_boxExits`: a map whose graph over the ball of `Eᵤ`
  consists of exits of an entrance disc has all exits of that disc on its graph.
* `SymplecticGeometry.exists_forall_lipschitzOnWith_of_image_closedBall_eq`: for long transit
  times, a map whose graph over the ball is the set of exits of an entrance disc is `δ`-Lipschitz
  with sup norm at most `δ`, uniformly in the disc.
* `SymplecticGeometry.eventuallyFlatOn_of_image_closedBall_eq`: maps `h p τ` with `h p 0 = 0`
  whose graphs are the sets of exits of a family of entrance discs at the transit times `-log τ`,
  `0 < τ ≤ e ^ (-T)`, become flat as `τ → 0⁺` (`SymplecticGeometry.EventuallyFlatOn`): for every
  `δ > 0` they are `δ`-Lipschitz with sup norm at most `δ` for all `τ ≥ 0` near `0`, uniformly in
  the disc.
* `SymplecticGeometry.norm_sub_le_of_image_closedBall_eq`: if the time-`h` maps move a point
  `(x, y)` of the box by `O(h)` in `Eᵤ` and by `O(h ‖x‖)` in `Eₛ`, a `δ`-flat graph of exits moves
  by at most `2 * K * δ * h` when the transit time grows by `h ≤ 1`.
* `SymplecticGeometry.exists_forall_norm_sub_le_mul_of_image_closedBall_eq`: if the time-`h` maps
  move a point `(x, y)` of the box by `O(h)` in `Eᵤ` and by `O(h ‖x‖)` in `Eₛ`, then for long
  transit times the graph of exits moves by at most `η * h` when the transit time grows by `h ≤ 1`.
* `SymplecticGeometry.IsBoxExitGraphs`: maps `h p τ`, for `p` in a set of members, that are flat
  near `τ = 0` uniformly in `p`, jointly continuous in `(τ, p, z)`, and whose graphs are the sets
  of exits of a family of entrance discs.
* `SymplecticGeometry.IsBoxExitGraphs.mapsTo_closedBall`: for `T ≥ 0`, exit graphs map the ball
  of radius `r` of `Eᵤ` into the ball of radius `r` of `Eₛ`.
* `SymplecticGeometry.IsBoxExitGraphs.exists_flow_eq`,
  `SymplecticGeometry.IsBoxExitGraphs.exists_flow_eq_of_mul_exp`: the flow for time `t` carries
  the exit graph at the parameter `τ` to the one at `τ * e ^ (-t)`, forward along orbit segments
  that stay in the box, and backward from every point of the graph.
* `SymplecticGeometry.exists_continuousOn_pairs_and_graph_eq_exits`: the orbit segments from a
  continuous family of entrance discs to a free exit point, as pairs of points chosen continuously
  in the transit time, the disc and the exit coordinate, with the broken pairs at `τ = 0`. Their
  exit coordinates `h p τ` vanish at `τ = 0` and are exit graphs of the box
  (`SymplecticGeometry.IsBoxExitGraphs`).
* `SymplecticGeometry.snd_eq_of_mem_boxGluingPairs_of_image_closedBall_eq`: the exit point of a
  glued pair of transit time `t` lies on any graph over the ball of `Eᵤ` that is the set of exits of
  the entrance disc at that transit time.

## Implementation notes

The graph is found with the one-box gluing of
`SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear`: the exit of
the disc of `p` over a point `z` of `Eᵤ` is the gluing of the entrance disc `γ p` with the exit
disc `{(x, z)}`, the graph of a constant map over `Eₛ`, which is `0`-Lipschitz. So
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`, applied to the family of
these pairs of discs indexed by `(p, z)`, gives the pairs of
`SymplecticGeometry.exists_continuousOn_pairs_and_graph_eq_exits`, continuous in `(τ, p, z)`, whose
exit coordinate is `0` at `τ = 0`; the same theorem reads `h` off them.
That no other exit lies over `z` is `SymplecticGeometry.eq_of_flow_eq_of_flow_eq`, applied to the
same constant exit disc. The Lipschitz bound comes from the λ-lemma
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, whose graph is then the graph of
`h p τ`; that step uses only `h p 0 = 0` and the graph identity, not the pairs, and is
`SymplecticGeometry.eventuallyFlatOn_of_image_closedBall_eq`. For the linear
box, Tau Ceti reads the gluing parameter and the exit direction off an exit point in
`TauCeti.eq_and_eq_of_toLp_smul_smul_eq`; here the transit time is fixed and only the uniqueness of
the exit over a point of `Eᵤ` is needed.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **A graph of exits contains every exit.** Let `Φ` be a semiflow on the box `‖x‖, ‖y‖ ≤ r`
whose time-`s` maps, `0 < s ≤ 1`, satisfy `SymplecticGeometry.FlowConeEstimates` with slope bound
`S`, let `g₀` be an `S`-Lipschitz map on the ball of radius `ρ₀ ≤ r` of `Eᵤ` with values in the
ball of radius `r`, and let `t ≥ 0`. If every point `(h₀ z, z)`, `‖z‖ ≤ r`, is the image under
`Φ t` of a point `(g₀ w, w)`, `‖w‖ ≤ ρ₀`, whose orbit segment over `[0, t]` lies in the box, then
the graph of `h₀` over the ball of radius `r` is exactly the set `boxExits Φ r ρ₀ t g₀` of these
images. -/
theorem image_closedBall_eq_boxExits (hΦ : IsBoxSemiflow Φ r) {S : ℝ≥0}
    (hΦs : FlowConeEstimates Φ r S) {ρ₀ : ℝ} (hρ₀r : ρ₀ ≤ r) {g₀ : Eᵤ → Eₛ}
    (hg₀ : LipschitzOnWith S g₀ (closedBall 0 ρ₀))
    (hg₀r : MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r)) {t : ℝ} (ht : 0 ≤ t) {h₀ : Eᵤ → Eₛ}
    (hexit : ∀ z ∈ closedBall (0 : Eᵤ) r, (h₀ z, z) ∈ boxExits Φ r ρ₀ t g₀) :
    (fun z ↦ (h₀ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ t g₀ := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hexit z hz
  · intro hx
    obtain ⟨w, hw, hseg, rfl⟩ := mem_boxExits.1 hx
    set z := (Φ t (g₀ w, w)).2
    have hz : z ∈ closedBall (0 : Eᵤ) r := (boxExits_subset ht g₀ hx).2
    obtain ⟨w', hw', hseg', heq'⟩ := mem_boxExits.1 (hexit z hz)
    refine ⟨z, hz, ?_⟩
    dsimp only
    -- Both exits lie on the exit disc `{(x, z)}`, the graph of a constant map.
    rw [← heq', eq_of_flow_eq_of_flow_eq hΦ hΦs (S' := 0) (by simp)
      (closedBall_subset_closedBall hρ₀r) hg₀ hg₀r (D' := univ) (h₀ := fun _ ↦ z)
      (LipschitzWith.const' _).lipschitzOnWith ht hw' hw hseg' hseg (mem_univ _) (mem_univ _)
      (by rw [heq']) rfl]

/-- **Graphs of exits are flat after a long transit.** Under the hypotheses of the
continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, for every
`δ > 0` there is `T` such that for every `S`-Lipschitz entrance disc `g₀` over the ball of radius
`ρ₀` with values in the ball of radius `r`, and every `t ≥ T`, a map `h₀` whose graph over the ball
of radius `r` is the set of points `Φ t (g₀ w, w)`, `‖w‖ ≤ ρ₀`, with orbit segment over `[0, t]` in
the box, is `δ`-Lipschitz with sup norm at most `δ` on that ball. -/
theorem exists_forall_lipschitzOnWith_of_image_closedBall_eq [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    {S : ℝ≥0} (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ t ≥ T, ∀ h₀ : Eᵤ → Eₛ,
        (fun z ↦ (h₀ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ t g₀ →
        LipschitzOnWith δ h₀ (closedBall 0 r) ∧ ∀ z ∈ closedBall (0 : Eᵤ) r, ‖h₀ z‖ ≤ δ := by
  obtain ⟨T, hT⟩ := exists_forall_flow_lipschitzOnWith hΦ hcont hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hδ
  refine ⟨T, fun g₀ hg₀ hg₀r t ht h₀ hgraph ↦ ?_⟩
  obtain ⟨g, horb, hlip, hsup⟩ := hT g₀ hg₀ hg₀r t ht
  -- The graph of the λ-lemma lies in the graph of `h₀`, read with the factors swapped.
  have hhg : EqOn h₀ g (closedBall 0 r) := fun z hz ↦ by
    have hmem : (z, g z) ∈ (closedBall 0 r).graphOn h₀ := by
      simpa [← hgraph] using horb z hz
    exact (mem_graphOn.1 hmem).2
  refine ⟨fun x hx y hy ↦ ?_, fun z hz ↦ hhg hz ▸ hsup z hz⟩
  rw [hhg hx, hhg hy]
  exact hlip hx hy

/-- **Families of graphs of exits are flat near `τ = 0`.** Under the hypotheses of the
continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, let `γ p`, for
`p ∈ Q`, be `S`-Lipschitz entrance discs over the ball of radius `ρ₀` with values in the ball of
radius `r`, and let `h p τ : Eᵤ → Eₛ` be maps with `h p 0 = 0` for `p ∈ Q` whose graphs over the
ball of radius `r` are, for `0 < τ ≤ e ^ (-T)` and `p ∈ Q`, the sets of exits of `γ p` at the
transit time `-log τ`. Then the maps `h p τ` become flat on the ball of radius `r` as `τ → 0⁺`,
uniformly in `p ∈ Q` (`SymplecticGeometry.EventuallyFlatOn`): for every `δ > 0` and all `τ ≥ 0`
close enough to `0`, `h p τ` is `δ`-Lipschitz with sup norm at most `δ` there, for every `p ∈ Q`
at once. -/
theorem eventuallyFlatOn_of_image_closedBall_eq [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    {S : ℝ≥0} (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {P : Type*} {Q : Set P} {γ : P → Eᵤ → Eₛ}
    (hγ : ∀ p ∈ Q, LipschitzOnWith S (γ p) (closedBall 0 ρ₀))
    (hγr : ∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 r)) {T : ℝ}
    {h : P → ℝ → Eᵤ → Eₛ} (hh0 : ∀ p ∈ Q, h p 0 = 0)
    (hgraph : ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ Q,
      (fun z ↦ (h p τ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ (-Real.log τ) (γ p)) :
    EventuallyFlatOn (𝓝[≥] 0) Q (fun τ p ↦ h p τ) (closedBall 0 r) := by
  refine eventuallyFlatOn_iff.2 fun δ hδ ↦ ?_
  -- At `τ = 0` the map `h p 0` vanishes; for `τ > 0` its graph over the ball is the set of
  -- exits, which is the graph of a flat map once `τ` is small.
  obtain ⟨Tδ, hTδ⟩ := exists_forall_lipschitzOnWith_of_image_closedBall_eq hΦ hcont hΦs hΦ₁ hk hm
    hmS hS hρ₀ hρ₀r hδ
  filter_upwards [Ico_mem_nhdsGE (Real.exp_pos (-max Tδ T))] with τ hτ p hp
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · rw [hh0 p hp]
    exact ⟨(LipschitzWith.const' 0).lipschitzOnWith.weaken hδ.le, fun _ _ ↦ by simp⟩
  have hτ' : τ ∈ Ioc 0 (Real.exp (-T)) :=
    ⟨hτ0, hτ.2.le.trans (Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _)))⟩
  have hTτ : Tδ ≤ -Real.log τ := Real.le_neg_log_of_le_exp_neg hτ0
    (hτ.2.le.trans (Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))))
  exact hTδ (γ p) (hγ p hp) (hγr p hp) _ hTτ _ (hgraph τ hτ' p hp)

omit [NormedSpace ℝ Eᵤ] in
/-- **A flat graph of exits moves slowly with the transit time.** Let `Φ` be a semiflow on the box
`‖x‖, ‖y‖ ≤ r` whose time-`h` maps, `0 ≤ h ≤ 1`, move a point `(x, y)` of the box by at most
`K * h` in the unstable factor and by at most `K * h * ‖x‖` in the stable factor, let `g₀` map the
ball of radius `ρ₀ ≤ r` of `Eᵤ` into the ball of radius `r`, and let `t ≥ 0` and `0 ≤ h ≤ 1`.
Let `h₀` be `δ`-Lipschitz with sup norm at most `δ` on the ball of radius `r`, and suppose that
the graphs of `h₀` and `h₁` over that ball are the sets of exits of `g₀` at the transit times `t`
and `t + h`. Then `‖h₁ z - h₀ z‖ ≤ 2 * K * δ * h` on that ball. -/
theorem norm_sub_le_of_image_closedBall_eq (hΦ : IsBoxSemiflow Φ r) {ρ₀ : ℝ} (hρ₀r : ρ₀ ≤ r)
    {K : ℝ≥0}
    (hKu : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).2 - p.2‖ ≤ K * h)
    (hKs : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).1 - p.1‖ ≤ K * h * ‖p.1‖)
    {g₀ : Eᵤ → Eₛ} (hg₀r : MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r)) {t : ℝ} (ht : 0 ≤ t)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {δ : ℝ≥0} {h₀ h₁ : Eᵤ → Eₛ}
    (hlip : LipschitzOnWith δ h₀ (closedBall 0 r))
    (hsup : ∀ z ∈ closedBall (0 : Eᵤ) r, ‖h₀ z‖ ≤ δ)
    (hgraph₀ : (fun z ↦ (h₀ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ t g₀)
    (hgraph₁ : (fun z ↦ (h₁ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ (t + h) g₀)
    {z : Eᵤ} (hz : z ∈ closedBall (0 : Eᵤ) r) :
    ‖h₁ z - h₀ z‖ ≤ 2 * K * δ * h := by
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  -- Start from the exit over `z` at time `t + h`, and go back to time `t`.
  have hmem₁ : (h₁ z, z) ∈ (fun z ↦ (h₁ z, z)) '' closedBall 0 r := ⟨z, hz, rfl⟩
  rw [hgraph₁] at hmem₁
  obtain ⟨w, hw, hseg, heq⟩ := mem_boxExits.1 hmem₁
  have hq : Φ t (g₀ w, w) ∈ box := hseg t ⟨ht, le_add_of_nonneg_right hh.1⟩
  have hmem₀ : Φ t (g₀ w, w) ∈ (fun z ↦ (h₀ z, z)) '' closedBall 0 r := by
    rw [hgraph₀, mem_boxExits]
    exact ⟨w, hw, fun u hu ↦ hseg u ⟨hu.1, hu.2.trans (le_add_of_nonneg_right hh.1)⟩, rfl⟩
  obtain ⟨z'', hz'', hq''⟩ := hmem₀
  replace hq'' : (h₀ z'', z'') = Φ t (g₀ w, w) := hq''
  have hx : (g₀ w, w) ∈ box :=
    ⟨hg₀r hw, closedBall_subset_closedBall hρ₀r hw⟩
  -- The time-`h` map carries the exit `(h₀ z'', z'')` at time `t` to `(h₁ z, z)`.
  have hflow : Φ h (h₀ z'', z'') = (h₁ z, z) := by
    rw [hq'', ← heq, add_comm t h, hΦ.map_add h hh.1 t ht _ hx hq]
  have hbox : (h₀ z'', z'') ∈ box := hq'' ▸ hq
  have hu := hKu _ hbox h hh
  have hs := hKs _ hbox h hh
  rw [hflow] at hu hs
  dsimp only at hu hs
  have hsup'' := hsup z'' hz''
  calc ‖h₁ z - h₀ z‖ ≤ ‖h₁ z - h₀ z''‖ + ‖h₀ z'' - h₀ z‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ K * h * δ + δ * (K * h) := by
        have h0 := hh.1
        gcongr
        · exact hs.trans (by gcongr)
        · exact hlip.norm_sub_le_of_le hz'' hz (by rw [norm_sub_rev] at hu; exact hu)
    _ = 2 * K * δ * h := by ring

/-- **Graphs of exits move slowly with the transit time.** Let `Φ` satisfy the hypotheses of
`SymplecticGeometry.exists_forall_lipschitzOnWith_of_image_closedBall_eq`, and suppose that for
`0 ≤ h ≤ 1` the time-`h` map moves a point `(x, y)` of the box by at most `K * h` in the unstable
factor and by at most `K * h * ‖x‖` in the stable factor. Then for every `η > 0` there is `T` such
that for every `S`-Lipschitz entrance disc `g₀` over the ball of radius `ρ₀` with values in the
ball of radius `r`, all `t ≥ T` and `0 ≤ h ≤ 1`, and any maps `h₀`, `h₁` whose graphs over the
ball of radius `r` are the sets of exits of `g₀` at the transit times `t` and `t + h`, we have
`‖h₁ z - h₀ z‖ ≤ η * h` on that ball.

The bound on the stable factor vanishes on the unstable axis `x = 0`; for the linear model
`x' = -x` it is `‖e ^ (-h) • x - x‖ ≤ h * ‖x‖`. -/
theorem exists_forall_norm_sub_le_mul_of_image_closedBall_eq [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    {S : ℝ≥0} (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {K : ℝ≥0}
    (hKu : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).2 - p.2‖ ≤ K * h)
    (hKs : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).1 - p.1‖ ≤ K * h * ‖p.1‖)
    {η : ℝ≥0} (hη : 0 < η) :
    ∃ T : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ t ≥ T, ∀ h ∈ Icc (0 : ℝ) 1,
        ∀ h₀ h₁ : Eᵤ → Eₛ,
        (fun z ↦ (h₀ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ t g₀ →
        (fun z ↦ (h₁ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ (t + h) g₀ →
        ∀ z ∈ closedBall (0 : Eᵤ) r, ‖h₁ z - h₀ z‖ ≤ η * h := by
  -- Graphs of exits are `δ`-flat after a long transit, with `2 * K * δ ≤ η`.
  obtain ⟨δ, hδ, hKδ⟩ := exists_pos_mul_lt hη (2 * K)
  replace hKδ : 2 * K * (δ : ℝ) ≤ η := by exact_mod_cast hKδ.le
  obtain ⟨T, hT⟩ := exists_forall_lipschitzOnWith_of_image_closedBall_eq hΦ hcont hΦs hΦ₁ hk hm
    hmS hS hρ₀ hρ₀r hδ
  refine ⟨max T 0, fun g₀ hg₀ hg₀r t ht h hh h₀ h₁ hgraph₀ hgraph₁ z hz ↦ ?_⟩
  obtain ⟨hlip, hsup⟩ := hT g₀ hg₀ hg₀r t ((le_max_left _ _).trans ht) h₀ hgraph₀
  exact (norm_sub_le_of_image_closedBall_eq hΦ hρ₀r hKu hKs hg₀r
    ((le_max_right _ _).trans ht) hh hlip hsup hgraph₀ hgraph₁ hz).trans
    (mul_le_mul_of_nonneg_right hKδ hh.1)

/-- The maps `h p τ : Eᵤ → Eₛ`, for `p ∈ Q`, are exit graphs of the box `‖x‖, ‖y‖ ≤ r` of `Φ`
for the entrance discs `γ p` over the ball of radius `ρ₀`, for the transit times `t ≥ T`,
written as `τ = e ^ (-t)`:
* they become flat near `τ = 0`, uniformly in `p`: for every `δ > 0` and all `τ ≥ 0` near `0`,
  every `h p τ` with `p ∈ Q` is `δ`-Lipschitz on the ball of radius `r` with norm at most `δ`
  there;
* `(τ, p, z) ↦ h p τ z` is continuous on `([0, e ^ (-T)] × Q) × closedBall 0 r`;
* for `0 < τ ≤ e ^ (-T)` and `p ∈ Q`, the graph `{(h p τ z, z)}` over the ball of radius `r` is
  the set `boxExits Φ r ρ₀ (-log τ) (γ p)` of exits of the disc `γ p` at transit time `-log τ`.
-/
structure IsBoxExitGraphs {P : Type*} [TopologicalSpace P] (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ)
    (r ρ₀ T : ℝ) (γ : P → Eᵤ → Eₛ) (Q : Set P) (h : P → ℝ → Eᵤ → Eₛ) : Prop where
  /-- The maps become flat near `τ = 0`, uniformly over the members. -/
  eventuallyFlatOn : EventuallyFlatOn (𝓝[≥] 0) Q (fun τ p ↦ h p τ) (closedBall 0 r)
  /-- The maps are jointly continuous in the parameter, the member and the point. -/
  continuousOn : ContinuousOn (fun x : (ℝ × P) × Eᵤ ↦ h x.1.2 x.1.1 x.2)
    ((Icc 0 (Real.exp (-T)) ×ˢ Q) ×ˢ closedBall 0 r)
  /-- For `τ > 0`, the graph of each map over the ball is the set of exits at transit time
  `-log τ`. -/
  image_eq : ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ Q,
    (fun z ↦ (h p τ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ (-Real.log τ) (γ p)

omit [NormedSpace ℝ Eᵤ] in
/-- Exit graphs over a set of members are exit graphs over any smaller set of members. -/
theorem IsBoxExitGraphs.mono {P : Type*} [TopologicalSpace P] {ρ₀ T : ℝ} {γ : P → Eᵤ → Eₛ}
    {Q Q' : Set P} {h : P → ℝ → Eᵤ → Eₛ} (hh : IsBoxExitGraphs Φ r ρ₀ T γ Q h) (hQ : Q' ⊆ Q) :
    IsBoxExitGraphs Φ r ρ₀ T γ Q' h where
  eventuallyFlatOn := hh.eventuallyFlatOn.mono hQ subset_rfl
  continuousOn := hh.continuousOn.mono (prod_mono (prod_mono subset_rfl hQ) subset_rfl)
  image_eq τ hτ p hp := hh.image_eq τ hτ p (hQ hp)

omit [NormedSpace ℝ Eᵤ] in
/-- Exit graphs vanish at `τ = 0` on the ball of radius `r`, for every member. -/
theorem IsBoxExitGraphs.apply_zero {P : Type*} [TopologicalSpace P] {ρ₀ T : ℝ} {γ : P → Eᵤ → Eₛ}
    {Q : Set P} {h : P → ℝ → Eᵤ → Eₛ} (hh : IsBoxExitGraphs Φ r ρ₀ T γ Q h) {p : P} (hp : p ∈ Q)
    {z : Eᵤ} (hz : z ∈ closedBall 0 r) : h p 0 z = 0 :=
  hh.eventuallyFlatOn.apply_eq_zero (pure_le_nhdsWithin (mem_Ici.2 le_rfl)) hp hz

omit [NormedSpace ℝ Eᵤ] in
/-- For `0 ≤ τ ≤ e ^ (-T)` with `T ≥ 0`, an exit graph maps the ball of radius `r` of `Eᵤ` into
the ball of radius `r` of `Eₛ`: at `τ = 0` it vanishes there, and for `τ > 0` its graph consists
of exits, which lie in the box. -/
theorem IsBoxExitGraphs.mapsTo_closedBall {P : Type*} [TopologicalSpace P] {ρ₀ T : ℝ}
    {γ : P → Eᵤ → Eₛ} {Q : Set P} {h : P → ℝ → Eᵤ → Eₛ} (hh : IsBoxExitGraphs Φ r ρ₀ T γ Q h)
    (hT : 0 ≤ T) {τ : ℝ} (hτ : τ ∈ Icc 0 (Real.exp (-T))) {p : P} (hp : p ∈ Q) :
    MapsTo (h p τ) (closedBall 0 r) (closedBall 0 r) := by
  intro z hz
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · rw [hh.apply_zero hp hz]
    exact mem_closedBall_self (nonneg_of_mem_closedBall hz)
  · have hmem : (h p τ z, z) ∈ boxExits Φ r ρ₀ (-Real.log τ) (γ p) := by
      rw [← hh.image_eq τ ⟨hτ0, hτ.2⟩ p hp]
      exact mem_image_of_mem _ hz
    have hle : τ ≤ 1 := hτ.2.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 hT))
    exact (boxExits_subset (neg_nonneg.2 (Real.log_nonpos hτ.1 hle)) _ hmem).1

omit [NormedSpace ℝ Eᵤ] in
/-- **Exit graphs are carried forward along the flow.** Let `h` be exit graphs of a semiflow `Φ`
on the box `‖x‖, ‖y‖ ≤ r`, for entrance discs `γ p` over the ball of radius `ρ₀ ≤ r` with values
in the ball of radius `r`, with `T ≥ 0`. Let `p ∈ Q`, `0 < τ ≤ e ^ (-T)`, `t ≥ 0` and `‖z‖ ≤ r`.
If the orbit segment of `(h p τ z, z)` over `[0, t]` lies in the box, then its image under `Φ t`
is the point `(h p τ' z', z')` of the exit graph at the parameter `τ' = τ * e ^ (-t)`, for some
`‖z'‖ ≤ r`: transit time `-log τ` followed by time `t` is transit time `-log τ'`. -/
theorem IsBoxExitGraphs.exists_flow_eq {P : Type*} [TopologicalSpace P] {ρ₀ T : ℝ}
    {γ : P → Eᵤ → Eₛ} {Q : Set P} {h : P → ℝ → Eᵤ → Eₛ} (hh : IsBoxExitGraphs Φ r ρ₀ T γ Q h)
    (hΦ : IsBoxSemiflow Φ r) (hρ₀r : ρ₀ ≤ r)
    (hγr : ∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 r)) (hT : 0 ≤ T) {p : P}
    (hp : p ∈ Q) {τ : ℝ} (hτ : τ ∈ Ioc 0 (Real.exp (-T))) {t : ℝ} (ht : 0 ≤ t) {z : Eᵤ}
    (hz : z ∈ closedBall 0 r)
    (hseg : ∀ u ∈ Icc 0 t, Φ u (h p τ z, z) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ∃ z' ∈ closedBall (0 : Eᵤ) r, Φ t (h p τ z, z) = (h p (τ * Real.exp (-t)) z', z') := by
  have ht₀ : 0 ≤ -Real.log τ := neg_nonneg.2 (Real.log_nonpos hτ.1.le
    (hτ.2.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 hT))))
  have hmem : (h p τ z, z) ∈ boxExits Φ r ρ₀ (-Real.log τ) (γ p) := by
    rw [← hh.image_eq τ hτ p hp]
    exact mem_image_of_mem _ hz
  obtain ⟨w, hw, hseg₀, hx⟩ := mem_boxExits.1 hmem
  have hy : (γ p w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨hγr p hp hw, closedBall_subset_closedBall hρ₀r hw⟩
  have hy₀ := hseg₀ _ ⟨ht₀, le_rfl⟩
  have hτ' : τ * Real.exp (-t) ∈ Ioc 0 (Real.exp (-T)) :=
    ⟨mul_pos hτ.1 (Real.exp_pos _), (mul_le_of_le_one_right hτ.1.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans hτ.2⟩
  have hlog : -Real.log (τ * Real.exp (-t)) = t + -Real.log τ := by
    rw [Real.log_mul hτ.1.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  -- The orbit of the entrance point `(γ p w, w)` runs through `(h p τ z, z)` and on for time `t`.
  have hexit : Φ t (h p τ z, z) ∈ boxExits Φ r ρ₀ (-Real.log (τ * Real.exp (-t))) (γ p) := by
    refine mem_boxExits.2 ⟨w, hw, fun u hu ↦ ?_, ?_⟩
    · rw [hlog] at hu
      rcases le_total u (-Real.log τ) with hut | hut
      · exact hseg₀ u ⟨hu.1, hut⟩
      · rw [← sub_add_cancel u (-Real.log τ), hΦ.map_add _ (sub_nonneg.2 hut) _ ht₀ _ hy hy₀, hx]
        exact hseg _ ⟨sub_nonneg.2 hut, by linarith [hu.2]⟩
    · rw [hlog, hΦ.map_add t ht _ ht₀ _ hy hy₀, hx]
  rw [← hh.image_eq _ hτ' p hp] at hexit
  obtain ⟨z', hz', hz'eq⟩ := hexit
  exact ⟨z', hz', hz'eq.symm⟩

omit [NormedSpace ℝ Eᵤ] in
/-- **Exit graphs are carried backward along the flow.** Let `h` be exit graphs of a semiflow `Φ`
on the box `‖x‖, ‖y‖ ≤ r`, for entrance discs `γ p` over the ball of radius `ρ₀ ≤ r` with values
in the ball of radius `r`, with `T ≥ 0`. Let `p ∈ Q`, `τ > 0`, `s ≥ 0` with
`τ * e ^ s ≤ e ^ (-T)`, and `‖z‖ ≤ r`. Then `(h p τ z, z)` is the image under `Φ s` of a point
`(h p τ' z', z')` of the exit graph at the parameter `τ' = τ * e ^ s`, for some `‖z'‖ ≤ r`, whose
orbit segment over `[0, s]` lies in the box. -/
theorem IsBoxExitGraphs.exists_flow_eq_of_mul_exp {P : Type*} [TopologicalSpace P] {ρ₀ T : ℝ}
    {γ : P → Eᵤ → Eₛ} {Q : Set P} {h : P → ℝ → Eᵤ → Eₛ} (hh : IsBoxExitGraphs Φ r ρ₀ T γ Q h)
    (hΦ : IsBoxSemiflow Φ r) (hρ₀r : ρ₀ ≤ r)
    (hγr : ∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 r)) (hT : 0 ≤ T) {p : P}
    (hp : p ∈ Q) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) (hτs : τ * Real.exp s ≤ Real.exp (-T))
    {z : Eᵤ} (hz : z ∈ closedBall 0 r) :
    ∃ z' ∈ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 s, Φ u (h p (τ * Real.exp s) z', z') ∈
        closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ s (h p (τ * Real.exp s) z', z') = (h p τ z, z) := by
  have hτle : τ ≤ τ * Real.exp s := le_mul_of_one_le_right hτ.le (Real.one_le_exp hs)
  have hτ' : τ * Real.exp s ∈ Ioc 0 (Real.exp (-T)) := ⟨hτ.trans_le hτle, hτs⟩
  have ht₀ : 0 ≤ -Real.log (τ * Real.exp s) := neg_nonneg.2 (Real.log_nonpos hτ'.1.le
    (hτs.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 hT))))
  have hlog : s + -Real.log (τ * Real.exp s) = -Real.log τ := by
    rw [Real.log_mul hτ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hmem : (h p τ z, z) ∈ boxExits Φ r ρ₀ (-Real.log τ) (γ p) := by
    rw [← hh.image_eq τ ⟨hτ, hτle.trans hτs⟩ p hp]
    exact mem_image_of_mem _ hz
  obtain ⟨w, hw, hseg₀, hx⟩ := mem_boxExits.1 hmem
  have hy : (γ p w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨hγr p hp hw, closedBall_subset_closedBall hρ₀r hw⟩
  -- The point sought is where the orbit of `(γ p w, w)` is at time `-log τ - s`.
  have hseg' : ∀ u ∈ Icc 0 (-Real.log (τ * Real.exp s)),
      Φ u (γ p w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    fun u hu ↦ hseg₀ u ⟨hu.1, by linarith [hu.2]⟩
  have hy₀ := hseg' _ ⟨ht₀, le_rfl⟩
  have hexit : Φ (-Real.log (τ * Real.exp s)) (γ p w, w) ∈
      boxExits Φ r ρ₀ (-Real.log (τ * Real.exp s)) (γ p) :=
    mem_boxExits.2 ⟨w, hw, hseg', rfl⟩
  rw [← hh.image_eq _ hτ' p hp] at hexit
  obtain ⟨z', hz', hz'eq⟩ := hexit
  dsimp only at hz'eq
  refine ⟨z', hz', fun u hu ↦ ?_, ?_⟩
  · rw [hz'eq, ← hΦ.map_add u hu.1 _ ht₀ _ hy hy₀]
    exact hseg₀ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [hz'eq, ← hΦ.map_add s hs _ ht₀ _ hy hy₀, hlog, hx]

/-- **The pairs of a box with free exit, continuously in the transit time, the entrance disc and
the exit point.** Let `Φ` satisfy the hypotheses of the continuous-time λ-lemma
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, with `Eᵤ` finite-dimensional and
`(t, x) ↦ Φ t x` continuous on `[0, 1] × box`, and let `γ p`, for `p` in a set `Q` of a
topological space, be `S`-Lipschitz maps on the ball of radius `ρ₀` of `Eᵤ` with values in the
ball of radius `r`, continuous in `p` at each point. Then there are `T ≥ 0` and maps
`F : ℝ × P × Eᵤ → (Eₛ × Eᵤ) × (Eₛ × Eᵤ)` and `h p τ : Eᵤ → Eₛ`, with `F` continuous on
`[0, e ^ (-T)] × Q × closedBall 0 r`, such that for `p ∈ Q` and `‖z‖ ≤ r`:

* both points of `F (τ, p, z)` lie in the box, and its second point is `(h p τ z, z)`;
* `F (0, p, z)` is the broken pair `((γ p 0, 0), (0, z))`, and `h p 0 = 0` for every `p`;
* for `0 < τ ≤ e ^ (-T)` and `t = -log τ`, `F (τ, p, z)` is a pair `((γ p w, w), Φ t (γ p w, w))`
  of a point of the entrance disc of `p` whose orbit segment over `[0, t]` lies in the box and of
  its image, and every such pair is `F (τ, p, z)` for some `z` in the ball;
* the maps `h p τ` are exit graphs of the box over `Q` (`SymplecticGeometry.IsBoxExitGraphs`):
  they become flat near `τ = 0` uniformly in `p ∈ Q`, `((τ, p), z) ↦ h p τ z` is continuous on
  `([0, e ^ (-T)] × Q) × closedBall 0 r`, and for `0 < τ ≤ e ^ (-T)` the graph `{(h p τ z, z)}`
  over the ball is the set of exits `boxExits Φ r ρ₀ (-log τ) (γ p)`.

The flatness of the exit graphs is `SymplecticGeometry.eventuallyFlatOn_of_image_closedBall_eq`,
and `SymplecticGeometry.snd_eq_of_mem_boxGluingPairs_of_image_closedBall_eq` puts the exit points
of glued pairs on the graph of `h`. -/
theorem exists_continuousOn_pairs_and_graph_eq_exits [FiniteDimensional ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S : ℝ≥0}
    (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {P : Type*} [TopologicalSpace P] {Q : Set P}
    {γ : P → Eᵤ → Eₛ} (hγ : ∀ p ∈ Q, LipschitzOnWith S (γ p) (closedBall 0 ρ₀))
    (hγr : ∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hγc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ γ p w) Q) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ (F : ℝ × P × Eᵤ → (Eₛ × Eᵤ) × (Eₛ × Eᵤ)) (h : P → ℝ → Eᵤ → Eₛ),
      ContinuousOn F (Icc 0 (Real.exp (-T)) ×ˢ Q ×ˢ closedBall 0 r) ∧
      (∀ q ∈ Icc 0 (Real.exp (-T)) ×ˢ Q ×ˢ closedBall (0 : Eᵤ) r,
        (F q).1 ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
          (F q).2 ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
          (F q).2 = (h q.2.1 q.1 q.2.2, q.2.2)) ∧
      (∀ p ∈ Q, ∀ z ∈ closedBall (0 : Eᵤ) r, F (0, p, z) = ((γ p 0, 0), (0, z))) ∧
      (∀ p, h p 0 = 0) ∧
      (∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ Q, ∀ z ∈ closedBall (0 : Eᵤ) r,
        ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
          (∀ u ∈ Icc 0 (-Real.log τ),
            Φ u (γ p w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
          F (τ, p, z) = ((γ p w, w), Φ (-Real.log τ) (γ p w, w))) ∧
      (∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ Q, ∀ w ∈ closedBall (0 : Eᵤ) ρ₀,
        (∀ u ∈ Icc 0 (-Real.log τ),
          Φ u (γ p w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ∃ z ∈ closedBall (0 : Eᵤ) r,
          F (τ, p, z) = ((γ p w, w), Φ (-Real.log τ) (γ p w, w))) ∧
      IsBoxExitGraphs Φ r ρ₀ T γ Q h := by
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hr : 0 < r := hρ₀.trans_le hρ₀r
  -- The pair over `z` glues `γ p` with the exit disc `{(x, z)}`, indexed by `(p, z)`.
  obtain ⟨T, hT, F, hFc, hF, hF0⟩ := exists_continuousOn_flow_mem_box_and_flow_mem_graph hΦ hΦc
    hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r (S' := 0) (by simp) hr (A := Q ×ˢ closedBall (0 : Eᵤ) r)
    (g := fun q ↦ γ q.1) (h := fun q _ ↦ q.2) (fun q hq ↦ hγ q.1 hq.1)
    (fun q hq ↦ hγr q.1 hq.1) (fun _ _ ↦ LipschitzWith.const' _ |>.lipschitzOnWith)
    (fun q hq _ _ ↦ hq.2) (fun w hw ↦ (hγc w hw).comp continuousOn_fst fun _ hq ↦ hq.1)
    (fun _ _ ↦ continuousOn_snd)
  have hlog : ∀ τ ∈ Ioc 0 (Real.exp (-T)), 0 ≤ -Real.log τ := fun τ hτ ↦
    hT.trans (Real.le_neg_log_of_le_exp_neg hτ.1 hτ.2)
  classical
  let h : P → ℝ → Eᵤ → Eₛ := fun p τ z ↦ if τ = 0 then 0 else (F (τ, (p, z))).2.1
  -- For `τ > 0`, the pair over `z` is an orbit segment from the entrance disc, ending over `z`.
  have hpos : ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ Q, ∀ z ∈ closedBall (0 : Eᵤ) r,
      ∃ w ∈ closedBall (0 : Eᵤ) ρ₀, (∀ u ∈ Icc 0 (-Real.log τ), Φ u (γ p w, w) ∈ box) ∧
        (Φ (-Real.log τ) (γ p w, w)).2 = z ∧
        F (τ, p, z) = ((γ p w, w), Φ (-Real.log τ) (γ p w, w)) := fun τ hτ p hp z hz ↦ by
    obtain ⟨w, hw, hseg, x, -, heq, hFq⟩ := hF τ hτ (p, z) ⟨hp, hz⟩
    exact ⟨w, hw, hseg, by rw [heq], by rw [hFq, heq]⟩
  have hpair : ∀ q ∈ Icc 0 (Real.exp (-T)) ×ˢ Q ×ˢ closedBall (0 : Eᵤ) r,
      (F q).1 ∈ box ∧ (F q).2 ∈ box ∧ (F q).2 = (h q.2.1 q.1 q.2.2, q.2.2) := by
    rintro ⟨τ, p, z⟩ ⟨hτ, hp, hz⟩
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [hF0 (p, z) ⟨hp, hz⟩]
      exact ⟨⟨hγr p hp (mem_closedBall_self hρ₀.le), mem_closedBall_self hr.le⟩,
        ⟨mem_closedBall_self hr.le, hz⟩, by simp [h]⟩
    · obtain ⟨w, hw, hseg, hz', hFq⟩ := hpos τ ⟨hτ0, hτ.2⟩ p hp z hz
      refine ⟨hFq ▸ ⟨hγr p hp hw, closedBall_subset_closedBall hρ₀r hw⟩,
        hFq ▸ hseg _ ⟨hlog τ ⟨hτ0, hτ.2⟩, le_rfl⟩, Prod.ext ?_ ?_⟩
      · simp [h, hτ0.ne']
      · rw [hFq]
        exact hz'
  -- Every orbit segment from the entrance disc is the pair over its exit coordinate, as both
  -- end on the exit disc `{(x, z)}`, the graph of a constant map.
  have hsurj : ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ Q, ∀ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ u ∈ Icc 0 (-Real.log τ), Φ u (γ p w, w) ∈ box) →
      ∃ z ∈ closedBall (0 : Eᵤ) r, F (τ, p, z) = ((γ p w, w), Φ (-Real.log τ) (γ p w, w)) := by
    intro τ hτ p hp w hw hseg
    have hy := hseg _ ⟨hlog τ hτ, le_rfl⟩
    obtain ⟨w', hw', hseg', hz', hFq⟩ := hpos τ hτ p hp _ hy.2
    have hww : w' = w := eq_of_flow_eq_of_flow_eq hΦ hΦs.flowConeEstimates (S' := 0) (by simp)
      (closedBall_subset_closedBall hρ₀r) (hγ p hp) (hγr p hp) (D' := univ)
      (h₀ := fun _ ↦ (Φ (-Real.log τ) (γ p w, w)).2) (LipschitzWith.const' _).lipschitzOnWith
      (hlog τ hτ) hw' hw hseg' hseg (mem_univ _) (mem_univ _) (Prod.ext rfl hz') rfl
    subst hww
    exact ⟨_, hy.2, hFq⟩
  -- `h p τ z` is the first coordinate of the second point of `F (τ, p, z)`.
  have hhc : ContinuousOn (fun q : ℝ × P × Eᵤ ↦ h q.2.1 q.1 q.2.2)
      (Icc 0 (Real.exp (-T)) ×ˢ Q ×ˢ closedBall 0 r) :=
    ((continuous_fst.comp continuous_snd).comp_continuousOn hFc).congr fun q hq ↦
      (congrArg Prod.fst (hpair q hq).2.2).symm
  -- The same continuity, with the variables grouped as `((τ, p), z)`.
  have hjoint : ContinuousOn (fun q : (ℝ × P) × Eᵤ ↦ h q.1.2 q.1.1 q.2)
      ((Icc 0 (Real.exp (-T)) ×ˢ Q) ×ˢ closedBall 0 r) :=
    hhc.comp (f := fun q : (ℝ × P) × Eᵤ ↦ (q.1.1, (q.1.2, q.2))) (by fun_prop)
      fun _ hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩
  have hgraph : ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ Q,
      (fun z ↦ (h p τ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ (-Real.log τ) (γ p) := by
    intro τ hτ p hp
    refine image_closedBall_eq_boxExits hΦ hΦs.flowConeEstimates hρ₀r (hγ p hp) (hγr p hp)
      (hlog τ hτ) fun z hz ↦ ?_
    obtain ⟨w, hw, hseg, -, hFq⟩ := hpos τ hτ p hp z hz
    refine mem_boxExits.2 ⟨w, hw, hseg, ?_⟩
    have h2 := (hpair (τ, p, z) ⟨Ioc_subset_Icc_self hτ, hp, hz⟩).2.2
    simp only [hFq] at h2
    exact h2
  have hh0 : ∀ p, h p 0 = 0 := fun p ↦ by ext; simp [h]
  refine ⟨T, hT, F, h, hFc, hpair, fun p hp z hz ↦ hF0 (p, z) ⟨hp, hz⟩, hh0,
    fun τ hτ p hp z hz ↦ ?_, hsurj,
    ⟨eventuallyFlatOn_of_image_closedBall_eq hΦ (fun x hx ↦ hΦc.uncurry_right x hx) hΦs hΦ₁
      hk hm hmS hS hρ₀ hρ₀r hγ hγr (fun p _ ↦ hh0 p) hgraph, hjoint, hgraph⟩⟩
  obtain ⟨w, hw, hseg, -, hFq⟩ := hpos τ hτ p hp z hz
  exact ⟨w, hw, hseg, hFq⟩

omit [NormedSpace ℝ Eᵤ] in
/-- **The exit point of a glued pair lies on a graph of exits.** If the graph `{(h₀ z, z)}` of
`h₀` over the ball of radius `r` of `Eᵤ` is the set of exits of the entrance disc `g₀` at the
transit time `t`, then for every exit disc `h'` the exit point of each glued pair of `g₀` and `h'`
of transit time `t` is the point of that graph over its `Eᵤ`-coordinate. -/
theorem snd_eq_of_mem_boxGluingPairs_of_image_closedBall_eq {ρ₀ ρ₀' t : ℝ} {g₀ h₀ : Eᵤ → Eₛ}
    (hgraph : (fun z ↦ (h₀ z, z)) '' closedBall 0 r = boxExits Φ r ρ₀ t g₀) {h' : Eₛ → Eᵤ}
    {x : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)} (hx : x ∈ boxGluingPairs Φ r ρ₀ ρ₀' {t} g₀ h') :
    x.2 = (h₀ x.2.2, x.2.2) := by
  obtain ⟨t', rfl, hexit⟩ := exists_snd_mem_boxExits_of_mem_boxGluingPairs hx
  rw [← hgraph] at hexit
  obtain ⟨z, -, hz⟩ := hexit
  rw [← hz]

end SymplecticGeometry
