/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension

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
`h p τ` depends continuously on `(τ, p)` for the sup norm on the ball, at `τ = 0` included.

In the nonlinear case this replaces the explicit exit map `(r, w) ↦ (r • g (r • w), w)` of the
linear box of Tau Ceti's `Analysis/Calculus/Morse/Gluing/Corner.lean`, whose strict derivative
`TauCeti.hasStrictFDerivAt_toLp_smul_smul` gives the control used there: here Lipschitz bounds take
the place of that derivative.

## Main results

* `SymplecticGeometry.flow_eq_of_snd_flow_eq`: two exits of one entrance disc, after the same
  transit time, with the same unstable coordinate are equal.
* `SymplecticGeometry.exists_graph_eq_exits`: the exits of a continuous family of entrance discs
  form a continuous family of Lipschitz graphs over the ball of `Eᵤ`, with constants tending to
  zero as the transit time tends to infinity, which contains the exit point of every glued pair.

## Implementation notes

The graph is found with the one-box gluing of
`SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear`: the exit of
the disc of `p` over a point `z` of `Eᵤ` is the gluing of the entrance disc `γ p` with the exit
disc `{(x, z)}`, the graph of a constant map over `Eₛ`, which is `0`-Lipschitz. So
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`, applied to the family of
these pairs of discs indexed by `(p, z)`, gives a map continuous in `(τ, p, z)` with value `0` at
`τ = 0`. That no other exit lies over `z` is the cone estimate
`SymplecticGeometry.norm_fst_flow_sub_le_and_norm_snd_sub_le`, as in the proof of
`SymplecticGeometry.eq_of_flow_eq_of_flow_eq`. The Lipschitz bound comes from the λ-lemma
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, whose graph is then the graph of
`h p τ`. The uniform convergence in `(τ, p)` follows from the joint continuity and the compactness
of the ball by `IsCompact.mem_uniformity_of_prod`; its proof adapts that of Tau Ceti's
`Continuous.tendstoUniformlyOn_of_tendsto` to a family continuous only on a set. For the linear
box, Tau Ceti reads the gluing parameter and the exit direction off an exit point in
`TauCeti.eq_and_eq_of_toLp_smul_smul_eq`; here the transit time is fixed and only the uniqueness of
the exit over a point of `Eᵤ` is needed.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Function Metric Set Topology Uniformity
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **The exits of an entrance disc lie over distinct unstable coordinates.** Let `Φ` be a
semiflow on the box `‖x‖, ‖y‖ ≤ r` whose time-`s` maps, `0 < s ≤ 1`, satisfy
`SymplecticGeometry.FlowConeEstimates` with slope bound `S`, and let `g₀` be an `S`-Lipschitz map
on a set `D ⊆ closedBall 0 r` of `Eᵤ` with values in the ball of radius `r`. If two points
`(g₀ w, w)` and `(g₀ w', w')` of its graph have their orbit segments over `[0, t]` in the box and
`Φ t` sends them to points with the same unstable coordinate, then it sends them to the same
point. -/
theorem flow_eq_of_snd_flow_eq (hΦ : IsBoxSemiflow Φ r) {S : ℝ≥0}
    (hΦs : FlowConeEstimates Φ r S) {D : Set Eᵤ} (hDr : D ⊆ closedBall 0 r) {g₀ : Eᵤ → Eₛ}
    (hg₀ : LipschitzOnWith S g₀ D) (hg₀r : MapsTo g₀ D (closedBall 0 r)) {t : ℝ} (ht : 0 ≤ t)
    {w w' : Eᵤ} (hw : w ∈ D) (hw' : w' ∈ D)
    (hwt : ∀ u ∈ Icc 0 t, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hwt' : ∀ u ∈ Icc 0 t, Φ u (g₀ w', w') ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (heq : (Φ t (g₀ w, w)).2 = (Φ t (g₀ w', w')).2) :
    Φ t (g₀ w, w) = Φ t (g₀ w', w') := by
  obtain ⟨hcone, -⟩ := norm_fst_flow_sub_le_and_norm_snd_sub_le hΦ hΦs (p := (g₀ w, w))
    (q := (g₀ w', w')) ⟨hg₀r hw, hDr hw⟩ ⟨hg₀r hw', hDr hw'⟩
    (lipschitzOnWith_iff_norm_sub_le.1 hg₀ hw hw') ht hwt hwt'
  rw [heq, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hcone
  exact Prod.ext hcone heq

/-- **The exits of a box as a continuous family of Lipschitz graphs.** Let `Φ` satisfy the
hypotheses of the continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`,
with `Eᵤ` finite-dimensional and `(t, x) ↦ Φ t x` continuous on `[0, 1] × box`, and let `γ p`,
for `p` in a set `Q` of a topological space, be `S`-Lipschitz maps on the ball of radius `ρ₀` of
`Eᵤ` with values in the ball of radius `r`, continuous in `p` at each point. Then there are
`T₀ ≥ 0` and maps `h p τ : Eᵤ → Eₛ` such that, for `p ∈ Q`:

* for `0 < τ ≤ e ^ (-T₀)`, the graph `{(h p τ z, z)}` over the ball of radius `r` is exactly the
  set of points `Φ t (γ p w, w)`, `t = -log τ`, `w` in the ball of radius `ρ₀`, whose orbit
  segment over `[0, t]` lies in the box;
* `h p 0 = 0`;
* for every `δ > 0` and all `τ ≥ 0` close enough to `0`, `h p τ` is `δ`-Lipschitz on the ball of
  radius `r` with sup norm at most `δ` there, for every `p ∈ Q` at once;
* `(τ, p, z) ↦ h p τ z` is continuous on `[0, e ^ (-T₀)] × Q × closedBall 0 r`, and so `h p τ`
  tends to `h p₀ τ₀` uniformly on the ball as `(τ, p)` tends to `(τ₀, p₀)` in
  `[0, e ^ (-T₀)] × Q`;
* for every exit disc `h'` and every `t ≥ T₀`, the exit point of a glued pair of `p` of transit
  time `t` (`SymplecticGeometry.boxGluingPairs`) lies on the graph of `h p (e ^ (-t))`.

For the linear flow of a split box, Tau Ceti's `Analysis/Calculus/Morse/Gluing/Corner.lean` has
these exits by an explicit formula, smooth in the gluing parameter; here only Lipschitz bounds are
given. -/
theorem exists_graph_eq_exits [FiniteDimensional ℝ Eᵤ]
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
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∃ h : P → ℝ → Eᵤ → Eₛ,
      (∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)),
        (fun z ↦ (h p τ z, z)) '' closedBall 0 r =
          {x | ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
            (∀ u ∈ Icc 0 (-Real.log τ),
              Φ u (γ p w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
            Φ (-Real.log τ) (γ p w, w) = x}) ∧
      (∀ p, h p 0 = 0) ∧
      (∀ δ : ℝ≥0, 0 < δ → ∀ᶠ τ in 𝓝[≥] 0, ∀ p ∈ Q,
        LipschitzOnWith δ (h p τ) (closedBall 0 r) ∧ ∀ z ∈ closedBall (0 : Eᵤ) r, ‖h p τ z‖ ≤ δ) ∧
      ContinuousOn (fun q : (ℝ × P) × Eᵤ ↦ h q.1.2 q.1.1 q.2)
        ((Icc 0 (Real.exp (-T₀)) ×ˢ Q) ×ˢ closedBall 0 r) ∧
      (∀ q ∈ Icc 0 (Real.exp (-T₀)) ×ˢ Q, TendstoUniformlyOn (fun q' : ℝ × P ↦ h q'.2 q'.1)
        (h q.2 q.1) (𝓝[Icc 0 (Real.exp (-T₀)) ×ˢ Q] q) (closedBall 0 r)) ∧
      ∀ p ∈ Q, ∀ t ≥ T₀, ∀ (ρ₀' : ℝ) (h' : Eₛ → Eᵤ),
        ∀ x ∈ boxGluingPairs Φ r ρ₀ ρ₀' {t} (γ p) h', x.2 = (h p (Real.exp (-t)) x.2.2, x.2.2) := by
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hr : 0 < r := hρ₀.trans_le hρ₀r
  -- The exit over `z` is the gluing of `γ p` with the exit disc `{(x, z)}`, indexed by `(p, z)`.
  obtain ⟨T, F, hFc, hF, hF0⟩ := exists_continuousOn_flow_mem_box_and_flow_mem_graph hΦ hΦc hΦs
    hΦ₁ hk hm hmS hS hρ₀ hρ₀r (S' := 0) (by simp) hr (A := Q ×ˢ closedBall (0 : Eᵤ) r)
    (g := fun q ↦ γ q.1) (h := fun q _ ↦ q.2) (fun q hq ↦ hγ q.1 hq.1)
    (fun q hq ↦ hγr q.1 hq.1) (fun _ _ ↦ LipschitzWith.const' _ |>.lipschitzOnWith)
    (fun q hq _ _ ↦ hq.2) (fun w hw ↦ (hγc w hw).comp continuousOn_fst fun _ hq ↦ hq.1)
    (fun _ _ ↦ continuousOn_snd)
  set T₀ := max T 0
  have hT₀ : Icc 0 (Real.exp (-T₀)) ⊆ Icc 0 (Real.exp (-T)) :=
    Icc_subset_Icc_right (Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _)))
  have hlog : ∀ τ ∈ Ioc 0 (Real.exp (-T₀)), T₀ ≤ -Real.log τ := fun τ hτ ↦
    le_neg.2 ((Real.log_le_iff_le_exp hτ.1).2 hτ.2)
  classical
  let h : P → ℝ → Eᵤ → Eₛ := fun p τ z ↦ if τ = 0 then 0 else (F (τ, (p, z))).2.1
  have hhF : ∀ τ ∈ Icc 0 (Real.exp (-T)), ∀ p ∈ Q, ∀ z ∈ closedBall (0 : Eᵤ) r,
      h p τ z = (F (τ, (p, z))).2.1 := fun τ _ p hp z hz ↦ by
    rcases eq_or_ne τ 0 with rfl | hτ
    · simp [h, hF0 (p, z) ⟨hp, hz⟩]
    · simp [h, hτ]
  -- For `τ > 0`, `F` gives an exit of the disc of `p` over each `z` of the ball, on the graph.
  have hexit : ∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)), ∀ z ∈ closedBall (0 : Eᵤ) r,
      ∃ w ∈ closedBall (0 : Eᵤ) ρ₀, (∀ u ∈ Icc 0 (-Real.log τ), Φ u (γ p w, w) ∈ box) ∧
        Φ (-Real.log τ) (γ p w, w) = (h p τ z, z) := fun p hp τ hτ z hz ↦ by
    obtain ⟨w, hw, hseg, x, -, heq, hFq⟩ :=
      hF τ ⟨hτ.1, (hT₀ (Ioc_subset_Icc_self hτ)).2⟩ (p, z) ⟨hp, hz⟩
    refine ⟨w, hw, hseg, ?_⟩
    rw [hhF τ (hT₀ (Ioc_subset_Icc_self hτ)) p hp z hz, hFq]
    exact heq
  have hgraph : ∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)),
      (fun z ↦ (h p τ z, z)) '' closedBall 0 r =
        {x | ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
          (∀ u ∈ Icc 0 (-Real.log τ), Φ u (γ p w, w) ∈ box) ∧
          Φ (-Real.log τ) (γ p w, w) = x} := by
    intro p hp τ hτ
    have ht : 0 ≤ -Real.log τ := (le_max_right _ _).trans (hlog τ hτ)
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hexit p hp τ hτ z hz
    · rintro ⟨w, hw, hseg, rfl⟩
      have hz : (Φ (-Real.log τ) (γ p w, w)).2 ∈ closedBall (0 : Eᵤ) r :=
        (hseg _ ⟨ht, le_rfl⟩).2
      obtain ⟨w', hw', hseg', heq'⟩ := hexit p hp τ hτ _ hz
      refine ⟨_, hz, ?_⟩
      dsimp only
      rw [← heq']
      exact flow_eq_of_snd_flow_eq hΦ hΦs.flowConeEstimates (closedBall_subset_closedBall hρ₀r)
        (hγ p hp) (hγr p hp) ht hw' hw hseg' hseg (by rw [heq'])
  have hjoint : ContinuousOn (fun q : (ℝ × P) × Eᵤ ↦ h q.1.2 q.1.1 q.2)
      ((Icc 0 (Real.exp (-T₀)) ×ˢ Q) ×ˢ closedBall 0 r) := by
    have hmaps : MapsTo (fun q : (ℝ × P) × Eᵤ ↦ (q.1.1, (q.1.2, q.2)))
        ((Icc 0 (Real.exp (-T₀)) ×ˢ Q) ×ˢ closedBall 0 r)
        (Icc 0 (Real.exp (-T)) ×ˢ (Q ×ˢ closedBall 0 r)) :=
      fun q hq ↦ ⟨hT₀ hq.1.1, hq.1.2, hq.2⟩
    refine ((continuous_fst.comp continuous_snd).comp_continuousOn
      (hFc.comp (by fun_prop) hmaps)).congr fun q hq ↦ ?_
    exact hhF _ (hT₀ hq.1.1) _ hq.1.2 _ hq.2
  refine ⟨T₀, le_max_right _ _, h, hgraph, fun p ↦ by ext; simp [h], fun δ hδ ↦ ?_,
    hjoint, fun q hq ↦ ?_, ?_⟩
  · -- The graph of the λ-lemma is the graph of `h p τ`.
    obtain ⟨Tδ, hTδ⟩ := exists_forall_flow_lipschitzOnWith hΦ
      (fun x hx ↦ hΦc.uncurry_right x hx) hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hδ
    filter_upwards [Ico_mem_nhdsGE (Real.exp_pos (-max Tδ T₀))] with τ hτ p hp
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · simp only [h, ↓reduceIte]
      exact ⟨(LipschitzWith.const' 0).lipschitzOnWith.weaken hδ.le,
        fun _ _ ↦ by simp⟩
    have hτ' : τ ∈ Ioc 0 (Real.exp (-T₀)) :=
      ⟨hτ0, hτ.2.le.trans (Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _)))⟩
    have hTτ : Tδ ≤ -Real.log τ := le_neg.2 ((Real.log_le_iff_le_exp hτ0).2
      (hτ.2.le.trans (Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _)))))
    obtain ⟨g, horb, hlip, hsup⟩ := hTδ (γ p) (hγ p hp) (hγr p hp) _ hTτ
    have hhg : EqOn (h p τ) g (closedBall 0 r) := fun z hz ↦ by
      obtain ⟨w, hw, hseg, heq⟩ := horb z hz
      have hmem : (g z, z) ∈ (fun z ↦ (h p τ z, z)) '' closedBall 0 r := by
        rw [hgraph p hp τ hτ']
        exact ⟨w, hw, hseg, heq⟩
      obtain ⟨z', -, hz'⟩ := hmem
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hz'
      exact h1
    refine ⟨fun x hx y hy ↦ ?_, fun z hz ↦ (hhg hz).symm ▸ hsup z hz⟩
    rw [hhg hx, hhg hy]
    exact hlip hx hy
  · -- Uniform continuity in the parameter, the ball being compact.
    intro u hu
    obtain ⟨v, hv, hvu⟩ := (isCompact_closedBall (0 : Eᵤ) r).mem_uniformity_of_prod
      (f := fun q : ℝ × P ↦ h q.2 q.1) hjoint hq (symm_le_uniformity hu)
    filter_upwards [hv] with q' hq' z hz
    exact hvu q' hq' z hz
  · intro p hp t ht ρ₀' h' x hx
    obtain ⟨t', rfl, w, hw, hseg, z, -, heq, rfl⟩ := mem_boxGluingPairs.1 hx
    have hτ : Real.exp (-t') ∈ Ioc 0 (Real.exp (-T₀)) :=
      ⟨Real.exp_pos _, Real.exp_le_exp.2 (neg_le_neg ht)⟩
    have hx : (z, h' z) ∈ (fun z ↦ (h p (Real.exp (-t')) z, z)) '' closedBall 0 r := by
      rw [hgraph p hp _ hτ, Real.log_exp, neg_neg]
      exact ⟨w, hw, hseg, heq⟩
    obtain ⟨z', -, hz'⟩ := hx
    rw [← hz']

end SymplecticGeometry
