/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Succ
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Succ.Basic

/-!
# Uniform moves of the step's output near the broken chain

The forward and backward moves of the step's output
`BoxChainData.IsSuccChart.…_of_nonneg_of_mem_ball` and `…_of_nonpos_of_mem_ball`
(`ParamChainMove/Succ/Basic.lean`) hold for all times in a neighbourhood of `0` that depends
on the chain. This file gives one time bound for all the chains whose exit coordinate `v` is
close to the exit vector `z` of the broken chain (and, going forward, whose parameter of box `k`
is small). It also puts the entrance-disc points of
all the chains of the step's output that continue chains of `P` near the broken chain in one
compact subset of the open box `k + 1`, which the moves backward along the orbit need.

## Main results

* `BoxChainData.IsSuccChart.exists_succDisc_eq`: on a chain that continues `P (τ, y, v)` with
  `‖v - z‖ ≤ ε'`, the entrance disc `succDisc μ Γ' pr` of box `k + 1` is a disc
  `Γ' (τ k) (m (τ, y)) s` of the step, with `(τ k, m (τ, y), s)` in its compact set of members.
* `BoxChainData.IsSuccChart.exists_isCompact_forall_succDisc_mem`: if `ρ₂ < r'` and `Γ'` is
  jointly continuous on its members and the closed ball of radius `ρ₂`, a compact subset of the
  open box of radius `r'` contains the points `(succDisc μ Γ' pr x₀ τ p b w, w)`, `‖w‖ ≤ ρ₂`, of
  all those chains.
* `BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonneg`: for
  every `ε > 0` there are `ε₀ > 0`, `a₀ > 0` and `η > 0` such that every chain of the updated data
  that continues `P (τ, y, v)` with `‖v - z‖ < ε₀` and `τ k < a₀` can be moved forward along its
  orbit for every time `t ∈ [0, η)` that keeps the new parameter `b * Real.exp t` of box `k + 1`
  in `[0, a']` and at most `1`, with `‖v'' - v‖ < ε` for the new exit coordinate `v''`.
* `BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonpos`: the
  same for the backward move, with `ε₀ > 0` and `η > 0`, for every time `t ∈ (-η, 0]` that keeps
  the new parameter `τ k * Real.exp (-t)` of box `k` at most `a'` and `Real.exp (-T₀)`. It needs
  `ρ₂ < r'`, the continuity of `Γ'` above, and joint continuity of the backward orbits of
  `Φ (k + 1)`.
* `BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_abs_lt`: the
  two moves together, with `ε₀ > 0`, `a₀ > 0` and `η > 0`, for every time `|t| < η` on the chains
  whose last two parameters are below `a₀`.

The proof of the forward move applies the one-time move
`BoxChainData.IsSuccChart.…_of_nonneg_of_forall_norm_sub_lt` of `ParamChainMove/Succ/Basic.lean`
and supplies its hypotheses uniformly:
* the closeness of the new exit coordinate from
  `BoxChainData.HasChainExitGraphs.eventually_forall_norm_sub_lt_and_mem_closedBall`;
* the orbit of the exit coordinate of box `k` from
  `SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact`, over a box of radius
  `ρ < r k`, which holds all those exit coordinates: `‖v‖ ≤ ρ` because `‖z‖ < r k`, and the stable
  part `h (m (τ, y)) (τ k) v` has norm at most `ρ` for small `τ k`, by the flatness of the exit
  graphs;
* at a broken box `k + 1`, the orbit of the entrance point, which lies on the stable axis, from
  `SymplecticGeometry.FlowBoxEstimates.apply_mem_of_snd_eq_zero`, for all times `t ≤ 1`;
* at a positive parameter of box `k + 1`, from
  `SymplecticGeometry.BoxChainData.forall_flow_mem_of_mem_boxPieces_of_pos`.

The backward move applies the one-time move
`BoxChainData.IsSuccChart.…_of_nonpos_of_forall_norm_sub_lt` of `ParamChainMove/Succ/Basic.lean`
in the same way. The closeness of the new exit coordinate comes again from
`BoxChainData.HasChainExitGraphs.eventually_forall_norm_sub_lt_and_mem_closedBall`; the orbit
of box `k` needs no condition on the time there. The orbit conditions in box `k + 1` come from
`BoxChainData.eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos_of_isCompact` and
`BoxChainData.eventually_exists_flow_eq_of_read_eq_of_zero_of_isCompact`, applied to the compact
set of `BoxChainData.IsSuccChart.exists_isCompact_forall_succDisc_mem`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- **The entrance disc of a chain of the step's output is a disc of the step.** Let `P`, `h`,
`m`, the step `Γ'`, `pr`, `a'`, `ν` through box `k + 1` for `D' = D.updateBox (k + 1) ρ₂ r' T` be
as in `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`, with
`ρ₂ ≤ r'`. Let `P (τ, y, v) = (x₀, τ, p)` with `τ ∈ [0, a] ^ (k + 1)`, `τ k ∈ [0, a']`, `y ∈ S`
and `‖v - z‖ ≤ ε'`. Then there is `s` with `(τ k, m (τ, y), s)` in
`[0, τ₁] × A × closedBall 0 δ₁'` such that the disc `D'.succDisc μ Γ' pr x₀ τ p t` is
`Γ' (τ k) (m (τ, y)) s` at every box parameter `t`. -/
theorem IsSuccChart.exists_succDisc_eq
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup W]
    {k : ℕ} {ρ₂ r' T : ℝ} {z : (D.B k).unstable} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} {pr : (D.B (k + 1)).stable → W} {S' : Set (Y × W)} {G' : Set (Chains M (k + 2))}
    {δ₁' τ₁ a' T₁ : ℝ} {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)} {ε' : ℝ}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν)
    (hP : D.IsParamChart Γ k a S G P) (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hρ₂ : ρ₂ ≤ r')
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M}
    (hτ : τ ∈ univ.pi (fun _ ↦ Icc 0 a)) (hτk : τ (Fin.last k) ∈ Icc 0 a') {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall z ε') (hPx : P (τ, y, v) = (x₀, τ, p)) :
    ∃ s : W, (τ (Fin.last k), m (τ, y), s) ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁' ∧
      ∀ t, (D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr x₀ τ p t =
        Γ' (τ (Fin.last k)) (m (τ, y)) s := by
  have hk : k < k + 1 := k.lt_succ_self
  have hmA : m (τ, y) ∈ A := hE.mapsTo ⟨hτ, hy⟩
  -- The slice coordinate `s` of an entrance point that the transition carries back to `v`.
  obtain ⟨s, hs', u, hu, hνv⟩ := hs.exists_exit_eq _ hτk _ hmA v hv
  have hQ : (τ (Fin.last k), m (τ, y), s) ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁' :=
    ⟨⟨hτk.1, hτk.2.trans hs.le_τ₁⟩, hmA, hs'⟩
  refine ⟨s, hQ, fun t ↦ ?_⟩
  have key := (D.updateBox (k + 1) ρ₂ r' T).succDisc_eq (Γ' := Γ') (ν := ν) (pr := pr)
    (hP.updateBox hk ρ₂ r' T).snd_fst_apply (hE.updateBox hk ρ₂ r' T).read_exit
    (hE.updateBox hk ρ₂ r' T).apply_eq hτ hy (s := s) (u := u)
    (by rw [D.r_updateBox_of_ne hk.ne]; exact hs.exit_mem _ hQ u hu)
    (by rw [D.T_updateBox_self]; exact hs.negGradientFlow_read_eq _ hQ u hu)
    (hread' ⟨ball_subset_closedBall (hs.mapsTo_disc _ hQ hu).1,
      closedBall_subset_closedBall hρ₂ hu⟩) (hs.pr_disc _ hQ u hu) t
  rwa [hνv, hPx] at key

/-- **Moving the last entrance point of a chain of the step's output forward, with one time
bound near the broken chain.** Let `P`, `h`, `m`, the step `Γ'`, `pr`, `a'`, `ν` through box
`k + 1` for `D' = D.updateBox (k + 1) ρ₂ r' T`, the discs
`Γ₁ = Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)`, the semiflow `Φ k` and the charts be as in
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`, with
`(t, w) ↦ Φ k t w` continuous on `[0, 1]` times the box of radius `r k`, and let `Φ (k + 1)` be a
semiflow on the box of radius `r'` whose time-`s` maps, `0 < s ≤ 1`, satisfy the box estimates
`FlowBoxEstimates` (these maps then keep the stable axis, which that lemma assumes). Let the exit
vector `z` of the broken chain have `‖z‖ < r k`, let `ε' > 0` and let `ε > 0`.

Then there are `ε₀ > 0`, `a₀ > 0` and `η > 0` with the following property. Let
`(x₀, snoc τ b, snoc p q)` be a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose first point
and first `k + 1` pieces are those of `P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`, `τ k < a₀`,
`y ∈ S` and `‖v - z‖ < ε₀`. Then for every time `0 ≤ t < η` with `b * Real.exp t ≤ 1` such that
`b * Real.exp t` lies in `[0, a']`, there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `P (τ, y, v)` in the time `t` to that of `v''` at the new
  parameter;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, with the same `y`,
  `τ''` being `τ` with the new parameter of box `k`. -/
theorem IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonneg
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup W]
    {k : ℕ} {ρ₂ r' T : ℝ} {z : (D.B k).unstable} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} {pr : (D.B (k + 1)).stable → W} {S' : Set (Y × W)} {G' : Set (Chains M (k + 2))}
    {δ₁' τ₁ a' T₁ : ℝ} {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)} {ε' : ℝ}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν)
    (hP : D.IsParamChart Γ k a S G P) (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P) (hρ₂ : ρ₂ ≤ r')
    (hΦ : (D.updateBox (k + 1) ρ₂ r' T).ReadsFlow)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hΦkc : ContinuousOn (fun q : ℝ × ((D.B k).stable × (D.B k).unstable) ↦ D.Φ k q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
        closedBall (0 : (D.B k).unstable) (D.r k))))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) r') {S₁ : ℝ≥0}
    (hFB : FlowBoxEstimates (D.Φ (k + 1)) r' S₁)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    (hzr : ‖z‖ < D.r k) (hε' : 0 < ε') {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ > (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {x₀ : M} {τ : Fin (k + 1) → ℝ}
      {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M},
      (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
        (D.updateBox (k + 1) ρ₂ r' T).paramChains
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          (Icc 0 a') (k + 2) →
      τ ∈ univ.pi (fun _ ↦ Icc 0 a) → τ (Fin.last k) < a₀ → ∀ y ∈ S,
      ∀ v : (D.B k).unstable, ‖v - z‖ < ε₀ → P (τ, y, v) = (x₀, τ, p) →
      ∀ t, 0 ≤ t → t < η → b * Real.exp t ≤ 1 → b * Real.exp t ∈ Icc 0 a' →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
          (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
            (b * Real.exp t) : Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          (D.updateBox (k + 1) ρ₂ r' T).paramChains
            (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
            (Icc 0 a') (k + 2) ∧
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
          (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
            Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hr₁ : (D.updateBox (k + 1) ρ₂ r' T).r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hρ₁ : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  -- The exit coordinates near the broken chain lie in the box of radius `ρ < r k`.
  set ρ := (‖z‖ + D.r k) / 2 with hρ_def
  have hρ0 : 0 < ρ := by linarith [norm_nonneg z]
  have hρr' : ρ < D.r k := by linarith
  set ε₀ := min (ε' / 2) ((D.r k - ‖z‖) / 2)
  have hε₀ : 0 < ε₀ := lt_min (by linarith) (by linarith)
  have hε₀' : ε₀ < ε' := (min_le_left _ _).trans_lt (by linarith)
  -- The stable part of the exit coordinate is small for a small parameter of box `k`.
  obtain ⟨a₂, ha₂, ha₂s⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hE.isBoxExitGraphs.eventuallyFlatOn.eventually_norm_le hρ0)
  have hKbox : closedBall (0 : (D.B k).stable) ρ ×ˢ closedBall (0 : (D.B k).unstable) ρ ⊆
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k) :=
    prod_mono (closedBall_subset_closedBall hρr'.le) (closedBall_subset_closedBall hρr'.le)
  -- One neighbourhood of times for the orbits in box `k` and for the closeness of `v''`.
  have H₁ := eventually_forall_mem_forall_flow_mem_of_isCompact (Φ := D.Φ k)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (prod_mono (closedBall_subset_ball hρr') (closedBall_subset_ball hρr'))
    (fun q hq ↦ hΦk.map_zero q (hKbox hq))
    (fun q hq ↦ (hΦkc _ ⟨⟨le_rfl, zero_le_one⟩, hKbox hq⟩).mono (prod_mono subset_rfl hKbox))
  have H₂ := hE.eventually_forall_norm_sub_lt_and_mem_closedBall hread z hε₀' hε
  obtain ⟨η, hη, hηt⟩ := Metric.eventually_nhds_iff_ball.1
    (H₁.and (H₂.and (Iio_mem_nhds zero_lt_one)))
  refine ⟨ε₀, hε₀, min a₂ (Real.exp (-T₀)), lt_min ha₂ (Real.exp_pos _), η, hη, ?_⟩
  intro x₀ τ p b q hx hτ hτa₀ y hy v hvz hPx t ht htη hbt₁ hbtI
  have hb : 0 ≤ b := by
    simpa using ((D.updateBox (k + 1) ρ₂ r' T).param_mem_of_mem_pieceChains hx (Fin.last _)).1
  have hτk : τ (Fin.last k) ∈ Icc 0 a' :=
    (D.updateBox (k + 1) ρ₂ r' T).param_mem_of_snoc_mem_pieceChains hx _
  have htI : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a' :=
    ⟨mul_nonneg hτk.1 (Real.exp_pos _).le, (mul_le_of_le_one_right hτk.1
      (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans hτk.2⟩
  obtain ⟨hsegK, hclose, ht₁⟩ := hηt t (mem_ball_zero_iff.2 (by rwa [Real.norm_of_nonneg ht]))
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := (hτa₀.trans_le (min_le_right _ _)).le
  have hvρ : ‖v‖ ≤ ρ := by
    linarith [norm_sub_norm_le v z, (min_le_right _ _ : ε₀ ≤ (D.r k - ‖z‖) / 2)]
  have hv : v ∈ closedBall (0 : (D.B k).unstable) (D.r k) :=
    mem_closedBall_zero_iff.2 (hvρ.trans hρr'.le)
  have hvz' : v ∈ closedBall z ε' := mem_closedBall_iff_norm.2 (hvz.trans hε₀').le
  have hmA : m (τ, y) ∈ A := hE.mapsTo ⟨hτ, hy⟩
  have hhρ : ‖h (m (τ, y)) (τ (Fin.last k)) v‖ ≤ ρ :=
    ha₂s ⟨(hτ _ trivial).1, hτa₀.trans_le (min_le_left _ _)⟩ _ hmA v hv
  refine hs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt hP hE hdet
    hind hρ₂ hΦ hΦk hax hρr hγr ha₁ hm hΦk₁ hFB.flowConeEstimates.snd_apply_eq_zero hread' hx hτ
    hτT hy hv hPx hb hvz' (hclose τ hτ hτT y hy v hv hvz.le) ht hbt₁ htI hbtI
    (hsegK _ ⟨mem_closedBall_zero_iff.2 hhρ, mem_closedBall_zero_iff.2 hvρ⟩)
    (fun hb0 w hw z₁ hz₁ he ↦ ?_)
    (fun _ z₁ hz₁ _ u hu ↦ ?_)
  · -- At a box `k + 1` with a positive parameter, the moved entrance coordinate follows the
    -- orbit of the last piece, along the disc `Γ' (τ k) (m (τ, y)) s` of the step.
    have htb : t ≤ -Real.log b := by
      have hl := Real.log_le_log (by positivity) hbt₁
      rw [Real.log_mul hb0.ne' (Real.exp_pos t).ne', Real.log_exp, Real.log_one] at hl
      linarith
    obtain ⟨-, -, hq, -⟩ := (D.updateBox (k + 1) ρ₂ r' T).mem_pieceChains_snoc.1 hx
    simp only [Function.update_self] at hq
    obtain ⟨s, hQ, hdisc⟩ := hs.exists_succDisc_eq hP hE hρ₂ hread' hτ hτk hy hvz' hPx
    have hΓr : MapsTo ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr x₀ τ p b)
        (closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1)))
        (closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).r (k + 1))) := by
      rw [hρ₁, hr₁, hdisc]
      exact fun w hw ↦ ball_subset_closedBall (hs.mapsTo_disc _ hQ hw).1
    have := forall_flow_mem_of_mem_boxPieces_of_pos hΦ (by rwa [hr₁]) (by rwa [hr₁]) hΓr
      (by rwa [hρ₁, hr₁]) hb0 hq ht htb
      (by rw [hr₁]; exact closedBall_subset_closedBall hρ₂ hw) (by rwa [hr₁]) he
    rwa [hr₁] at this
  · -- At a broken box `k + 1`, the entrance coordinate lies on the stable axis, which the
    -- time-`u` maps, `0 < u ≤ 1`, keep in the box.
    have hr' : 0 ≤ r' := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hz₁)
    have hz₀ : (z₁, (0 : (D.B (k + 1)).unstable)) ∈ closedBall 0 r' ×ˢ closedBall 0 r' :=
      ⟨hz₁, mem_closedBall_self hr'⟩
    rcases hu.1.eq_or_lt with hu0 | hu0
    · rw [← hu0, hΦk₁.map_zero _ hz₀]
      exact hz₀
    · exact hFB.apply_mem_of_snd_eq_zero u ⟨hu0, hu.2.trans ht₁.le⟩ _ hz₀ rfl

/-- **The entrance discs of the step's output lie in one compact subset of the open box.** Let
`P`, `h`, `m`, the step `Γ'`, `pr`, `a'`, `ν` through box `k + 1` for
`D' = D.updateBox (k + 1) ρ₂ r' T` and the discs
`Γ₁ = Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)` be as in
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`, with
`ρ₂ < r'`, and let `(q, w) ↦ Γ' q.1 q.2.1 q.2.2 w` be continuous on
`([0, τ₁] × A × closedBall 0 δ₁') × closedBall 0 ρ₂`.

Then there is a compact set `K` inside the open box `ball 0 r' ×ˢ ball 0 r'` of box `k + 1` that
contains the point `(D'.succDisc μ Γ' pr x₀ τ p b w, w)` for every `‖w‖ ≤ ρ₂` and every chain
`(x₀, snoc τ b, snoc p q)` of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose first point and first
`k + 1` pieces are those of `P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`, `y ∈ S` and
`‖v - z‖ ≤ ε'`. -/
theorem IsSuccChart.exists_isCompact_forall_succDisc_mem
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup W]
    {k : ℕ} {ρ₂ r' T : ℝ} {z : (D.B k).unstable} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} {pr : (D.B (k + 1)).stable → W} {S' : Set (Y × W)} {G' : Set (Chains M (k + 2))}
    {δ₁' τ₁ a' T₁ : ℝ} {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)} {ε' : ℝ}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν)
    (hP : D.IsParamChart Γ k a S G P) (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hρ₂ : ρ₂ < r')
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    (hΓc : ContinuousOn (fun x : (ℝ × X × W) × (D.B (k + 1)).unstable ↦
        Γ' x.1.1 x.1.2.1 x.1.2.2 x.2)
      ((Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁') ×ˢ closedBall 0 ρ₂)) :
    ∃ K : Set ((D.B (k + 1)).stable × (D.B (k + 1)).unstable), IsCompact K ∧
      K ⊆ ball (0 : (D.B (k + 1)).stable) r' ×ˢ ball 0 r' ∧
      ∀ {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M},
      (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
        (D.updateBox (k + 1) ρ₂ r' T).paramChains
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          (Icc 0 a') (k + 2) →
      τ ∈ univ.pi (fun _ ↦ Icc 0 a) → ∀ y ∈ S, ∀ v ∈ closedBall z ε',
      P (τ, y, v) = (x₀, τ, p) → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr x₀ τ p b w, w) ∈ K := by
  -- `K` is the image of the compact set of members and entrance coordinates under the discs.
  refine ⟨(fun x : (ℝ × X × W) × (D.B (k + 1)).unstable ↦ (Γ' x.1.1 x.1.2.1 x.1.2.2 x.2, x.2)) ''
      ((Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁') ×ˢ closedBall 0 ρ₂),
    (hs.hasChainExitGraphs.isCompact.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (hΓc.prodMk continuousOn_snd), ?_, ?_⟩
  · rintro _ ⟨x, ⟨hq, hw⟩, rfl⟩
    exact ⟨(hs.mapsTo_disc _ hq hw).1,
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hρ₂)⟩
  · intro x₀ τ p b q hx hτ y hy v hv hPx w hw
    obtain ⟨s, hQ, hdisc⟩ := hs.exists_succDisc_eq hP hE hρ₂.le hread' hτ
      ((D.updateBox (k + 1) ρ₂ r' T).param_mem_of_snoc_mem_pieceChains hx _) hy hv hPx
    rw [hdisc]
    exact ⟨((τ (Fin.last k), m (τ, y), s), w), ⟨hQ, hw⟩, rfl⟩

/-- **Moving the last entrance point of a chain of the step's output back, with one time bound
near the broken chain.** Let `P`, `h`, `m`, the step `Γ'`, `pr`, `a'`, `ν` through box `k + 1`
for `D' = D.updateBox (k + 1) ρ₂ r' T`, the discs
`Γ₁ = Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)`, the semiflow `Φ k`, `Φ (k + 1)` and the
charts be as in
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_mem_ball`,
with `0 ≤ ρ₂ < r'` and `a' ≤ a`, except that the backward orbits of `Φ (k + 1)` are asked to be
jointly continuous: `(s, w) ↦ Φ (k + 1) (-s) w` is continuous on `[0, 1]` times the box of radius
`r'`. Let `(q, w) ↦ Γ' q.1 q.2.1 q.2.2 w` be continuous on
`([0, τ₁] × A × closedBall 0 δ₁') × closedBall 0 ρ₂`, let the exit vector `z` of the broken chain
have `‖z‖ < r k`, let `ε' > 0` and let `ε > 0`.

Then there are `ε₀ > 0` and `η > 0` with the following property. Let `(x₀, snoc τ b, snoc p q)`
be a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose first point and first `k + 1` pieces
are those of `P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`, `y ∈ S` and `‖v - z‖ < ε₀`. Then for every
time `-η < t ≤ 0` with `τ k * Real.exp (-t) ≤ Real.exp (-T₀)` and `τ k * Real.exp (-t) ≤ a'`,
there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `v''` at the new parameter in the time `-t` to that of
  `P (τ, y, v)`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, with the same `y`,
  `τ''` being `τ` with the new parameter of box `k`.

No bound on the parameter `τ k` is needed beyond the condition `τ k * Real.exp (-t) ≤
Real.exp (-T₀)` on `t`, which gives `τ k ≤ Real.exp (-T₀)`. The chain puts `τ k` and `b` in
`[0, a']`, so the new parameter `b * Real.exp t ≤ b` of box `k + 1` is in `[0, a']` too. -/
theorem IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonpos
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup W]
    {k : ℕ} {ρ₂ r' T : ℝ} {z : (D.B k).unstable} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} {pr : (D.B (k + 1)).stable → W} {S' : Set (Y × W)} {G' : Set (Chains M (k + 2))}
    {δ₁' τ₁ a' T₁ : ℝ} {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)} {ε' : ℝ}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν)
    (hP : D.IsParamChart Γ k a S G P) (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P) (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ < r')
    (ha' : a' ≤ a)
    (hΦ : (D.updateBox (k + 1) ρ₂ r' T).ReadsFlow)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hadd : ∀ s s' : ℝ, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k),
      D.Φ k s' q ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k) →
        D.Φ k (s + s') q = D.Φ k s (D.Φ k s' q))
    (hcont : ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), ContinuousOn (fun s ↦ D.Φ k (-s) q) (Icc 0 1))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k (-s) q).1 = 0)
    (hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → ‖q.2‖ ≤ ‖(D.Φ k s q).2‖)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) r')
    (hadd₁ : ∀ s s' : ℝ, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r',
      D.Φ (k + 1) s' q ∈ closedBall 0 r' ×ˢ closedBall 0 r' →
        D.Φ (k + 1) (s + s') q = D.Φ (k + 1) s (D.Φ (k + 1) s' q))
    (hcont₁ : ContinuousOn
      (fun s : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) (-s.1) s.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r')))
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r', q.2 = 0 → (D.Φ (k + 1) (-s) q).2 = 0)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    (hΓc : ContinuousOn (fun x : (ℝ × X × W) × (D.B (k + 1)).unstable ↦
        Γ' x.1.1 x.1.2.1 x.1.2.2 x.2)
      ((Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁') ×ˢ closedBall 0 ρ₂))
    (hzr : ‖z‖ < D.r k) (hε' : 0 < ε') {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {x₀ : M} {τ : Fin (k + 1) → ℝ}
      {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M},
      (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
        (D.updateBox (k + 1) ρ₂ r' T).paramChains
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          (Icc 0 a') (k + 2) →
      τ ∈ univ.pi (fun _ ↦ Icc 0 a) → ∀ y ∈ S,
      ∀ v : (D.B k).unstable, ‖v - z‖ < ε₀ → P (τ, y, v) = (x₀, τ, p) →
      ∀ t, -η < t → t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) →
      τ (Fin.last k) * Real.exp (-t) ≤ a' →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
          (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
            (b * Real.exp t) : Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          (D.updateBox (k + 1) ρ₂ r' T).paramChains
            (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
            (Icc 0 a') (k + 2) ∧
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
          (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
            Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hr₁ : (D.updateBox (k + 1) ρ₂ r' T).r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hρ₁ : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  -- The exit coordinates near the broken chain lie in the open box of radius `r k`.
  set ε₀ := min (ε' / 2) ((D.r k - ‖z‖) / 2)
  have hε₀ : 0 < ε₀ := lt_min (by linarith) (by linarith)
  have hε₀' : ε₀ < ε' := (min_le_left _ _).trans_lt (by linarith)
  -- One compact set in the open box `k + 1` for the entrance discs of all these chains.
  obtain ⟨K, hK, hKr, hKmem⟩ := hs.exists_isCompact_forall_succDisc_mem hP hE hρ₂ hread' hΓc
  have hKb : K ⊆ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall 0 r' :=
    hKr.trans (prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hcK : ∀ w ∈ K, ContinuousWithinAt
      (fun s : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) (-s.1) s.2)
      (Icc 0 1 ×ˢ K) (0, w) :=
    fun w hw ↦ (hcont₁.mono (prod_mono subset_rfl hKb)) _ ⟨⟨le_rfl, zero_le_one⟩, hw⟩
  -- One neighbourhood of times for the orbits in box `k + 1` and for the closeness of `v''`.
  have H₁ := eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos_of_isCompact
    (D := D.updateBox (k + 1) ρ₂ r' T)
    (Γ := Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
    hΦ (j := k + 1) (by rwa [hr₁]) (by rwa [hr₁]) (by rwa [hr₁]) hK (by rwa [hr₁]) hcK
    (Icc 0 a')
  have H₀ := eventually_exists_flow_eq_of_read_eq_of_zero_of_isCompact
    (D := D.updateBox (k + 1) ρ₂ r' T)
    (Γ := Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
    (j := k + 1) (by rwa [hr₁]) (by rwa [hr₁]) (by rwa [hr₁]) (by rwa [hr₁]) hK (by rwa [hr₁])
    hcK (Icc 0 a')
  rw [hr₁, hρ₁] at H₁
  rw [hr₁] at H₀
  simp only [Function.update_self] at H₁ H₀
  have H₂ := hE.eventually_forall_norm_sub_lt_and_mem_closedBall hread z hε₀' hε
  obtain ⟨η, hη, hηt⟩ := Metric.eventually_nhds_iff_ball.1 (H₁.and (H₀.and H₂))
  refine ⟨ε₀, hε₀, η, hη, ?_⟩
  intro x₀ τ p b q hx hτ y hy v hvz hPx t htη ht htT hta
  obtain ⟨h₁, h₀, hclose⟩ :=
    hηt t (mem_ball_zero_iff.2 (by rw [Real.norm_of_nonpos ht]; linarith))
  have hbI : b ∈ Icc 0 a' := by
    simpa using (D.updateBox (k + 1) ρ₂ r' T).param_mem_of_mem_pieceChains hx (Fin.last _)
  have hτk : τ (Fin.last k) ∈ Icc 0 a' :=
    (D.updateBox (k + 1) ρ₂ r' T).param_mem_of_snoc_mem_pieceChains hx _
  -- The new parameters lie in `[0, a']`: that of box `k` by `hta`, that of box `k + 1` because
  -- it shrinks.
  have htI : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a' :=
    ⟨mul_nonneg hτk.1 (Real.exp_pos _).le, hta⟩
  have hbtI : b * Real.exp t ∈ Icc 0 a' :=
    ⟨mul_nonneg hbI.1 (Real.exp_pos _).le,
      (mul_le_of_le_one_right hbI.1 (Real.exp_le_one_iff.2 ht)).trans hbI.2⟩
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) :=
    (le_mul_of_one_le_right (hτ _ trivial).1 (Real.one_le_exp (neg_nonneg.2 ht))).trans htT
  have hv : ‖v‖ < D.r k := by
    linarith [norm_sub_norm_le v z, (min_le_right _ _ : ε₀ ≤ (D.r k - ‖z‖) / 2)]
  have hvz' : v ∈ closedBall z ε' := mem_closedBall_iff_norm.2 (hvz.trans hε₀').le
  refine hs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt hP hE
    hdet hind hρ₂.le ha' hΦ hΦk hadd hcont hax hexp hρr hγr ha₁ hm hread' hx hτ hy hv hPx hbI.1
    (hbI.2.trans (ha'.trans ha₁)) hvz'
    (hclose τ hτ hτT y hy v (mem_closedBall_zero_iff.2 hv.le) hvz.le) ht htT htI hbtI
    (fun hb0 w hw z₁ hz₁ he ↦ ?_) ?_
  · -- At a positive parameter of box `k + 1`, its entrance disc lies in `K`.
    exact h₁ ht x₀ τ p b q hx hb0 (fun w' hw' _ ↦ hKmem hx hτ y hy v hvz' hPx w' hw') (z₁, w)
      ⟨hz₁, closedBall_subset_closedBall hρ₂.le hw⟩ he
  · -- At a broken box `k + 1`, the centre of its entrance disc lies in `K`.
    rintro rfl
    exact h₀ ht x₀ τ p q hx (hKmem hx hτ y hy v hvz' hPx 0 (mem_closedBall_self hρ₂0))

/-- **Moving the last entrance point of a chain of the step's output by a small time of either
sign, with one time bound near the broken chain.** Let the data satisfy the hypotheses of both
`BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonneg` and
`BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonpos`, with
`a' > 0`, and let `ε > 0`.

Then there are `ε₀ > 0`, `a₀ > 0` and `η > 0` with the following property. Let
`(x₀, snoc τ b, snoc p q)` be a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose first point
and first `k + 1` pieces are those of `P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`, `τ k < a₀`,
`b < a₀`, `y ∈ S` and `‖v - z‖ < ε₀`. Then for every time `|t| < η` there is `v''` with
`‖v'' - v‖ < ε` such that:
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, with the same `y`,
  `τ''` being `τ` with the new parameter of box `k`.

The bound `a₀` keeps the parameter that the move makes larger, `b * Real.exp t` for `t ≥ 0` and
`τ k * Real.exp (-t)` for `t ≤ 0`, below `a'`, `1` and `Real.exp (-T₀)`, as the one-sided moves
ask. -/
theorem IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_abs_lt
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup W]
    {k : ℕ} {ρ₂ r' T : ℝ} {z : (D.B k).unstable} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} {pr : (D.B (k + 1)).stable → W} {S' : Set (Y × W)} {G' : Set (Chains M (k + 2))}
    {δ₁' τ₁ a' T₁ : ℝ} {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)} {ε' : ℝ}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν)
    (hP : D.IsParamChart Γ k a S G P) (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P) (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ < r')
    (ha'0 : 0 < a') (ha' : a' ≤ a)
    (hΦ : (D.updateBox (k + 1) ρ₂ r' T).ReadsFlow)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hΦkc : ContinuousOn (fun q : ℝ × ((D.B k).stable × (D.B k).unstable) ↦ D.Φ k q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
        closedBall (0 : (D.B k).unstable) (D.r k))))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    (hadd : ∀ s s' : ℝ, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k),
      D.Φ k s' q ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k) →
        D.Φ k (s + s') q = D.Φ k s (D.Φ k s' q))
    (hcont : ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), ContinuousOn (fun s ↦ D.Φ k (-s) q) (Icc 0 1))
    (hax' : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k (-s) q).1 = 0)
    (hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → ‖q.2‖ ≤ ‖(D.Φ k s q).2‖)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) r') {S₁ : ℝ≥0}
    (hFB : FlowBoxEstimates (D.Φ (k + 1)) r' S₁)
    (hadd₁ : ∀ s s' : ℝ, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r',
      D.Φ (k + 1) s' q ∈ closedBall 0 r' ×ˢ closedBall 0 r' →
        D.Φ (k + 1) (s + s') q = D.Φ (k + 1) s (D.Φ (k + 1) s' q))
    (hcont₁ : ContinuousOn
      (fun s : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) (-s.1) s.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r')))
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r', q.2 = 0 → (D.Φ (k + 1) (-s) q).2 = 0)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    (hΓc : ContinuousOn (fun x : (ℝ × X × W) × (D.B (k + 1)).unstable ↦
        Γ' x.1.1 x.1.2.1 x.1.2.2 x.2)
      ((Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁') ×ˢ closedBall 0 ρ₂))
    (hzr : ‖z‖ < D.r k) (hε' : 0 < ε') {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ > (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {x₀ : M} {τ : Fin (k + 1) → ℝ}
      {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M},
      (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
        (D.updateBox (k + 1) ρ₂ r' T).paramChains
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          (Icc 0 a') (k + 2) →
      τ ∈ univ.pi (fun _ ↦ Icc 0 a) → τ (Fin.last k) < a₀ → b < a₀ → ∀ y ∈ S,
      ∀ v : (D.B k).unstable, ‖v - z‖ < ε₀ → P (τ, y, v) = (x₀, τ, p) → ∀ t, |t| < η →
      ∃ v'' : (D.B k).unstable, ‖v'' - v‖ < ε ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
            (b * Real.exp t) : Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          (D.updateBox (k + 1) ρ₂ r' T).paramChains
            (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
            (Icc 0 a') (k + 2) ∧
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
          (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
            Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  obtain ⟨ε₀f, hε₀f, a₀f, ha₀f, ηf, hηf, hfwd⟩ :=
    hs.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonneg hP hE hdet hind hρ₂.le hΦ
      hΦk hΦkc hax hρr hγr ha₁ hm hread hΦk₁ hFB hread' hzr hε' hε
  obtain ⟨ε₀b, hε₀b, ηb, hηb, hbwd⟩ :=
    hs.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonpos hP hE hdet hind hρ₂0 hρ₂ ha'
      hΦ hΦk hadd hcont hax' hexp hρr hγr ha₁ hm hread hΦk₁ hadd₁ hcont₁ hax₁ hread' hΓc hzr hε'
      hε
  set η := min ηf ηb
  have hη : 0 < η := lt_min hηf hηb
  -- The parameters below `a₀` stay below `min a' 1` and `Real.exp (-T₀)` after a time `|t| < η`.
  set c := min (min a' 1) (Real.exp (-T₀))
  have hc : 0 < c := lt_min (lt_min ha'0 one_pos) (Real.exp_pos _)
  set a₀ := min a₀f (c * Real.exp (-η))
  have ha₀ : 0 < a₀ := lt_min ha₀f (mul_pos hc (Real.exp_pos _))
  have hgrow {u t : ℝ} (hu0 : 0 ≤ u) (hu : u < a₀) (ht : t ≤ η) : u * Real.exp t ≤ c := by
    calc u * Real.exp t ≤ u * Real.exp η := by gcongr
      _ ≤ c * Real.exp (-η) * Real.exp η :=
        mul_le_mul_of_nonneg_right (hu.le.trans (min_le_right _ _)) (Real.exp_pos _).le
      _ = c := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨min ε₀f ε₀b, lt_min hε₀f hε₀b, a₀, ha₀, η, hη,
    fun {x₀ τ p b q} hx hτ hτk hb y hy v hv hPx t ht ↦ ?_⟩
  have hb0 : 0 ≤ b := by
    simpa using ((D.updateBox (k + 1) ρ₂ r' T).param_mem_of_mem_pieceChains hx (Fin.last _)).1
  rcases le_total 0 t with ht0 | ht0
  · have hbt := hgrow hb0 hb (le_of_abs_le ht.le)
    obtain ⟨v'', -, hv'', -, hx', hP''⟩ := hfwd hx hτ (hτk.trans_le (min_le_left _ _)) y hy v
      (hv.trans_le (min_le_left _ _)) hPx t ht0
      (by linarith [le_abs_self t, min_le_left ηf ηb])
      (hbt.trans ((min_le_left _ _).trans (min_le_right _ _)))
      ⟨mul_nonneg hb0 (Real.exp_pos _).le, hbt.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    exact ⟨v'', hv'', hx', hP''⟩
  · have hτt := hgrow (hτ _ (mem_univ _)).1 hτk (t := -t)
      (by rw [← abs_of_nonpos ht0]; exact ht.le)
    obtain ⟨v'', -, hv'', -, hx', hP''⟩ := hbwd hx hτ y hy v (hv.trans_le (min_le_right _ _))
      hPx t (by linarith [abs_lt.1 ht, min_le_right ηf ηb]) ht0 (hτt.trans (min_le_right _ _))
      (hτt.trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨v'', hv'', hx', hP''⟩

end BoxChainData

end SymplecticGeometry

end
