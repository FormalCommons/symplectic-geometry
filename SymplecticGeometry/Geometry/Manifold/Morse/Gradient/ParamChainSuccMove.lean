/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction

/-!
# The gluing through several boxes: the backward move of the step's output for short times

`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos` moves the
entrance point of the new box `k + 1` of a chain of the step's output back along its orbit, but
asks for two orbit conditions in box `k + 1`, one at a positive last parameter and one at the
parameter `0`. When the entrance disc of box `k + 1` lies in the open box, both hold for every
time `t ≤ 0` close enough to `0`, by
`BoxChainData.eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos` and
`BoxChainData.eventually_exists_flow_eq_of_read_eq_of_zero`. This file puts the three together.

## Main results

* `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_mem_ball`:
  the backward move of a chain of the step's output, for all short times `t ≤ 0`, with no orbit
  hypothesis left. It is the counterpart for `t ≤ 0` of
  `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_mem_ball`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti
open scoped ContDiff Manifold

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

/-- **Moving the last entrance point of a chain of the step's output back, for all short
times.** Let `P`, `h`, `m`, the step `Γ'`, `pr`, `a'`, `ν` through box `k + 1` for
`D' = D.updateBox (k + 1) ρ₂ r' T`, the discs `Γ₁ = Function.update Γ (k + 1)
(D'.succDisc μ Γ' pr)`, the semiflow `Φ k` and the chain `(x₀, snoc τ b, snoc p q)` be as in
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`, with
`0 ≤ ρ₂`. Let `Φ (k + 1)` be a semiflow on the box of radius `r'` with the group law across
signs and continuous backward orbits, whose time-`(-s)` maps, `0 < s ≤ 1`, keep the stable axis
on the box. Suppose there is room in box `k + 1`: for `‖w‖ ≤ ρ₂`, the point
`(D'.succDisc μ Γ' pr x₀ τ p b w, w)` of the entrance disc lies in the open box of radius `r'`
(so `ρ₂ < r'` when the unstable space of box `k + 1` is nontrivial).

Then the orbit hypotheses of that lemma hold for every time `t ≤ 0` close enough to `0`, so its
conclusion holds with none of them left: for every such `t` with
`τ k * Real.exp (-t) ≤ Real.exp (-T₀)` for which `τ k * Real.exp (-t)` and `b * Real.exp t` lie
in `[0, a']`, the moved chain is again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` that
continues `P (τ'', y, v'')`, for some `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε`, `Φ k`
carrying the exit coordinate of `v''` at the new parameter in the time `-t` to that of
`P (τ, y, v)`. -/
theorem IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_mem_ball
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
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P) (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ ≤ r')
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
    (hcont₁ : ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r',
      ContinuousOn (fun s ↦ D.Φ (k + 1) (-s) q) (Icc 0 1))
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r', q.2 = 0 → (D.Φ (k + 1) (-s) q).2 = 0)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ₂ r' T).paramChains
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
        (Icc 0 a') (k + 2))
    (hroom : ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr x₀ τ p b w, w) ∈
        ball (0 : (D.B (k + 1)).stable) r' ×ˢ ball 0 r')
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p)) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hvz : ‖v - z‖ < ε')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) →
      τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a' → b * Real.exp t ∈ Icc 0 a' →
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
  -- At a positive parameter, the orbit condition in box `k + 1`.
  have H₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < b → t ≤ 0 →
      ∀ y ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r',
        (D.B (k + 1)).read y = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t), D.Φ (k + 1) u y ∈ closedBall 0 r' ×ˢ closedBall 0 r' := by
    rcases lt_or_ge 0 b with hb0 | hb0
    · have H := eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos hΦ (j := k + 1)
        (by rwa [hr₁]) (by rwa [hr₁]) (by rwa [hr₁]) (by rwa [hr₁]) hx hb0
        (fun w hw ↦ by
          rw [hρ₁] at hw
          rw [hr₁, Function.update_self]
          exact hroom w hw)
      rw [hr₁] at H
      exact H.mono fun _ H _ ↦ H
    · exact Eventually.of_forall fun _ h ↦ absurd h hb0.not_gt
  -- At the parameter `0`, the orbit condition in box `k + 1`.
  have H₀ : ∀ᶠ t in 𝓝 (0 : ℝ), b = 0 → t ≤ 0 →
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r', (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
          (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈ closedBall 0 r' ×ˢ closedBall 0 r') ∧
          D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0) := by
    rcases eq_or_ne b 0 with rfl | hb0
    · have H := eventually_exists_flow_eq_of_read_eq_of_zero (j := k + 1)
        (by rwa [hr₁]) (by rwa [hr₁]) (by rwa [hr₁]) (by rwa [hr₁]) (by rwa [hr₁]) hx
        (by
          rw [hr₁, Function.update_self]
          exact hroom 0 (mem_closedBall_self hρ₂0))
      rw [hr₁] at H
      exact H.mono fun _ H _ ↦ H
    · exact Eventually.of_forall fun _ h ↦ absurd h hb0
  filter_upwards [hs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos hP hE hdet hind hρ₂
    ha' hΦ hΦk hadd hcont hax hexp hρr hγr ha₁ hm hread hread' hx hτ hy hv hPx hb hb₁ hvz hε,
    H₁, H₀] with t H h₁ h₀ ht htT htI hbtI
  exact H ht htT htI hbtI
    (fun hb0 w hw z₁ hz₁ he ↦ h₁ hb0 ht (z₁, w) ⟨hz₁, closedBall_subset_closedBall hρ₂ hw⟩ he)
    (fun hb0 ↦ h₀ hb0 ht)

end BoxChainData

end SymplecticGeometry

end
