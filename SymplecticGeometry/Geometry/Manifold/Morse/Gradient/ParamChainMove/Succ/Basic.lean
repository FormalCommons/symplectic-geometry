/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Succ
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Icc
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainPassage
import SymplecticGeometry.Topology.ContinuousOn

/-!
# Moving the last entrance point of a chain of the step's output along its orbit

The step `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ_of_brokenChain` of the gluing
through several boxes outputs the data bundled in `SymplecticGeometry.BoxChainData.IsSuccChart`:
the discs of the new box `k + 1`, the slice coordinate and the bound of the new parameters. This
file specializes to that output the moves of `ParamChainMove/Icc.lean`, which slide the entrance
point of the last box of a chain along its orbit, and shows that their orbit hypotheses hold for
all short times when the discs leave room in their boxes.

## Main results

* `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`,
  `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`:
  for the output of the step, moving the entrance point of the new box `k + 1` of a chain of the
  updated data along its orbit, for all box parameters, gives again such a chain, whose first
  `k + 1` pieces are again a value of the input parametrization with the same slice parameter
  `y`. These are the moves of `ParamChainMove/Icc.lean` for the step's data, discs and bound.
* `BoxChainData.IsSuccChart.…_of_nonneg_of_forall_norm_sub_lt`,
  `BoxChainData.IsSuccChart.…_of_nonpos_of_forall_norm_sub_lt` (the two moves above with these
  suffixes): those moves at one given time `t`, which take as a hypothesis the closeness of the
  moved exit coordinate to `v` that
  `SymplecticGeometry.BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall`
  gives for short times.
* `BoxChainData.forall_flow_mem_of_mem_boxPieces_of_pos`: the rest of the orbit of a piece of a
  box with a positive parameter, entered later along that orbit, stays in the box.
* `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_mem_ball`
  is the forward move for all short times, with no orbit hypothesis left, when the exit
  coordinate of box `k` and the disc of box `k + 1` leave room in their boxes.
* `BoxChainData.eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos`,
  `BoxChainData.eventually_exists_flow_eq_of_read_eq_of_zero`: the orbit conditions in the last
  box that the backward move asks for, at a positive last parameter and at the parameter `0`,
  hold for all small times `t ≤ 0` when the entrance disc of the last box lies in the open box.
  Each is the case of a single point of the lemma below with the same name and the suffix
  `_of_isCompact`.
* `BoxChainData.eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos_of_isCompact`,
  `BoxChainData.eventually_exists_flow_eq_of_read_eq_of_zero_of_isCompact`: the same orbit
  conditions with one neighbourhood of times for all chains whose entrance points lie in a given
  compact subset of the open box (at a positive parameter, the points of the entrance disc that
  box `j` reads as `q.1`; at the parameter `0`, the point `(Γ j x₀ τ p 0 0, 0)`), from
  `SymplecticGeometry.eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact`.
* `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_mem_ball`:
  the backward move for all short times `t ≤ 0`, with no orbit hypothesis left, when the entrance
  disc of box `k + 1` lies in the open box. It removes the two orbit hypotheses of
  `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos` by the two
  pointwise lemmas above.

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

namespace IsSuccChart

/-- **Moving the last entrance point of a chain of the step's output forward along its orbit at
a given time.** The form at one time `t ≥ 0` of
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`: under its
hypotheses on `P`, `h`, `m`, the step through box `k + 1`, `Φ`, the charts and the chain
`(x₀, snoc τ b, snoc p q)`, suppose that every value `P (τ'', y, v'')`, with
`τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is
the image of that of `P (τ, y, v)` under the flow for the time `t` has `‖v'' - v‖ < ε` and
`‖v'' - z‖ ≤ ε'`, as `BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall`
gives for `t` close enough to `0`. Then, if `t` meets the other conditions on the time there,
there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed
there.
This form assumes neither `ε > 0` nor that the chart of box `k` reads its whole box, and of
`v` it assumes only `‖v - z‖ ≤ ε'`, not the strict bound. -/
theorem exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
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
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) r')
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r', q.2 = 0 → (D.Φ (k + 1) s q).2 = 0)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ₂ r' T).paramChains
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
        (Icc 0 a') (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y}
    (hy : y ∈ S) {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k))
    (hPx : P (τ, y, v) = (x₀, τ, p)) (hvz : v ∈ closedBall z ε')
    {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : 0 ≤ t) (hbt₁ : b * Real.exp t ≤ 1) (hbta : b * Real.exp t ≤ a')
    (hsegk : ∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k))
    (hseg : 0 < b → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 r' ×ˢ closedBall 0 r')
    (hseg₁ : b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈ closedBall 0 r' ×ˢ closedBall 0 r') :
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
  have hk : k < k + 1 := k.lt_succ_self
  have hrk : (D.updateBox (k + 1) ρ₂ r' T).r k = D.r k := D.r_updateBox_of_ne hk.ne _ _ _
  have hρk : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ k = D.ρ₀ k := D.ρ₀_updateBox_of_ne hk.ne _ _ _
  have hr₁ : (D.updateBox (k + 1) ρ₂ r' T).r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hρ₁ : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  have hT₁ : (D.updateBox (k + 1) ρ₂ r' T).T (k + 1) = T := D.T_updateBox_self _ _ _ _
  have hmA : m (τ, y) ∈ A := hE.mapsTo ⟨hτ, hy⟩
  -- The chain bounds its parameters, and so the moved ones.
  have hb : 0 ≤ b := by
    simpa using ((D.updateBox (k + 1) ρ₂ r' T).param_mem_of_mem_pieceChains hx (Fin.last _)).1
  have hτk : τ (Fin.last k) ∈ Icc 0 a' :=
    (D.updateBox (k + 1) ρ₂ r' T).param_mem_of_snoc_mem_pieceChains hx _
  have htI : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a' :=
    ⟨mul_nonneg hτk.1 (Real.exp_pos _).le, (mul_le_of_le_one_right hτk.1
      (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans hτk.2⟩
  have H :=
    HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    hΦ (hE.updateBox hk ρ₂ r' T) ((hP.updateBox hk ρ₂ r' T).update_of_lt hk _)
    (hdet.updateBox hk ρ₂ r' T) (hind.updateBox hk ρ₂ r' T) (by rwa [hrk]) (by rwa [hrk])
    (by rwa [hρk, hrk]) (by rwa [hρk, hrk]) ha₁ hm (by rwa [hr₁])
    (by rwa [hr₁]) (Function.update_self _ _ _) (Q := Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁')
    (fun q hq u hu ↦ by
      rw [hρ₁] at hu
      exact ⟨by rw [hT₁]; exact hs.negGradientFlow_read_eq q hq u hu, hs.pr_disc q hq u hu⟩)
    (fun q hq ↦ by
      rw [hρ₁, hr₁]
      exact (hs.mapsTo_disc q hq).mono_right (sdiff_subset.trans ball_subset_closedBall))
    (by rwa [hρ₁, hr₁]) (by rwa [hr₁]) hx hτ hτT hy (by rwa [hrk]) hPx hb hvz
    (fun s₀ hs₀ v'' hv'' ↦ by
      obtain ⟨s, hs', u, hu, he⟩ := hs.exists_exit_eq s₀ hs₀.2 _ hmA v'' hv''
      exact ⟨s, u, by rwa [hρ₁], ⟨⟨hs₀.2.1, hs₀.2.2.trans hs.le_τ₁⟩, hmA, hs'⟩, he⟩) (by rwa [hrk])
  rw [hrk, hr₁, hρ₁] at H
  exact H ht hbt₁ htI ⟨mul_nonneg hb (Real.exp_pos _).le, hbta⟩ hsegk hseg hseg₁

end IsSuccChart

/-- **Moving the last entrance point of a chain of the step's output forward along its orbit.**
Let `P` be a parametrization of chains through the first `k + 1` boxes
(`BoxChainData.IsParamChart`) with exit graphs `h` over the member map `m`
(`BoxChainData.HasChainExitGraphs`), whose first pieces are determined by the last entrance point
(`BoxChainData.IsDeterminedByLastEntrance`) and do not depend on the exit at a broken last box
(`BoxChainData.IsIndependentOfExitAtBrokenLast`), and let the discs `Γ'`, the slice coordinate
`pr`, the bound `a'` and the exit coordinate `ν` form a step through box `k + 1` for
`D' = D.updateBox (k + 1) ρ₂ r' T` (`BoxChainData.IsSuccChart`), with `ρ₂ ≤ r'`, as
`BoxChainData.IsParamChart.exists_succ_of_brokenChain` gives them. Let `D'` read the flow in its
boxes, let `Φ k` and `Φ (k + 1)` be semiflows on the boxes of radii `r k` and `r'` whose
time-`s` maps, `0 < s ≤ 1`, keep the unstable axis of box `k` and the stable axis of box
`k + 1`, let the charts of these boxes read them, and let `m` not depend on the last box
parameter.

Let `(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes of `D'` along the discs
`Γ₁ = Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)` with box parameters in `[0, a']`
(`BoxChainData.paramChains`) whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`, `τ k ≤ Real.exp (-T₀)`, `‖v‖ ≤ r k` and
`‖v - z‖ < ε'`. Let `ε > 0`.

Then for every time `t ≥ 0` close enough to `0` such that `b * Real.exp t ≤ a'` (the chain gives
the other bounds of the new parameters in `[0, a']`), `b * Real.exp t ≤ 1`, the orbit of
the exit coordinate of `P (τ, y, v)` under `Φ k` stays in the box over `[0, t]`, and the orbit
condition in box `k + 1` of
`BoxChainData.HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg` holds
at the radii `ρ₂` and `r'`, there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `P (τ, y, v)` in the time `t` to that of `v''` at the new
  parameter;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, with the same `y`,
  `τ''` being `τ` with the new parameter of box `k`.

A broken box stays broken: its new parameter is again `0`. -/
theorem IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg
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
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) r')
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r', q.2 = 0 → (D.Φ (k + 1) s q).2 = 0)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ₂ r' T).paramChains
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
        (Icc 0 a') (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y}
    (hy : y ∈ S) {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k))
    (hPx : P (τ, y, v) = (x₀, τ, p)) (hvz : ‖v - z‖ < ε') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → b * Real.exp t ≤ 1 → b * Real.exp t ≤ a' →
      (∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
        closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) →
      (0 < b → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
        ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
          (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 r' ×ˢ closedBall 0 r') →
      (b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
        (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈ closedBall 0 r' ×ˢ closedBall 0 r') →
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
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy hv hvz hε]
    with t hclose
  exact hs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    hP hE hdet hind hρ₂ hΦ hΦk hax hρr hγr ha₁ hm hΦk₁ hax₁ hread' hx hτ hτT hy hv hPx
    (mem_closedBall_iff_norm.2 hvz.le) hclose

/-- **A piece of box `j` with a positive parameter, entered later along its orbit.** Let the maps
`Φ i` read the flow in their boxes (`BoxChainData.ReadsFlow`), `Φ j` be a semiflow on box `j`
read by its chart, and the entrance disc `γ'` map the closed ball of radius `ρ₀ j ≤ r j` into
that of radius `r j`. Let `q` be a piece of box `j` along `γ'` with parameter `b > 0`, so with box
time `-Real.log b`, and `0 ≤ t ≤ -Real.log b`. If a point `(z₁, w)` of the box with
`‖w‖ ≤ r j` is read as the image of the entrance point of `q` under the flow for the time `t`,
then its orbit under `Φ j` stays in the box over `[0, -Real.log b - t]`: it is the rest of the
orbit of the piece. -/
theorem forall_flow_mem_of_mem_boxPieces_of_pos (hΦ : D.ReadsFlow) {j : ℕ}
    (hΦj : IsBoxSemiflow (D.Φ j) (D.r j))
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {γ' : (D.B j).unstable → (D.B j).stable}
    (hγ' : MapsTo γ' (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j))) (hρr : D.ρ₀ j ≤ D.r j)
    {X : Set ((D.B j).stable × (D.B j).unstable)} {b : ℝ} (hb : 0 < b) {q : M × M}
    (hq : q ∈ D.boxPieces j γ' X b) {t : ℝ} (ht : 0 ≤ t) (htb : t ≤ -Real.log b)
    {w : (D.B j).unstable} (hw : w ∈ closedBall 0 (D.r j))
    {z₁ : (D.B j).stable} (hz₁ : z₁ ∈ closedBall 0 (D.r j))
    (he : (D.B j).read (z₁, w) = negGradientFlow g hf t q.1) :
    ∀ u ∈ Icc 0 (-Real.log b - t),
      D.Φ j u (z₁, w) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) := by
  rw [D.boxPieces_of_pos hb] at hq
  obtain ⟨w₀, hw₀, hseg, -, rfl⟩ := D.mem_segmentPieces.1 hq
  have hy₀ : (γ' w₀, w₀) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) :=
    ⟨hγ' hw₀, closedBall_subset_closedBall hρr hw₀⟩
  have hseg' : ∀ u ∈ Icc 0 t,
      D.Φ j u (γ' w₀, w₀) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) :=
    fun u hu ↦ hseg u ⟨hu.1, hu.2.trans htb⟩
  have ht' := hseg' t ⟨ht, le_rfl⟩
  have heq : (z₁, w) = D.Φ j t (γ' w₀, w₀) :=
    (D.B j).injOn_read hread ⟨hz₁, hw⟩ ht'
      (he.trans (D.readsFlow_def.1 hΦ j t _ ht hseg'))
  intro u hu
  rw [heq, ← hΦj.map_add u hu.1 t ht _ hy₀ ht']
  exact hseg (u + t) ⟨add_nonneg hu.1 ht, by linarith [hu.2]⟩

/-- **Moving the last entrance point of a chain of the step's output forward, for all short
times.** Let `P`, `h`, `m`, the step `Γ'`, `pr`, `a'`, `ν` through box `k + 1` for
`D' = D.updateBox (k + 1) ρ₂ r' T`, the discs `Γ₁ = Function.update Γ (k + 1)
(D'.succDisc μ Γ' pr)`, the semiflows `Φ k` and `Φ (k + 1)` and the chain
`(x₀, snoc τ b, snoc p q)` be as in
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`, with
`0 ≤ ρ₂`, and let `(t, w) ↦ Φ k t w` and `(t, w) ↦ Φ (k + 1) t w` be continuous on `[0, 1]`
times the boxes of radii `r k` and `r'`. Suppose there is room in both boxes: the exit
coordinate `(h (m (τ, y)) (τ k) v, v)` of `P (τ, y, v)` lies in the open box of radius `r k`, and
the disc `D'.succDisc μ Γ' pr` on `(x₀, τ, p)` maps the closed ball of radius `ρ₂` into the open
ball of radius `r'`.

Then the orbit hypotheses of that lemma hold for every time `t ≥ 0` close enough to `0` with
`b * Real.exp t ≤ 1`, so its conclusion holds with none of them left: for every such `t` with
`b * Real.exp t ≤ a'`, the moved chain is again a
chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` that continues `P (τ'', y, v'')`, for some `v''`
with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε`, `Φ k` carrying the exit coordinate of `P (τ, y, v)` in
the time `t` to that of `v''` at the new parameter. -/
theorem IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_mem_ball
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
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) r')
    (hΦk₁c : ContinuousOn
      (fun q : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r')))
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r', q.2 = 0 → (D.Φ (k + 1) s q).2 = 0)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ₂ r' T).paramChains
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
        (Icc 0 a') (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y}
    (hy : y ∈ S) {v : (D.B k).unstable} (hv : ‖v‖ < D.r k)
    (hhv : ‖h (m (τ, y)) (τ (Fin.last k)) v‖ < D.r k)
    (hΓr : MapsTo ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr x₀ τ p b)
      (closedBall 0 ρ₂) (ball 0 r'))
    (hPx : P (τ, y, v) = (x₀, τ, p)) (hvz : ‖v - z‖ < ε') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → b * Real.exp t ≤ 1 → b * Real.exp t ≤ a' →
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
  -- The exit coordinate of box `k` stays in the box for a short time.
  have he₀ : (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
      closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k) :=
    ⟨mem_closedBall_zero_iff.2 hhv.le, mem_closedBall_zero_iff.2 hv.le⟩
  have H₁ := eventually_forall_flow_mem_of_mem_ball_of_continuousOn (Φ := D.Φ k)
    ⟨mem_ball_zero_iff.2 hhv, mem_ball_zero_iff.2 hv⟩ (hΦk.map_zero _ he₀) hΦkc
  -- The last piece, along the disc `succDisc μ Γ' pr` on `(x₀, τ, p)`.
  obtain ⟨-, -, hq, -⟩ := (D.updateBox (k + 1) ρ₂ r' T).mem_pieceChains_snoc.1 hx
  simp only [Function.update_self] at hq
  have hΓr' : MapsTo ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr x₀ τ p b)
      (closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1)))
      (closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).r (k + 1))) := by
    rw [hρ₁, hr₁]
    exact hΓr.mono_right ball_subset_closedBall
  -- At a broken box `k + 1`, the entrance coordinate stays in the box for a short time.
  have H₃ : ∀ᶠ t in 𝓝 (0 : ℝ), b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈ closedBall 0 r' ×ˢ closedBall 0 r' := by
    rcases eq_or_ne b 0 with rfl | hb0
    · have h0 := hΓr (mem_closedBall_self hρ₂0)
      have hr' : 0 < r' := pos_of_mem_ball h0
      have hy₀ : ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr x₀ τ p 0 0,
          (0 : (D.B (k + 1)).unstable)) ∈ closedBall 0 r' ×ˢ closedBall 0 r' :=
        ⟨ball_subset_closedBall h0, mem_closedBall_self hr'.le⟩
      filter_upwards [eventually_forall_flow_mem_of_mem_ball_of_continuousOn (Φ := D.Φ (k + 1))
        ⟨h0, mem_ball_self hr'⟩ (hΦk₁.map_zero _ hy₀) hΦk₁c] with t ht
      intro _ z₁ hz₁ he
      rw [(D.updateBox (k + 1) ρ₂ r' T).boxPieces_of_nonpos le_rfl] at hq
      obtain ⟨_, -, -, hq⟩ := hq
      rw [hq] at he
      rw [(D.B (k + 1)).injOn_read hread'
        ⟨hz₁, mem_closedBall_self (x := (0 : (D.B (k + 1)).unstable)) hr'.le⟩ hy₀ he]
      exact ht
    · exact Eventually.of_forall fun _ h ↦ absurd h hb0
  filter_upwards [hs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg hP hE hdet hind hρ₂
    hΦ hΦk hax hρr hγr ha₁ hm hread hΦk₁ hax₁ hread' hx hτ hτT hy
    (mem_closedBall_zero_iff.2 hv.le) hPx hvz hε, H₁, H₃] with t H h₁ h₃ ht hbt hbta
  refine H ht hbt hbta h₁ (fun hb0 w hw z₁ hz₁ he ↦ ?_) h₃
  -- At a box `k + 1` with a positive parameter, the moved entrance coordinate follows the orbit
  -- of the last piece.
  have htb : t ≤ -Real.log b := by
    have hl := Real.log_le_log (by positivity) hbt
    rw [Real.log_mul hb0.ne' (Real.exp_pos t).ne', Real.log_exp, Real.log_one] at hl
    linarith
  have := forall_flow_mem_of_mem_boxPieces_of_pos hΦ (by rwa [hr₁]) (by rwa [hr₁]) hΓr'
    (by rwa [hρ₁, hr₁]) hb0 hq ht htb (by rw [hr₁]; exact closedBall_subset_closedBall hρ₂ hw)
    (by rwa [hr₁]) he
  rwa [hr₁] at this

namespace IsSuccChart

/-- **Moving the last entrance point of a chain of the step's output back along its orbit at a
given time.** The form at one time `t ≤ 0` of
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`: under its
hypotheses on `P`, `h`, `m`, the step through box `k + 1`, `Φ`, the chart of box `k + 1`, `a'`
and the chain `(x₀, snoc τ b, snoc p q)`, suppose that every value `P (τ'', y, v'')`, with
`τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is
the image of that of `P (τ, y, v)` under the flow for the time `t` has `‖v'' - v‖ < ε` and
`‖v'' - z‖ ≤ ε'`, as `BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall`
gives for `t` close enough to `0`. Then, if `t` meets the other conditions on the time there,
there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed
there.
This form assumes neither `ε > 0` nor that the chart of box `k` reads its whole box, and of
`v` it assumes only `‖v - z‖ ≤ ε'`, not the strict bound. -/
theorem exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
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
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P) (hρ₂ : ρ₂ ≤ r') (ha' : a' ≤ a)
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
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ₂ r' T).paramChains
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
        (Icc 0 a') (k + 2))
    {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hvz : v ∈ closedBall z ε') {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : t ≤ 0) (htT : τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀))
    (htI : τ (Fin.last k) * Real.exp (-t) ≤ a')
    (hseg : 0 < b → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 r' ×ˢ closedBall 0 r')
    (hback : b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
        (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈ closedBall 0 r' ×ˢ closedBall 0 r') ∧
        D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0)) :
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
  have hk : k < k + 1 := k.lt_succ_self
  have hrk : (D.updateBox (k + 1) ρ₂ r' T).r k = D.r k := D.r_updateBox_of_ne hk.ne _ _ _
  have hρk : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ k = D.ρ₀ k := D.ρ₀_updateBox_of_ne hk.ne _ _ _
  have hr₁ : (D.updateBox (k + 1) ρ₂ r' T).r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hρ₁ : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  have hT₁ : (D.updateBox (k + 1) ρ₂ r' T).T (k + 1) = T := D.T_updateBox_self _ _ _ _
  -- The chain bounds its parameters, and so the moved ones, but for the upper bound on the
  -- parameter of box `k`, which grows when `t ≤ 0`.
  have hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a := fun j _ ↦ Icc_subset_Icc_right ha'
    ((D.updateBox (k + 1) ρ₂ r' T).param_mem_of_snoc_mem_pieceChains hx j)
  have hb : b ∈ Icc 0 a' := ((D.updateBox (k + 1) ρ₂ r' T).mem_pieceChains_snoc.1 hx).2.1
  have hτk : 0 ≤ τ (Fin.last k) := (hτ _ trivial).1
  have hmA : m (τ, y) ∈ A := hE.mapsTo ⟨hτ, hy⟩
  have H :=
    HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
    hΦ (hE.updateBox hk ρ₂ r' T) ((hP.updateBox hk ρ₂ r' T).update_of_lt hk _)
    (hdet.updateBox hk ρ₂ r' T) (hind.updateBox hk ρ₂ r' T) (by rwa [hrk]) (by rwa [hrk])
    (by rwa [hrk]) (by rwa [hrk]) (by rwa [hrk]) (by rwa [hρk, hrk]) (by rwa [hρk, hrk]) ha₁ hm
    (Function.update_self _ _ _) (Q := Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁')
    (fun q hq u hu ↦ by
      rw [hρ₁] at hu
      exact ⟨by rw [hT₁]; exact hs.negGradientFlow_read_eq q hq u hu, hs.pr_disc q hq u hu⟩)
    (fun q hq ↦ by
      rw [hρ₁, hr₁]
      exact (hs.mapsTo_disc q hq).mono_right (sdiff_subset.trans ball_subset_closedBall))
    (by rwa [hρ₁, hr₁]) (by rwa [hr₁]) hx hτ hy (by rwa [hrk]) hPx hb.1
    (hb.2.trans (ha'.trans ha₁)) hvz
    (fun s₀ hs₀ v'' hv'' ↦ by
      obtain ⟨s, hs', u, hu, he⟩ := hs.exists_exit_eq s₀ hs₀.2 _ hmA v'' hv''
      exact ⟨s, u, by rwa [hρ₁], ⟨⟨hs₀.2.1, hs₀.2.2.trans hs.le_τ₁⟩, hmA, hs'⟩, he⟩) (by rwa [hrk])
  rw [hrk, hr₁, hρ₁] at H
  exact H ht (htI.trans ha') htT ⟨mul_nonneg hτk (Real.exp_pos _).le, htI⟩
    ⟨mul_nonneg hb.1 (Real.exp_pos _).le,
      (mul_le_of_le_one_right hb.1 (Real.exp_le_one_iff.2 ht)).trans hb.2⟩ hseg hback

end IsSuccChart


/-- **Moving the last entrance point of a chain of the step's output back along its orbit.**
Let `P`, `h`, `m`, the step `Γ'`, `pr`, `a'`, `ν` through box `k + 1` for
`D' = D.updateBox (k + 1) ρ₂ r' T` and the discs `Γ₁ = Function.update Γ (k + 1)
(D'.succDisc μ Γ' pr)` be as in
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`. Let `Φ k` be a
semiflow on box `k` with the hypotheses of
`BoxChainData.HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`, let the
charts of boxes `k` and `k + 1` read their boxes of radii `r k` and `r'`, and let `m` not depend
on the last box parameter.

Let `(x₀, snoc τ b, snoc p q)` be a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose first
point and first `k + 1` pieces are those of `P (τ, y, v)`, with `y ∈ S`, `‖v‖ < r k` and
`‖v - z‖ < ε'`, and let `a' ≤ a`. Let `ε > 0`. The chain puts `τ` in `[0, a'] ^ (k + 1)`, so in
`[0, a] ^ (k + 1)`.

Then for every time `t ≤ 0` close enough to `0` such that `τ k * Real.exp (-t)` is at most
`Real.exp (-T₀)` and at most `a'` (the chain makes it nonnegative, and puts `b * Real.exp t` in
`[0, a']`), and the orbit condition in box `k + 1` of
`BoxChainData.HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos` holds
at the radii `ρ₂` and `r'`, there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `v''` at the new parameter in the time `-t` to that of
  `P (τ, y, v)`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, with the same `y`,
  `τ''` being `τ` with the new parameter of box `k`.

A broken box stays broken: its new parameter is again `0`. -/
theorem IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos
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
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P) (hρ₂ : ρ₂ ≤ r') (ha' : a' ≤ a)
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
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ₂ r' T).paramChains
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
        (Icc 0 a') (k + 2))
    {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p)) (hvz : ‖v - z‖ < ε')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) →
      τ (Fin.last k) * Real.exp (-t) ≤ a' →
      (0 < b → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
        ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
          (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 r' ×ˢ closedBall 0 r') →
      (b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
        (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) r',
          (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈ closedBall 0 r' ×ˢ closedBall 0 r') ∧
          D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0)) →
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
  -- The chain puts `τ` in `[0, a'] ^ (k + 1)`, and `a' ≤ a`.
  have hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a := fun j _ ↦ Icc_subset_Icc_right ha'
    ((D.updateBox (k + 1) ρ₂ r' T).param_mem_of_snoc_mem_pieceChains hx j)
  by_cases hτT : τ (Fin.last k) ≤ Real.exp (-T₀)
  swap
  · -- Then no time `t ≤ 0` has `τ k * Real.exp (-t) ≤ Real.exp (-T₀)`.
    filter_upwards with t ht htT
    exact absurd ((le_mul_of_one_le_right (hτ _ trivial).1
      (Real.one_le_exp (neg_nonneg.2 ht))).trans htT) hτT
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy
    (mem_closedBall_zero_iff.2 hv.le) hvz hε] with t hclose
  exact hs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
    hP hE hdet hind hρ₂ ha' hΦ hΦk hadd hcont hax hexp hρr hγr ha₁ hm hread' hx hy hv hPx
    (mem_closedBall_iff_norm.2 hvz.le) hclose

/-- **The orbit in the last box moved back for a short time, at a positive parameter,
uniformly over a compact set.** Let `D` read the flow in its boxes, let the chart of box `j`
read its box of radius `r j`, let `Φ j` be a semiflow on that box with the group law across
signs, let `K` be a compact subset of the open box of radius `r j`, and let
`(s, y) ↦ Φ j (-s) y` be continuous within `[0, 1] ×ˢ K` at each point `(0, y)`, `y ∈ K`.

Then one neighbourhood of `0` serves every chain: for every time `t ≤ 0` close enough to `0`,
the conclusion of
`BoxChainData.eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos` at `t` holds for
every chain `(x₀, snoc τ b, snoc p q)` of
`D.paramChains Γ I (j + 1)` with `b > 0` such that each entrance-disc point
`(Γ j x₀ τ p b w, w)`, `‖w‖ ≤ ρ₀ j`, that box `j` reads as `q.1` lies in `K`. -/
theorem eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos_of_isCompact
    (hΦ : D.ReadsFlow) {j : ℕ}
    (hΦj : IsBoxSemiflow (D.Φ j) (D.r j))
    (hadd : ∀ s s' : ℝ, ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j),
      D.Φ j s' y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) →
        D.Φ j (s + s') y = D.Φ j s (D.Φ j s' y))
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {K : Set ((D.B j).stable × (D.B j).unstable)} (hK : IsCompact K)
    (hKr : K ⊆ ball (0 : (D.B j).stable) (D.r j) ×ˢ ball 0 (D.r j))
    (hcont : ∀ y ∈ K, ContinuousWithinAt
      (fun s : ℝ × ((D.B j).stable × (D.B j).unstable) ↦ D.Φ j (-s.1) s.2) (Icc 0 1 ×ˢ K) (0, y))
    (I : Set ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 →
      ∀ (x₀ : M) (τ : Fin j → ℝ) (p : Fin j → M × M) (b : ℝ) (q : M × M),
        (x₀, (Fin.snoc τ b : Fin (j + 1) → ℝ), (Fin.snoc p q : Fin (j + 1) → M × M)) ∈
          D.paramChains Γ I (j + 1) → 0 < b →
        (∀ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
          (D.B j).read (Γ j x₀ τ p b w, w) = q.1 → (Γ j x₀ τ p b w, w) ∈ K) →
        ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
            closedBall (0 : (D.B j).unstable) (D.r j),
          (D.B j).read y = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ j u y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) := by
  have hKb : K ⊆ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall 0 (D.r j) :=
    hKr.trans (prod_mono ball_subset_closedBall ball_subset_closedBall)
  filter_upwards [eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact hK hKr
    (fun y hy ↦ hΦj.map_zero y (hKb hy)) (fun y hy a b ↦ hadd a b y (hKb hy)) hcont]
    with t ht ht0 x₀ τ p b q hx hb hK y hy hyq u hu
  obtain ⟨-, -, hq, -⟩ := D.mem_pieceChains_snoc.1 hx
  rw [D.boxPieces_of_pos hb] at hq
  obtain ⟨w₀, hw₀, hseg, -, rfl⟩ := D.mem_segmentPieces.1 hq
  obtain ⟨hback, hfwd, hret, hT⟩ := ht ht0 _ (hK w₀ hw₀ rfl)
  have htK := hback t ⟨le_rfl, ht0⟩
  -- Box `j` reads `Φ j t` of the entrance coordinate as the flow of the entrance point.
  have hr := D.read_eq_negGradientFlow_read_of_nonpos hΦ ht0 hfwd
  rw [hret] at hr
  obtain rfl := (D.B j).injOn_read hread hy htK (hyq.trans hr.symm)
  exact hT _ hseg u hu

/-- **The orbit in the last box of a chain moved back for a short time, at a positive
parameter.** Let `D` read the flow in its boxes, let the chart of box `j` read its box of radius
`r j`, let `Φ j` be a semiflow on that box with the group law across signs and continuous
backward orbits, and let `(x₀, snoc τ b, snoc p q)` be a chain through the first `j + 1` boxes of
`D.paramChains Γ I (j + 1)` with last parameter `b > 0`, whose entrance disc of box `j` lies in
the open box over the closed ball of radius `ρ₀ j`.

Then for every time `t ≤ 0` close enough to `0`, every point `y` of the box of radius `r j` that
box `j` reads as the image of the entrance point `q.1` under the flow for the time `t` has its
orbit under `Φ j` in the box over `[0, -Real.log b - t]`. This is the orbit hypothesis at a
positive parameter of
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`, for the
radii `r j` in place of `ρ₂ ≤ r'`.

It is the case of
`BoxChainData.eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos_of_isCompact` where
`K` is the single entrance-disc point that box `j` reads as `q.1`. -/
theorem eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos (hΦ : D.ReadsFlow) {j : ℕ}
    (hΦj : IsBoxSemiflow (D.Φ j) (D.r j))
    (hadd : ∀ s s' : ℝ, ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j),
      D.Φ j s' y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) →
        D.Φ j (s + s') y = D.Φ j s (D.Φ j s' y))
    (hcont : ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j), ContinuousOn (fun s ↦ D.Φ j (-s) y) (Icc 0 1))
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin j → ℝ} {p : Fin j → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (j + 1) → ℝ), (Fin.snoc p q : Fin (j + 1) → M × M)) ∈
      D.paramChains Γ I (j + 1))
    (hb : 0 < b)
    (hroom : ∀ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
      (Γ j x₀ τ p b w, w) ∈ ball (0 : (D.B j).stable) (D.r j) ×ˢ ball 0 (D.r j)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 →
      ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j),
        (D.B j).read y = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ j u y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) := by
  have hbox : ∀ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j), (Γ j x₀ τ p b w, w) ∈
      closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j) :=
    fun w hw ↦ ⟨ball_subset_closedBall (hroom w hw).1, ball_subset_closedBall (hroom w hw).2⟩
  obtain ⟨-, -, hq, -⟩ := D.mem_pieceChains_snoc.1 hx
  rw [D.boxPieces_of_pos hb] at hq
  obtain ⟨w₀, hw₀, -, -, hq⟩ := D.mem_segmentPieces.1 hq
  set y₀ : (D.B j).stable × (D.B j).unstable := (Γ j x₀ τ p b w₀, w₀)
  -- Over a single point, joint continuity at `(0, y₀)` is continuity of its backward orbit.
  have hc : ∀ y ∈ ({y₀} : Set ((D.B j).stable × (D.B j).unstable)), ContinuousWithinAt
      (fun s : ℝ × ((D.B j).stable × (D.B j).unstable) ↦ D.Φ j (-s.1) s.2)
      (Icc 0 1 ×ˢ {y₀}) (0, y) := by
    rintro y rfl
    exact (hcont _ (hbox w₀ hw₀) 0 ⟨le_rfl, zero_le_one⟩).prod_singleton_right
  filter_upwards [eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos_of_isCompact hΦ hΦj
    hadd hread isCompact_singleton (singleton_subset_iff.2 (hroom w₀ hw₀)) hc I] with t ht ht0
  -- Box `j` reads only the point `y₀` of the entrance disc as `q.1`.
  refine ht ht0 x₀ τ p b q hx hb fun w hw hwq ↦ ?_
  rw [hq] at hwq
  exact (D.B j).injOn_read hread (hbox w hw) (hbox w₀ hw₀) hwq

/-- **The orbit in the last box moved back for a short time, at the parameter `0`, uniformly
over a compact set.** Let `Φ j` be a semiflow on the box of radius `r j` with the group law
across signs, whose time-`(-s)` maps, `0 < s ≤ 1`, keep the stable axis on the box, let the
chart of box `j` read that box, let `K` be a compact subset of the open box of radius `r j`, and
let `(s, y) ↦ Φ j (-s) y` be continuous within `[0, 1] ×ˢ K` at each point `(0, y)`, `y ∈ K`.

Then one neighbourhood of `0` serves every chain: for every time `t ≤ 0` close enough to `0`,
the conclusion of `BoxChainData.eventually_exists_flow_eq_of_read_eq_of_zero` at `t` holds for
every chain `(x₀, snoc τ 0, snoc p q)` of
`D.paramChains Γ I (j + 1)` whose point `(Γ j x₀ τ p 0 0, 0)` of the entrance disc lies in
`K`. -/
theorem eventually_exists_flow_eq_of_read_eq_of_zero_of_isCompact {j : ℕ}
    (hΦj : IsBoxSemiflow (D.Φ j) (D.r j))
    (hadd : ∀ s s' : ℝ, ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j),
      D.Φ j s' y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) →
        D.Φ j (s + s') y = D.Φ j s (D.Φ j s' y))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j), y.2 = 0 → (D.Φ j (-s) y).2 = 0)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {K : Set ((D.B j).stable × (D.B j).unstable)} (hK : IsCompact K)
    (hKr : K ⊆ ball (0 : (D.B j).stable) (D.r j) ×ˢ ball 0 (D.r j))
    (hcont : ∀ y ∈ K, ContinuousWithinAt
      (fun s : ℝ × ((D.B j).stable × (D.B j).unstable) ↦ D.Φ j (-s.1) s.2) (Icc 0 1 ×ˢ K) (0, y))
    (I : Set ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 →
      ∀ (x₀ : M) (τ : Fin j → ℝ) (p : Fin j → M × M) (q : M × M),
        (x₀, (Fin.snoc τ 0 : Fin (j + 1) → ℝ), (Fin.snoc p q : Fin (j + 1) → M × M)) ∈
          D.paramChains Γ I (j + 1) →
        (Γ j x₀ τ p 0 0, (0 : (D.B j).unstable)) ∈ K →
        ∀ z₁ ∈ closedBall (0 : (D.B j).stable) (D.r j), (D.B j).read (z₁, 0) = q.1 →
          ∃ z₂ ∈ closedBall (0 : (D.B j).stable) (D.r j),
            (∀ u ∈ Icc 0 (-t),
              D.Φ j u (z₂, 0) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) ∧
            D.Φ j (-t) (z₂, 0) = (z₁, 0) := by
  have hKb : K ⊆ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall 0 (D.r j) :=
    hKr.trans (prod_mono ball_subset_closedBall ball_subset_closedBall)
  filter_upwards [eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact hK hKr
    (fun y hy ↦ hΦj.map_zero y (hKb hy)) (fun y hy a b ↦ hadd a b y (hKb hy))
    hcont, Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht ht1 ht0 x₀ τ p q hx hxK
  obtain ⟨-, -, hq, -⟩ := D.mem_pieceChains_snoc.1 hx
  rw [D.boxPieces_of_nonpos le_rfl] at hq
  obtain ⟨-, -, -, rfl⟩ := hq
  intro z₁ hz₁ hzq
  have hy₀K := hKb hxK
  obtain ⟨hback, hfwd, hret, -⟩ := ht ht0 _ hxK
  have htK := hback t ⟨le_rfl, ht0⟩
  -- The chart reads only one point of the box as `q.1`.
  rw [(D.B j).injOn_read hread
    (show (z₁, (0 : (D.B j).unstable)) ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j) from ⟨hz₁, ball_subset_closedBall (hKr hxK).2⟩)
    hy₀K hzq]
  -- Going back from the stable axis for a short time stays on it.
  have h₂ : (D.Φ j t (Γ j x₀ τ p 0 0, 0)).2 = 0 := by
    rcases ht0.lt_or_eq with h | rfl
    · simpa using hax (-t) ⟨neg_pos.2 h, by linarith [mem_Ioi.1 ht1]⟩ _ hy₀K rfl
    · rw [hΦj.map_zero _ hy₀K]
  refine ⟨_, htK.1, ?_⟩
  rw [show ((D.Φ j t (Γ j x₀ τ p 0 0, 0)).1, (0 : (D.B j).unstable)) =
    D.Φ j t (Γ j x₀ τ p 0 0, 0) from Prod.ext rfl h₂.symm]
  exact ⟨hfwd, hret⟩

/-- **The orbit in the last box of a chain moved back for a short time, at the parameter `0`.**
Let `Φ j` be a semiflow on the box of radius `r j` with the group law across signs and
continuous backward orbits, whose time-`(-s)` maps, `0 < s ≤ 1`, keep the stable axis on the
box, let the chart of box `j` read that box, and let `(x₀, snoc τ 0, snoc p q)` be a chain of
`D.paramChains Γ I (j + 1)` whose point `(Γ j x₀ τ p 0 0, 0)` of the entrance disc lies in the
open box.

Then for every time `t ≤ 0` close enough to `0`, every point `(z₁, 0)` of the box that box `j`
reads as the entrance point `q.1` is reached at the time `-t` from a point `(z₂, 0)` of the box
whose orbit under `Φ j` stays in the box over `[0, -t]`. This is the orbit hypothesis at the
parameter `0` of
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`, for the
radius `r j` in place of `r'`. -/
theorem eventually_exists_flow_eq_of_read_eq_of_zero {j : ℕ}
    (hΦj : IsBoxSemiflow (D.Φ j) (D.r j))
    (hadd : ∀ s s' : ℝ, ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j),
      D.Φ j s' y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) →
        D.Φ j (s + s') y = D.Φ j s (D.Φ j s' y))
    (hcont : ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j), ContinuousOn (fun s ↦ D.Φ j (-s) y) (Icc 0 1))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j), y.2 = 0 → (D.Φ j (-s) y).2 = 0)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin j → ℝ} {p : Fin j → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (j + 1) → ℝ), (Fin.snoc p q : Fin (j + 1) → M × M)) ∈
      D.paramChains Γ I (j + 1))
    (hroom : (Γ j x₀ τ p 0 0, (0 : (D.B j).unstable)) ∈
      ball (0 : (D.B j).stable) (D.r j) ×ˢ ball 0 (D.r j)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 →
      ∀ z₁ ∈ closedBall (0 : (D.B j).stable) (D.r j), (D.B j).read (z₁, 0) = q.1 →
        ∃ z₂ ∈ closedBall (0 : (D.B j).stable) (D.r j),
          (∀ u ∈ Icc 0 (-t), D.Φ j u (z₂, 0) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) ∧
          D.Φ j (-t) (z₂, 0) = (z₁, 0) := by
  have hy₀K : (Γ j x₀ τ p 0 0, (0 : (D.B j).unstable)) ∈
      closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j) :=
    ⟨ball_subset_closedBall hroom.1, ball_subset_closedBall hroom.2⟩
  set y₀ : (D.B j).stable × (D.B j).unstable := (Γ j x₀ τ p 0 0, 0)
  -- Over a single point, joint continuity at `(0, y₀)` is continuity of its backward orbit.
  have hc : ∀ y ∈ ({y₀} : Set ((D.B j).stable × (D.B j).unstable)), ContinuousWithinAt
      (fun s : ℝ × ((D.B j).stable × (D.B j).unstable) ↦ D.Φ j (-s.1) s.2)
      (Icc 0 1 ×ˢ {y₀}) (0, y) := by
    rintro y rfl
    exact (hcont _ hy₀K 0 ⟨le_rfl, zero_le_one⟩).prod_singleton_right
  filter_upwards [eventually_exists_flow_eq_of_read_eq_of_zero_of_isCompact hΦj hadd hax hread
    isCompact_singleton (singleton_subset_iff.2 hroom) hc I] with t ht ht0
  exact ht ht0 x₀ τ p q hx rfl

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
`τ k * Real.exp (-t) ≤ Real.exp (-T₀)` and `τ k * Real.exp (-t) ≤ a'`, the moved chain is
again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` that continues `P (τ'', y, v'')`, for
some `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε`, `Φ k` carrying the exit
coordinate of `v''` at the new parameter in the time `-t` to that of `P (τ, y, v)`. -/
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
    {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p)) (hvz : ‖v - z‖ < ε')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) →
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
    ha' hΦ hΦk hadd hcont hax hexp hρr hγr ha₁ hm hread hread' hx hy hv hPx hvz hε,
    H₁, H₀] with t H h₁ h₀ ht htT hta
  exact H ht htT hta
    (fun hb0 w hw z₁ hz₁ he ↦ h₁ hb0 ht (z₁, w) ⟨hz₁, closedBall_subset_closedBall hρ₂ hw⟩ he)
    (fun hb0 ↦ h₀ hb0 ht)

end BoxChainData

end SymplecticGeometry

end
