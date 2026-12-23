/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Basic

/-!
# Moving the passage between two boxes of a chain of a parametrization along its orbit

Let `P` be a parametrization of chains through the first `k + 1` boxes
(`SymplecticGeometry.BoxChainData.IsParamChart`) with exit graphs along it
(`SymplecticGeometry.BoxChainData.HasChainExitGraphs`), and let `(x₀, snoc τ b, snoc p q)` be a
chain through the first `k + 2` boxes whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, the disc of box `k + 1` being the disc `SymplecticGeometry.BoxChainData.succDisc`
of the step. This file moves the passage from box `k` to box `k + 1` of that chain along its
orbit by a time `t`, the exit point of box `k` and the entrance point of box `k + 1` together,
and finds the first `k + 1` pieces of the moved chain again as a value `P (τ'', y, v'')`. It puts
together the moves of the last exit point of `P (τ, y, v)` and the step
`SymplecticGeometry.BoxChainData.HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq`
of `ParamChainMove/Basic.lean`.

The file states each move twice, forward (`t ≥ 0`) and back (`t ≤ 0`). The form at one time `t`
takes as a hypothesis that `t` is close enough to `0` for the conclusion of
`SymplecticGeometry.BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall`
to hold at `t`: every exit coordinate `v''` reached by moving the last exit point by `t` has
`‖v'' - v‖ < ε` and `v'' ∈ closedBall z ε'`. The form with `∀ᶠ t in 𝓝 0` follows from it by
that lemma. A bound on `t` that is uniform in the chain needs the form at one time, since a
filter statement at each chain cannot be made uniform afterwards.

## Main results

* `BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`,
  `BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`:
  with both last box parameters positive, moving the passage from box `k` to box `k + 1` along
  its orbit by a time `t` gives again a chain, with the parameters `τ k * Real.exp (-t)` and
  `b * Real.exp t`, whose first `k + 1` pieces are `P (τ'', y, v'')`, for every time `t` close
  enough to `0`, with `v''` as close to `v` as asked.
* `IsIndependentOfExitAtBrokenLast.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`,
  `IsIndependentOfExitAtBrokenLast.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`:
  the same when box `k` is broken, `τ k = 0`, and `0 < b`, under
  `IsIndependentOfExitAtBrokenLast`: the parameter of box `k` stays `0`, that of box `k + 1`
  becomes `b * Real.exp t`, and the first `k + 1` pieces are `P (τ, y, v'')`.
* `IsDeterminedByLastEntrance.…_of_nonneg_of_forall_norm_sub_lt`,
  `IsIndependentOfExitAtBrokenLast.…_of_nonneg_of_forall_norm_sub_lt`, and the same with
  `_of_nonpos_of_forall_norm_sub_lt` (the four moves above with these suffixes): those moves at
  one given time `t`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

namespace IsDeterminedByLastEntrance

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` back along its orbit at a given time, on the
disc of the step.** The form at one time `t ≤ 0` of
`BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`:
under its hypotheses on `Φ`, the charts, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box
`k + 1`, the transition, the cover by the values of `ν` and the chain `(x₀, snoc τ b, snoc p q)`,
suppose that every value `P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`,
`τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is the image of that of
`P (τ, y, v)` under the flow for the time `t` has `‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other conditions on the time there, there is `v''` with
`‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0`, nor `‖v - z‖ < ε'`, nor that the chart of box `k` reads its
whole box. -/
theorem exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k)) (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : 0 < τ (Fin.last k)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 < b) (hb₁ : b ≤ 1) {z : (D.B k).unstable} {ε' : ℝ}
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : t ≤ 0) (hta : τ (Fin.last k) * Real.exp (-t) ≤ a)
    (htT : τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀))
    (htI : τ (Fin.last k) * Real.exp (-t) ∈ I) (hbtI : b * Real.exp t ∈ I)
    (hseg : ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
      D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
        (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
      (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
          (b * Real.exp t) : Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) ∧
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
        (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
          Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  obtain ⟨v'', hv'', -, hΦeq, hPeq⟩ := hdet.exists_update_negGradientFlow_eq_of_nonpos hΦ hE hP
    hΦk hρr hγr ha₁ hm hτ hτk hy hv ht hta htT
  have hs₀ : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a := ⟨by positivity, hta⟩
  obtain ⟨hlt, hv''z⟩ := hclose _ ((update_mem_pi_iff_of_mem hτ).2 fun _ ↦ hs₀)
    (by rwa [Function.update_self]) v'' hv'' (by rw [← hPeq]; simp only [Function.update_self])
  have hcov' := hcov _ ⟨hs₀, htI⟩ v'' hv''z
  rw [← hm τ hτ _ hs₀ y hy] at hcov'
  rw [hPx] at hPeq
  have hbt₁ : b * Real.exp t ≤ 1 :=
    (mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.2 ht)).trans hb₁
  exact ⟨v'', hv'', hlt, hΦeq,
    hE.snoc_negGradientFlow_mem_paramChains_of_eq hΦ hP hΓ hν hΓr hρr₁ hread' hx hτ hy hb hb₁
      hbt₁ hbtI hs₀ htI hv'' hPeq hcov' hseg, hPeq.symm⟩

end IsDeterminedByLastEntrance

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` back along its orbit, on the disc of the
step.** Let `P` be a parametrization of chains through the first `k + 1` boxes
(`BoxChainData.IsParamChart`) along the discs `Γ`, with exit graphs `h` over the member map `m`
(`BoxChainData.HasChainExitGraphs`), whose first pieces are determined by the last entrance point
(`BoxChainData.IsDeterminedByLastEntrance`), under the hypotheses of
`BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos`, and let the
chart of box `k` read its whole box. Let the disc of box `k + 1` and the transition be as in
`BoxChainData.HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq`.

Let `(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in
`I` (`BoxChainData.paramChains`) whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, with `0 < τ k` and `0 < b ≤ 1`. Let `‖v - z‖ < ε'`, and suppose that, for every
box parameter `s₀ ∈ [0, a] ∩ I`, every `v''` with `‖v'' - z‖ ≤ ε'` is a value
`ν s₀ (m (τ, y)) s u` with `(s₀, m (τ, y), s) ∈ Q` and `‖u‖ ≤ ρ₀ (k + 1)`. Let `ε > 0`.

Then for every time `t ≤ 0` close enough to `0` such that `τ k * Real.exp (-t)` is at most `a`
and `Real.exp (-T₀)` and lies in `I`, as does `b * Real.exp t`, and such that the orbit of
`Φ (k + 1)` from every point of box `k + 1` read as `negGradientFlow g hf t q.1`, with stable
part of norm at most `r (k + 1)` and unstable part of norm at most `ρ₀ (k + 1)`, stays in the
box over the new box time `-Real.log b - t`, there is `v''` with `‖v''‖ ≤ r k` and
`‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `v''` at the new parameter in the time `-t` to that of
  `P (τ, y, v)`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, `τ''` being `τ` with
  the new parameter of box `k`. -/
theorem IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k)) (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : 0 < τ (Fin.last k)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 < b) (hb₁ : b ≤ 1) {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ a →
      τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) → τ (Fin.last k) * Real.exp (-t) ∈ I →
      b * Real.exp t ∈ I →
      (∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
          (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
            (b * Real.exp t) : Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          D.paramChains Γ I (k + 2) ∧
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
          (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
            Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  by_cases hτT : τ (Fin.last k) ≤ Real.exp (-T₀)
  swap
  · -- Then no time `t ≤ 0` has `τ k * Real.exp (-t) ≤ Real.exp (-T₀)`.
    filter_upwards with t ht _ htT
    exact absurd ((le_mul_of_one_le_right hτk.le (Real.one_le_exp (neg_nonneg.2 ht))).trans htT)
      hτT
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy hv hvz hε]
    with t hclose
  exact hdet.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt hΦ hE hP
    hΦk hρr hγr ha₁ hm hΓ hν hΓr hρr₁ hread' hx hτ hτk hy hv hPx hb hb₁ hcov hclose

namespace IsDeterminedByLastEntrance

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` forward along its orbit at a given time, on
the disc of the step.** The form at one time `t ≥ 0` of
`BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`:
under its hypotheses on `Φ`, the charts, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box
`k + 1`, the transition, the cover by the values of `ν` and the chain `(x₀, snoc τ b, snoc p q)`,
suppose that every value `P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`,
`τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is the image of that of
`P (τ, y, v)` under the flow for the time `t` has `‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other conditions on the time there, there is `v''` with
`‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0`, nor `‖v - z‖ < ε'`, nor that the chart of box `k` reads its
whole box. -/
theorem exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k)) (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : 0 < τ (Fin.last k))
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 < b) {z : (D.B k).unstable} {ε' : ℝ}
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : 0 ≤ t) (hbt₁ : b * Real.exp t ≤ 1) (htI : τ (Fin.last k) * Real.exp (-t) ∈ I)
    (hbtI : b * Real.exp t ∈ I)
    (hsegk : ∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k))
    (hseg : ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
      D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
        (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
      (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
          (b * Real.exp t) : Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) ∧
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
        (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
          Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  obtain ⟨v'', hv'', hΦeq, hPeq⟩ := hdet.exists_update_negGradientFlow_eq_of_nonneg hΦ hE hP
    hΦk hρr hγr ha₁ hm hτ hτk hτT hy hv ht hsegk
  have hle : τ (Fin.last k) * Real.exp (-t) ≤ τ (Fin.last k) :=
    mul_le_of_le_one_right hτk.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))
  have hs₀ : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a := ⟨by positivity, hle.trans (hτ _ trivial).2⟩
  obtain ⟨hlt, hv''z⟩ := hclose _ ((update_mem_pi_iff_of_mem hτ).2 fun _ ↦ hs₀)
    (by rw [Function.update_self]; exact hle.trans hτT) v'' hv''
    (by rw [← hPeq]; simp only [Function.update_self])
  have hcov' := hcov _ ⟨hs₀, htI⟩ v'' hv''z
  rw [← hm τ hτ _ hs₀ y hy] at hcov'
  rw [hPx] at hPeq
  have hb₁ : b ≤ 1 := (le_mul_of_one_le_right hb.le (Real.one_le_exp ht)).trans hbt₁
  exact ⟨v'', hv'', hlt, hΦeq,
    hE.snoc_negGradientFlow_mem_paramChains_of_eq hΦ hP hΓ hν hΓr hρr₁ hread' hx hτ hy hb hb₁
      hbt₁ hbtI hs₀ htI hv'' hPeq hcov' hseg, hPeq.symm⟩

end IsDeterminedByLastEntrance

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` forward along its orbit, on the disc of the
step.** Under the hypotheses of
`BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`
on `Φ`, the charts, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the transition
and the cover by the values of `ν`, let `(x₀, snoc τ b, snoc p q)` be a chain through the
first `k + 2` boxes with box parameters in `I` whose first point and first `k + 1` pieces are
those of `P (τ, y, v)`, with `0 < τ k ≤ Real.exp (-T₀)` and `0 < b`, and let `‖v - z‖ < ε'`
and `ε > 0`.

Then for every time `t ≥ 0` close enough to `0` such that `b * Real.exp t ≤ 1`, the new
parameters `τ k * Real.exp (-t)` and `b * Real.exp t` lie in `I`, the orbit of the exit
coordinate `(h (m (τ, y)) (τ k) v, v)` of `P (τ, y, v)` under `Φ k` stays in the box over
`[0, t]`, and the orbit of `Φ (k + 1)` from every point of box `k + 1` read as
`negGradientFlow g hf t q.1`, with stable part of norm at most `r (k + 1)` and unstable part of
norm at most `ρ₀ (k + 1)`, stays in the box over the new box time `-Real.log b - t`, there is
`v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `P (τ, y, v)` in the time `t` to that of `v''` at the new
  parameter;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, `τ''` being `τ` with
  the new parameter of box `k`. -/
theorem IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k)) (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : 0 < τ (Fin.last k))
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 < b) {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → b * Real.exp t ≤ 1 → τ (Fin.last k) * Real.exp (-t) ∈ I →
      b * Real.exp t ∈ I →
      (∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
        closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) →
      (∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
          (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
            (b * Real.exp t) : Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          D.paramChains Γ I (k + 2) ∧
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
          (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
            Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy hv hvz hε]
    with t hclose
  exact hdet.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    hΦ hE hP hΦk hρr hγr ha₁ hm hΓ hν hΓr hρr₁ hread' hx hτ hτk hτT hy hv hPx hb hcov hclose

variable {D} in
/-- The common step of
`BoxChainData.IsIndependentOfExitAtBrokenLast.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`
and `…_of_nonneg`: when box `k` is broken, `τ k = 0`, and moving the exit point of box `k` of
`P (τ, y, v)` by the flow for the time `t` gives `P (τ, y, v'')` with `v''` covered by the values
of `ν`, `BoxChainData.HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq` applies
with the parameter `0` of box `k`, since updating `τ` at its last index to `0` gives `τ`. -/
private theorem HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_last_eq_zero
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hPx : P (τ, y, v) = (x₀, τ, p)) (hb : 0 < b) (hb₁ : b ≤ 1) {t : ℝ}
    (hbt₁ : b * Real.exp t ≤ 1) (hbtI : b * Real.exp t ∈ I) {v'' : (D.B k).unstable}
    (hv'' : v'' ∈ closedBall 0 (D.r k))
    (hPeq : ((P (τ, y, v)).1, τ,
      Function.update (P (τ, y, v)).2.2 (Fin.last k)
        (((P (τ, y, v)).2.2 (Fin.last k)).1,
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2)) = P (τ, y, v''))
    {z : (D.B k).unstable} {ε' : ℝ}
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ((0 : ℝ), m (τ, y), s) ∈ Q ∧ ν 0 (m (τ, y)) s u = v'')
    (hv''z : v'' ∈ closedBall z ε')
    (hseg : ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    (x₀, (Fin.snoc τ (b * Real.exp t) : Fin (k + 2) → ℝ),
      (Fin.snoc (Function.update p (Fin.last k)
          ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
        (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2) := by
  have hupd : Function.update τ (Fin.last k) 0 = τ := Function.update_eq_self_iff.2 hτk.symm
  -- The parameter `0 = τ k` of box `k` lies in `[0, a]` and in `I`.
  have h0I : (0 : ℝ) ∈ I := by
    rw [← hτk]
    exact D.param_mem_of_snoc_mem_pieceChains hx (Fin.last k)
  have h0a : (0 : ℝ) ∈ Icc 0 a := hτk ▸ hτ (Fin.last k) trivial
  rw [hPx] at hPeq
  have hmem := hE.snoc_negGradientFlow_mem_paramChains_of_eq hΦ hP hΓ hν hΓr hρr₁ hread' hx hτ hy
    hb hb₁ hbt₁ hbtI (s₀ := 0) h0a h0I hv'' (by rw [hupd]; exact hPeq)
    (by rw [hupd]; exact hcov v'' hv''z) hseg
  rwa [hupd] at hmem

namespace IsIndependentOfExitAtBrokenLast

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` back along its orbit at a given time, on the
disc of the step, when box `k` is broken.** The form at one time `t ≤ 0` of
`IsIndependentOfExitAtBrokenLast.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`:
under its hypotheses on `Φ`, `P`, `h`, `m`, the chart of box `k + 1`, the disc
`succDisc μ Γ' pr` of box `k + 1`, the transition, the cover by the values of `ν` and the chain
`(x₀, snoc τ b, snoc p q)`, with `τ k = 0` and `‖v‖ < r k`, suppose that every value
`P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`,
whose last exit point is the image of that of `P (τ, y, v)` under the flow for the time `t` has
`‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other conditions on the time there, there is `v''` with
`‖v''‖ ≤ ‖v‖` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0`, nor `‖v - z‖ < ε'`, nor that the chart of box `k` reads its
whole box. -/
theorem exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
    (h₀ : ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), D.Φ k 0 q = q)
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
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 < b) (hb₁ : b ≤ 1) {z : (D.B k).unstable} {ε' : ℝ}
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ((0 : ℝ), m (τ, y), s) ∈ Q ∧ ν 0 (m (τ, y)) s u = v'')
    {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : t ≤ 0) (hbtI : b * Real.exp t ∈ I)
    (hseg : ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    ∃ v'' : (D.B k).unstable, ‖v''‖ ≤ ‖v‖ ∧ ‖v'' - v‖ < ε ∧
      (∀ u ∈ Icc 0 (-t), D.Φ k u (0, v'') ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) ∧
      D.Φ k (-t) (0, v'') = (0, v) ∧
      (x₀, (Fin.snoc τ (b * Real.exp t) : Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) ∧
      P (τ, y, v'') =
        (x₀, τ, Function.update p (Fin.last k)
          ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := hτk ▸ (Real.exp_pos _).le
  obtain ⟨v'', hv''v, hsegk, hΦeq, hPeq⟩ := hind.exists_update_negGradientFlow_eq_of_nonpos hΦ hE
    hP h₀ hadd hcont hax hexp hτ hτk hy hv ht
  have hv'' : v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k) :=
    mem_closedBall_zero_iff.2 (hv''v.trans hv.le)
  have hbt₁ : b * Real.exp t ≤ 1 :=
    (mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.2 ht)).trans hb₁
  obtain ⟨hlt, hv''z⟩ := hclose τ hτ hτT v'' hv'' (by rw [← hPeq]; simp only [Function.update_self])
  exact ⟨v'', hv''v, hlt, hsegk, hΦeq,
    hE.snoc_negGradientFlow_mem_paramChains_of_last_eq_zero hΦ hP hΓ hν hΓr hρr₁ hread' hx hτ
      hτk hy hPx hb hb₁ hbt₁ hbtI hv'' hPeq hcov hv''z hseg, by rw [← hPeq, hPx]⟩

end IsIndependentOfExitAtBrokenLast

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` back along its orbit, on the disc of the
step, when box `k` is broken.** Let `P` be a parametrization of chains through the first `k + 1`
boxes (`BoxChainData.IsParamChart`) along the discs `Γ`, with exit graphs `h` over the member map
`m` (`BoxChainData.HasChainExitGraphs`), whose first point and first `k` pieces do not depend on
the exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`), under the
hypotheses on `Φ k` of
`BoxChainData.IsIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonpos`, and
let the chart of box `k` read its whole box. Let the disc of box `k + 1` and the transition be as
in `BoxChainData.HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq`.

Let `(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in
`I` (`BoxChainData.paramChains`) whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, with `τ k = 0`, `‖v‖ < r k` and `0 < b ≤ 1`. Let `‖v - z‖ < ε'`, and suppose
that every `v''` with `‖v'' - z‖ ≤ ε'` is a value `ν 0 (m (τ, y)) s u` at the box parameter `0`,
with `(0, m (τ, y), s) ∈ Q` and `‖u‖ ≤ ρ₀ (k + 1)`. Let `ε > 0`.

Then for every time `t ≤ 0` close enough to `0` such that `b * Real.exp t` lies in `I`, and such
that the orbit of `Φ (k + 1)` from every point of box `k + 1` read as `negGradientFlow g hf t q.1`,
with stable part of norm at most `r (k + 1)` and unstable part of norm at most `ρ₀ (k + 1)`, stays
in the box over the new box time `-Real.log b - t`, there is `v''` with `‖v''‖ ≤ ‖v‖` and
`‖v'' - v‖ < ε` such that:
* the orbit of `(0, v'')` under `Φ k` stays in the box over `[0, -t]` and reaches `(0, v)` at the
  time `-t`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, the parameter of box `k` staying `0` and that of box `k + 1` becoming `b * Real.exp t`,
  gives again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ, y, v'')`. -/
theorem IsIndependentOfExitAtBrokenLast.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
    (h₀ : ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), D.Φ k 0 q = q)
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
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 < b) (hb₁ : b ≤ 1) {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ((0 : ℝ), m (τ, y), s) ∈ Q ∧ ν 0 (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → b * Real.exp t ∈ I →
      (∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
      ∃ v'' : (D.B k).unstable, ‖v''‖ ≤ ‖v‖ ∧ ‖v'' - v‖ < ε ∧
        (∀ u ∈ Icc 0 (-t), D.Φ k u (0, v'') ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) ∧
        D.Φ k (-t) (0, v'') = (0, v) ∧
        (x₀, (Fin.snoc τ (b * Real.exp t) : Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          D.paramChains Γ I (k + 2) ∧
        P (τ, y, v'') =
          (x₀, τ, Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hvr : v ∈ closedBall (0 : (D.B k).unstable) (D.r k) := mem_closedBall_zero_iff.2 hv.le
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := hτk ▸ (Real.exp_pos _).le
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy hvr hvz hε]
    with t hclose
  exact hind.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt hΦ hE hP
    h₀ hadd hcont hax hexp hΓ hν hΓr hρr₁ hread' hx hτ hτk hy hv hPx hb hb₁ hcov hclose

namespace IsIndependentOfExitAtBrokenLast

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` forward along its orbit at a given time, on
the disc of the step, when box `k` is broken.** The form at one time `t ≥ 0` of
`IsIndependentOfExitAtBrokenLast.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`:
under its hypotheses on `Φ`, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition, the cover by the values of `ν` and the chain `(x₀, snoc τ b, snoc p q)`, with
`τ k = 0`, suppose that every value `P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`,
`τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is the image of that of
`P (τ, y, v)` under the flow for the time `t` has `‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other conditions on the time there, there is `v''` with
`‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0`, nor `‖v - z‖ < ε'`, nor that the chart of box `k` reads its
whole box. -/
theorem exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 < b) {z : (D.B k).unstable} {ε' : ℝ}
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ((0 : ℝ), m (τ, y), s) ∈ Q ∧ ν 0 (m (τ, y)) s u = v'')
    {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : 0 ≤ t) (hbt₁ : b * Real.exp t ≤ 1) (hbtI : b * Real.exp t ∈ I)
    (hsegk : ∀ u ∈ Icc 0 t, D.Φ k u (0, v) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k))
    (hseg : ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
      D.Φ k t (0, v) = (0, v'') ∧
      (x₀, (Fin.snoc τ (b * Real.exp t) : Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) ∧
      P (τ, y, v'') =
        (x₀, τ, Function.update p (Fin.last k)
          ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := hτk ▸ (Real.exp_pos _).le
  obtain ⟨v'', hv'', hΦeq, hPeq⟩ := hind.exists_update_negGradientFlow_eq_of_nonneg hΦ hE hP hΦk
    hax hτ hτk hy hv ht hsegk
  have hb₁ : b ≤ 1 := (le_mul_of_one_le_right hb.le (Real.one_le_exp ht)).trans hbt₁
  obtain ⟨hlt, hv''z⟩ := hclose τ hτ hτT v'' hv'' (by rw [← hPeq]; simp only [Function.update_self])
  exact ⟨v'', hv'', hlt, hΦeq,
    hE.snoc_negGradientFlow_mem_paramChains_of_last_eq_zero hΦ hP hΓ hν hΓr hρr₁ hread' hx hτ
      hτk hy hPx hb hb₁ hbt₁ hbtI hv'' hPeq hcov hv''z hseg, by rw [← hPeq, hPx]⟩

end IsIndependentOfExitAtBrokenLast

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` forward along its orbit, on the disc of the
step, when box `k` is broken.** Under the hypotheses of
`BoxChainData.IsIndependentOfExitAtBrokenLast.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`
on `P`, `h`, `m`, the chart of box `k`, the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition and the cover by the values of `ν`, let `Φ k` be a semiflow on box `k` whose time-`s`
maps, `0 < s ≤ 1`, keep the unstable axis, in place of the hypotheses there on `Φ k`.
Let `(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in
`I` whose first point and first `k + 1` pieces are those of `P (τ, y, v)`, with `τ k = 0`,
`‖v‖ ≤ r k` and `0 < b`, and let `‖v - z‖ < ε'` and `ε > 0`.

Then for every time `t ≥ 0` close enough to `0` such that `b * Real.exp t ≤ 1` and lies in `I`,
the orbit of `(0, v)` under `Φ k` stays in the box over `[0, t]`, and the orbit of `Φ (k + 1)`
from every point of box `k + 1` read as `negGradientFlow g hf t q.1`, with stable part of norm at
most `r (k + 1)` and unstable part of norm at most `ρ₀ (k + 1)`, stays in the box over the new box
time `-Real.log b - t`, there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries `(0, v)` in the time `t` to `(0, v'')`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, the parameter of box `k` staying `0` and that of box `k + 1` becoming `b * Real.exp t`,
  gives again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ, y, v'')`. -/
theorem IsIndependentOfExitAtBrokenLast.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {pr : (D.B (k + 1)).stable → W}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) {Q : Set (ℝ × X × W)}
    (hν : ∀ q ∈ Q, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓr : ∀ q ∈ Q, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (hρr₁ : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 < b) {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ((0 : ℝ), m (τ, y), s) ∈ Q ∧ ν 0 (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → b * Real.exp t ≤ 1 → b * Real.exp t ∈ I →
      (∀ u ∈ Icc 0 t, D.Φ k u (0, v) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) →
      (∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k t (0, v) = (0, v'') ∧
        (x₀, (Fin.snoc τ (b * Real.exp t) : Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          D.paramChains Γ I (k + 2) ∧
        P (τ, y, v'') =
          (x₀, τ, Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := hτk ▸ (Real.exp_pos _).le
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy hv hvz hε]
    with t hclose
  exact hind.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    hΦ hE hP hΦk hax hΓ hν hΓr hρr₁ hread' hx hτ hτk hy hv hPx hb hcov hclose

end BoxChainData

end SymplecticGeometry

end
