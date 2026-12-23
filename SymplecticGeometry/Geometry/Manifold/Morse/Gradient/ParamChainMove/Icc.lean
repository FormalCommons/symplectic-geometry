/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.ExitGraphs
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Broken
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Passage

/-!
# Moving the passage between two boxes along its orbit, for all box parameters

Let `P` parametrize chains through the first `k + 1` boxes
(`SymplecticGeometry.BoxChainData.IsParamChart`) with exit graphs
(`SymplecticGeometry.BoxChainData.HasChainExitGraphs`), and let the disc of box `k + 1` be the disc
`SymplecticGeometry.BoxChainData.succDisc` of the step. `ParamChainMove/Passage.lean` and
`ParamChainMove/Broken.lean` move the passage from box `k` to box `k + 1` of a chain
`(x₀, snoc τ b, snoc p q)` through `k + 2` boxes along its orbit, in four cases: each of the box
parameters `τ k` and `b` is positive or `0`. This file puts the four cases together, for each sign
of the time `t`, into one statement for all box parameters `τ k ∈ [0, a]` and `b ∈ [0, 1]`. The
parameters become `τ k * Real.exp (-t)` and `b * Real.exp t`, so a broken box stays broken, and
the moved first `k + 1` pieces are again a value `P (τ'', y, v'')` with `v''` close to `v`.

The hypotheses are those of the four cases together: `P` is determined by its last entrance
point (`SymplecticGeometry.BoxChainData.IsDeterminedByLastEntrance`), for a positive box `k`, and
its first pieces do not depend on the exit at a broken box `k`
(`SymplecticGeometry.BoxChainData.IsIndependentOfExitAtBrokenLast`). The condition on the orbit
in box `k + 1` differs between a positive and a broken box `k + 1`, so it is asked in each case.

## Main results

* `BoxChainData.HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`: the
  move back along the orbit, `t ≤ 0`.
* `BoxChainData.HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`: the
  move forward along the orbit, `t ≥ 0`.
* `HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt`,
  `HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt`:
  the two moves at one given time `t`, which take as a hypothesis the closeness of the moved
  exit coordinate to `v` that
  `SymplecticGeometry.BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall`
  gives for short times.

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

namespace HasChainExitGraphs

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` back along its orbit at a given time, on the
disc of the step, for all box parameters.** The form at one time `t ≤ 0` of
`BoxChainData.HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`: under
its hypotheses on `Φ`, the chart of box `k + 1`, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of
box `k + 1`, the transition, the cover by the values of `ν` and the chain
`(x₀, snoc τ b, snoc p q)`, suppose that every value `P (τ'', y, v'')`, with
`τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is
the image of that of `P (τ, y, v)` under the flow for the time `t` has `‖v'' - v‖ < ε` and
`‖v'' - z‖ ≤ ε'`, as `BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall`
gives for `t` close enough to `0`. Then, if `t` meets the other conditions on the time there,
there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0` nor that the chart of box `k` reads its whole box, and of
`v` it assumes only `‖v - z‖ ≤ ε'`, not the strict bound. -/
theorem exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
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
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) {z : (D.B k).unstable} {ε' : ℝ} (hvz : v ∈ closedBall z ε')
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
    (hseg : 0 < b → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1)))
    (hback : b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) ∧
        D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0)) :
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
  have hvr : v ∈ closedBall (0 : (D.B k).unstable) (D.r k) := mem_closedBall_zero_iff.2 hv.le
  rcases (hτ (Fin.last k) trivial).1.eq_or_lt with hτk | hτk
  · -- Box `k` is broken: its parameter stays `0`, and the exit graphs vanish there.
    have hτk' := hτk.symm
    have hupd : Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)) = τ := by
      rw [hτk', zero_mul]; exact Function.update_eq_self_iff.2 hτk'.symm
    have hh : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        h (m (τ, y)) (τ (Fin.last k)) w = 0 := fun w hw ↦ by
      rw [hτk']; exact hE.isBoxExitGraphs.apply_zero (hE.mapsTo ⟨hτ, hy⟩) hw
    have hτh : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) w = 0 := fun w hw ↦ by
      rw [hτk', zero_mul, ← hτk']; exact hh w hw
    rcases hb.eq_or_lt with rfl | hb
    · obtain ⟨v'', hv'', hlt, hΦeq, hx'', hP''⟩ :=
        hind.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
          hΦ hE hP hΦk.map_zero hadd hcont hax hexp hΓ hν hΓr hρr₁ hread' hx hτ hτk' hy hv hPx
          hvz (hcov _ ⟨hτ _ trivial, D.param_mem_of_snoc_mem_pieceChains hx _⟩) hclose ht
          (hback rfl)
      refine ⟨v'', hv'', hlt, by rw [hτh v'' hv'', hh v hvr]; exact hΦeq, ?_, hP''⟩
      rwa [zero_mul]
    · have h0I : (0 : ℝ) ∈ I := hτk' ▸ D.param_mem_of_snoc_mem_pieceChains hx (Fin.last k)
      have hcov₀ := hcov 0 ⟨⟨le_rfl, hτk' ▸ (hτ _ trivial).2⟩, h0I⟩
      obtain ⟨v'', hv''v, hlt, -, hΦeq, hx'', hP''⟩ :=
        hind.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
          hΦ hE hP hΦk.map_zero hadd hcont hax hexp hΓ hν hΓr hρr₁ hread' hx hτ hτk' hy hv hPx hb
          hb₁ hcov₀ hclose ht hbtI (hseg hb)
      have hv'' : v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k) :=
        mem_closedBall_zero_iff.2 (hv''v.trans hv.le)
      refine ⟨v'', hv'', hlt, by rw [hτh v'' hv'', hh v hvr]; exact hΦeq, ?_, ?_⟩
      · rwa [hupd]
      · rwa [hupd]
  · rcases hb.eq_or_lt with rfl | hb
    · obtain ⟨v'', hv'', hlt, hΦeq, hx'', hP''⟩ :=
        hdet.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
          hΦ hE hP hΦk hρr hγr ha₁ hm hΓ hν hΓr hρr₁ hread' hx hτ hτk hy hvr hPx hvz hcov hclose
          ht hta htT htI (hback rfl)
      exact ⟨v'', hv'', hlt, hΦeq, by rwa [zero_mul], hP''⟩
    · exact hdet.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
        hΦ hE hP hΦk hρr hγr ha₁ hm hΓ hν hΓr hρr₁ hread' hx hτ hτk hy hvr hPx hb hb₁ hcov hclose
        ht hta htT htI hbtI (hseg hb)

end HasChainExitGraphs

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` back along its orbit, on the disc of the
step, for all box parameters.** Let `P` be a parametrization of chains through the first `k + 1`
boxes (`BoxChainData.IsParamChart`) along the discs `Γ`, with exit graphs `h` over the member map
`m` (`BoxChainData.HasChainExitGraphs`), whose first pieces are determined by the last entrance
point (`BoxChainData.IsDeterminedByLastEntrance`) and do not depend on the exit at a broken last
box (`BoxChainData.IsIndependentOfExitAtBrokenLast`). Let `Φ k` be a semiflow on box `k` with
the hypotheses of
`BoxChainData.IsIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonpos`, let
`ρ₀ k`, the discs `γ` and `a` be as in
`BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos`, let
`m` not depend on the last box parameter, let the charts of boxes `k` and `k + 1` read their
whole boxes, and let the disc `succDisc μ Γ' pr` of box `k + 1`, the transition and the cover by
the values of `ν` be as in
`BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`.

Let `(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in
`I` (`BoxChainData.paramChains`) whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`, `0 ≤ b ≤ 1` and `‖v‖ < r k`. Let `‖v - z‖ < ε'` and
`ε > 0`.

Then for every time `t ≤ 0` close enough to `0` such that `τ k * Real.exp (-t)` is at most `a`
and `Real.exp (-T₀)` and lies in `I`, as does `b * Real.exp t`, and such that
* if `0 < b`, the orbit of `Φ (k + 1)` from every point of box `k + 1` read as
  `negGradientFlow g hf t q.1`, with stable part of norm at most `r (k + 1)` and unstable part of
  norm at most `ρ₀ (k + 1)`, stays in the box over the new box time `-Real.log b - t`;
* if `b = 0`, every point `(z₁, 0)` of the stable axis of box `k + 1` with `‖z₁‖ ≤ r (k + 1)`
  read as the entrance point `q.1` is the image under `Φ (k + 1)` in the time `-t` of a point
  `(z₂, 0)` with `‖z₂‖ ≤ r (k + 1)` whose orbit stays in the box over `[0, -t]`,

there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `v''` at the new parameter in the time `-t` to that of
  `P (τ, y, v)`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, `τ''` being `τ` with
  the new parameter of box `k`.

A broken box stays broken: its new parameter is again `0`. -/
theorem HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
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
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ a →
      τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) → τ (Fin.last k) * Real.exp (-t) ∈ I →
      b * Real.exp t ∈ I →
      (0 < b → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
      (b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈
            closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) ∧
          D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0)) →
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
    exact absurd ((le_mul_of_one_le_right (hτ _ trivial).1
      (Real.one_le_exp (neg_nonneg.2 ht))).trans htT) hτT
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy
    (mem_closedBall_zero_iff.2 hv.le) hvz hε] with t hclose
  exact hE.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt hΦ hP hdet
    hind hΦk hadd hcont hax hexp hρr hγr ha₁ hm hΓ hν hΓr hρr₁ hread' hx hτ hy hv hPx hb hb₁
    (mem_closedBall_iff_norm.2 hvz.le) hcov hclose

namespace HasChainExitGraphs

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` forward along its orbit at a given time, on
the disc of the step, for all box parameters.** The form at one time `t ≥ 0` of
`BoxChainData.HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`: under
its hypotheses on `Φ`, the charts, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition, the cover by the values of `ν` and the chain `(x₀, snoc τ b, snoc p q)`, suppose
that every value `P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and
`‖v''‖ ≤ r k`, whose last exit point is the image of that of `P (τ, y, v)` under the flow for the
time `t` has `‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other conditions on the time there, there is `v''` with
`‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0` nor that the chart of box `k` reads its whole box, and of
`v` it assumes only `‖v - z‖ ≤ ε'`, not the strict bound. -/
theorem exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) (D.r (k + 1)))
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)), q.2 = 0 → (D.Φ (k + 1) s q).2 = 0)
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
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y}
    (hy : y ∈ S) {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k))
    (hPx : P (τ, y, v) = (x₀, τ, p)) (hb : 0 ≤ b) {z : (D.B k).unstable} {ε' : ℝ}
    (hvz : v ∈ closedBall z ε')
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
    (hseg : 0 < b → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1)))
    (hseg₁ : b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈
        closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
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
  rcases (hτ (Fin.last k) trivial).1.eq_or_lt with hτk | hτk
  · -- Box `k` is broken: its parameter stays `0`, and the exit graphs vanish there.
    have hτk' := hτk.symm
    have hupd : Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)) = τ := by
      rw [hτk', zero_mul]; exact Function.update_eq_self_iff.2 hτk'.symm
    have hh : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        h (m (τ, y)) (τ (Fin.last k)) w = 0 := fun w hw ↦ by
      rw [hτk']; exact hE.isBoxExitGraphs.apply_zero (hE.mapsTo ⟨hτ, hy⟩) hw
    have hτh : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) w = 0 := fun w hw ↦ by
      rw [hτk', zero_mul, ← hτk']; exact hh w hw
    rcases hb.eq_or_lt with rfl | hb
    · obtain ⟨v'', hv'', hlt, hΦeq, hx'', hP''⟩ :=
        hind.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
          hΦ hE hP hΦk hax hΦk₁ hax₁ hΓ hν hΓr hρr₁ hread' hx hτ hτk' hy hv hPx hvz
          (hcov _ ⟨hτ _ trivial, D.param_mem_of_snoc_mem_pieceChains hx _⟩) hclose ht
          (by simpa only [hh v hv] using hsegk) (hseg₁ rfl)
      refine ⟨v'', hv'', hlt, by rw [hτh v'' hv'', hh v hv]; exact hΦeq, ?_, hP''⟩
      rwa [zero_mul]
    · have h0I : (0 : ℝ) ∈ I := hτk' ▸ D.param_mem_of_snoc_mem_pieceChains hx (Fin.last k)
      have hcov₀ := hcov 0 ⟨⟨le_rfl, hτk' ▸ (hτ _ trivial).2⟩, h0I⟩
      obtain ⟨v'', hv'', hlt, hΦeq, hx'', hP''⟩ :=
        hind.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
          hΦ hE hP hΦk hax hΓ hν hΓr hρr₁ hread' hx hτ hτk' hy hv hPx hb hcov₀ hclose ht hbt₁ hbtI
          (by simpa only [hh v hv] using hsegk) (hseg hb)
      refine ⟨v'', hv'', hlt, by rw [hτh v'' hv'', hh v hv]; exact hΦeq, ?_, ?_⟩
      · rwa [hupd]
      · rwa [hupd]
  · rcases hb.eq_or_lt with rfl | hb
    · obtain ⟨v'', hv'', hlt, hΦeq, hx'', hP''⟩ :=
        hdet.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
          hΦ hE hP hΦk hρr hγr ha₁ hm hΦk₁ hax₁ hΓ hν hΓr hρr₁ hread' hx hτ hτk hτT hy hv hPx hvz
          hcov hclose ht htI hsegk (hseg₁ rfl)
      exact ⟨v'', hv'', hlt, hΦeq, by rwa [zero_mul], hP''⟩
    · exact hdet.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
        hΦ hE hP hΦk hρr hγr ha₁ hm hΓ hν hΓr hρr₁ hread' hx hτ hτk hτT hy hv hPx hb hcov hclose ht
        hbt₁ htI hbtI hsegk (hseg hb)

end HasChainExitGraphs

variable {D} in
/-- **Moving the passage from box `k` to box `k + 1` forward along its orbit, on the disc of the
step, for all box parameters.** Let `P`, `h`, `m`, the charts, the disc `succDisc μ Γ' pr` of box
`k + 1`, the transition and the cover by the values of `ν` be as in
`BoxChainData.HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`. Let
`Φ k` and `Φ (k + 1)` be semiflows on their boxes whose time-`s` maps, `0 < s ≤ 1`, keep the
unstable axis of box `k` and the stable axis of box `k + 1`.

Let `(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in
`I` (`BoxChainData.paramChains`) whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`, `τ k ≤ Real.exp (-T₀)`, `0 ≤ b` and `‖v‖ ≤ r k`.
Let `‖v - z‖ < ε'` and `ε > 0`.

Then for every time `t ≥ 0` close enough to `0` such that `b * Real.exp t ≤ 1`, the new
parameters `τ k * Real.exp (-t)` and `b * Real.exp t` lie in `I`, the orbit of the exit
coordinate `(h (m (τ, y)) (τ k) v, v)` of `P (τ, y, v)` under `Φ k` stays in the box over
`[0, t]`, and
* if `0 < b`, the orbit of `Φ (k + 1)` from every point of box `k + 1` read as
  `negGradientFlow g hf t q.1`, with stable part of norm at most `r (k + 1)` and unstable part of
  norm at most `ρ₀ (k + 1)`, stays in the box over the new box time `-Real.log b - t`;
* if `b = 0`, the orbit under `Φ (k + 1)` of every point `(z₁, 0)` of the stable axis of box
  `k + 1` with `‖z₁‖ ≤ r (k + 1)` read as the entrance point `q.1` stays in the box over `[0, t]`,

there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `P (τ, y, v)` in the time `t` to that of `v''` at the new
  parameter;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, and the parameters of these boxes to `τ k * Real.exp (-t)` and `b * Real.exp t`, gives
  again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, `τ''` being `τ` with
  the new parameter of box `k`.

A broken box stays broken: its new parameter is again `0`. -/
theorem HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg
    (hΦ : D.ReadsFlow)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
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
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) (D.r (k + 1)))
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)), q.2 = 0 → (D.Φ (k + 1) s q).2 = 0)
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
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y}
    (hy : y ∈ S) {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k))
    (hPx : P (τ, y, v) = (x₀, τ, p)) (hb : 0 ≤ b) {z : (D.B k).unstable} {ε' : ℝ}
    (hvz : ‖v - z‖ < ε')
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → b * Real.exp t ≤ 1 → τ (Fin.last k) * Real.exp (-t) ∈ I →
      b * Real.exp t ∈ I →
      (∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
        closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) →
      (0 < b → ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
          ∀ u ∈ Icc 0 (-Real.log b - t),
            D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
      (b = 0 → ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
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
  exact hE.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    hΦ hP hdet hind hΦk hax hρr hγr ha₁ hm hΦk₁ hax₁ hΓ hν hΓr hρr₁ hread' hx hτ hτT hy hv hPx hb
    (mem_closedBall_iff_norm.2 hvz.le) hcov hclose

end BoxChainData

end SymplecticGeometry

end
