/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.ParamChains
public import SymplecticGeometry.Dynamics.LambdaLemma.BoxFlow
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Basic

/-!
# Moving the passage between two boxes along its orbit

`SymplecticGeometry.BoxChainData.snoc_snoc_negGradientFlow_mem_paramChains` moves the passage
between boxes `k` and `k + 1` of a chain of `SymplecticGeometry.BoxChainData.paramChains` along
its orbit, when both box parameters are positive: the exit point of box `k` and the entrance
point of box `k + 1` move by the flow for a time `t`, and the two parameters are multiplied by
`Real.exp (-t)` and `Real.exp t`. Three more theorems of this file do the same when one of the
two boxes, or both, is broken (parameter `≤ 0`). The parameter of a broken box does not
change.

A broken piece of box `j` is read from `(γ' 0, 0)` on the stable factor and from a point `(0, w)`
of the unstable factor (`SymplecticGeometry.BoxChainData.boxPieces_of_nonpos`). So moving the exit
of a broken box needs the moved exit point to be read from some `(0, w'')`, `‖w''‖ ≤ r k`, and
moving the entrance of a broken box needs the moved entrance point to be the point read from
`(γ'' 0, 0)`, for the disc `γ''` of that box on the moved prefix. Neither needs the flow to be
read in the broken box.

The four two-box moves are put together from one-box steps: moving the exit of the last box,
positive (`SymplecticGeometry.BoxChainData.snoc_negGradientFlow_snd_mem_paramChains`) or broken
(`SymplecticGeometry.BoxChainData.snoc_negGradientFlow_snd_mem_paramChains_of_nonpos`), and
moving the entrance of the last box while the chain before it is replaced by one whose last point
is moved by the same time, for a positive and for a broken last box.

The exit of a broken box is a point read from some `(0, w)`. The last section finds such points on
the orbits of the points of the unstable set near a point read from `(0, y₀)`, `‖y₀‖ ≤ r j`: inside
the box the chart reads them on the unstable factor directly, and on its boundary one first flows
back for a short time, which brings the unstable coordinate strictly inside
(`SymplecticGeometry.IsBoxFlow.apply_neg_mem_and_norm_snd_lt`).

## Main results

* `SymplecticGeometry.BoxChainData.snoc_negGradientFlow_snd_mem_paramChains`,
  `SymplecticGeometry.BoxChainData.snoc_negGradientFlow_snd_mem_paramChains_of_nonpos`: moving
  the exit point of the last box, positive or broken.
* `SymplecticGeometry.BoxChainData.mk_negGradientFlow_fst_mem_segmentPieces_sub`: moving the
  entrance point of one piece along its orbit.
* `SymplecticGeometry.BoxChainData.read_eq_negGradientFlow_read_of_nonpos`,
  `SymplecticGeometry.BoxChainData.exists_read_zero_eq_negGradientFlow_of_nonneg`: the flow read
  backward in one box, and the forward flow of one box keeping its stable axis.
* `SymplecticGeometry.BoxChainData.snoc_negGradientFlow_fst_mem_paramChains`,
  `SymplecticGeometry.BoxChainData.snoc_negGradientFlow_fst_mem_paramChains_of_nonpos`: moving
  the entrance point of the last box, positive or broken, over a moved prefix.
* `SymplecticGeometry.BoxChainData.snoc_snoc_negGradientFlow_mem_paramChains`: moving the
  passage between the last two boxes when both are positive.
* `SymplecticGeometry.BoxChainData.snoc_snoc_negGradientFlow_mem_paramChains_of_pos_of_nonpos`,
  `SymplecticGeometry.BoxChainData.snoc_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_pos`,
  `SymplecticGeometry.BoxChainData.snoc_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_nonpos`:
  moving the passage between the last two boxes when box `k + 1`, box `k`, or both are broken.
* `SymplecticGeometry.BoxChainData.exists_read_zero_eq_negGradientFlow_neg_mem_interior`: backward
  from a point of the unstable factor of a box, the flow on `M` is read strictly inside the box.
* `SymplecticGeometry.BoxChainData.eventually_exists_read_zero_eq_of_mem_unstableSet`,
  `SymplecticGeometry.BoxChainData.eventually_exists_read_zero_eq_negGradientFlow_mem`: near a
  point of the unstable factor of a box, inside it or on its boundary, the points of the unstable
  set have on their orbits a nearby point of that factor.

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

/-! ### One-box steps -/

/-- **Moving the last exit of a chain along its orbit.** Let each `Φ j` read the flow in box `j`
(`BoxChainData.ReadsFlow`), and let `(x₀, snoc τ a, snoc p q)` be a chain through the first
`k + 1` boxes with box parameters in `I` along the discs `Γ` (`BoxChainData.paramChains`), with
`0 < a ≤ 1`. Let `t` be a time with `a * Real.exp (-t) ∈ I` and `a * Real.exp (-t) ≤ 1`, such
that the disc of box `k` on the chain `(x₀, τ, p)` is the same at the parameters `a` and
`a * Real.exp (-t)`, and the orbit of `Φ k` from each point of that disc read as the entrance
point `q.1` stays in the box over the new box time `-Real.log (a * Real.exp (-t))`. Then moving
the exit point of box `k` by the flow for the time `t`, and the parameter of box `k` to
`a * Real.exp (-t)`, gives again a chain of `D.paramChains Γ I (k + 1)`. -/
theorem snoc_negGradientFlow_snd_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} {k : ℕ}
    {x₀ : M} {τ : Fin k → ℝ} {p : Fin k → M × M} {a t : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ a : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
      D.paramChains Γ I (k + 1))
    (ha : 0 < a) (ha₁ : a ≤ 1) (hat₁ : a * Real.exp (-t) ≤ 1) (hatI : a * Real.exp (-t) ∈ I)
    (hΓ : Γ k x₀ τ p (a * Real.exp (-t)) = Γ k x₀ τ p a)
    (hseg : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.ρ₀ k),
      (D.B k).read (Γ k x₀ τ p a w, w) = q.1 →
        ∀ u ∈ Icc 0 (-Real.log (a * Real.exp (-t))),
          D.Φ k u (Γ k x₀ τ p a w, w) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) :
    (x₀, (Fin.snoc τ (a * Real.exp (-t)) : Fin (k + 1) → ℝ),
      (Fin.snoc p (q.1, negGradientFlow g hf t q.2) : Fin (k + 1) → M × M)) ∈
        D.paramChains Γ I (k + 1) := by
  obtain ⟨hx, -, hq, hfst⟩ := D.mem_pieceChains_snoc.1 hx
  have hat : 0 < a * Real.exp (-t) := mul_pos ha (Real.exp_pos _)
  have hlog : -Real.log (a * Real.exp (-t)) = -Real.log a + t := by
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [D.boxPieces_of_pos ha] at hq
  rw [hlog] at hseg
  refine D.mem_pieceChains_snoc.2 ⟨hx, hatI, ?_, hfst⟩
  rw [D.boxPieces_of_pos hat, hΓ, hlog]
  exact D.mk_negGradientFlow_snd_mem_segmentPieces_add hΦ
    (neg_nonneg.2 (Real.log_nonpos ha.le ha₁))
    (hlog ▸ neg_nonneg.2 (Real.log_nonpos hat.le hat₁)) hq hseg

/-- **Moving the exit of a broken last box along its orbit.** Let `(x₀, snoc τ a, snoc p q)` be a
chain through the first `k + 1` boxes with box parameters in `I` along the discs `Γ`
(`BoxChainData.paramChains`), with box `k` broken, `a ≤ 0`. If the image of the exit point `q.2`
under the flow for the time `t` is read from a point `(0, w)` with `‖w‖ ≤ r k`, then moving that
exit point by the flow for the time `t`, the parameters staying the same, gives again a chain of
`D.paramChains Γ I (k + 1)`. -/
theorem snoc_negGradientFlow_snd_mem_paramChains_of_nonpos {I : Set ℝ} {k : ℕ} {x₀ : M}
    {τ : Fin k → ℝ} {p : Fin k → M × M} {a t : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ a : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
      D.paramChains Γ I (k + 1))
    (ha : a ≤ 0)
    (hw : ∃ w ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      (D.B k).read (0, w) = negGradientFlow g hf t q.2) :
    (x₀, (Fin.snoc τ a : Fin (k + 1) → ℝ),
      (Fin.snoc p (q.1, negGradientFlow g hf t q.2) : Fin (k + 1) → M × M)) ∈
        D.paramChains Γ I (k + 1) := by
  obtain ⟨hx, haI, hq, hfst⟩ := D.mem_pieceChains_snoc.1 hx
  rw [D.boxPieces_of_nonpos ha] at hq
  obtain ⟨y, -, -, hq⟩ := hq
  obtain ⟨w, hw, hread⟩ := hw
  refine D.mem_pieceChains_snoc.2 ⟨hx, haI, ?_, hfst⟩
  rw [D.boxPieces_of_nonpos ha]
  exact ⟨w, hw, mem_univ _, Prod.ext (by rw [hq]) hread.symm⟩

/-- **Moving the entrance of a piece along its orbit.** Let each `Φ j` read the flow in box `j`
(`BoxChainData.ReadsFlow`), and let `q` be a piece of box `j` of box time `s ≥ 0`, with any exit
set. If `s - t ≥ 0` and the image of the entrance point `q.1` under the flow for the time `t` is
read from a point `(γ'' w, w)` of a disc `γ''`, `‖w‖ ≤ ρ₀ j`, whose orbit under `Φ j` stays in
the box over `[0, s - t]`, then that image followed by the exit point of `q` is a piece of box
`j` of box time `s - t` along `γ''`, with free exit. -/
theorem mk_negGradientFlow_fst_mem_segmentPieces_sub (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' γ'' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {s t : ℝ} (hs : 0 ≤ s) (hst : 0 ≤ s - t) {q : M × M} (hq : q ∈ D.segmentPieces j γ' X s)
    (he : ∃ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
      (D.B j).read (γ'' w, w) = negGradientFlow g hf t q.1 ∧
        ∀ u ∈ Icc 0 (s - t),
          D.Φ j u (γ'' w, w) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) :
    (negGradientFlow g hf t q.1, q.2) ∈ D.segmentPieces j γ'' univ (s - t) := by
  obtain ⟨w, hw, he, hseg⟩ := he
  refine D.mem_segmentPieces.2 ⟨w, hw, hseg, mem_univ _, ?_⟩
  rw [← D.readsFlow_def.1 hΦ j _ _ hst hseg, he, ← Flow.map_add, sub_add_cancel,
    D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hs hq]

/-- **The flow read backward in a box.** Let each `Φ j` read the flow in box `j`
(`BoxChainData.ReadsFlow`). For `t ≤ 0`, if the orbit of `w` under `Φ j` stays in the box over
`[0, -t]`, then the point read from `w` is the image under the flow for the time `t` of the point
read from `Φ j (-t) w`. -/
theorem read_eq_negGradientFlow_read_of_nonpos (hΦ : D.ReadsFlow) {j : ℕ} {t : ℝ} (ht : t ≤ 0)
    {w : (D.B j).stable × (D.B j).unstable}
    (hseg : ∀ u ∈ Icc 0 (-t), D.Φ j u w ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) :
    (D.B j).read w = negGradientFlow g hf t ((D.B j).read (D.Φ j (-t) w)) := by
  rw [← D.readsFlow_def.1 hΦ j _ _ (neg_nonneg.2 ht) hseg, Flow.map_apply_map_neg]

/-- **The forward flow of a box keeps its stable axis, read on the manifold.** If `Φ j` is a
semiflow on box `j` whose time-`s` maps, `0 < s ≤ 1`, keep the stable axis, and `Φ` reads the
flow (`BoxChainData.ReadsFlow`), then for `‖z‖ ≤ r j` and `t ≥ 0` such that the orbit of `(z, 0)`
under `Φ j` stays in the box over `[0, t]`, the image of the point read from `(z, 0)` under the
flow for the time `t` is read from a point `(z', 0)` with `‖z'‖ ≤ r j`. -/
theorem exists_read_zero_eq_negGradientFlow_of_nonneg (hΦ : D.ReadsFlow) {j : ℕ}
    (hΦj : IsBoxSemiflow (D.Φ j) (D.r j))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j), q.2 = 0 → (D.Φ j s q).2 = 0)
    {z : (D.B j).stable} (hz : z ∈ closedBall 0 (D.r j)) {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ u ∈ Icc 0 t, D.Φ j u (z, 0) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) :
    ∃ z' ∈ closedBall (0 : (D.B j).stable) (D.r j),
      (D.B j).read (z', 0) = negGradientFlow g hf t ((D.B j).read (z, 0)) := by
  have hr : 0 ≤ D.r j := (norm_nonneg z).trans (mem_closedBall_zero_iff.1 hz)
  have h0 := snd_flow_eq_zero_of_forall_flow_mem hΦj hax ⟨hz, mem_closedBall_self hr⟩ rfl ht hseg
  refine ⟨_, (hseg t ⟨ht, le_rfl⟩).1, ?_⟩
  rw [D.readsFlow_def.1 hΦ j t _ ht hseg]
  exact congrArg _ (Prod.ext rfl h0.symm)

/-- **Moving the entrance of a positive last box along its orbit, over a moved prefix.** Let each
`Φ j` read the flow in box `j` (`BoxChainData.ReadsFlow`), let `(x₀, snoc τ b, snoc p q)` be a
chain through the first `k + 1` boxes with box parameters in `I` along the discs `Γ`
(`BoxChainData.paramChains`), with `0 < b ≤ 1`, and let `(x₀, τ', p')` be a chain through the
first `k` boxes whose last point is the image of that of `(x₀, τ, p)` under the flow for the time
`t`. Let `b * Real.exp t ∈ I` with `b * Real.exp t ≤ 1`, and let the image of the entrance point
`q.1` under the flow for the time `t` be read from a point `(γ'' w, w)`, `‖w‖ ≤ ρ₀ k`, of the disc
`γ''` that `Γ k` gives on `(x₀, τ', p')` at the parameter `b * Real.exp t`, whose orbit under
`Φ k` stays in the box over the new box time `-Real.log (b * Real.exp t)`. Then `(x₀, τ', p')`
followed by that moved entrance point and the exit point `q.2`, with parameter
`b * Real.exp t`, is a chain of `D.paramChains Γ I (k + 1)`. -/
theorem snoc_negGradientFlow_fst_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} {k : ℕ}
    {x₀ : M} {τ τ' : Fin k → ℝ} {p p' : Fin k → M × M} {b t : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
      D.paramChains Γ I (k + 1))
    (hx' : (x₀, τ', p') ∈ D.paramChains Γ I k)
    (hend : chainEnd x₀ p' = negGradientFlow g hf t (chainEnd x₀ p))
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbt₁ : b * Real.exp t ≤ 1) (hbtI : b * Real.exp t ∈ I)
    (he : ∃ w ∈ closedBall (0 : (D.B k).unstable) (D.ρ₀ k),
      (D.B k).read (Γ k x₀ τ' p' (b * Real.exp t) w, w) = negGradientFlow g hf t q.1 ∧
        ∀ u ∈ Icc 0 (-Real.log (b * Real.exp t)),
          D.Φ k u (Γ k x₀ τ' p' (b * Real.exp t) w, w) ∈
            closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) :
    (x₀, (Fin.snoc τ' (b * Real.exp t) : Fin (k + 1) → ℝ),
      (Fin.snoc p' (negGradientFlow g hf t q.1, q.2) : Fin (k + 1) → M × M)) ∈
        D.paramChains Γ I (k + 1) := by
  obtain ⟨-, -, hq, hfst⟩ := D.mem_pieceChains_snoc.1 hx
  have hbt : 0 < b * Real.exp t := mul_pos hb (Real.exp_pos _)
  have hlog : -Real.log (b * Real.exp t) = -Real.log b - t := by
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [D.boxPieces_of_pos hb] at hq
  rw [hlog] at he
  refine D.mem_pieceChains_snoc.2 ⟨hx', hbtI, ?_, ?_⟩
  · rw [D.boxPieces_of_pos hbt, hlog]
    exact D.mk_negGradientFlow_fst_mem_segmentPieces_sub hΦ
      (neg_nonneg.2 (Real.log_nonpos hb.le hb₁))
      (hlog ▸ neg_nonneg.2 (Real.log_nonpos hbt.le hbt₁)) hq he
  · rw [hend, hfst, ← Flow.map_add, ← Flow.map_add, add_comm]

/-- **Moving the entrance of a broken last box along its orbit, over a moved prefix.** Let
`(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 1` boxes with box parameters in `I`
along the discs `Γ` (`BoxChainData.paramChains`), with box `k` broken, `b ≤ 0`, and let
`(x₀, τ', p')` be a chain through the first `k` boxes whose last point is the image of that of
`(x₀, τ, p)` under the flow for the time `t`. If the image of the entrance point `q.1` under the
flow for the time `t` is the point read from `(γ'' 0, 0)`, for the disc `γ''` that `Γ k` gives on
`(x₀, τ', p')` at the parameter `b`, then `(x₀, τ', p')` followed by that moved entrance point and
the exit point `q.2`, with parameter `b`, is a chain of `D.paramChains Γ I (k + 1)`. -/
theorem snoc_negGradientFlow_fst_mem_paramChains_of_nonpos {I : Set ℝ} {k : ℕ} {x₀ : M}
    {τ τ' : Fin k → ℝ} {p p' : Fin k → M × M} {b t : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
      D.paramChains Γ I (k + 1))
    (hx' : (x₀, τ', p') ∈ D.paramChains Γ I k)
    (hend : chainEnd x₀ p' = negGradientFlow g hf t (chainEnd x₀ p)) (hb : b ≤ 0)
    (hread : (D.B k).read (Γ k x₀ τ' p' b 0, 0) = negGradientFlow g hf t q.1) :
    (x₀, (Fin.snoc τ' b : Fin (k + 1) → ℝ),
      (Fin.snoc p' (negGradientFlow g hf t q.1, q.2) : Fin (k + 1) → M × M)) ∈
        D.paramChains Γ I (k + 1) := by
  obtain ⟨-, hbI, hq, hfst⟩ := D.mem_pieceChains_snoc.1 hx
  rw [D.boxPieces_of_nonpos hb] at hq
  obtain ⟨y, hy, -, hq⟩ := hq
  refine D.mem_pieceChains_snoc.2 ⟨hx', hbI, ?_, ?_⟩
  · rw [D.boxPieces_of_nonpos hb]
    exact ⟨y, hy, mem_univ _, Prod.ext hread.symm (by rw [hq])⟩
  · rw [hend, hfst, ← Flow.map_add, ← Flow.map_add, add_comm]

/-! ### Moving the passage between two boxes -/

/-- **Moving the passage between two boxes along its orbit.** Let each `Φ j` read the flow in box
`j` (`BoxChainData.ReadsFlow`), and let `(x₀, snoc (snoc τ a) b, snoc (snoc p q₁) q₂)` be a chain
through the first `k + 2` boxes with box parameters in `I` along the discs `Γ`
(`BoxChainData.paramChains`), with `0 < a ≤ 1` and `0 < b ≤ 1`. Let `t` be a time with
`a * Real.exp (-t)` and `b * Real.exp t` in `I` and `≤ 1`, such that:
* the disc of box `k` on the chain `(x₀, τ, p)` is the same at the parameters `a` and
  `a * Real.exp (-t)`, and the orbit of `Φ k` from each point of that disc read as the entrance
  point `q₁.1` stays in the box over the new box time `-Real.log (a * Real.exp (-t))`;
* the image of the entrance point `q₂.1` of box `k + 1` under the flow for the time `t` is read
  from a point `(γ'' w, w)`, `‖w‖ ≤ ρ₀ (k + 1)`, of the disc `γ''` that `Γ (k + 1)` gives at the
  parameter `b * Real.exp t` on the moved chain through the first `k + 1` boxes, and the orbit of
  `Φ (k + 1)` from that point stays in the box over the new box time
  `-Real.log (b * Real.exp t)`.

Then the chain with the same first point and first `k` pieces, the exit point `q₁.2` of box `k`
and the entrance point `q₂.1` of box `k + 1` moved by the flow for the time `t`, the exit point
of box `k + 1` unchanged, and the parameters `a * Real.exp (-t)` and `b * Real.exp t` at boxes
`k` and `k + 1`, is again a chain of `D.paramChains Γ I (k + 2)`. -/
theorem snoc_snoc_negGradientFlow_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} {k : ℕ}
    {x₀ : M} {τ : Fin k → ℝ} {p : Fin k → M × M} {a b t : ℝ} {q₁ q₂ : M × M}
    (hx : (x₀, (Fin.snoc (Fin.snoc τ a) b : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p q₁) q₂ : Fin (k + 2) → M × M)) ∈ D.paramChains Γ I (k + 2))
    (ha : 0 < a) (ha₁ : a ≤ 1) (hat₁ : a * Real.exp (-t) ≤ 1) (hatI : a * Real.exp (-t) ∈ I)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbt₁ : b * Real.exp t ≤ 1) (hbtI : b * Real.exp t ∈ I)
    (hΓ : Γ k x₀ τ p (a * Real.exp (-t)) = Γ k x₀ τ p a)
    (hseg : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.ρ₀ k),
      (D.B k).read (Γ k x₀ τ p a w, w) = q₁.1 →
        ∀ u ∈ Icc 0 (-Real.log (a * Real.exp (-t))),
          D.Φ k u (Γ k x₀ τ p a w, w) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k))
    (he : ∃ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      (D.B (k + 1)).read (Γ (k + 1) x₀ (Fin.snoc τ (a * Real.exp (-t)))
          (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2)) (b * Real.exp t) w, w) =
        negGradientFlow g hf t q₂.1 ∧
      ∀ u ∈ Icc 0 (-Real.log (b * Real.exp t)),
        D.Φ (k + 1) u (Γ (k + 1) x₀ (Fin.snoc τ (a * Real.exp (-t)))
            (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2)) (b * Real.exp t) w, w) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    (x₀, (Fin.snoc (Fin.snoc τ (a * Real.exp (-t))) (b * Real.exp t) : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2))
        (negGradientFlow g hf t q₂.1, q₂.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) :=
  D.snoc_negGradientFlow_fst_mem_paramChains hΦ hx
    (D.snoc_negGradientFlow_snd_mem_paramChains hΦ (D.mem_pieceChains_snoc.1 hx).1 ha ha₁ hat₁
      hatI hΓ hseg)
    (by simp only [chainEnd_snoc]) hb hb₁ hbt₁ hbtI he

/-- **Moving the passage between two boxes along its orbit, when the second is broken.** Let each
`Φ j` read the flow in box `j` (`BoxChainData.ReadsFlow`), and let
`(x₀, snoc (snoc τ a) b, snoc (snoc p q₁) q₂)` be a chain through the first `k + 2` boxes with box
parameters in `I` along the discs `Γ` (`BoxChainData.paramChains`), with `0 < a ≤ 1` and box
`k + 1` broken, `b ≤ 0`. Let `t` be a time with `a * Real.exp (-t) ∈ I` and
`a * Real.exp (-t) ≤ 1`, such that:
* the disc of box `k` on the chain `(x₀, τ, p)` is the same at the parameters `a` and
  `a * Real.exp (-t)`, and the orbit of `Φ k` from each point of that disc read as the entrance
  point `q₁.1` stays in the box over the new box time `-Real.log (a * Real.exp (-t))`;
* the image of the entrance point `q₂.1` of box `k + 1` under the flow for the time `t` is the
  point read from `(γ'' 0, 0)`, for the disc `γ''` that `Γ (k + 1)` gives at the parameter `b` on
  the moved chain through the first `k + 1` boxes.

Then the chain with the same first point and first `k` pieces, the exit point `q₁.2` of box `k`
and the entrance point `q₂.1` of box `k + 1` moved by the flow for the time `t`, the exit point
of box `k + 1` unchanged, and the parameters `a * Real.exp (-t)` and `b` at boxes `k` and
`k + 1`, is again a chain of `D.paramChains Γ I (k + 2)`. -/
theorem snoc_snoc_negGradientFlow_mem_paramChains_of_pos_of_nonpos (hΦ : D.ReadsFlow)
    {I : Set ℝ} {k : ℕ} {x₀ : M} {τ : Fin k → ℝ} {p : Fin k → M × M} {a b t : ℝ}
    {q₁ q₂ : M × M}
    (hx : (x₀, (Fin.snoc (Fin.snoc τ a) b : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p q₁) q₂ : Fin (k + 2) → M × M)) ∈ D.paramChains Γ I (k + 2))
    (ha : 0 < a) (ha₁ : a ≤ 1) (hat₁ : a * Real.exp (-t) ≤ 1) (hatI : a * Real.exp (-t) ∈ I)
    (hb : b ≤ 0) (hΓ : Γ k x₀ τ p (a * Real.exp (-t)) = Γ k x₀ τ p a)
    (hseg : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.ρ₀ k),
      (D.B k).read (Γ k x₀ τ p a w, w) = q₁.1 →
        ∀ u ∈ Icc 0 (-Real.log (a * Real.exp (-t))),
          D.Φ k u (Γ k x₀ τ p a w, w) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k))
    (hread : (D.B (k + 1)).read (Γ (k + 1) x₀ (Fin.snoc τ (a * Real.exp (-t)))
        (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2)) b 0, 0) =
      negGradientFlow g hf t q₂.1) :
    (x₀, (Fin.snoc (Fin.snoc τ (a * Real.exp (-t))) b : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2))
        (negGradientFlow g hf t q₂.1, q₂.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) :=
  D.snoc_negGradientFlow_fst_mem_paramChains_of_nonpos hx
    (D.snoc_negGradientFlow_snd_mem_paramChains hΦ (D.mem_pieceChains_snoc.1 hx).1 ha ha₁ hat₁
      hatI hΓ hseg)
    (by simp only [chainEnd_snoc]) hb hread

/-- **Moving the passage between two boxes along its orbit, when the first is broken.** Let each
`Φ j` read the flow in box `j` (`BoxChainData.ReadsFlow`), and let
`(x₀, snoc (snoc τ a) b, snoc (snoc p q₁) q₂)` be a chain through the first `k + 2` boxes with box
parameters in `I` along the discs `Γ` (`BoxChainData.paramChains`), with box `k` broken, `a ≤ 0`,
and `0 < b ≤ 1`. Let `t` be a time with `b * Real.exp t ∈ I` and `b * Real.exp t ≤ 1`, such that:
* the image of the exit point `q₁.2` of box `k` under the flow for the time `t` is read from a
  point `(0, w'')` with `‖w''‖ ≤ r k`;
* the image of the entrance point `q₂.1` of box `k + 1` under the flow for the time `t` is read
  from a point `(γ'' w, w)`, `‖w‖ ≤ ρ₀ (k + 1)`, of the disc `γ''` that `Γ (k + 1)` gives at the
  parameter `b * Real.exp t` on the moved chain through the first `k + 1` boxes, and the orbit of
  `Φ (k + 1)` from that point stays in the box over the new box time
  `-Real.log (b * Real.exp t)`.

Then the chain with the same first point and first `k` pieces, the exit point `q₁.2` of box `k`
and the entrance point `q₂.1` of box `k + 1` moved by the flow for the time `t`, the exit point
of box `k + 1` unchanged, and the parameters `a` and `b * Real.exp t` at boxes `k` and `k + 1`,
is again a chain of `D.paramChains Γ I (k + 2)`. -/
theorem snoc_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_pos (hΦ : D.ReadsFlow)
    {I : Set ℝ} {k : ℕ} {x₀ : M} {τ : Fin k → ℝ} {p : Fin k → M × M} {a b t : ℝ}
    {q₁ q₂ : M × M}
    (hx : (x₀, (Fin.snoc (Fin.snoc τ a) b : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p q₁) q₂ : Fin (k + 2) → M × M)) ∈ D.paramChains Γ I (k + 2))
    (ha : a ≤ 0) (hb : 0 < b) (hb₁ : b ≤ 1) (hbt₁ : b * Real.exp t ≤ 1)
    (hbtI : b * Real.exp t ∈ I)
    (hw : ∃ w ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      (D.B k).read (0, w) = negGradientFlow g hf t q₁.2)
    (he : ∃ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      (D.B (k + 1)).read (Γ (k + 1) x₀ (Fin.snoc τ a)
          (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2)) (b * Real.exp t) w, w) =
        negGradientFlow g hf t q₂.1 ∧
      ∀ u ∈ Icc 0 (-Real.log (b * Real.exp t)),
        D.Φ (k + 1) u (Γ (k + 1) x₀ (Fin.snoc τ a)
            (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2)) (b * Real.exp t) w, w) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    (x₀, (Fin.snoc (Fin.snoc τ a) (b * Real.exp t) : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2))
        (negGradientFlow g hf t q₂.1, q₂.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) :=
  D.snoc_negGradientFlow_fst_mem_paramChains hΦ hx
    (D.snoc_negGradientFlow_snd_mem_paramChains_of_nonpos (D.mem_pieceChains_snoc.1 hx).1 ha hw)
    (by simp only [chainEnd_snoc]) hb hb₁ hbt₁ hbtI he

/-- **Moving the passage between two broken boxes along its orbit.** Let
`(x₀, snoc (snoc τ a) b, snoc (snoc p q₁) q₂)` be a chain through the first `k + 2` boxes with box
parameters in `I` along the discs `Γ` (`BoxChainData.paramChains`), with boxes `k` and `k + 1`
broken, `a ≤ 0` and `b ≤ 0`. Let `t` be a time such that:
* the image of the exit point `q₁.2` of box `k` under the flow for the time `t` is read from a
  point `(0, w'')` with `‖w''‖ ≤ r k`;
* the image of the entrance point `q₂.1` of box `k + 1` under the flow for the time `t` is the
  point read from `(γ'' 0, 0)`, for the disc `γ''` that `Γ (k + 1)` gives at the parameter `b` on
  the moved chain through the first `k + 1` boxes.

Then the chain with the same first point, first `k` pieces and box parameters, the exit point
`q₁.2` of box `k` and the entrance point `q₂.1` of box `k + 1` moved by the flow for the time `t`,
and the exit point of box `k + 1` unchanged, is again a chain of `D.paramChains Γ I (k + 2)`. -/
theorem snoc_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_nonpos {I : Set ℝ} {k : ℕ}
    {x₀ : M} {τ : Fin k → ℝ} {p : Fin k → M × M} {a b t : ℝ} {q₁ q₂ : M × M}
    (hx : (x₀, (Fin.snoc (Fin.snoc τ a) b : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p q₁) q₂ : Fin (k + 2) → M × M)) ∈ D.paramChains Γ I (k + 2))
    (ha : a ≤ 0) (hb : b ≤ 0)
    (hw : ∃ w ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      (D.B k).read (0, w) = negGradientFlow g hf t q₁.2)
    (hread : (D.B (k + 1)).read (Γ (k + 1) x₀ (Fin.snoc τ a)
        (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2)) b 0, 0) =
      negGradientFlow g hf t q₂.1) :
    (x₀, (Fin.snoc (Fin.snoc τ a) b : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2))
        (negGradientFlow g hf t q₂.1, q₂.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) :=
  D.snoc_negGradientFlow_fst_mem_paramChains_of_nonpos hx
    (D.snoc_negGradientFlow_snd_mem_paramChains_of_nonpos (D.mem_pieceChains_snoc.1 hx).1 ha hw)
    (by simp only [chainEnd_snoc]) hb hread

/-! ### Points of the unstable set near the unstable factor of a box -/

/-- **Near the open unstable factor, the unstable set is read on it.** Let box `j` read its box
of radius `r j` inside its chart, and let the points of that box whose reading lies in the
unstable set of `c (j + 1)` be those on the unstable factor. For `‖y₀‖ < r j`, every point near
the point read from `(0, y₀)` that lies in the unstable set of `c (j + 1)` is read from a point
`(0, y)` with `‖y‖ ≤ r j`. -/
theorem eventually_exists_read_zero_eq_of_mem_unstableSet {j : ℕ}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hU : ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
        closedBall (0 : (D.B j).unstable) (D.r j),
      (D.B j).read y ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) → y.1 = 0)
    {y₀ : (D.B j).unstable} (hy₀ : ‖y₀‖ < D.r j) :
    ∀ᶠ x in 𝓝 ((D.B j).read (0, y₀)),
      x ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) →
        ∃ y ∈ closedBall (0 : (D.B j).unstable) (D.r j), (D.B j).read (0, y) = x := by
  have hr : 0 < D.r j := (norm_nonneg _).trans_lt hy₀
  have h0 : ((0 : (D.B j).stable), y₀) ∈
      closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j) :=
    ⟨mem_closedBall_self hr.le, mem_closedBall_zero_iff.2 hy₀.le⟩
  have hsrc := (D.B j).read_mem_source (hread h0)
  -- The two coordinates of a point near `read (0, y₀)` are near `(0, y₀)`.
  have hball : ball (0 : (D.B j).stable) (D.r j) ×ˢ ball (0 : (D.B j).unstable) (D.r j) ∈
      𝓝 (((0 : (D.B j).stable), y₀)) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_zero_iff.2 hy₀⟩
  filter_upwards [(D.B j).q.open_source.mem_nhds hsrc,
    (D.B j).tendsto_addLEquiv_symm_q_read (hread h0) hball] with x hx hxφ hxU
  rw [mem_preimage, NegGradientBoxChart.addLEquiv_symm_q] at hxφ
  have hxread := (D.B j).read_readStable_readUnstable hx
  have hK : ((D.B j).readStable x, (D.B j).readUnstable x) ∈
      closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j) :=
    ⟨ball_subset_closedBall hxφ.1, ball_subset_closedBall hxφ.2⟩
  have h1 : (D.B j).readStable x = 0 := hU _ hK (by rwa [hxread])
  exact ⟨_, hK.2, by rw [← h1, hxread]⟩

/-- **Backward from a point of the unstable factor, the flow on `M` is read strictly inside the
box.** Let each `Φ j` read the flow in box `j` (`BoxChainData.ReadsFlow`), and let `Φ j` be a flow
on the box of radius `r₁ ≤ D.r j` (`SymplecticGeometry.IsBoxFlow`). Let `y₀ ≠ 0` with
`‖y₀‖ ≤ r₁`, so that the point read from `(0, y₀)` may lie on the boundary of that box. Then for
every neighbourhood `V` of that point there are a time `s > 0` and a point `y` with `‖y‖ < ‖y₀‖`
such that the flow on `M` carries the point read from `(0, y₀)` in the time `-s` to the point read
from `(0, y)`, which lies in the interior of `V`. -/
theorem exists_read_zero_eq_negGradientFlow_neg_mem_interior (hΦ : D.ReadsFlow) {j : ℕ}
    {r₁ : ℝ} (hr₁ : r₁ ≤ D.r j) (hΦj : IsBoxFlow (D.Φ j) r₁) {y₀ : (D.B j).unstable}
    (hy₀ : ‖y₀‖ ≤ r₁) (hy0 : y₀ ≠ 0) {V : Set M} (hV : V ∈ 𝓝 ((D.B j).read (0, y₀))) :
    ∃ s > 0, ∃ y : (D.B j).unstable, ‖y‖ < ‖y₀‖ ∧
      (D.B j).read (0, y) = negGradientFlow g hf (-s) ((D.B j).read (0, y₀)) ∧
      (D.B j).read (0, y) ∈ interior V := by
  set φ := negGradientFlow g hf
  set o := (D.B j).read (0, y₀)
  have h0 : ((0 : (D.B j).stable), y₀) ∈
      closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁ :=
    ⟨mem_closedBall_self ((norm_nonneg _).trans hy₀), mem_closedBall_zero_iff.2 hy₀⟩
  have hKD : closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁ ⊆
      closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) := by gcongr
  -- Flow back for a short time `s` that keeps the point in the interior of `V`.
  have hcont : Tendsto (fun s : ℝ ↦ φ (-s) o) (𝓝[>] 0) (𝓝 o) := by
    have h := (φ.continuous continuous_neg (continuous_const (y := o))).tendsto (0 : ℝ)
    rw [neg_zero, Flow.map_zero_apply] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hsV, hs⟩ :=
    ((hcont.eventually (interior_mem_nhds.2 hV)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨-, hfst, hlt⟩ := hΦj.apply_neg_mem_and_norm_snd_lt hy₀ hy0 hs
  -- The orbit of `Φ j (-s) (0, y₀)` over `[0, s]` lies in the box and ends at `(0, y₀)`.
  obtain ⟨hseg, hback⟩ := hΦj.forall_apply_apply_neg_mem_and_apply_apply_neg h0 hs.1.le
    fun u hu ↦ (hΦj.apply_neg_mem_and_fst_eq_zero h0 rfl hu.1).1
  have hw : (D.B j).read (0, (D.Φ j (-s) (0, y₀)).2) = φ (-s) o := by
    have h := D.read_eq_negGradientFlow_read_of_nonpos hΦ (neg_nonpos.2 hs.1.le)
      (by rw [neg_neg]; exact fun u hu ↦ hKD (hseg u hu))
    rw [neg_neg, hback] at h
    rw [← h]
    exact congrArg _ (Prod.ext hfst.symm rfl)
  exact ⟨s, hs.1, _, hlt, hw, hw ▸ hsV⟩

/-- **Points of the unstable set near a point of the unstable factor of a box.** Let each `Φ j`
read the flow in box `j` (`BoxChainData.ReadsFlow`), let `Φ j` be a flow on the box of radius
`r j > 0` (`SymplecticGeometry.IsBoxFlow`), read by box `j` inside its chart, and let the points
of that box whose reading lies in the unstable set of `c (j + 1)` be those on the unstable factor.
Let `‖y₀‖ ≤ r j`, so that the point read from `(0, y₀)` may be an exit point of the box. Then for
every neighbourhood `V` of that point, every point near it that lies in the unstable set of
`c (j + 1)` has on its orbit, at some time `t`, a point read from some `(0, y)` with `‖y‖ ≤ r j`
that lies in `V`. -/
theorem eventually_exists_read_zero_eq_negGradientFlow_mem (hΦ : D.ReadsFlow) {j : ℕ}
    (hΦj : IsBoxFlow (D.Φ j) (D.r j)) (hr : 0 < D.r j)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hU : ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
        closedBall (0 : (D.B j).unstable) (D.r j),
      (D.B j).read y ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) → y.1 = 0)
    {y₀ : (D.B j).unstable} (hy₀ : ‖y₀‖ ≤ D.r j) {V : Set M}
    (hV : V ∈ 𝓝 ((D.B j).read (0, y₀))) :
    ∀ᶠ x in 𝓝 ((D.B j).read (0, y₀)),
      x ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) →
        ∃ t : ℝ, ∃ y ∈ closedBall (0 : (D.B j).unstable) (D.r j),
          (D.B j).read (0, y) = negGradientFlow g hf t x ∧ (D.B j).read (0, y) ∈ V := by
  rcases hy₀.lt_or_eq with hlt | heq
  · filter_upwards [D.eventually_exists_read_zero_eq_of_mem_unstableSet hread hU hlt, hV]
      with x hx hxV hxU
    obtain ⟨y, hy, rfl⟩ := hx hxU
    exact ⟨0, y, hy, by rw [Flow.map_zero_apply], hxV⟩
  -- On the boundary of the box, flow back for a short time `s` that keeps the point in `V`.
  set φ := negGradientFlow g hf
  set o := (D.B j).read (0, y₀)
  have hy0 : y₀ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at heq
    exact hr.ne heq
  obtain ⟨s, -, y', hlt, hw, hsV⟩ :=
    D.exists_read_zero_eq_negGradientFlow_neg_mem_interior hΦ le_rfl hΦj hy₀ hy0 hV
  have h1 := D.eventually_exists_read_zero_eq_of_mem_unstableSet hread hU (heq ▸ hlt)
  rw [hw] at h1 hsV
  have hc : Tendsto (φ (-s)) (𝓝 o) (𝓝 (φ (-s) o)) :=
    (φ.continuous continuous_const continuous_id).tendsto o
  filter_upwards [hc.eventually (h1.and (isOpen_interior.mem_nhds hsV))] with x ⟨hx, hxV⟩ hxU
  obtain ⟨y, hy, hxy⟩ := hx ((Flow.apply_mem_unstableSet_iff φ (-s)).2 hxU)
  exact ⟨-s, y, hy, hxy, hxy ▸ interior_subset hxV⟩

end BoxChainData

end SymplecticGeometry

end
