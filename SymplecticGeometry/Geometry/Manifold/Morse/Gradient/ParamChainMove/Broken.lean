/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.ExitGraphs
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainPassage

/-!
# Moving the passage into a broken box along its orbit

Let `P` parametrize chains through the first `k + 1` boxes
(`SymplecticGeometry.BoxChainData.IsParamChart`) with exit graphs
(`SymplecticGeometry.BoxChainData.HasChainExitGraphs`), and let the disc of box `k + 1` be the disc
`SymplecticGeometry.BoxChainData.succDisc` of the step. `ParamChainMove/Passage.lean` moves the
passage from box `k` to box `k + 1` of a chain through `k + 2` boxes along its orbit when the
parameter of box `k + 1` is positive. This file does the same when box `k + 1` is broken, its
parameter being `0`, while box `k` is positive or broken.

A broken piece of box `k + 1` enters the box at the single point read from `(γ'' 0, 0)`, where
`γ''` is the disc of box `k + 1` on the first `k + 1` pieces. So the moved entrance point has to
be the point read from `(γ'' 0, 0)` for the disc on the moved first pieces. The moved first
pieces are a value `P (τ'', y, v'')`, and, by a cover of exit coordinates, `v'' = ν s₀ m s u`;
`SymplecticGeometry.BoxChainData.HasChainExitGraphs.disc_eq_and_read_eq_and_mem_paramChains_of_eq`
(`ParamChainMove/Basic.lean`) then gives the disc `Γ' s₀ m s` on them, and the moved entrance
point read from `(Γ' s₀ m s u, u)`. It is also read from a point `(z, 0)` of the stable axis of
box `k + 1`: forward because the flow of that box keeps the stable axis
(`SymplecticGeometry.BoxChainData.exists_read_zero_eq_negGradientFlow_of_nonneg`), backward
under a premise on the backward orbit, which stays in the box only for short times
(`SymplecticGeometry.BoxChainData.read_eq_negGradientFlow_read_of_nonpos`). Since box `k + 1`
reads its points injectively (`SymplecticGeometry.NegGradientBoxChart.injOn_read`), `u = 0`, and
the moved entrance point is that of a broken piece on the moved first pieces.

## Main results

* `BoxChainData.HasChainExitGraphs.snoc_zero_negGradientFlow_mem_paramChains_of_eq`:
  the common step: once the moved first `k + 1` pieces are a value of `P` covered by `ν`, and the
  moved entrance point of box `k + 1` is read from a point of the stable axis, the moved chain is
  again a chain, box `k + 1` staying broken.
* `IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos`,
  `IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg`:
  the moves for `0 < τ k`, the parameter of box `k` becoming `τ k * Real.exp (-t)`.
* `IsIndependentOfExitAtBrokenLast.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos`,
  `IsIndependentOfExitAtBrokenLast.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg`:
  the moves for `τ k = 0`, stated in the same shape (`τ k * Real.exp (-t)` is then `0`).
* `IsDeterminedByLastEntrance.…_of_nonneg_of_forall_norm_sub_lt`,
  `IsIndependentOfExitAtBrokenLast.…_of_nonneg_of_forall_norm_sub_lt`, and the same with
  `_of_nonpos_of_forall_norm_sub_lt` (the four moves above with these suffixes): those moves at
  one given time `t`, which take as a hypothesis the closeness of the moved exit coordinate to
  `v` that
  `SymplecticGeometry.BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall`
  gives for short times. The four moves with `∀ᶠ t in 𝓝 0` follow from them.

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

variable {D} in
/-- **The entrance point of a broken box `k + 1` on the disc of the step.** Let `P` parametrize
chains through the first `k + 1` boxes with exit graphs `h` over the member map `m`, let the disc
of box `k + 1` be `BoxChainData.succDisc μ Γ' pr`, and let the transition and the discs `Γ'` be
as in `BoxChainData.HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq`. If
`(x₀, snoc τ 0, snoc p q)` is a chain through the first `k + 2` boxes whose first point and first
`k + 1` pieces are `P (τ, y, v)`, with `v = ν (τ k) (m (τ, y)) s u` for some
`(τ k, m (τ, y), s) ∈ Q` and `‖u‖ ≤ ρ₀ (k + 1)`, then the entrance point `q.1` of the broken box
`k + 1` is read from a point `(z, 0)` of the stable axis with `‖z‖ ≤ r (k + 1)`. -/
theorem HasChainExitGraphs.exists_read_zero_eq_fst_of_snoc_zero_mem_paramChains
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    (hcov : ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      (τ (Fin.last k), m (τ, y), s) ∈ Q ∧ ν (τ (Fin.last k)) (m (τ, y)) s u = v) :
    ∃ z ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)), (D.B (k + 1)).read (z, 0) = q.1 := by
  obtain ⟨s, u, hu, hsQ, hνv⟩ := hcov
  obtain ⟨hflow, hpr⟩ := hν _ hsQ u hu
  have htarget : (D.B (k + 1)).addL (Γ' (τ (Fin.last k)) (m (τ, y)) s u, u) ∈
      (D.B (k + 1)).q.target :=
    hread' ⟨hΓr _ hsQ hu, closedBall_subset_closedBall hρr₁ hu⟩
  have key := D.succDisc_eq (Γ' := Γ') (ν := ν) (pr := pr) hP.snd_fst_apply hE.read_exit
    hE.apply_eq hτ hy (s := s) (u := u) (by rw [hνv]; exact hv) hflow htarget hpr 0
  rw [hνv, hPx] at key
  obtain ⟨-, -, hq, -⟩ := D.mem_pieceChains_snoc.1 hx
  rw [D.boxPieces_of_nonpos le_rfl] at hq
  obtain ⟨w, -, -, hq⟩ := hq
  have hρ : 0 ≤ D.ρ₀ (k + 1) := (norm_nonneg u).trans (mem_closedBall_zero_iff.1 hu)
  refine ⟨Γ' (τ (Fin.last k)) (m (τ, y)) s 0, hΓr _ hsQ (mem_closedBall_self hρ), ?_⟩
  rw [hq, hΓ]
  dsimp only
  rw [key]

variable {D} in
/-- **Moving the entrance point of a broken box `k + 1` along its orbit, on the disc of the
step.** Let `P` parametrize chains through the first `k + 1` boxes along the discs `Γ`
(`BoxChainData.IsParamChart`) with exit graphs `h` over the member map `m`
(`BoxChainData.HasChainExitGraphs`), and let the disc of box `k + 1`, the transition and the
discs `Γ'` be as in `BoxChainData.HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq`.
Let `(x₀, snoc τ 0, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in
`I`, box `k + 1` being broken, and let `t` be a time.

Suppose that the first point and the first `k + 1` pieces, with the exit point of box `k` moved
by the flow for the time `t` and the box parameters changed to `τ''` in `[0, a] ^ (k + 1)` with
entries in `I`, are `P (τ'', y, v'')`, where `v'' = ν (τ'' k) (m (τ'', y)) s u` with
`(τ'' k, m (τ'', y), s) ∈ Q` and `‖u‖ ≤ ρ₀ (k + 1)`; and that the image of the entrance point
`q.1` under the flow for the time `t` is read from a point `(z, 0)` of the stable axis of box
`k + 1` with `‖z‖ ≤ r (k + 1)`. Then moving the entrance point of box `k + 1` by the flow for the
time `t` as well, box `k + 1` staying broken, gives again a chain of `D.paramChains Γ I (k + 2)`:
the moved entrance point is read from `(Γ' (τ'' k) (m (τ'', y)) s 0, 0)`, the entrance point of a
broken piece on the disc that `succDisc` gives on `P (τ'', y, v'')`. -/
theorem HasChainExitGraphs.snoc_zero_negGradientFlow_mem_paramChains_of_eq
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    {y : Y} (hy : y ∈ S) {t : ℝ} {τ'' : Fin (k + 1) → ℝ} (hτ'' : τ'' ∈ univ.pi fun _ ↦ Icc 0 a)
    (hτ''I : ∀ i, τ'' i ∈ I) {v'' : (D.B k).unstable} (hv'' : v'' ∈ closedBall 0 (D.r k))
    (hPeq : (x₀, τ'', Function.update p (Fin.last k)
        ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) = P (τ'', y, v''))
    (hcov : ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      (τ'' (Fin.last k), m (τ'', y), s) ∈ Q ∧ ν (τ'' (Fin.last k)) (m (τ'', y)) s u = v'')
    (hz : ∃ z ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
      (D.B (k + 1)).read (z, 0) = negGradientFlow g hf t q.1) :
    (x₀, (Fin.snoc τ'' 0 : Fin (k + 2) → ℝ),
      (Fin.snoc (Function.update p (Fin.last k)
          ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
        (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2) := by
  set p'' := Function.update p (Fin.last k)
    ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2) with hp''_def
  -- The new exit coordinate `v''` is `ν (τ'' k) (m (τ'', y)) s u` for a member of `Q`.
  obtain ⟨s, u, hu, hsQ, hνv⟩ := hcov
  obtain ⟨hdisc, hent, hpre⟩ := hE.disc_eq_and_read_eq_and_mem_paramChains_of_eq hP hΓ hν hΓr
    hρr₁ hread' hx hy hτ'' hτ''I hv'' hPeq hu hsQ hνv
  -- The moved entrance point is also read from a point of the stable axis, so `u = 0`.
  obtain ⟨z, hz, hzq⟩ := hz
  have hr : 0 ≤ D.r (k + 1) := (norm_nonneg z).trans (mem_closedBall_zero_iff.1 hz)
  have hu0 : u = 0 := congrArg Prod.snd ((D.B (k + 1)).injOn_read hread'
    ⟨hΓr _ hsQ hu, closedBall_subset_closedBall hρr₁ hu⟩ ⟨hz, mem_closedBall_self hr⟩
    (hent.trans hzq.symm))
  subst hu0
  refine D.snoc_negGradientFlow_fst_mem_paramChains_of_nonpos hx hpre ?_ le_rfl ?_
  · simp only [chainEnd_succ, hp''_def, Function.update_self]
  · rw [hdisc]
    exact hent

namespace IsDeterminedByLastEntrance

variable {D} in
/-- **Moving the passage from a positive box `k` into a broken box `k + 1` back along its orbit
at a given time, on the disc of the step.** The form at one time `t ≤ 0` of
`IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos`: under
its hypotheses on `Φ`, the charts, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition, the cover by the values of `ν` and the chain `(x₀, snoc τ 0, snoc p q)`, suppose
that every value `P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and
`‖v''‖ ≤ r k`, whose last exit point is the image of that of `P (τ, y, v)` under the flow for the
time `t` has `‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other conditions on the time there, there is `v''` with
`‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0` nor that the chart of box `k` reads its whole box, and of
`v` it assumes only `‖v - z‖ ≤ ε'`, not the strict bound. -/
theorem exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : 0 < τ (Fin.last k)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    {z : (D.B k).unstable} {ε' : ℝ} (hvz : v ∈ closedBall z ε')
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
    (htI : τ (Fin.last k) * Real.exp (-t) ∈ I)
    (hback : ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) ∧
        D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
      D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
        (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
      (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t))) 0 :
          Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) ∧
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
        (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
          Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτI : ∀ i, τ i ∈ I := D.param_mem_of_snoc_mem_pieceChains hx
  obtain ⟨z₁, hz₁, hz₁q⟩ := hE.exists_read_zero_eq_fst_of_snoc_zero_mem_paramChains hP hΓ hν hΓr
    hρr₁ hread' hx hτ hy hv hPx (hcov _ ⟨hτ _ trivial, hτI _⟩ v hvz)
  obtain ⟨v'', hv'', -, hΦeq, hPeq⟩ := hdet.exists_update_negGradientFlow_eq_of_nonpos hΦ hE hP
    hΦk hρr hγr ha₁ hm hτ hτk hy hv ht hta htT
  have hs₀ : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a := ⟨by positivity, hta⟩
  have hτ'' : Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)) ∈
      univ.pi fun _ ↦ Icc 0 a := (update_mem_pi_iff_of_mem hτ).2 fun _ ↦ hs₀
  obtain ⟨hlt, hv''z⟩ := hclose _ hτ'' (by rwa [Function.update_self]) v'' hv''
    (by rw [← hPeq]; simp only [Function.update_self])
  have hcov' := hcov _ ⟨hs₀, htI⟩ v'' hv''z
  rw [← hm τ hτ _ hs₀ y hy] at hcov'
  rw [hPx] at hPeq
  -- The moved entrance point of box `k + 1` is read from a point of the stable axis.
  obtain ⟨z₂, hz₂, hseg₂, heq₂⟩ := hback z₁ hz₁ hz₁q
  have hz : (D.B (k + 1)).read (z₂, 0) = negGradientFlow g hf t q.1 := by
    rw [D.read_eq_negGradientFlow_read_of_nonpos hΦ ht hseg₂, heq₂, hz₁q]
  refine ⟨v'', hv'', hlt, hΦeq,
    hE.snoc_zero_negGradientFlow_mem_paramChains_of_eq hP hΓ hν hΓr hρr₁ hread' hx hy hτ''
      (fun i ↦ ?_) hv'' hPeq (by simpa only [Function.update_self] using hcov') ⟨z₂, hz₂, hz⟩,
    hPeq.symm⟩
  rcases eq_or_ne i (Fin.last k) with rfl | hi
  · simpa only [Function.update_self] using htI
  · simpa only [Function.update_of_ne hi] using hτI i

end IsDeterminedByLastEntrance

variable {D} in
/-- **Moving the passage from a positive box `k` into a broken box `k + 1` back along its orbit,
on the disc of the step.** Let `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition and the cover by the values of `ν` be as in
`BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`,
and let `(x₀, snoc τ 0, snoc p q)` be a chain through the first `k + 2` boxes with box parameters
in `I`, box `k + 1` being broken, whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, with `0 < τ k`. Let `‖v - z‖ < ε'` and `ε > 0`.

Then for every time `t ≤ 0` close enough to `0` such that `τ k * Real.exp (-t)` is at most `a`
and `Real.exp (-T₀)` and lies in `I`, and such that every point `(z₁, 0)` of the stable axis of
box `k + 1` with `‖z₁‖ ≤ r (k + 1)` read as the entrance point `q.1` is the image under
`Φ (k + 1)` in the time `-t` of a point `(z₂, 0)` with `‖z₂‖ ≤ r (k + 1)` whose orbit stays in
the box over `[0, -t]`, there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `v''` at the new parameter in the time `-t` to that of
  `P (τ, y, v)`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, the parameter of box `k` to `τ k * Real.exp (-t)` and box `k + 1` staying broken, gives
  again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, `τ''` being `τ` with
  the new parameter of box `k`. -/
theorem IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : 0 < τ (Fin.last k)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ a →
      τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) → τ (Fin.last k) * Real.exp (-t) ∈ I →
      (∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈
            closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) ∧
          D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0)) →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
          (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t))) 0 :
            Fin (k + 2) → ℝ),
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
  exact hdet.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt hΦ
    hE hP hΦk hρr hγr ha₁ hm hΓ hν hΓr hρr₁ hread' hx hτ hτk hy hv hPx
    (mem_closedBall_iff_norm.2 hvz.le) hcov hclose

namespace IsDeterminedByLastEntrance

variable {D} in
/-- **Moving the passage from a positive box `k` into a broken box `k + 1` forward along its
orbit at a given time, on the disc of the step.** The form at one time `t ≥ 0` of
`IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg`: under
its hypotheses on `Φ`, the charts, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition, the cover by the values of `ν` and the chain `(x₀, snoc τ 0, snoc p q)`, suppose
that every value `P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and
`‖v''‖ ≤ r k`, whose last exit point is the image of that of `P (τ, y, v)` under the flow for the
time `t` has `‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other conditions on the time there, there is `v''` with
`‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0` nor that the chart of box `k` reads its whole box, and of
`v` it assumes only `‖v - z‖ ≤ ε'`, not the strict bound. -/
theorem exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : 0 < τ (Fin.last k))
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    {z : (D.B k).unstable} {ε' : ℝ} (hvz : v ∈ closedBall z ε')
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : 0 ≤ t) (htI : τ (Fin.last k) * Real.exp (-t) ∈ I)
    (hsegk : ∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k))
    (hseg₁ : ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈
        closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
      D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
        (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
      (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t))) 0 :
          Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) ∧
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
        (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
          Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτI : ∀ i, τ i ∈ I := D.param_mem_of_snoc_mem_pieceChains hx
  obtain ⟨z₁, hz₁, hz₁q⟩ := hE.exists_read_zero_eq_fst_of_snoc_zero_mem_paramChains hP hΓ hν hΓr
    hρr₁ hread' hx hτ hy hv hPx
    (hcov _ ⟨hτ _ trivial, hτI _⟩ v hvz)
  obtain ⟨v'', hv'', hΦeq, hPeq⟩ := hdet.exists_update_negGradientFlow_eq_of_nonneg hΦ hE hP
    hΦk hρr hγr ha₁ hm hτ hτk hτT hy hv ht hsegk
  have hle : τ (Fin.last k) * Real.exp (-t) ≤ τ (Fin.last k) :=
    mul_le_of_le_one_right hτk.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))
  have hs₀ : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a := ⟨by positivity, hle.trans (hτ _ trivial).2⟩
  have hτ'' : Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)) ∈
      univ.pi fun _ ↦ Icc 0 a := (update_mem_pi_iff_of_mem hτ).2 fun _ ↦ hs₀
  obtain ⟨hlt, hv''z⟩ := hclose _ hτ'' (by rw [Function.update_self]; exact hle.trans hτT) v'' hv''
    (by rw [← hPeq]; simp only [Function.update_self])
  have hcov' := hcov _ ⟨hs₀, htI⟩ v'' hv''z
  rw [← hm τ hτ _ hs₀ y hy] at hcov'
  rw [hPx] at hPeq
  -- The moved entrance point of box `k + 1` is read from a point of the stable axis.
  obtain ⟨z₂, hz₂, hz⟩ :=
    D.exists_read_zero_eq_negGradientFlow_of_nonneg hΦ hΦk₁ hax₁ hz₁ ht (hseg₁ z₁ hz₁ hz₁q)
  rw [hz₁q] at hz
  refine ⟨v'', hv'', hlt, hΦeq,
    hE.snoc_zero_negGradientFlow_mem_paramChains_of_eq hP hΓ hν hΓr hρr₁ hread' hx hy hτ''
      (fun i ↦ ?_) hv'' hPeq (by simpa only [Function.update_self] using hcov') ⟨z₂, hz₂, hz⟩,
    hPeq.symm⟩
  rcases eq_or_ne i (Fin.last k) with rfl | hi
  · simpa only [Function.update_self] using htI
  · simpa only [Function.update_of_ne hi] using hτI i

end IsDeterminedByLastEntrance

variable {D} in
/-- **Moving the passage from a positive box `k` into a broken box `k + 1` forward along its
orbit, on the disc of the step.** Under the hypotheses of
`BoxChainData.IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos`
on `Φ`, the charts, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the transition and
the cover by the values of `ν`, let `Φ (k + 1)` be a semiflow on box `k + 1` whose time-`s` maps,
`0 < s ≤ 1`, keep the stable axis. Let `(x₀, snoc τ 0, snoc p q)` be a chain through the first
`k + 2` boxes with box parameters in `I`, box `k + 1` being broken, whose first point and first
`k + 1` pieces are those of `P (τ, y, v)`, with `0 < τ k ≤ Real.exp (-T₀)`, and let
`‖v - z‖ < ε'` and `ε > 0`.

Then for every time `t ≥ 0` close enough to `0` such that `τ k * Real.exp (-t)` lies in `I`,
the orbit of the exit coordinate `(h (m (τ, y)) (τ k) v, v)` of `P (τ, y, v)` under `Φ k` stays in
the box over `[0, t]`, and the orbit under `Φ (k + 1)` of every point `(z₁, 0)` of the stable axis
of box `k + 1` with `‖z₁‖ ≤ r (k + 1)` read as the entrance point `q.1` stays in the box over
`[0, t]`, there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k` carries the exit coordinate of `P (τ, y, v)` in the time `t` to that of `v''` at the new
  parameter;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, the parameter of box `k` to `τ k * Real.exp (-t)` and box `k + 1` staying broken, gives
  again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ'', y, v'')`, `τ''` being `τ` with
  the new parameter of box `k`. -/
theorem IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτk : 0 < τ (Fin.last k))
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ s₀ ∈ Icc 0 a ∩ I, ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (s₀, m (τ, y), s) ∈ Q ∧ ν s₀ (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → τ (Fin.last k) * Real.exp (-t) ∈ I →
      (∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
        closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) →
      (∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
          (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t))) 0 :
            Fin (k + 2) → ℝ),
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
  exact hdet.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    hΦ hE hP hΦk hρr hγr ha₁ hm hΦk₁ hax₁ hΓ hν hΓr hρr₁ hread' hx hτ hτk hτT hy hv hPx
    (mem_closedBall_iff_norm.2 hvz.le) hcov hclose

namespace IsIndependentOfExitAtBrokenLast

variable {D} in
/-- **Moving the passage from a broken box `k` into a broken box `k + 1` forward along its orbit
at a given time, on the disc of the step.** The form at one time `t ≥ 0` of
`IsIndependentOfExitAtBrokenLast.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg`:
under its hypotheses on `Φ`, `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition, the cover by the values of `ν` and the chain `(x₀, snoc τ 0, snoc p q)`, with
`τ k = 0`, suppose that every value `P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`,
`τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is the image of that of
`P (τ, y, v)` under the flow for the time `t` has `‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other conditions on the time there, there is `v''` with
`‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0` nor that the chart of box `k` reads its whole box, and of
`v` it assumes only `‖v - z‖ ≤ ε'`, not the strict bound. -/
theorem exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    {z : (D.B k).unstable} {ε' : ℝ} (hvz : v ∈ closedBall z ε')
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (τ (Fin.last k), m (τ, y), s) ∈ Q ∧ ν (τ (Fin.last k)) (m (τ, y)) s u = v'')
    {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : 0 ≤ t)
    (hsegk : ∀ u ∈ Icc 0 t, D.Φ k u (0, v) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k))
    (hseg₁ : ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈
        closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
      D.Φ k t (0, v) = (0, v'') ∧
      (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t))) 0 :
          Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) ∧
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
        (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
          Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτI : ∀ i, τ i ∈ I := D.param_mem_of_snoc_mem_pieceChains hx
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := by rw [hb]; positivity
  obtain ⟨z₁, hz₁, hz₁q⟩ := hE.exists_read_zero_eq_fst_of_snoc_zero_mem_paramChains hP hΓ hν hΓr
    hρr₁ hread' hx hτ hy hv hPx
    (hcov v hvz)
  have hτ' : Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)) = τ := by
    rw [hb, zero_mul]
    exact Function.update_eq_self_iff.2 hb.symm
  rw [hτ']
  obtain ⟨v'', hv'', hΦeq, hPeq⟩ :=
    hind.exists_update_negGradientFlow_eq_of_nonneg hΦ hE hP hΦk hax hτ hb hy hv ht hsegk
  obtain ⟨hlt, hv''z⟩ := hclose τ hτ hτT v'' hv'' (by rw [← hPeq]; simp only [Function.update_self])
  rw [hPx] at hPeq
  -- The moved entrance point of box `k + 1` is read from a point of the stable axis.
  obtain ⟨z₂, hz₂, hz⟩ :=
    D.exists_read_zero_eq_negGradientFlow_of_nonneg hΦ hΦk₁ hax₁ hz₁ ht (hseg₁ z₁ hz₁ hz₁q)
  rw [hz₁q] at hz
  exact ⟨v'', hv'', hlt, hΦeq,
    hE.snoc_zero_negGradientFlow_mem_paramChains_of_eq hP hΓ hν hΓr hρr₁ hread' hx hy hτ hτI hv''
      hPeq (hcov v'' hv''z) ⟨z₂, hz₂, hz⟩, hPeq.symm⟩

end IsIndependentOfExitAtBrokenLast

variable {D} in
/-- **Moving the passage from a broken box `k` into a broken box `k + 1` forward along its orbit,
on the disc of the step.** Let `P` parametrize chains through the first `k + 1` boxes
(`BoxChainData.IsParamChart`) with exit graphs `h` over the member map `m`
(`BoxChainData.HasChainExitGraphs`), whose first point and first `k` pieces do not depend on the
exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`), and let `Φ` read the
flow (`BoxChainData.ReadsFlow`). Let `Φ k` and `Φ (k + 1)` be semiflows on their boxes whose
time-`s` maps, `0 < s ≤ 1`, keep the unstable axis of box `k` and the stable axis of box `k + 1`,
and let the chart of box `k` read its whole box. Let the disc `succDisc μ Γ' pr` of box `k + 1`,
the transition and the cover by the values of `ν` be as in
`BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`,
the cover being asked only at the parameter `τ k` of box `k`.

Let `(x₀, snoc τ 0, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in
`I`, box `k + 1` being broken, whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, with `τ k = 0`, and let `‖v - z‖ < ε'` and `ε > 0`. Then for every time `t ≥ 0`
close enough to `0` such that the orbit of `(0, v)` under `Φ k` stays in the box over `[0, t]`,
and the orbit under `Φ (k + 1)` of every point `(z₁, 0)` of the stable axis of box `k + 1` with
`‖z₁‖ ≤ r (k + 1)` read as the entrance point `q.1` stays in the box over `[0, t]`, there is
`v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k t (0, v) = (0, v'')`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, both boxes staying broken, gives again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ, y, v'')`.

The parameter of box `k` is written `τ k * Real.exp (-t)`, as in
`IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg`;
it is `0`. -/
theorem IsIndependentOfExitAtBrokenLast.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hPx : P (τ, y, v) = (x₀, τ, p))
    {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (τ (Fin.last k), m (τ, y), s) ∈ Q ∧ ν (τ (Fin.last k)) (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t →
      (∀ u ∈ Icc 0 t, D.Φ k u (0, v) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) →
      (∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∀ u ∈ Icc 0 t, D.Φ (k + 1) u (z₁, 0) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k t (0, v) = (0, v'') ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t))) 0 :
            Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          D.paramChains Γ I (k + 2) ∧
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
          (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
            Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := by rw [hb]; positivity
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy hv hvz hε]
    with t hclose
  exact hind.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonneg_of_forall_norm_sub_lt
    hΦ hE hP hΦk hax hΦk₁ hax₁ hΓ hν hΓr hρr₁ hread' hx hτ hb hy hv hPx
    (mem_closedBall_iff_norm.2 hvz.le) hcov hclose

namespace IsIndependentOfExitAtBrokenLast

variable {D} in
/-- **Moving the passage from a broken box `k` into a broken box `k + 1` back along its orbit at
a given time, on the disc of the step.** The form at one time `t ≤ 0` of
`IsIndependentOfExitAtBrokenLast.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos`:
under its hypotheses on `Φ`, `P`, `h`, `m`, the chart of box `k + 1`, the disc
`succDisc μ Γ' pr` of box `k + 1`, the transition, the cover by the values of `ν` and the chain
`(x₀, snoc τ 0, snoc p q)`, with `τ k = 0` and `‖v‖ < r k`, suppose that every value
`P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`,
whose last exit point is the image of that of `P (τ, y, v)` under the flow for the time `t` has
`‖v'' - v‖ < ε` and `‖v'' - z‖ ≤ ε'`, as
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` gives for `t` close
enough to `0`. Then, if `t` meets the other condition on the time there, there is `v''` with
`‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` that has the three properties listed there.
This form assumes neither `ε > 0` nor that the chart of box `k` reads its whole box, and of
`v` it assumes only `‖v - z‖ ≤ ε'`, not the strict bound. -/
theorem exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p))
    {z : (D.B k).unstable} {ε' : ℝ} (hvz : v ∈ closedBall z ε')
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (τ (Fin.last k), m (τ, y), s) ∈ Q ∧ ν (τ (Fin.last k)) (m (τ, y)) s u = v'')
    {ε : ℝ} {t : ℝ}
    (hclose : ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε')
    (ht : t ≤ 0)
    (hback : ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
      (D.B (k + 1)).read (z₁, 0) = q.1 →
      ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) ∧
        D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
      D.Φ k (-t) (0, v'') = (0, v) ∧
      (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t))) 0 :
          Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) ∧
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
        (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
          Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτI : ∀ i, τ i ∈ I := D.param_mem_of_snoc_mem_pieceChains hx
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := by rw [hb]; positivity
  have hvr : v ∈ closedBall (0 : (D.B k).unstable) (D.r k) := mem_closedBall_zero_iff.2 hv.le
  obtain ⟨z₁, hz₁, hz₁q⟩ := hE.exists_read_zero_eq_fst_of_snoc_zero_mem_paramChains hP hΓ hν hΓr
    hρr₁ hread' hx hτ hy hvr hPx (hcov v hvz)
  have hτ' : Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)) = τ := by
    rw [hb, zero_mul]
    exact Function.update_eq_self_iff.2 hb.symm
  rw [hτ']
  obtain ⟨v'', hvv, -, hΦeq, hPeq⟩ := hind.exists_update_negGradientFlow_eq_of_nonpos hΦ hE hP h₀
    hadd hcont hax hexp hτ hb hy hv ht
  have hv'' : v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k) :=
    mem_closedBall_zero_iff.2 (hvv.trans hv.le)
  obtain ⟨hlt, hv''z⟩ := hclose τ hτ hτT v'' hv'' (by rw [← hPeq]; simp only [Function.update_self])
  rw [hPx] at hPeq
  -- The moved entrance point of box `k + 1` is read from a point of the stable axis.
  obtain ⟨z₂, hz₂, hseg₂, heq₂⟩ := hback z₁ hz₁ hz₁q
  have hz : (D.B (k + 1)).read (z₂, 0) = negGradientFlow g hf t q.1 := by
    rw [D.read_eq_negGradientFlow_read_of_nonpos hΦ ht hseg₂, heq₂, hz₁q]
  exact ⟨v'', hv'', hlt, hΦeq,
    hE.snoc_zero_negGradientFlow_mem_paramChains_of_eq hP hΓ hν hΓr hρr₁ hread' hx hy hτ hτI hv''
      hPeq (hcov v'' hv''z) ⟨z₂, hz₂, hz⟩, hPeq.symm⟩

end IsIndependentOfExitAtBrokenLast

variable {D} in
/-- **Moving the passage from a broken box `k` into a broken box `k + 1` back along its orbit,
on the disc of the step.** Let `P` parametrize chains through the first `k + 1` boxes
(`BoxChainData.IsParamChart`) with exit graphs `h` over the member map `m`
(`BoxChainData.HasChainExitGraphs`), whose first point and first `k` pieces do not depend on the
exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`), let `Φ` read the flow
(`BoxChainData.ReadsFlow`), let `Φ k` be as in
`BoxChainData.IsIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonpos`, and
let the chart of box `k` read its whole box. Let the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition and the cover by the values of `ν` be as in
`BoxChainData.IsDeterminedByLastEntrance.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`,
the cover being asked only at the parameter `τ k` of box `k`.

Let `(x₀, snoc τ 0, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in
`I`, box `k + 1` being broken, whose first point and first `k + 1` pieces are those of
`P (τ, y, v)`, with `τ k = 0` and `‖v‖ < r k`, and let `‖v - z‖ < ε'` and `ε > 0`. Then for every
time `t ≤ 0` close enough to `0` such that every point `(z₁, 0)` of the stable axis of box
`k + 1` with `‖z₁‖ ≤ r (k + 1)` read as the entrance point `q.1` is the image under `Φ (k + 1)` in
the time `-t` of a point `(z₂, 0)` with `‖z₂‖ ≤ r (k + 1)` whose orbit stays in the box over
`[0, -t]`, there is `v''` with `‖v''‖ ≤ r k` and `‖v'' - v‖ < ε` such that:
* `Φ k (-t) (0, v'') = (0, v)`;
* moving the exit point of box `k` and the entrance point of box `k + 1` by the flow for the time
  `t`, both boxes staying broken, gives again a chain of `D.paramChains Γ I (k + 2)`;
* its first point and first `k + 1` pieces are those of `P (τ, y, v'')`.

The parameter of box `k` is written `τ k * Real.exp (-t)`, as in
`IsDeterminedByLastEntrance.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos`;
it is `0`. -/
theorem IsIndependentOfExitAtBrokenLast.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos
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
    {I : Set ℝ} {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ 0 : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      D.paramChains Γ I (k + 2))
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p))
    {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε')
    (hcov : ∀ v'' ∈ closedBall z ε',
      ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        (τ (Fin.last k), m (τ, y), s) ∈ Q ∧ ν (τ (Fin.last k)) (m (τ, y)) s u = v'')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 →
      (∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, 0) = q.1 →
        ∃ z₂ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
          (∀ u ∈ Icc 0 (-t), D.Φ (k + 1) u (z₂, 0) ∈
            closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) ∧
          D.Φ (k + 1) (-t) (z₂, 0) = (z₁, 0)) →
      ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), ‖v'' - v‖ < ε ∧
        D.Φ k (-t) (0, v'') = (0, v) ∧
        (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t))) 0 :
            Fin (k + 2) → ℝ),
          (Fin.snoc (Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
            (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
          D.paramChains Γ I (k + 2) ∧
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
          (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
            Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
  have hτT : τ (Fin.last k) ≤ Real.exp (-T₀) := by rw [hb]; positivity
  have hvr : v ∈ closedBall (0 : (D.B k).unstable) (D.r k) := mem_closedBall_zero_iff.2 hv.le
  filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy hvr hvz hε]
    with t hclose
  exact hind.exists_snoc_zero_negGradientFlow_mem_paramChains_of_nonpos_of_forall_norm_sub_lt hΦ
    hE hP h₀ hadd hcont hax hexp hΓ hν hΓr hρr₁ hread' hx hτ hb hy hv hPx
    (mem_closedBall_iff_norm.2 hvz.le) hcov hclose

end BoxChainData

end SymplecticGeometry

end
