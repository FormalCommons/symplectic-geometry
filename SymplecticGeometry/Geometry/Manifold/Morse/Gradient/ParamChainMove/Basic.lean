/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.BoxFlow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainPassage

/-!
# Moving the last exit point of a chain of a parametrization along its orbit

Let `P` be a parametrization of chains through the first `k + 1` boxes
(`SymplecticGeometry.BoxChainData.IsParamChart`) with exit graphs along it
(`SymplecticGeometry.BoxChainData.HasChainExitGraphs`). This file moves the last exit point of a
value `P (τ, y, v)` along its orbit, and finds the moved chain again as a value of `P`. When
`0 < τ k`, the last box parameter is multiplied by `Real.exp (-t)`; when the last box is broken,
`τ k = 0`, that parameter stays `0` and only `v` changes. The moved chain is the move
`SymplecticGeometry.BoxChainData.Chains.flowMove` of the value by the times `Pi.single (k + 1) t`
(`SymplecticGeometry.BoxChainData.Chains.flowMove_single_last`).

When `0 < τ k`, both last pieces have the same positive parameter and the same exit point, so
they have the same entrance point, whatever their entrance discs
(`SymplecticGeometry.BoxChainData.fst_eq_of_mem_boxPieces_of_snd_eq`). One common step then asks
that the first point and the first `k` pieces of the two values be determined by that entrance
point. Two cases give this:

* the first `k` box parameters are positive: for every parametrization, equal last entrance
  points give equal ends of the first `k` pieces, since the flow is injective, and
  `SymplecticGeometry.BoxChainData.eq_of_mem_paramChains_of_chainEnd_eq` then gives the rest of
  the chain (`SymplecticGeometry.BoxChainData.IsParamChart.fst_eq_and_init_eq_of_fst_last_eq`);
* the first `k` box parameters may vanish, and `P` has the property
  `SymplecticGeometry.BoxChainData.IsDeterminedByLastEntrance` (`ParamChainChart/Basic.lean`).

Neither case puts a condition on how the disc `Γ k` depends on its box parameter.

When the last box parameter vanishes, the last piece enters box `k` at a point that depends on
the first point and the first `k` pieces, and leaves it at the point read from `(0, v)`. For
this case `ParamChainChart/Basic.lean` defines a second property of `P`,
`SymplecticGeometry.BoxChainData.IsIndependentOfExitAtBrokenLast`: the first point and the first
`k` pieces do not depend on `v`. The chart at box `0` has it. Under it, moving the exit point
along its orbit only moves `v`: forward, the flow of box `k` keeps the unstable axis
(`SymplecticGeometry.fst_flow_eq_zero_of_forall_flow_mem`); backward, a point of that axis
strictly inside the box has a preimage on it
(`SymplecticGeometry.exists_forall_flow_mem_and_flow_eq_of_norm_lt`). The entrance point of the
last piece is the image of the end of the first `k` pieces under the transition, so it does not
change either.

The file ends with two tools for moving the passage between two boxes along its orbit, when the
disc of box `k + 1` is the disc `SymplecticGeometry.BoxChainData.succDisc` of the step and the
passage follows a value `P (τ, y, v)`. First, the moved value is `P (τ'', y, v'')`, and `v''`
stays close to `v` for short times, since the chart of box `k` and the flow are continuous.
Second, once an exit coordinate near `v` that the transition carries to that disc is found, the
entrance point of box `k + 1` moved by the same time lies on the disc on the moved value, by
`SymplecticGeometry.BoxChainData.snoc_negGradientFlow_fst_mem_paramChains`
(`ParamChainPassage.lean`), so the moved chain is again a chain. The moves of the passage
themselves are in `ParamChainMove/Passage.lean`.

## Main results

* `SymplecticGeometry.BoxChainData.fst_eq_and_init_eq_of_mem_paramChains_succ`,
  `SymplecticGeometry.BoxChainData.IsParamChart.fst_eq_and_init_eq_of_fst_last_eq`: such chains,
  with the same first `k` box parameters, have the same first point and the same first `k`
  pieces, when those parameters are positive (or the entrances of the broken pieces agree).
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonpos`,
  `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonneg`:
  for `τ ∈ (0, a] ^ (k + 1)` and a time `t`, moving the last exit point of `P (τ, y, v)` along
  its orbit by `t` gives the chain `P (τ'', y, v'')`, where the box flow carries `(h _ _ v, v)`
  to `(h _ _ v'', v'')` in the time `t` if `t ≥ 0`, and `(h _ _ v'', v'')` to `(h _ _ v, v)` in
  the time `-t` if `t ≤ 0`. The case `t ≥ 0` is reduced to the case `t ≤ 0` applied to
  `P (τ'', y, v'')`.
* `BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos`,
  `BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonneg`:
  the same for `τ ∈ [0, a] ^ (k + 1)` with `0 < τ k`, under the property
  `IsDeterminedByLastEntrance`.
* `BoxChainData.IsIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonneg`,
  `BoxChainData.IsIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonpos`:
  the same moves for `τ k = 0`, the last box parameter staying `0`, under
  `IsIndependentOfExitAtBrokenLast`.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.eventually_forall_norm_sub_lt`: when the
  last exit point of `P (τ, y, v)` moves along its orbit for a short time, the exit coordinate `v`
  moves little, uniformly in `τ`, `y` and `v`, since the exit points all lie in the closed box,
  which is compact; `HasChainExitGraphs.eventually_norm_sub_lt` is its case of one chain.
* `BoxChainData.HasChainExitGraphs.eventually_forall_norm_sub_lt_and_mem_closedBall`:
  it then also stays in the closed ball `closedBall z ε'` when `‖v - z‖ ≤ ε₀` for a fixed
  `ε₀ < ε'`; `HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` is its case of one
  chain, with `‖v - z‖ < ε'`, and
  `HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall_of_nonpos` its form for times
  `t ≤ 0` with `τ k * Real.exp (-t) ≤ Real.exp (-T₀)`, without asking `τ k ≤ Real.exp (-T₀)`.
* `BoxChainData.HasChainExitGraphs.exists_forall_norm_le_and_eventually_forall_flow_mem`: near
  an exit vector `z₀` with `‖z₀‖ < r k`, the stable parts of the exit points with a small last
  box parameter have norm at most `ρ = (‖z₀‖ + r k) / 2 < r k`, by the flatness of the exit
  graphs, and one time bound keeps the short orbits of all the points of the compact box of
  radius `ρ` in the box of radius `r k`
  (`SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact`).
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq`:
  for a chain through `k + 2` boxes and a disc of box `k + 1` given by
  `SymplecticGeometry.BoxChainData.succDisc`, once the first `k + 1` pieces with the exit point of
  box `k` moved along its orbit are a value of `P` at an exit coordinate that the transition
  carries to that disc, moving the entrance point of box `k + 1` along its orbit by the same time
  gives again a chain: the moved entrance point lies on the disc that `succDisc` gives on the
  moved first pieces (`SymplecticGeometry.BoxChainData.succDisc_eq`).

The moves of the whole passage from box `k` to box `k + 1` along its orbit that these results
give are in `ParamChainMove/Passage.lean`.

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

/-- **A chain with box parameters is determined, up to its last piece, by its first parameters
and its last entrance point.** If each `Φ j` reads the negative gradient flow forward in box `j`
(`BoxChainData.ReadsFlow`) and the parameters lie in `[0, 1]`, two chains with box parameters
through `k + 1` boxes with the same first `k` parameters, the same entrance point at each box
`j < k` with `τ j = 0`, and whose last pieces enter box `k` at the same point, have the same
first point and the same first `k` pieces. For first parameters in `(0, 1]` the hypothesis on
broken entrances is void. -/
theorem fst_eq_and_init_eq_of_mem_paramChains_succ (hΦ : D.ReadsFlow) {I : Set ℝ}
    (hI : I ⊆ Icc 0 1) {k : ℕ} {x x' : Chains M (k + 1)} (hx : x ∈ D.paramChains Γ I (k + 1))
    (hx' : x' ∈ D.paramChains Γ I (k + 1)) (h₂ : Fin.init x.2.1 = Fin.init x'.2.1)
    (h₃ : ∀ j, Fin.init x.2.1 j = 0 → (Fin.init x.2.2 j).1 = (Fin.init x'.2.2 j).1)
    (he : (x.2.2 (Fin.last k)).1 = (x'.2.2 (Fin.last k)).1) :
    x.1 = x'.1 ∧ Fin.init x.2.2 = Fin.init x'.2.2 := by
  have h := D.eq_of_mem_paramChains_of_chainEnd_eq hΦ hI (D.mem_pieceChains_succ.1 hx).1
    (D.mem_pieceChains_succ.1 hx').1 h₂ (D.chainEnd_init_eq_of_mem_pieceChains_succ hx hx' he) h₃
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.2⟩

variable {D} in
/-- **The first pieces of a value of a parametrization are determined by its last entrance
point, when the first box parameters are positive.** Let each `Φ j` read the flow in box `j`
(`BoxChainData.ReadsFlow`), let `P` be a parametrization of chains through the first `k + 1`
boxes (`BoxChainData.IsParamChart`) with `a ≤ 1`, and let `τ, τ' ∈ [0, a] ^ (k + 1)` have the
same first `k` parameters, all positive. If the last pieces of `P (τ, y, v)` and `P (τ', y, v')`
enter box `k` at the same point, then these chains have the same first point and the same first
`k` pieces. No condition is put on how the discs depend on the box parameters. -/
theorem IsParamChart.fst_eq_and_init_eq_of_fst_last_eq (hΦ : D.ReadsFlow) {Y : Type*}
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) (ha₁ : a ≤ 1) {τ τ' : Fin (k + 1) → ℝ}
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτ' : τ' ∈ univ.pi fun _ ↦ Icc 0 a)
    (hinit : Fin.init τ = Fin.init τ') (hpos : ∀ j, 0 < Fin.init τ j) {y : Y} (hy : y ∈ S)
    {v v' : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) (hv' : v' ∈ closedBall 0 (D.r k))
    (he : ((P (τ, y, v)).2.2 (Fin.last k)).1 = ((P (τ', y, v')).2.2 (Fin.last k)).1) :
    (P (τ, y, v)).1 = (P (τ', y, v')).1 ∧
      Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ', y, v')).2.2 := by
  have hx₂ := hP.snd_fst_apply τ hτ y hy v hv
  refine D.fst_eq_and_init_eq_of_mem_paramChains_succ hΦ (Icc_subset_Icc_right ha₁)
    (hP.mem_paramChains _ ⟨hτ, hy, hv⟩) (hP.mem_paramChains _ ⟨hτ', hy, hv'⟩) ?_
    (fun j hj ↦ absurd hj (by rw [hx₂]; exact (hpos j).ne')) he
  rw [hx₂, hP.snd_fst_apply τ' hτ' y hy v' hv', hinit]

variable {D} in
/-- The common step of the moves of the last exit point below: for a time `t ≤ 0`, if the point
read from `(h (m (τ, y)) (τ k * Real.exp (-t)) v'', v'')` is the image of the last exit point of
`P (τ, y, v)` under the flow for the time `t`, then moving that exit point by the flow for the
time `t`, and the last box parameter to `τ k * Real.exp (-t)`, gives the chain `P (τ'', y, v'')`,
where `τ''` is `τ` with that last parameter. It asks the determination of the first point and the
first `k` pieces by the last entrance point only over the parameters that share their first `k`
parameters with `τ`, at the given `y`. -/
private theorem HasChainExitGraphs.update_negGradientFlow_eq_of_read_eq
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : 0 < τ (Fin.last k))
    {y : Y} (hy : y ∈ S)
    (hdet : ∀ τ₁ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), Fin.init τ₁ = Fin.init τ →
      ∀ τ₂ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), Fin.init τ₂ = Fin.init τ →
        ∀ v₁ ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ∀ v₂ ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            ((P (τ₁, y, v₁)).2.2 (Fin.last k)).1 = ((P (τ₂, y, v₂)).2.2 (Fin.last k)).1 →
              (P (τ₁, y, v₁)).1 = (P (τ₂, y, v₂)).1 ∧
                Fin.init (P (τ₁, y, v₁)).2.2 = Fin.init (P (τ₂, y, v₂)).2.2)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : t ≤ 0)
    (hta : τ (Fin.last k) * Real.exp (-t) ≤ a) {v'' : (D.B k).unstable}
    (hv'' : v'' ∈ closedBall 0 (D.r k))
    (hread : (D.B k).read (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
      negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2) :
    (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) =
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') := by
  rw [Chains.flowMove_single_last, hP.snd_fst_apply τ hτ y hy v hv]
  set b := τ (Fin.last k) * Real.exp (-t)
  set τ'' := Function.update τ (Fin.last k) b
  have hbt : 0 < b := mul_pos hb (Real.exp_pos _)
  have hτ''k : τ'' (Fin.last k) = b := Function.update_self _ _ _
  have hτ'' : τ'' ∈ univ.pi fun _ ↦ Icc 0 a :=
    (update_mem_pi_iff_of_mem hτ).2 fun _ ↦ ⟨hbt.le, hta⟩
  set x := P (τ, y, v)
  set x'' := P (τ'', y, v'')
  have hx₂ : x.2.1 = τ := hP.snd_fst_apply τ hτ y hy v hv
  have hx''₂ : x''.2.1 = τ'' := hP.snd_fst_apply τ'' hτ'' y hy v'' hv''
  -- The last exit point of `x''` is the moved exit point of `x`.
  have hexit : (x''.2.2 (Fin.last k)).2 = negGradientFlow g hf t (x.2.2 (Fin.last k)).2 := by
    rw [hE.read_exit _ hτ'' y hy v'' hv'', hm τ hτ _ ⟨hbt.le, hta⟩ y hy, hτ''k,
      hread]
  -- The moved last piece of `x` is a piece of box `k` with parameter `b`.
  have hlast := (D.mem_pieceChains_succ.1 (hP.mem_paramChains (τ, y, v) ⟨hτ, hy, hv⟩)).2.2.1
  rw [hx₂, D.boxPieces_of_pos hb] at hlast
  have hlog : -Real.log (τ (Fin.last k)) + t = -Real.log b := by
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hb₁ : b ≤ 1 := hta.trans ha₁
  have hmoved := D.mk_negGradientFlow_snd_mem_segmentPieces_add_of_nonpos hΦ ht
    (by rw [hlog]; exact neg_nonneg.2 (Real.log_nonpos hbt.le hb₁)) hlast
  rw [hlog, ← D.boxPieces_of_pos hbt] at hmoved
  have hlast'' :=
    (D.mem_pieceChains_succ.1 (hP.mem_paramChains (τ'', y, v'') ⟨hτ'', hy, hv''⟩)).2.2.1
  rw [hx''₂, hτ''k] at hlast''
  -- So the two last pieces have the same entrance point.
  have hentr := D.fst_eq_of_mem_boxPieces_of_snd_eq hΦ hbt hb₁ hmoved hlast'' hexit.symm
  dsimp only at hentr
  obtain ⟨h₁, hinit⟩ := hdet τ hτ rfl τ'' hτ'' (Fin.init_update_last τ b) v hv v'' hv'' hentr
  have hq : ((x.2.2 (Fin.last k)).1, negGradientFlow g hf t (x.2.2 (Fin.last k)).2) =
      x''.2.2 (Fin.last k) := Prod.ext hentr hexit.symm
  refine Prod.ext h₁ (Prod.ext hx''₂.symm ?_)
  rw [← Fin.snoc_init_self (Function.update _ _ _), Fin.init_update_last, Function.update_self,
    hinit, hq, Fin.snoc_init_self]

variable {D} in
/-- The common proof of
`BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos` and
`BoxChainData.HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonpos`, with the
determination by the last entrance point asked only over the parameters that share their first
`k` parameters with `τ`, at the given `y`. -/
private theorem HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonpos_aux
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k)) (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : 0 < τ (Fin.last k))
    {y : Y} (hy : y ∈ S)
    (hdet : ∀ τ₁ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), Fin.init τ₁ = Fin.init τ →
      ∀ τ₂ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), Fin.init τ₂ = Fin.init τ →
        ∀ v₁ ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ∀ v₂ ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            ((P (τ₁, y, v₁)).2.2 (Fin.last k)).1 = ((P (τ₂, y, v₂)).2.2 (Fin.last k)).1 →
              (P (τ₁, y, v₁)).1 = (P (τ₂, y, v₂)).1 ∧
                Fin.init (P (τ₁, y, v₁)).2.2 = Fin.init (P (τ₂, y, v₂)).2.2)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : t ≤ 0)
    (hta : τ (Fin.last k) * Real.exp (-t) ≤ a)
    (htT : τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      (∀ u ∈ Icc 0 (-t), D.Φ k u (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∈
        closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) ∧
      D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
        (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
      (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) =
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') := by
  obtain ⟨v'', hv'', hseg, hΦeq⟩ := hE.isBoxExitGraphs.exists_flow_eq_of_mul_exp hΦk hρr hγr
    hE.nonneg (hE.mapsTo (mk_mem_prod hτ hy)) hb (neg_nonneg.2 ht) htT hv
  refine ⟨v'', hv'', hseg, hΦeq,
    hE.update_negGradientFlow_eq_of_read_eq hΦ hP ha₁ hm hτ hb hy hdet hv ht hta hv'' ?_⟩
  rw [hE.read_exit τ hτ y hy v hv, ← hΦeq]
  exact D.read_eq_negGradientFlow_read_of_nonpos hΦ ht hseg

variable {D} in
/-- The common proof of
`BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonneg` and
`BoxChainData.HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonneg`, with the
determination by the last entrance point asked only over the parameters that share their first
`k` parameters with `τ`, at the given `y`. -/
private theorem HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonneg_aux
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k)) (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : 0 < τ (Fin.last k))
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S)
    (hdet : ∀ τ₁ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), Fin.init τ₁ = Fin.init τ →
      ∀ τ₂ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), Fin.init τ₂ = Fin.init τ →
        ∀ v₁ ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ∀ v₂ ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            ((P (τ₁, y, v₁)).2.2 (Fin.last k)).1 = ((P (τ₂, y, v₂)).2.2 (Fin.last k)).1 →
              (P (τ₁, y, v₁)).1 = (P (τ₂, y, v₂)).1 ∧
                Fin.init (P (τ₁, y, v₁)).2.2 = Fin.init (P (τ₂, y, v₂)).2.2)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
        (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
      (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) =
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') := by
  obtain ⟨v'', hv'', hΦeq⟩ := hE.isBoxExitGraphs.exists_flow_eq hΦk hρr hγr hE.nonneg
    (hE.mapsTo (mk_mem_prod hτ hy)) ⟨hb, hτT⟩ ht hv hseg
  refine ⟨v'', hv'', hΦeq, ?_⟩
  have hbt : τ (Fin.last k) * Real.exp (-t) ∈ Ioc 0 a :=
    ⟨mul_pos hb (Real.exp_pos _), (mul_le_of_le_one_right hb.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans (hτ _ trivial).2⟩
  have hexp : τ (Fin.last k) * Real.exp (-t) * Real.exp (-(-t)) = τ (Fin.last k) := by
    rw [neg_neg, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hτ'' : Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)) ∈
      univ.pi fun _ ↦ Icc 0 a :=
    (update_mem_pi_iff_of_mem hτ).2 fun _ ↦ Ioc_subset_Icc_self hbt
  have hinit := Fin.init_update_last τ (τ (Fin.last k) * Real.exp (-t))
  -- Moving the last exit of `P (τ'', y, v'')` back by the time `t` gives `P (τ, y, v)`.
  have key := hE.update_negGradientFlow_eq_of_read_eq hΦ hP ha₁ hm hτ''
    (by rw [Function.update_self]; exact hbt.1) hy
    (fun τ₁ h₁ e₁ τ₂ h₂ e₂ ↦ hdet τ₁ h₁ (e₁.trans hinit) τ₂ h₂ (e₂.trans hinit)) hv''
    (neg_nonpos.2 ht) (by rw [Function.update_self, hexp]; exact (hτ _ trivial).2) hv (v'' := v)
    (by
      rw [hE.read_exit _ hτ'' y hy v'' hv'', hm τ hτ _ (Ioc_subset_Icc_self hbt) y hy,
        Function.update_self, hexp, ← hΦeq, ← D.readsFlow_def.1 hΦ k _ _ ht hseg,
        ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply])
  rw [Function.update_self, hexp, Function.update_idem, Function.update_eq_self] at key
  rw [← key, Chains.flowMove_flowMove, ← Pi.single_add, neg_add_cancel, Pi.single_zero,
    Chains.flowMove_zero]

variable {D} in
/-- **Moving the last exit of a chain of a parametrization back along its orbit, with earlier
boxes that may be broken.** Under the hypotheses of
`BoxChainData.HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonpos` on `Φ`, `P`, `h`
and `m`, let the first point and the first `k` pieces of a value of `P` be determined by the
entrance point of its last piece (`BoxChainData.IsDeterminedByLastEntrance`).

Let `τ ∈ [0, a] ^ (k + 1)` with `0 < τ k`, `y ∈ S`, `‖v‖ ≤ r k`, and let `t ≤ 0` be a time with
`τ k * Real.exp (-t) ≤ a` and `τ k * Real.exp (-t) ≤ Real.exp (-T₀)`. Then there is `‖v''‖ ≤ r k`
such that the orbit of `(h (m (τ, y)) (τ k * Real.exp (-t)) v'', v'')` under `Φ k` stays in the
box over `[0, -t]` and reaches `(h (m (τ, y)) (τ k) v, v)` at the time `-t`, and such that moving
the last exit point of `P (τ, y, v)` by the flow for the time `t`, and its last box parameter to
`τ k * Real.exp (-t)`, gives the chain `P (τ'', y, v'')`, where `τ''` is `τ` with that last
parameter. -/
theorem IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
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
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : 0 < τ (Fin.last k))
    {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : t ≤ 0)
    (hta : τ (Fin.last k) * Real.exp (-t) ≤ a)
    (htT : τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      (∀ u ∈ Icc 0 (-t), D.Φ k u (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∈
        closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) ∧
      D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
        (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
      (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) =
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') :=
  hE.exists_update_negGradientFlow_eq_of_nonpos_aux hΦ hP hΦk hρr hγr ha₁ hm hτ hb hy
    (fun τ₁ h₁ e₁ τ₂ h₂ e₂ ↦ (D.isDeterminedByLastEntrance_def k a S P).1 hdet τ₁ h₁ τ₂ h₂
      (e₁.trans e₂.symm) y hy) hv ht hta htT

variable {D} in
/-- **Moving the last exit of a chain of a parametrization forward along its orbit, with earlier
boxes that may be broken.** Under the hypotheses of
`BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos`
on `Φ`, `P`, `h` and `m`, let `τ ∈ [0, a] ^ (k + 1)` with `0 < τ k ≤ Real.exp (-T₀)`, `y ∈ S`,
`‖v‖ ≤ r k`, and let `t ≥ 0` be a time such that the orbit of `(h (m (τ, y)) (τ k) v, v)` under
`Φ k` stays in the box over `[0, t]`. Then there is `‖v''‖ ≤ r k` such that the image of that
point under `Φ k t` is `(h (m (τ, y)) (τ k * Real.exp (-t)) v'', v'')`, and such that moving the
last exit point of `P (τ, y, v)` by the flow for the time `t`, and its last box parameter to
`τ k * Real.exp (-t)`, gives the chain `P (τ'', y, v'')`, where `τ''` is `τ` with that last
parameter. -/
theorem IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonneg
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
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
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : 0 < τ (Fin.last k))
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
        (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
      (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) =
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') :=
  hE.exists_update_negGradientFlow_eq_of_nonneg_aux hΦ hP hΦk hρr hγr ha₁ hm hτ hb hτT hy
    (fun τ₁ h₁ e₁ τ₂ h₂ e₂ ↦ (D.isDeterminedByLastEntrance_def k a S P).1 hdet τ₁ h₁ τ₂ h₂
      (e₁.trans e₂.symm) y hy) hv ht hseg

variable {D} in
/-- **Moving the last exit of a chain of a parametrization back along its orbit.** Let each `Φ j`
read the flow in box `j` (`BoxChainData.ReadsFlow`), let `P` be a parametrization of chains
through the first `k + 1` boxes (`BoxChainData.IsParamChart`) with exit graphs `h` along it over
the member map `m` (`BoxChainData.HasChainExitGraphs`), where `Φ k` is a semiflow on the box of
radius `r k`, `ρ₀ k ≤ r k` and the discs `γ p`, `p ∈ A`, map the ball of radius `ρ₀ k` into that
of radius `r k`. Suppose that `a ≤ 1` and that `m (τ, y)` does not change when the last box
parameter `τ k` does.

Let `τ ∈ (0, a] ^ (k + 1)`, `y ∈ S`, `‖v‖ ≤ r k`, and let `t ≤ 0` be a time with
`τ k * Real.exp (-t) ≤ a` and `τ k * Real.exp (-t) ≤ Real.exp (-T₀)`. Then there is `‖v''‖ ≤ r k`
such that the orbit of `(h (m (τ, y)) (τ k * Real.exp (-t)) v'', v'')` under `Φ k` stays in the
box over `[0, -t]` and reaches `(h (m (τ, y)) (τ k) v, v)` at the time `-t`, and such that moving
the last exit point of `P (τ, y, v)` by the flow for the time `t`, and its last box parameter to
`τ k * Real.exp (-t)`, gives the chain `P (τ'', y, v'')`, where `τ''` is `τ` with that last
parameter. -/
theorem HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonpos (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Ioc 0 a) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : t ≤ 0)
    (hta : τ (Fin.last k) * Real.exp (-t) ≤ a)
    (htT : τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      (∀ u ∈ Icc 0 (-t), D.Φ k u (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∈
        closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) ∧
      D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
        (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
      (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) =
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') :=
  hE.exists_update_negGradientFlow_eq_of_nonpos_aux hΦ hP hΦk hρr hγr ha₁ hm
    (fun i _ ↦ Ioc_subset_Icc_self (hτ i trivial)) (hτ _ trivial).1 hy
    (fun _ h₁ e₁ _ h₂ e₂ _ hv₁ _ hv₂ ↦ hP.fst_eq_and_init_eq_of_fst_last_eq hΦ ha₁ h₁ h₂
      (e₁.trans e₂.symm) (e₁ ▸ fun j ↦ by simpa only [Fin.init] using (hτ _ trivial).1) hy hv₁
      hv₂) hv ht hta htT

variable {D} in
/-- **Moving the last exit of a chain of a parametrization forward along its orbit.** Under the
hypotheses of `BoxChainData.HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonpos` on
`Φ`, `P`, `h` and `m`, let `τ ∈ (0, a] ^ (k + 1)` with `τ k ≤ Real.exp (-T₀)`, `y ∈ S`,
`‖v‖ ≤ r k`, and let `t ≥ 0` be a time such that the orbit of `(h (m (τ, y)) (τ k) v, v)` under
`Φ k` stays in the box over `[0, t]`. Then there is `‖v''‖ ≤ r k` such that the image of that
point under `Φ k t` is `(h (m (τ, y)) (τ k * Real.exp (-t)) v'', v'')`, so that `v''` is its
unstable coordinate, and such that moving the last exit point of `P (τ, y, v)` by the flow for
the time `t`, and its last box parameter to `τ k * Real.exp (-t)`, gives the chain
`P (τ'', y, v'')`, where `τ''` is `τ` with that last parameter. -/
theorem HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonneg (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Ioc 0 a)
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
        (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
      (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) =
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') :=
  hE.exists_update_negGradientFlow_eq_of_nonneg_aux hΦ hP hΦk hρr hγr ha₁ hm
    (fun i _ ↦ Ioc_subset_Icc_self (hτ i trivial)) (hτ _ trivial).1 hτT hy
    (fun _ h₁ e₁ _ h₂ e₂ _ hv₁ _ hv₂ ↦ hP.fst_eq_and_init_eq_of_fst_last_eq hΦ ha₁ h₁ h₂
      (e₁.trans e₂.symm) (e₁ ▸ fun j ↦ by simpa only [Fin.init] using (hτ _ trivial).1) hy hv₁
      hv₂) hv ht hseg

variable {D} in
/-- The common step of
`BoxChainData.IsIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonneg` and
`…_of_nonpos`: for `τ` with `τ k = 0`, if the point read from `(0, v'')` is the image of the
point read from `(0, v)` under the flow for the time `t`, then moving the last exit point of
`P (τ, y, v)` by the flow for the time `t` gives the chain `P (τ, y, v'')`. -/
private theorem IsIndependentOfExitAtBrokenLast.update_negGradientFlow_eq_of_read_eq
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : τ (Fin.last k) = 0)
    {y : Y} (hy : y ∈ S) {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ}
    {v'' : (D.B k).unstable} (hv'' : v'' ∈ closedBall 0 (D.r k))
    (hread : (D.B k).read (0, v'') = negGradientFlow g hf t ((D.B k).read (0, v))) :
    (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) = P (τ, y, v'') := by
  rw [Chains.flowMove_single_last, hP.snd_fst_apply τ hτ y hy v hv, hb, zero_mul,
    Function.update_eq_self_iff.2 hb.symm]
  set x := P (τ, y, v)
  set x'' := P (τ, y, v'')
  obtain ⟨h₁, hinit⟩ :=
    (D.isIndependentOfExitAtBrokenLast_def k a S P).1 hind τ hτ hb y hy v hv v'' hv''
  -- The last pieces enter box `k` at the image of the end of the first `k` pieces.
  have hentr : (x.2.2 (Fin.last k)).1 = (x''.2.2 (Fin.last k)).1 := by
    rw [(D.mem_pieceChains_succ.1 (hP.mem_paramChains (τ, y, v) ⟨hτ, hy, hv⟩)).2.2.2,
      (D.mem_pieceChains_succ.1 (hP.mem_paramChains (τ, y, v'') ⟨hτ, hy, hv''⟩)).2.2.2, h₁,
      hinit]
  -- At a broken last box, the last exit points are read from points of the unstable factor.
  have hq : ((x.2.2 (Fin.last k)).1, negGradientFlow g hf t (x.2.2 (Fin.last k)).2) =
      x''.2.2 (Fin.last k) := Prod.ext hentr (by
    rw [hE.snd_last_eq_read_zero hτ hb hy hv, hE.snd_last_eq_read_zero hτ hb hy hv'', hread])
  refine Prod.ext h₁ (Prod.ext (hP.snd_fst_apply τ hτ y hy v'' hv'').symm ?_)
  rw [← Fin.snoc_init_self (Function.update _ _ _), Fin.init_update_last, Function.update_self,
    hinit, hq, Fin.snoc_init_self]

variable {D} in
/-- **Moving the last exit of a chain of a parametrization forward along its orbit, when the last
box is broken.** Let `P` be a parametrization of chains with exit graphs
(`BoxChainData.HasChainExitGraphs`) whose first point and first `k` pieces do not depend on the
exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`), let `Φ k` be a
semiflow on box `k` whose time-`s` maps, `0 < s ≤ 1`, keep the unstable axis, and let it read
the flow (`BoxChainData.ReadsFlow`).

Let `τ ∈ [0, a] ^ (k + 1)` with `τ k = 0`, `y ∈ S`, `‖v‖ ≤ r k`, and let `t ≥ 0` be a time such
that the orbit of `(0, v)` under `Φ k` stays in the box over `[0, t]`. Then there is
`‖v''‖ ≤ r k` with `Φ k t (0, v) = (0, v'')`, and moving the last exit point of `P (τ, y, v)` by
the flow for the time `t`, the box parameters staying `τ`, gives the chain `P (τ, y, v'')`. -/
theorem IsIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonneg
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : τ (Fin.last k) = 0)
    {y : Y} (hy : y ∈ S) {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ}
    (ht : 0 ≤ t)
    (hseg : ∀ u ∈ Icc 0 t, D.Φ k u (0, v) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k), D.Φ k t (0, v) = (0, v'') ∧
      (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) = P (τ, y, v'') := by
  have hr : 0 ≤ D.r k := (norm_nonneg v).trans (mem_closedBall_zero_iff.1 hv)
  have h0v : ((0 : (D.B k).stable), v) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k) :=
    ⟨mem_closedBall_self hr, hv⟩
  have hfst : (D.Φ k t (0, v)).1 = 0 := fst_flow_eq_zero_of_forall_flow_mem hΦk hax h0v rfl ht hseg
  have hΦeq : D.Φ k t (0, v) = (0, (D.Φ k t (0, v)).2) := Prod.ext hfst rfl
  refine ⟨_, (hseg t ⟨ht, le_rfl⟩).2, hΦeq,
    hind.update_negGradientFlow_eq_of_read_eq hE hP hτ hb hy hv (hseg t ⟨ht, le_rfl⟩).2 ?_⟩
  rw [D.readsFlow_def.1 hΦ k t _ ht hseg, ← hΦeq]

variable {D} in
/-- **Moving the last exit of a chain of a parametrization back along its orbit, when the last
box is broken.** Let `P` be a parametrization of chains with exit graphs
(`BoxChainData.HasChainExitGraphs`) whose first point and first `k` pieces do not depend on the
exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`), let `Φ k` read the
flow (`BoxChainData.ReadsFlow`), and let it be a flow on box `k` (`SymplecticGeometry.IsBoxFlow`).

Let `τ ∈ [0, a] ^ (k + 1)` with `τ k = 0`, `y ∈ S`, `‖v‖ < r k`, and let `t ≤ 0`. Then there is
`v''` with `‖v''‖ ≤ ‖v‖` whose point `(0, v'')` has its orbit under `Φ k` in the box over
`[0, -t]` and reaches `(0, v)` at the time `-t`, and moving the last exit point of `P (τ, y, v)`
by the flow for the time `t`, the box parameters staying `τ`, gives the chain `P (τ, y, v'')`. -/
theorem IsIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonpos
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hind : D.IsIndependentOfExitAtBrokenLast k a S P)
    (hΦk : IsBoxFlow (D.Φ k) (D.r k))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : τ (Fin.last k) = 0)
    {y : Y} (hy : y ∈ S) {v : (D.B k).unstable} (hv : ‖v‖ < D.r k) {t : ℝ} (ht : t ≤ 0) :
    ∃ v'' : (D.B k).unstable, ‖v''‖ ≤ ‖v‖ ∧
      (∀ u ∈ Icc 0 (-t), D.Φ k u (0, v'') ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) ∧
      D.Φ k (-t) (0, v'') = (0, v) ∧
      (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) t) = P (τ, y, v'') := by
  obtain ⟨v'', hv'', hseg, hΦeq⟩ := exists_forall_flow_mem_and_flow_eq_of_norm_lt
    hΦk.toIsBoxLocalFlow (fun s hs q hq _ ↦ hΦk.norm_snd_le_norm_snd_apply s hs q hq) hv
    (neg_nonneg.2 ht)
  have hvr : v ∈ closedBall (0 : (D.B k).unstable) (D.r k) := mem_closedBall_zero_iff.2 hv.le
  refine ⟨v'', hv'', hseg, hΦeq,
    hind.update_negGradientFlow_eq_of_read_eq hE hP hτ hb hy hvr
      (mem_closedBall_zero_iff.2 (hv''.trans hv.le)) ?_⟩
  rw [← hΦeq]
  exact D.read_eq_negGradientFlow_read_of_nonpos hΦ ht hseg

variable {D} in
/-- **The exit coordinate moves little when the last exit point moves for a short time,
uniformly.** Let `P` have exit graphs `h` over the member map `m`
(`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its whole box, and let
`ε > 0`. Then for every time `t` close enough to `0`, every `τ ∈ [0, a] ^ (k + 1)` with
`τ k ≤ Real.exp (-T₀)`, every `y ∈ S` and every `‖v‖ ≤ r k`, every value `P (τ'', y, v'')`, with
`τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is the
image of that of `P (τ, y, v)` under the flow for the time `t`, has `‖v'' - v‖ < ε`. -/
theorem HasChainExitGraphs.eventually_forall_norm_sub_lt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ (Fin.last k) ≤ Real.exp (-T₀) → ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ'' (Fin.last k) ≤ Real.exp (-T₀) →
          ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
              negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 → ‖v'' - v‖ < ε := by
  -- The exit points of the chains all lie in the closed box, which is compact.
  have hbox : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) ≤ Real.exp (-T₀) →
      ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
          closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k) :=
    fun τ hτ hτT y hy v hv ↦ ⟨hE.mapsTo_closedBall_of_le_exp hτ hτT hy hv, hv⟩
  filter_upwards [(D.B k).eventually_forall_norm_sub_lt_of_read_eq_negGradientFlow
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) hread hε]
    with t ht τ hτ hτT y hy v hv τ'' hτ'' hτ''T v'' hv'' heq
  rw [hE.read_exit τ'' hτ'' y hy v'' hv'', hE.read_exit τ hτ y hy v hv] at heq
  exact (norm_snd_le _).trans_lt
    (ht _ (hbox τ hτ hτT y hy v hv) _ (hread (hbox τ'' hτ'' hτ''T y hy v'' hv'')) heq)

variable {D} in
/-- **The exit points near an exit vector lie in a smaller closed box, whose short orbits stay
in the box.** Let `P` have exit graphs `h` over the member map `m`
(`BoxChainData.HasChainExitGraphs`), let `Φ k` be a flow on the box of radius `r k`
(`SymplecticGeometry.IsBoxFlow`), and let `‖z₀‖ < r k`. Write `ρ = (‖z₀‖ + r k) / 2`, so that
`‖z₀‖ < ρ < r k`. Then there is `δ > 0` such that:
* for every `τ ∈ [0, a] ^ (k + 1)` with `τ k < δ`, every `y ∈ S` and every `‖v‖ ≤ r k`, the
  stable part `h (m (τ, y)) (τ k) v` of the exit point has norm at most `ρ`;
* for every time `t` close enough to `0`, every point of the closed box of radius `ρ` stays in
  the closed box of radius `r k` under `Φ k u` for every `u ∈ [0, t]`. -/
theorem HasChainExitGraphs.exists_forall_norm_le_and_eventually_forall_flow_mem {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hΦk : IsBoxFlow (D.Φ k) (D.r k)) {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < D.r k) :
    ∃ δ > (0 : ℝ),
      (∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ → ∀ y ∈ S,
        ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ‖h (m (τ, y)) (τ (Fin.last k)) v‖ ≤ (‖z₀‖ + D.r k) / 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ closedBall (0 : (D.B k).stable) ((‖z₀‖ + D.r k) / 2) ×ˢ
        closedBall (0 : (D.B k).unstable) ((‖z₀‖ + D.r k) / 2), ∀ u ∈ Icc 0 t,
          D.Φ k u q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
            closedBall (0 : (D.B k).unstable) (D.r k) := by
  have hρ0 : 0 < (‖z₀‖ + D.r k) / 2 := by linarith [norm_nonneg z₀]
  have hρr : (‖z₀‖ + D.r k) / 2 < D.r k := by linarith
  have hKbox := prod_mono (closedBall_subset_closedBall (x := (0 : (D.B k).stable)) hρr.le)
    (closedBall_subset_closedBall (x := (0 : (D.B k).unstable)) hρr.le)
  -- The stable part of the exit point is small for a small last box parameter.
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hE.isBoxExitGraphs.eventuallyFlatOn.eventually_norm_le hρ0)
  refine ⟨δ, hδ, fun τ hτ hτδ y hy v hv ↦ hδs ⟨(hτ _ trivial).1, hτδ⟩ _ (hE.mapsTo ⟨hτ, hy⟩) v hv,
    ?_⟩
  -- One time bound for the orbits of all the points of the compact box of radius `ρ`.
  exact eventually_forall_mem_forall_flow_mem_of_isCompact (Φ := D.Φ k)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (prod_mono (closedBall_subset_ball hρr) (closedBall_subset_ball hρr))
    (fun q hq ↦ hΦk.map_zero q (hKbox hq))
    (fun q hq ↦ (hΦk.continuousOn_Icc_zero_one _ ⟨⟨le_rfl, zero_le_one⟩, hKbox hq⟩).mono
      (prod_mono subset_rfl hKbox))

variable {D} in
/-- **The exit coordinate moves little when the last exit point moves for a short time.** Let
`P` have exit graphs `h` over the member map `m` (`BoxChainData.HasChainExitGraphs`), let the
chart of box `k` read its whole box, and let `τ ∈ [0, a] ^ (k + 1)` with
`τ k ≤ Real.exp (-T₀)`, `y ∈ S`, `‖v‖ ≤ r k` and `ε > 0`. Then for every time `t` close enough to
`0`, every value `P (τ'', y, v'')`, with `τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and
`‖v''‖ ≤ r k`, whose last exit point is the image of that of `P (τ, y, v)` under the flow for the
time `t`, has `‖v'' - v‖ < ε`. -/
theorem HasChainExitGraphs.eventually_norm_sub_lt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a)
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : v ∈ closedBall 0 (D.r k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 → ‖v'' - v‖ < ε := by
  filter_upwards [hE.eventually_forall_norm_sub_lt hread hε] with t ht
    using ht τ hτ hτT y hy v hv

variable {D} in
/-- **The exit coordinate stays in a ball around `z` when the last exit point moves for a short
time, uniformly.** Under the hypotheses of
`BoxChainData.HasChainExitGraphs.eventually_forall_norm_sub_lt`, let `ε₀ < ε'`. Then for every
time `t` close enough to `0`, every `τ ∈ [0, a] ^ (k + 1)` with `τ k ≤ Real.exp (-T₀)`, every
`y ∈ S` and every `‖v‖ ≤ r k` with `‖v - z‖ ≤ ε₀`, every value `P (τ'', y, v'')`, with
`τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is the
image of that of `P (τ, y, v)` under the flow for the time `t`, has `‖v'' - v‖ < ε` and
`‖v'' - z‖ ≤ ε'`. -/
theorem HasChainExitGraphs.eventually_forall_norm_sub_lt_and_mem_closedBall {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (z : (D.B k).unstable) {ε₀ ε' : ℝ} (hε₀ : ε₀ < ε') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ (Fin.last k) ≤ Real.exp (-T₀) → ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ‖v - z‖ ≤ ε₀ → ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
          τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
              negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
                ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε' := by
  filter_upwards [hE.eventually_forall_norm_sub_lt hread (lt_min hε (sub_pos.2 hε₀))]
    with t ht τ hτ hτT y hy v hv hvz τ'' hτ'' hτ''T v'' hv'' heq
  have hlt := ht τ hτ hτT y hy v hv τ'' hτ'' hτ''T v'' hv'' heq
  refine ⟨hlt.trans_le (min_le_left _ _), ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub v'' v z, min_le_right ε (ε' - ε₀)]

variable {D} in
/-- **The exit coordinate stays in a ball around `z` when the last exit point moves for a short
time.** Under the hypotheses of `BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt`, let
`‖v - z‖ < ε'`. Then for every time `t` close enough to `0`, every value `P (τ'', y, v'')`, with
`τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is the
image of that of `P (τ, y, v)` under the flow for the time `t`, has `‖v'' - v‖ < ε` and
`‖v'' - z‖ ≤ ε'`. -/
theorem HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a)
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : v ∈ closedBall 0 (D.r k)) {z : (D.B k).unstable} {ε' : ℝ} (hvz : ‖v - z‖ < ε') {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
            ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε' := by
  filter_upwards [hE.eventually_forall_norm_sub_lt_and_mem_closedBall hread z hvz hε] with t ht
    using ht τ hτ hτT y hy v hv le_rfl

variable {D} in
/-- **The exit coordinate stays in a ball around `z` when the last exit point moves back for a
short time.** The form of
`BoxChainData.HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall` for times `t ≤ 0`
with `τ k * Real.exp (-t) ≤ Real.exp (-T₀)`, which does not assume `τ k ≤ Real.exp (-T₀)`: for
every such time `t` close enough to `0`, every value `P (τ'', y, v'')`, with
`τ'' ∈ [0, a] ^ (k + 1)`, `τ'' k ≤ Real.exp (-T₀)` and `‖v''‖ ≤ r k`, whose last exit point is the
image of that of `P (τ, y, v)` under the flow for the time `t`, has `‖v'' - v‖ < ε` and
`‖v'' - z‖ ≤ ε'`. When `Real.exp (-T₀) < τ k`, no time `t ≤ 0` has
`τ k * Real.exp (-t) ≤ Real.exp (-T₀)`, so the statement then holds for every `t`. -/
theorem HasChainExitGraphs.eventually_norm_sub_lt_and_mem_closedBall_of_nonpos {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {z : (D.B k).unstable} {ε' : ℝ}
    (hvz : ‖v - z‖ < ε') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) →
      ∀ τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
        τ'' (Fin.last k) ≤ Real.exp (-T₀) → ∀ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ((P (τ'', y, v'')).2.2 (Fin.last k)).2 =
            negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2 →
              ‖v'' - v‖ < ε ∧ v'' ∈ closedBall z ε' := by
  by_cases hτT : τ (Fin.last k) ≤ Real.exp (-T₀)
  · filter_upwards [hE.eventually_norm_sub_lt_and_mem_closedBall hread hτ hτT hy hv hvz hε]
      with t hclose _ _ using hclose
  · filter_upwards with t ht htT
    exact absurd ((le_mul_of_one_le_right (hτ _ trivial).1
      (Real.one_le_exp (neg_nonneg.2 ht))).trans htT) hτT

variable {D} in
/-- **The disc and the entrance point of box `k + 1` over a replaced prefix, on the disc of the
step.** Let `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the transition and the
discs `Γ'` be as in `BoxChainData.HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq`,
and let `(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes with box parameters
in `I`. Let `(x₀'', τ'', p'') = P (τ'', y, v'')`, with `τ''` in `[0, a] ^ (k + 1)` with entries in
`I`, have as last exit point the image of that of `p` under the flow for the time `t`, where
`v'' = ν (τ'' k) (m (τ'', y)) s u` with `(τ'' k, m (τ'', y), s) ∈ Q` and `‖u‖ ≤ ρ₀ (k + 1)`.
Then:
* on `(x₀'', τ'', p'')`, the disc of box `k + 1` is `Γ' (τ'' k) (m (τ'', y)) s`, whatever the
  parameter of box `k + 1`;
* the image of the entrance point `q.1` under the flow for the time `t` is read from
  `(Γ' (τ'' k) (m (τ'', y)) s u, u)`;
* `(x₀'', τ'', p'')` is a chain of `D.paramChains Γ I (k + 1)`. -/
theorem HasChainExitGraphs.disc_eq_and_read_eq_and_mem_paramChains_of_eq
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
    {y : Y} (hy : y ∈ S) {t : ℝ} {τ'' : Fin (k + 1) → ℝ} (hτ'' : τ'' ∈ univ.pi fun _ ↦ Icc 0 a)
    (hτ''I : ∀ i, τ'' i ∈ I) {v'' : (D.B k).unstable} (hv'' : v'' ∈ closedBall 0 (D.r k))
    {x₀'' : M} {p'' : Fin (k + 1) → M × M} (hPeq : (x₀'', τ'', p'') = P (τ'', y, v''))
    (hend : (p'' (Fin.last k)).2 = negGradientFlow g hf t (p (Fin.last k)).2)
    {s : W} {u : (D.B (k + 1)).unstable} (hu : u ∈ closedBall 0 (D.ρ₀ (k + 1)))
    (hsQ : (τ'' (Fin.last k), m (τ'', y), s) ∈ Q)
    (hνv : ν (τ'' (Fin.last k)) (m (τ'', y)) s u = v'') :
    (∀ r : ℝ, Γ (k + 1) x₀'' τ'' p'' r = Γ' (τ'' (Fin.last k)) (m (τ'', y)) s) ∧
    (D.B (k + 1)).read (Γ' (τ'' (Fin.last k)) (m (τ'', y)) s u, u) =
      negGradientFlow g hf t q.1 ∧
    (x₀'', τ'', p'') ∈ D.paramChains Γ I (k + 1) := by
  obtain ⟨hflow, hpr⟩ := hν _ hsQ u hu
  have htarget : (D.B (k + 1)).addL (Γ' (τ'' (Fin.last k)) (m (τ'', y)) s u, u) ∈
      (D.B (k + 1)).q.target :=
    hread' ⟨hΓr _ hsQ hu, closedBall_subset_closedBall hρr₁ hu⟩
  -- The new last exit point of box `k` is read from the exit coordinate `v''`.
  have hexit := hE.read_exit τ'' hτ'' y hy v'' hv''
  rw [← hPeq] at hexit
  dsimp only at hexit
  rw [hend] at hexit
  refine ⟨fun r ↦ ?_, ?_, ?_⟩
  · -- The disc of box `k + 1` on the new first pieces, by `succDisc_eq`.
    have key := D.succDisc_eq (Γ' := Γ') (ν := ν) (pr := pr) hP.snd_fst_apply hE.read_exit
      hE.apply_eq hτ'' hy (s := s) (u := u) (by rw [hνv]; exact hv'') hflow htarget hpr r
    rw [hνv, ← hPeq] at key
    rw [hΓ]
    exact key
  · -- The entrance point of box `k + 1` is the image of the exit point of box `k`.
    obtain ⟨-, -, -, hfst⟩ := D.mem_pieceChains_snoc.1 hx
    rw [chainEnd_succ] at hfst
    rw [hνv] at hflow
    rw [← hflow, ← hexit, hfst, ← Flow.map_add, ← Flow.map_add, add_comm]
  · have hmem : (x₀'', τ'', p'') ∈ D.paramChains Γ (Icc 0 a) (k + 1) := by
      rw [hPeq]
      exact hP.mem_paramChains _ ⟨hτ'', hy, hv''⟩
    exact D.mem_pieceChains_of_forall_mem hmem hτ''I

variable {D} in
/-- **The disc and the entrance point of box `k + 1` after a move of the exit point of box `k`,
on the disc of the step.** Let `P`, `h`, `m`, the disc `succDisc μ Γ' pr` of box `k + 1`, the
transition and the discs `Γ'` be as in
`BoxChainData.HasChainExitGraphs.disc_eq_and_read_eq_and_mem_paramChains_of_eq`, and let
`(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in `I`
and `τ ∈ [0, a] ^ (k + 1)`. Write `s₀ = τ k * Real.exp (-t)` and let `τ''` be `τ` with `s₀` at
its last index. Suppose that `s₀ ∈ [0, a] ∩ I`, that the move
`Chains.flowMove (negGradientFlow g hf) (Pi.single (k + 1) t)` of `(x₀, τ, p)` is
`P (τ'', y, v'')` with `‖v''‖ ≤ r k`, and that `v'' = ν s₀ (m (τ'', y)) s u` with
`(s₀, m (τ'', y), s) ∈ Q` and `‖u‖ ≤ ρ₀ (k + 1)`. Then, `p''` being the pieces of that move:
* on `(x₀, τ'', p'')`, the disc of box `k + 1` is `Γ' s₀ (m (τ'', y)) s`, whatever the parameter
  of box `k + 1`;
* the image of the entrance point `q.1` under the flow for the time `t` is read from
  `(Γ' s₀ (m (τ'', y)) s u, u)`;
* `(x₀, τ'', p'')` is a chain of `D.paramChains Γ I (k + 1)`. -/
theorem HasChainExitGraphs.disc_eq_and_read_eq_and_mem_paramChains_of_flowMove_eq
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
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S) {t : ℝ}
    (hs₀ : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a) (hs₀I : τ (Fin.last k) * Real.exp (-t) ∈ I)
    {v'' : (D.B k).unstable} (hv'' : v'' ∈ closedBall 0 (D.r k))
    (hPeq : Chains.flowMove (negGradientFlow g hf) (Pi.single (k + 1) t)
        ((x₀, τ, p) : Chains M (k + 1)) =
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v''))
    {s : W} {u : (D.B (k + 1)).unstable} (hu : u ∈ closedBall 0 (D.ρ₀ (k + 1)))
    (hsQ : (τ (Fin.last k) * Real.exp (-t),
      m (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y), s) ∈ Q)
    (hνv : ν (τ (Fin.last k) * Real.exp (-t))
      (m (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y)) s u = v'') :
    (∀ r : ℝ, Γ (k + 1) x₀ (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
          (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) r =
        Γ' (τ (Fin.last k) * Real.exp (-t))
          (m (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y)) s) ∧
      (D.B (k + 1)).read (Γ' (τ (Fin.last k) * Real.exp (-t))
          (m (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y)) s u, u) =
        negGradientFlow g hf t q.1 ∧
      ((x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
          Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) :
        Chains M (k + 1)) ∈ D.paramChains Γ I (k + 1) := by
  rw [Chains.flowMove_single_last] at hPeq
  dsimp only at hPeq
  set s₀ := τ (Fin.last k) * Real.exp (-t)
  set τ'' := Function.update τ (Fin.last k) s₀ with hτ''_def
  have hτ'' : τ'' ∈ univ.pi fun _ ↦ Icc 0 a := (update_mem_pi_iff_of_mem hτ).2 fun _ ↦ hs₀
  have e₁ : τ'' (Fin.last k) = s₀ := Function.update_self _ _ _
  have hτ''I : ∀ i, τ'' i ∈ I := fun i ↦ by
    rcases eq_or_ne i (Fin.last k) with rfl | hi
    · simpa only [e₁] using hs₀I
    · simpa only [hτ''_def, Function.update_of_ne hi] using
        D.param_mem_of_snoc_mem_pieceChains hx i
  rw [← e₁] at hsQ hνv
  obtain ⟨hdisc, hent, hpre⟩ := hE.disc_eq_and_read_eq_and_mem_paramChains_of_eq hP hΓ hν hΓr
    (t := t) hρr₁ hread' hx hy hτ'' hτ''I hv'' hPeq (by rw [Function.update_self]) hu hsQ hνv
  rw [e₁] at hdisc hent
  exact ⟨hdisc, hent, hpre⟩

variable {D} in
/-- **Moving the entrance point of box `k + 1` along its orbit, on the disc of the step.** Let
`P` parametrize chains through the first `k + 1` boxes along the discs `Γ`
(`BoxChainData.IsParamChart`) with exit graphs `h` over the member map `m`
(`BoxChainData.HasChainExitGraphs`). Let the disc of box `k + 1` be
`BoxChainData.succDisc μ Γ' pr`, and let the transition carry, for `q ∈ Q` and
`‖u‖ ≤ ρ₀ (k + 1)`, the exit of box `k` read from the exit coordinate `ν q u` to the point read
from `(Γ' q u, u)`, with `pr (Γ' q u) = q.2.2`, where `ν q u` stands for `ν q.1 q.2.1 q.2.2 u`
and likewise for `Γ'`; let the discs `Γ' q` map the ball of radius `ρ₀ (k + 1) ≤ r (k + 1)` into
that of radius `r (k + 1)`, and let the chart of box `k + 1` read its whole box. Let
`(x₀, snoc τ b, snoc p q)` be a chain through the first `k + 2` boxes with box parameters in `I`,
`τ ∈ [0, a] ^ (k + 1)`, `y ∈ S` and `0 < b ≤ 1`, and let `t` be a time with `b * Real.exp t ≤ 1`
in `I`.

Write `s₀ = τ k * Real.exp (-t)`, and suppose that `s₀ ∈ [0, a] ∩ I` and that the move
`Chains.flowMove (negGradientFlow g hf) (Pi.single (k + 1) t)` of `(x₀, τ, p)`, which moves the
exit point of box `k` by the flow for the time `t` and changes the parameter of box `k` to `s₀`,
is `P (τ'', y, v'')`, `τ''` being `τ` with that parameter, where `v'' = ν s₀ (m (τ'', y)) s u` with
`(s₀, m (τ'', y), s) ∈ Q` and `‖u‖ ≤ ρ₀ (k + 1)`; and that the orbit of `Φ (k + 1)` from every
point of box `k + 1` read as `negGradientFlow g hf t q.1`, with stable part of norm at most
`r (k + 1)` and unstable part of norm at most `ρ₀ (k + 1)`, stays in the box over the new box
time `-Real.log b - t`. Then the same move of `(x₀, snoc τ b, snoc p q)`, which also moves the
entrance point of box `k + 1` by the flow for the time `t` and changes the parameter of box
`k + 1` to `b * Real.exp t` (`Chains.flowMove_single_snoc`), gives again a chain of
`D.paramChains Γ I (k + 2)`: the moved entrance point is read from
`(Γ' s₀ (m (τ'', y)) s u, u)`, a point of the disc that `succDisc`
gives on `P (τ'', y, v'')` (`BoxChainData.succDisc_eq`). -/
theorem HasChainExitGraphs.snoc_negGradientFlow_mem_paramChains_of_eq (hΦ : D.ReadsFlow)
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
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S) (hb : 0 < b) (hb₁ : b ≤ 1) {t : ℝ}
    (hbt₁ : b * Real.exp t ≤ 1) (hbtI : b * Real.exp t ∈ I)
    (hs₀ : τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a) (hs₀I : τ (Fin.last k) * Real.exp (-t) ∈ I)
    {v'' : (D.B k).unstable} (hv'' : v'' ∈ closedBall 0 (D.r k))
    (hPeq : Chains.flowMove (negGradientFlow g hf) (Pi.single (k + 1) t)
        ((x₀, τ, p) : Chains M (k + 1)) =
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v''))
    (hcov : ∃ s : W, ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      (τ (Fin.last k) * Real.exp (-t),
          m (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y), s) ∈ Q ∧
        ν (τ (Fin.last k) * Real.exp (-t))
          (m (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y)) s u = v'')
    (hseg : ∀ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ∀ z₁ ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (D.B (k + 1)).read (z₁, w) = negGradientFlow g hf t q.1 →
        ∀ u ∈ Icc 0 (-Real.log b - t),
          D.Φ (k + 1) u (z₁, w) ∈ closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    Chains.flowMove (negGradientFlow g hf) (Pi.single (k + 1) t)
        ((x₀, Fin.snoc τ b, Fin.snoc p q) : Chains M (k + 2)) ∈ D.paramChains Γ I (k + 2) := by
  rw [Chains.flowMove_single_snoc]
  obtain ⟨s, u, hu, hsQ, hνv⟩ := hcov
  obtain ⟨hdisc, hent, hpre⟩ :=
    hE.disc_eq_and_read_eq_and_mem_paramChains_of_flowMove_eq hP hΓ hν hΓr hρr₁ hread' hx
      hτ hy hs₀ hs₀I hv'' hPeq hu hsQ hνv
  have hlog : -Real.log (b * Real.exp t) = -Real.log b - t := by
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine D.snoc_negGradientFlow_fst_mem_paramChains hΦ hx hpre ?_ hb hb₁ hbt₁ hbtI
    ⟨u, hu, by rw [hdisc]; exact hent, ?_⟩
  · simp only [chainEnd_succ, Function.update_self]
  · rw [hdisc, hlog]
    exact hseg u hu _ (hΓr _ hsQ hu) hent

end BoxChainData

end SymplecticGeometry

end
