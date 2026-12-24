/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Geometry.Manifold.Flow.TransverseSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.LastExit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold

/-!
# The gluing through several boxes: the last exit near an end that is a minimum

Along a parametrization `P` of chains through the first `k + 1` boxes of
`SymplecticGeometry.BoxChainData` with exit graphs of the last box
(`SymplecticGeometry.BoxChainData.HasChainExitGraphs`), the last exit point of `P (τ, y, v)` is
near the point read in box `k` from `(0, z₀)` when the last box parameter `τ k` is small and `v`
is near an exit vector `z₀` with `‖z₀‖ < r k`
(`SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_forall_snd_last_mem`,
`ParamChainChart/ExitGraphs.lean`).

When the trajectories end at a nondegenerate critical point `y` of Morse index `0`, a minimum of
`f`, no box is put at `y`: its stable set is open
(`SymplecticGeometry.isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero`), so if the
point read from `(0, z₀)` lies in it, so do the last exit points of the chains above. This file
proves this, and gives the compact set of last free coordinates `v` that the closing off of the
gluing at such an end takes: the points of the closed ball of radius `ε` about `z₀` in an affine
subspace `z₀ + H₁` of the unstable subspace of box `k`.

On such a slice, the partner of a chain is unique even when the last exit point moves along its
orbit: the unstable coordinate of box `k` is transverse to the flow at the point read from
`(0, z₀)`
(`SymplecticGeometry.NegGradientBoxChart.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv`),
so a small move of the last exit point that keeps it on the slice is trivial. Conversely, every
chain near the broken chain whose last exit point is near the point read from `(0, z₀)` has a
partner on that slice: the partner of
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`,
with its last exit point moved along its orbit to the slice
(`ParamChainMove/LastExit.lean`).

## Main results

* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_forall_snd_last_mem_stableSet`: the
  last exit point of `P (τ, y, v)` lies in the stable set of a critical point of Morse index `0`
  when `τ k` is small and `v` is near `z₀`.
* The compact set `{v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε` of last free coordinates, for a subspace
  `H₁` of the unstable subspace of box `k`:
`SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_isCompact_forall_snd_last_mem_stableSet`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_isCompact_forall_snd_last_mem_stableSet`:
  the same for a chart of the induction over the boxes
  (`SymplecticGeometry.BoxChainData.IsGluingTower`), such as the one that
  `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain` returns.
* `BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_mem_unstableSet`:
  the uniqueness of the partner when the last exit point moves too, for last free coordinates on
  a slice through `z₀` transverse to the flow, and its form with a last free coordinate near
  `z₀` and a small last box parameter,
  `BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_norm_sub_le`.
* `BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains_of_mem_unstableSet`:
  the existence of a partner whose last free coordinate lies on that slice.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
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

namespace HasChainExitGraphs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
  {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

/-- **The last exit lies in the stable set of a minimum.** Along a parametrization of chains with
exit graphs (`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its closed box of
radius `r k`, and let `‖z₀‖ < r k` be such that the point that box `k` reads from `(0, z₀)` lies
in the stable set of a nondegenerate critical point `c` of `f` of Morse index `0`. Then there are
`ε > 0` and `δ > 0` such that for `τ ∈ [0, a] ^ (k + 1)` with last box parameter `τ k < δ`,
`y ∈ S` and `‖v - z₀‖ ≤ ε`, the last exit point of `P (τ, y, v)` lies in the stable set of `c`
under the negative gradient flow. -/
theorem exists_forall_snd_last_mem_stableSet (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {c : M} (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c = 0) {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < D.r k)
    (hz₀c : (D.B k).read (0, z₀) ∈ Flow.stableSet (negGradientFlow g hf) c) :
    ∃ ε > 0, ∃ δ > 0, ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
      ∀ y ∈ S, ∀ v : (D.B k).unstable, ‖v - z₀‖ ≤ ε →
        ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ Flow.stableSet (negGradientFlow g hf) c :=
  hE.exists_forall_snd_last_mem hread hz₀
    ((isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero g hf hc hind).mem_nhds hz₀c)

/-- **The compact set of last free coordinates at a minimum.** Along a parametrization of chains
with exit graphs (`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its closed
box of radius `r k`, let `‖z₀‖ < r k` be such that the point that box `k` reads from `(0, z₀)`
lies in the stable set of a nondegenerate critical point `c` of `f` of Morse index `0`, and let
`H₁` be a subspace of the unstable subspace of box `k`. Then there are `ε > 0` and `δ > 0` such
that the set `K = {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε` is compact and contains `z₀`, and for
`τ ∈ [0, a] ^ (k + 1)` with last box parameter `τ k < δ`, `y ∈ S` and `v ∈ K`, the last exit
point of `P (τ, y, v)` lies in the stable set of `c` under the negative gradient flow. -/
theorem exists_isCompact_forall_snd_last_mem_stableSet
    (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {c : M} (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c = 0) {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < D.r k)
    (hz₀c : (D.B k).read (0, z₀) ∈ Flow.stableSet (negGradientFlow g hf) c)
    (H₁ : Submodule ℝ (D.B k).unstable) :
    ∃ ε > 0, ∃ δ > 0, IsCompact ({v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε) ∧
      z₀ ∈ {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε ∧
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
        ∀ y ∈ S, ∀ v ∈ {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε,
          ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ Flow.stableSet (negGradientFlow g hf) c := by
  obtain ⟨ε, hε, δ, hδ, hP⟩ := hE.exists_forall_snd_last_mem_stableSet hread hc hind hz₀ hz₀c
  have hH₁ : IsClosed {v : (D.B k).unstable | v - z₀ ∈ H₁} :=
    H₁.isClosed_of_finiteDimensional.preimage (continuous_sub_right z₀)
  refine ⟨ε, hε, δ, hδ, (isCompact_closedBall z₀ ε).inter_left hH₁,
    ⟨by simp, mem_closedBall_self hε.le⟩,
    fun τ hτ hτδ y hy v hv ↦ hP τ hτ hτδ y hy v (mem_closedBall_iff_norm.1 hv.2)⟩

end HasChainExitGraphs

namespace IsGluingTower

variable {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ}
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {k : ℕ} {a : ℝ} {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

/-- **The compact set of last free coordinates at a minimum**, for a chart of the induction over
the boxes (`BoxChainData.IsGluingTower`), such as the one that
`BoxChainData.exists_isParamChart_of_brokenChain` returns, with radii `r`. Let `‖z₀‖ < r k` be
such that the point that box `k` reads from `(0, z₀)` lies in the stable set of a nondegenerate
critical point `c` of `f` of Morse index `0`, and let `H₁` be a subspace of the unstable subspace
of box `k`. Then there are `ε > 0` and `δ > 0` such that the set
`K = {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε` is compact and contains `z₀`, and for
`τ ∈ [0, a] ^ (k + 1)` with last box parameter `τ k < δ`, `y ∈ S` and `v ∈ K`, the last exit
point of `P (τ, y, v)` lies in the stable set of `c` under the negative gradient flow. -/
theorem exists_isCompact_forall_snd_last_mem_stableSet
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    {c : M} (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c = 0) {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < r k)
    (hz₀c : (D.B k).read (0, z₀) ∈ Flow.stableSet (negGradientFlow g hf) c)
    (H₁ : Submodule ℝ (D.B k).unstable) :
    ∃ ε > 0, ∃ δ > 0, IsCompact ({v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε) ∧
      z₀ ∈ {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε ∧
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
        ∀ y ∈ S, ∀ v ∈ {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε,
          ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ Flow.stableSet (negGradientFlow g hf) c :=
  ht.isGluingChart.hasChainExitGraphs.exists_isCompact_forall_snd_last_mem_stableSet
    ht.isGluingChart.mapsTo_addL hc hind hz₀ hz₀c H₁

/-- **Uniqueness of the partner, with the last exit moved.** For a chart `P` of the induction
through the first `k + 1` boxes, let `z₀ ≠ 0` be an unstable vector of box `k` with `‖z₀‖ < r k`
whose point `x₀` read from `(0, z₀)` lies in the unstable set of the critical point `c (k + 1)` of
box `k`, inside a ball of radius `ρ` on which the box reads that unstable set in `ker P`, and let
`H` be a complement in `ker P` of the line spanned by the velocity at time `0` of the unstable
coordinate `ι (readUnstable (φ t x₀) - z₀)` (`ι` the identification `unstableEquivKer` of the
unstable subspace with `ker P`, `φ` the negative gradient flow). Then there are `ε > 0`, the sets
`N j` of `BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow`, and a
neighbourhood `N'` of `x₀` with the following property. Let `q` and `q'` be points of the cube of
the chart, with last box parameters at most `e ^ (-T₀)` and last free coordinates `v` with
`ι (v - z₀) ∈ H`, such that the piece `j` of `P q` enters box `j` at a point of `N j` for
`1 ≤ j ≤ k` and leaves box `k` at a point of `N'`, and let `t j` be times with `|t j| < ε`,
`t 0 = 0` and `t j = 0` for `j > k + 1`. If `P q'` is the chain `P q` moved by these times,
`(P q).flowMove φ t` (`BoxChainData.Chains.flowMove`), then `q' = q`.

Unlike `BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow`, the last exit
point may move along its orbit, by the time `t (k + 1)`. The unstable coordinate of the last
exit point of a chain of the chart is its last free coordinate
(`BoxChainData.HasChainExitGraphs.readUnstable_snd_last`), so the orbit of the last exit point
of `P q` meets the slice `ι (readUnstable · - z₀) ∈ H` at the times `0` and `t (k + 1)`, and the
uniqueness clause of `Flow.exists_continuousOn_apply_flow_mem_of_isCompl`, with the
transversality of `NegGradientBoxChart.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv`,
makes `t (k + 1)` vanish. -/
theorem exists_forall_eq_of_apply_eq_negGradientFlow_of_mem_unstableSet
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {ρ : ℝ}
    (hU : ∀ v ∈ closedBall (0 : E) ρ, (D.B k).q.symm v ∈
      Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) → (D.B k).P v = 0)
    {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < r k)
    (hzρ : ‖((D.B k).unstableEquivKer z₀ : E)‖ < ρ) (hz₀0 : z₀ ≠ 0)
    (hzU : (D.B k).read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)))
    {H : Submodule ℝ (LinearMap.ker ((D.B k).P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ (D.B k).unstableEquivKer
      ((D.B k).readUnstable (negGradientFlow g hf t ((D.B k).read (0, z₀))) - z₀)) 0) H) :
    ∃ ε > (0 : ℝ), ∃ N : ℕ → Set M,
      (∀ j < k, N (j + 1) ∈ 𝓝 (negGradientFlow g hf (T (j + 1)) (w j))) ∧
      ∃ N' ∈ 𝓝 ((D.B k).read (0, z₀)),
      ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
      ∀ q' ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
        q.1 (Fin.last k) ≤ Real.exp (-T₀) → q'.1 (Fin.last k) ≤ Real.exp (-T₀) →
        (D.B k).unstableEquivKer (q.2.2 - z₀) ∈ H →
        (D.B k).unstableEquivKer (q'.2.2 - z₀) ∈ H →
        (∀ j : Fin (k + 1), 0 < (j : ℕ) → ((P q).2.2 j).1 ∈ N j) →
        ((P q).2.2 (Fin.last k)).2 ∈ N' →
        ∀ t : ℕ → ℝ, t 0 = 0 → (∀ j, k + 1 < j → t j = 0) → (∀ j, |t j| < ε) →
        P q' = (P q).flowMove (negGradientFlow g hf) t → q' = q := by
  obtain ⟨ε₀, hε₀, N, hN, huniq⟩ := ht.exists_forall_eq_of_apply_eq_negGradientFlow
  have hgc := ht.isGluingChart
  have hz : (D.B k).addL (0, z₀) ∈ (D.B k).q.target :=
    hgc.mapsTo_addL ⟨mem_closedBall_self ((norm_nonneg z₀).trans hz₀.le),
      mem_closedBall_zero_iff.2 hz₀.le⟩
  -- Near the point read from `(0, z₀)`, the orbits meet the slice `ι (readUnstable · - z₀) ∈ H`
  -- at most once in a small time.
  obtain ⟨ε₁, hε₁, U, hUo, hxU, τ, -, -, hτ⟩ := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    obtain ⟨hπ, hπ0, hw, hK⟩ := (D.B k).contMDiffAt_readUnstable_and_isCompl_span_mvfderiv hU hz hzρ
      hz₀0 hzU hH
    exact Flow.exists_continuousOn_apply_flow_mem_of_isCompl (contMDiff_neg_mgradient_one hf)
      (flowOf_neg_mgradient_eq_negGradientFlow g hf) hπ hπ0 hw hK
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, N, hN, U, hUo.mem_nhds hxU,
    fun q hq q' hq' hqT hq'T hqH hq'H hqN hqU t ht0 htk htε hPq ↦ ?_⟩
  have hE := hgc.hasChainExitGraphs
  -- The unstable coordinates of the last exit points are the last free coordinates.
  have hread (p : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable)
      (hp : p ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)))
      (hpT : p.1 (Fin.last k) ≤ Real.exp (-T₀)) :
      (D.B k).readUnstable ((P p).2.2 (Fin.last k)).2 = p.2.2 :=
    hE.readUnstable_snd_last hgc.mapsTo_addL hp.1 hp.2.1
      (hE.mapsTo_closedBall_of_le_exp hp.1 hpT hp.2.1) hp.2.2
  -- The last exit point of `P q'` is that of `P q` moved by `t (k + 1)`.
  have hlast : ((P q').2.2 (Fin.last k)).2 =
      negGradientFlow g hf (t (k + 1)) ((P q).2.2 (Fin.last k)).2 := by
    rw [hPq, Chains.flowMove_def]
    simp only [Fin.val_last]
  -- So its orbit meets the slice at the times `0` and `t (k + 1)`, which agree.
  have h0 := (hτ _ hqU).2.2 0 (by simpa using hε₁) (by
    rw [Flow.map_zero_apply, hread q hq hqT]
    exact hqH)
  have hk1 : t (k + 1) = 0 := by
    refine ((hτ _ hqU).2.2 _ ((htε _).trans_le (min_le_right _ _)) ?_).trans h0.symm
    rw [← hlast, hread q' hq' hq'T]
    exact hq'H
  refine huniq q hq q' hq' hqN t ht0 (fun j hj ↦ ?_) (fun j ↦ (htε j).trans_le (min_le_left _ _))
    hPq
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | hj
  · exact hk1
  · exact htk j hj

/-- **Uniqueness of the partner, with the last exit moved**, for a last free coordinate near
`z₀` and a small last box parameter. This is
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_mem_unstableSet` with
the condition that `P q` leaves box `k` near the point read from `(0, z₀)`, and the bound
`e ^ (-T₀)` on the last box parameter of `q`, replaced, through
`BoxChainData.HasChainExitGraphs.exists_forall_snd_last_mem`, by `‖q.2.2 - z₀‖ ≤ η` and
`q.1 k < δ`, for some `η > 0` and `δ > 0`; the last box parameter of `q'` is still at most
`e ^ (-T₀)`. -/
theorem exists_forall_eq_of_apply_eq_negGradientFlow_of_norm_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {ρ : ℝ}
    (hU : ∀ v ∈ closedBall (0 : E) ρ, (D.B k).q.symm v ∈
      Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) → (D.B k).P v = 0)
    {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < r k)
    (hzρ : ‖((D.B k).unstableEquivKer z₀ : E)‖ < ρ) (hz₀0 : z₀ ≠ 0)
    (hzU : (D.B k).read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)))
    {H : Submodule ℝ (LinearMap.ker ((D.B k).P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ (D.B k).unstableEquivKer
      ((D.B k).readUnstable (negGradientFlow g hf t ((D.B k).read (0, z₀))) - z₀)) 0) H) :
    ∃ ε > (0 : ℝ), ∃ N : ℕ → Set M,
      (∀ j < k, N (j + 1) ∈ 𝓝 (negGradientFlow g hf (T (j + 1)) (w j))) ∧
      ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
      ∀ q' ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
        q.1 (Fin.last k) < δ → q'.1 (Fin.last k) ≤ Real.exp (-T₀) → ‖q.2.2 - z₀‖ ≤ η →
        (D.B k).unstableEquivKer (q.2.2 - z₀) ∈ H →
        (D.B k).unstableEquivKer (q'.2.2 - z₀) ∈ H →
        (∀ j : Fin (k + 1), 0 < (j : ℕ) → ((P q).2.2 j).1 ∈ N j) →
        ∀ t : ℕ → ℝ, t 0 = 0 → (∀ j, k + 1 < j → t j = 0) → (∀ j, |t j| < ε) →
        P q' = (P q).flowMove (negGradientFlow g hf) t → q' = q := by
  obtain ⟨ε, hε, N, hN, N', hN', huniq⟩ :=
    ht.exists_forall_eq_of_apply_eq_negGradientFlow_of_mem_unstableSet hU hz₀ hzρ hz₀0 hzU hH
  obtain ⟨η, hη, δ, hδ, hlast⟩ :=
    ht.isGluingChart.hasChainExitGraphs.exists_forall_snd_last_mem ht.isGluingChart.mapsTo_addL
      hz₀ hN'
  refine ⟨ε, hε, N, hN, η, hη, min δ (Real.exp (-T₀)), lt_min hδ (Real.exp_pos _),
    fun q hq q' hq' hqδ hq'T hqη hqH hq'H hqN ↦ huniq q hq q' hq' (hqδ.le.trans (min_le_right _ _))
      hq'T hqH hq'H hqN (hlast q.1 hq.1 (hqδ.trans_le (min_le_left _ _)) q.2.1 hq.2.1 q.2.2 hqη)⟩

/-- **Existence of the partner on the slice, with the last exit moved.** For a chart `P` of the
induction through the first `k + 1` boxes, let `z₀`, `ρ` and `H` be as in
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_mem_unstableSet`:
`z₀ ≠ 0` with `‖z₀‖ < r k`, whose point `x₀` read in box `k` from `(0, z₀)` lies in the unstable
set of the critical point `c (k + 1)`, inside a ball of radius `ρ` on which the box reads that
unstable set in `ker P`, and `H` a complement in `ker P` of the line spanned by the velocity at
time `0` of `ι (readUnstable (φ t x₀) - z₀)` (`ι` the identification `unstableEquivKer`, `φ` the
negative gradient flow). Let each `Φ j` read the flow in box `j` (`BoxChainData.ReadsFlow`) and
let `ε > 0`.

Then there are `δ > 0`, sets `N j` and `V j` as in
`BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`, and a neighbourhood
`N'` of `x₀`, with the following property. Let `c` be a chain through the first `k + 1` boxes,
for the data with the fields `ρ₀`, `r`, `T` and the discs `Γ` of the chart, with box parameters
in `[0, a]` and below `δ`, whose piece `j` enters box `j` at a point of `N j` for `1 ≤ j ≤ k`,
leaves box `j` at a point of `V j` for `j < k` and leaves box `k` at a point of `N'`, and whose
entrance point into box `0` has its stable reading in `S₀`. Then there are times `t j` with
`|t j| < ε`, `t 0 = 0` and `t j = 0` for `j > k + 1` such that the chain `c.flowMove φ t`
(`BoxChainData.Chains.flowMove`) has its box parameters `τ'` in `[0, a]` and is `P (τ', y, v)`
for some `y ∈ S` and `‖v‖ ≤ r k` with `ι (v - z₀) ∈ H`.

The times are those of the partner of
`BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`, whose last exit
point is that of `c`, with `t (k + 1)` replaced by the time `s` at which the orbit of that point
meets the slice `ι (readUnstable · - z₀) ∈ H`. This time comes from
`Flow.exists_continuousOn_apply_flow_mem_of_isCompl`, with the transversality of
`NegGradientBoxChart.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv`, and is small near
`x₀`; the last exit point of the partner is moved by `s` with
`BoxChainData.IsGluingTower.exists_forall_update_negGradientFlow_eq_of_abs_lt`. -/
theorem exists_eq_negGradientFlow_of_mem_paramChains_of_mem_unstableSet (hΦ : D.ReadsFlow)
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {ρ : ℝ}
    (hU : ∀ v ∈ closedBall (0 : E) ρ, (D.B k).q.symm v ∈
      Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) → (D.B k).P v = 0)
    {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < r k)
    (hzρ : ‖((D.B k).unstableEquivKer z₀ : E)‖ < ρ) (hz₀0 : z₀ ≠ 0)
    (hzU : (D.B k).read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)))
    {H : Submodule ℝ (LinearMap.ker ((D.B k).P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ (D.B k).unstableEquivKer
      ((D.B k).readUnstable (negGradientFlow g hf t ((D.B k).read (0, z₀))) - z₀)) 0) H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ → Set M,
      (∀ j < k, N (j + 1) ∈ 𝓝 (negGradientFlow g hf (T (j + 1)) (w j))) ∧
      ∃ V : ℕ → Set M, (∀ j < k, V j ∈ 𝓝 (w j)) ∧
      ∃ N' ∈ 𝓝 ((D.B k).read (0, z₀)),
      ∀ c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a)
          (k + 1),
        (∀ j, c.2.1 j < δ) → (∀ j : Fin (k + 1), 0 < (j : ℕ) → (c.2.2 j).1 ∈ N j) →
        (∀ j : Fin (k + 1), (j : ℕ) < k → (c.2.2 j).2 ∈ V j) →
        (c.2.2 (Fin.last k)).2 ∈ N' →
        (D.B 0).readStable (c.2.2 0).1 ∈ S₀ →
        ∃ t : ℕ → ℝ, t 0 = 0 ∧ (∀ j, k + 1 < j → t j = 0) ∧ (∀ j, |t j| < ε) ∧
          (c.flowMove (negGradientFlow g hf) t).2.1 ∈ univ.pi (fun _ ↦ Icc 0 a) ∧
          ∃ y ∈ S, ∃ v ∈ closedBall (0 : (D.B k).unstable) (r k),
            (D.B k).unstableEquivKer (v - z₀) ∈ H ∧
            P ((c.flowMove (negGradientFlow g hf) t).2.1, y, v) =
              c.flowMove (negGradientFlow g hf) t := by
  have hgc := ht.isGluingChart
  have hE := hgc.hasChainExitGraphs
  have hz : (D.B k).addL (0, z₀) ∈ (D.B k).q.target :=
    hgc.mapsTo_addL ⟨mem_closedBall_self ((norm_nonneg z₀).trans hz₀.le),
      mem_closedBall_zero_iff.2 hz₀.le⟩
  -- Near the point read from `(0, z₀)`, the orbits meet the slice `ι (readUnstable · - z₀) ∈ H`
  -- at a time `τ x`, continuous in the point and `0` at the point read from `(0, z₀)`.
  obtain ⟨ε₁, -, U, hUo, hxU, τ, hτ0, hτc, hτ⟩ := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    obtain ⟨hπ, hπ0, hw, hK⟩ := (D.B k).contMDiffAt_readUnstable_and_isCompl_span_mvfderiv hU hz hzρ
      hz₀0 hzU hH
    exact Flow.exists_continuousOn_apply_flow_mem_of_isCompl (contMDiff_neg_mgradient_one hf)
      (flowOf_neg_mgradient_eq_negGradientFlow g hf) hπ hπ0 hw hK
  -- The bounds of the move of the last exit point.
  obtain ⟨η, hη, ε₀, hε₀, δ₀, hδ₀, hmove⟩ :=
    ht.exists_forall_update_negGradientFlow_eq_of_abs_lt hΦ hz₀
  -- Last exit points near the point read from `(0, z₀)` have last free coordinate near `z₀`.
  obtain ⟨Vk, hVk, hVkv⟩ := hE.exists_mem_nhds_norm_sub_lt_of_le_exp hgc.mapsTo_addL
    (mem_closedBall_zero_iff.2 hz₀.le) hε₀
  -- The hitting time is small near the point read from `(0, z₀)`.
  have hτs : {x | |τ x| < min η (ε / 2)} ∈ 𝓝 ((D.B k).read (0, z₀)) := by
    have hτt := ((hτc.continuousAt (hUo.mem_nhds hxU)).abs).tendsto
    rw [hτ0, abs_zero] at hτt
    exact hτt.eventually (gt_mem_nhds (lt_min hη (half_pos hε)))
  obtain ⟨δ₁, hδ₁, N, hN, V, hV, hpart⟩ :=
    ht.exists_eq_negGradientFlow_of_mem_paramChains hΦ (half_pos hε)
  refine ⟨min δ₁ (min δ₀ (Real.exp (-T₀)) / Real.exp ε),
    lt_min hδ₁ (div_pos (lt_min hδ₀ (Real.exp_pos _)) (Real.exp_pos _)), N, hN, V, hV,
    U ∩ Vk ∩ {x | |τ x| < min η (ε / 2)}, inter_mem (inter_mem (hUo.mem_nhds hxU) hVk) hτs, ?_⟩
  intro c hc hcδ hcN hcV hcN' h0
  -- The partner, with the times `t`, whose last exit point is that of `c`.
  obtain ⟨t, ht0, htk, htε, hτ'a, y, hy, v, hv, hPv⟩ :=
    hpart c hc (fun j ↦ (hcδ j).trans_le (min_le_left _ _)) hcN hcV h0
  set φ := negGradientFlow g hf
  set τ' := (c.flowMove φ t).2.1 with hτ'
  have htk1 : t (k + 1) = 0 := htk _ (Nat.lt_succ_self k)
  have hlast : τ' (Fin.last k) < min δ₀ (Real.exp (-T₀)) := by
    rw [hτ', Chains.flowMove_snd_fst]
    refine Real.mul_exp_sub_lt_of_lt_div_exp (param_mem_of_mem_pieceChains _ hc _).1
      ((hcδ _).trans_le (min_le_right _ _)) ?_
    rw [Fin.val_last, htk1, sub_zero]
    linarith [le_abs_self (t k), htε k]
  have hend : ((c.flowMove φ t).2.2 (Fin.last k)).2 = (c.2.2 (Fin.last k)).2 := by
    rw [Chains.flowMove_def]
    simp only [Fin.val_last, htk1, Flow.map_zero_apply]
  have hvz : ‖v - z₀‖ < ε₀ := hVkv τ' hτ'a (hlast.le.trans (min_le_right _ _)) y hy v hv
    (by rw [hPv, hend]; exact hcN'.1.2)
  -- Move the last exit point of the partner by the hitting time `s` of the slice.
  set s := τ (c.2.2 (Fin.last k)).2
  have hs : |s| < min η (ε / 2) := hcN'.2
  obtain ⟨hτ''a, hτ''T, v'', hv'', hmv⟩ := hmove τ' hτ'a (hlast.trans_le (min_le_left _ _)) y hy
    v hvz s (hs.trans_le (min_le_left _ _))
  have ht' : t + Pi.single (k + 1) s = Function.update t (k + 1) s := by
    ext j
    rcases eq_or_ne j (k + 1) with rfl | hj
    · rw [Pi.add_apply, Pi.single_eq_same, Function.update_self, htk1, zero_add]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, Function.update_of_ne hj, add_zero]
  rw [hPv, Chains.flowMove_flowMove, ht'] at hmv
  set τ'' := Function.update τ' (Fin.last k) (τ' (Fin.last k) * Real.exp (-s)) with hτ''
  have hτ''mem : τ'' ∈ univ.pi fun _ ↦ Icc 0 a := by
    intro j _
    rcases eq_or_ne j (Fin.last k) with rfl | hj
    · rw [hτ'', Function.update_self]
      exact hτ''a
    · rw [hτ'', Function.update_of_ne hj]
      exact hτ'a j trivial
  have hτ''k : τ'' (Fin.last k) ≤ Real.exp (-T₀) := by
    rw [hτ'', Function.update_self]
    exact hτ''T
  have hsnd : (c.flowMove φ (Function.update t (k + 1) s)).2.1 = τ'' := by
    rw [hmv]
    exact hgc.isParamChart.snd_fst_apply τ'' hτ''mem y hy v'' hv''
  -- The unstable coordinate of the new last exit point is `v''`, on the slice.
  have hrd := hE.readUnstable_snd_last hgc.mapsTo_addL hτ''mem hy
    (hE.mapsTo_closedBall_of_le_exp hτ''mem hτ''k hy) hv''
  rw [← hmv, Chains.flowMove_def] at hrd
  simp only [Fin.val_last, Function.update_self] at hrd
  refine ⟨Function.update t (k + 1) s, by rw [Function.update_of_ne (by omega), ht0],
    fun j hj ↦ by rw [Function.update_of_ne (by omega), htk j (by omega)], fun j ↦ ?_,
    hsnd ▸ hτ''mem, y, hy, v'', hv'', ?_, by rw [hsnd, hmv]⟩
  · rw [Function.update_apply]
    split_ifs
    · exact hs.trans_le ((min_le_right _ _).trans (half_le_self hε.le))
    · exact (htε j).trans (half_lt_self hε)
  · rw [← hrd]
    exact (hτ _ hcN'.1.1).2.1

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
