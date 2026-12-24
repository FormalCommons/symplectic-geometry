/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainBase
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Geometry.Manifold.Flow.TransverseSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field

/-!
# The base set of the gluing at a start that is a maximum

When the start `x` of a broken trajectory is a maximum of `f`, no box is put at `x`: box `0` sits
at the first break, and the chart at box `0`
(`SymplecticGeometry.BoxChainData.exists_isParamChart_zero`) is taken over a compact set `S` of
stable vectors of box `0` around the stable coordinate `y₀` of
the point where the given orbit from `x` enters box `0`. The unstable set of a maximum is open
(`SymplecticGeometry.isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank`), so `S`
can be chosen such that the chains of this chart all start on orbits from `x`. This file proves
both steps.

The chart at box `0` only covers chains whose entrance point into box `0` has its stable
coordinate in the slice `y₀ + H₀`, where `H₀` is a complement of the direction `d` in which the
flow moves that coordinate at the entrance point `e`. A chain near the given one need not enter
box `0` on that slice; its partner is the chain whose entrance point into box `0` is moved along
its orbit by the small time at which the orbit crosses the slice. This file proves that this time
exists, depends continuously on the entrance point and is unique among small times, from
`Flow.exists_continuousOn_apply_flow_mem_of_isCompl` (`Flow/TransverseSlice.lean`) applied to the
shifted stable coordinate `readStable - y₀`.

## Main results

* `SymplecticGeometry.BoxChainData.exists_isCompact_forall_read_mem_unstableSet`: for a maximum
  `x` and a point read from `(y₀, 0)` in its unstable set, a compact neighbourhood `S` of `y₀` in
  any affine slice `y₀ + H₀` and a radius `ρ > 0` such that every point read from `(y, w)`, with
  `y ∈ S` and `‖w‖ ≤ ρ`, lies in the unstable set of `x`.
* `SymplecticGeometry.BoxChainData.fst_mem_unstableSet_of_mem_paramChains`: a chain with box
  parameters, along the entrance disc `BoxChainData.baseDisc` at box `0` with entrance radius at
  most `ρ`, whose entrance point into box `0` has stable coordinate in `S`, starts in the unstable
  set of `x`.
* `SymplecticGeometry.BoxChainData.IsParamChart.fst_mem_unstableSet`: so do all the chains of a
  chart at box `0` whose member map is the stable coordinate of the entrance point, such as the
  chart of `BoxChainData.exists_isParamChart_zero`.
* `SymplecticGeometry.BoxChainData.exists_continuousOn_readStable_flowMove_mem_iff`: the time
  `t₀` of the partner at box `0`. For every chain `c` whose entrance point into box `0` lies in a
  neighbourhood `U` of `e`, and all times `t` with `|t 0| < ε`, the chain moved by
  `BoxChainData.Chains.flowMove` with the times `t` enters box `0` on the slice `y₀ + H₀` exactly
  when `t 0` is `t₀` of the entrance point of `c`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Metric Module Set TauCeti Topology
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The base set at a start that is a maximum.** Let `x` be a nondegenerate critical point of
`f` of index `finrank ℝ E`, a maximum, and let `y₀ ≠ 0` be a stable vector with `‖y₀‖ < r 0`
such that `(D.B 0).addL (y₀, 0)` lies in the chart's target and the point read from `(y₀, 0)`
lies in the unstable set of `x`. Then for every subspace `H₀` of the stable space of box `0`
there are a compact set `S` of the affine slice `{y | y - y₀ ∈ H₀}` that is a neighbourhood of
`y₀` in it, with `0 ∉ S` and `S ⊆ closedBall 0 (r 0)`, and a radius `ρ > 0` such that the point
read from `(y, w)` lies in the unstable set of `x` for every `y ∈ S` and `‖w‖ ≤ ρ`. -/
theorem exists_isCompact_forall_read_mem_unstableSet {x : M}
    (hx : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E)
    {y₀ : (D.B 0).stable} (hy₀ : y₀ ≠ 0) (hy₀r : ‖y₀‖ < D.r 0)
    (hy₀t : (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target)
    (he : (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet x)
    (H₀ : Submodule ℝ (D.B 0).stable) :
    ∃ S : Set (D.B 0).stable, IsCompact S ∧ S ⊆ {y | y - y₀ ∈ H₀} ∧
      S ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀ ∧ (0 : (D.B 0).stable) ∉ S ∧ S ⊆ closedBall 0 (D.r 0) ∧
      ∃ ρ > 0, ∀ y ∈ S, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρ →
        (D.B 0).read (y, w) ∈ (negGradientFlow g hf).unstableSet x := by
  -- The points `(y, w)` read into the unstable set form a neighbourhood of `(y₀, 0)`.
  have hV : (D.B 0).addL ⁻¹' (D.B 0).q.target ∈ 𝓝 ((y₀, 0) : (D.B 0).stable × (D.B 0).unstable) :=
    ((D.B 0).q.open_target.preimage (D.B 0).addL.continuous).mem_nhds
      hy₀t
  have hU : (D.B 0).read ⁻¹' (negGradientFlow g hf).unstableSet x ∈
      𝓝 ((y₀, 0) : (D.B 0).stable × (D.B 0).unstable) :=
    (((D.B 0).continuousOn_read (mapsTo_preimage _ _)).continuousAt hV).preimage_mem_nhds
      ((isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank g hf hx
        hind).mem_nhds he)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  -- A radius `δ` below `ε`, `‖y₀‖` and `r 0 - ‖y₀‖`.
  obtain ⟨δ, hδ, hδε, hδy, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < ‖y₀‖ ∧ δ < D.r 0 - ‖y₀‖ := by
    have hm : 0 < min ε (min ‖y₀‖ (D.r 0 - ‖y₀‖)) :=
      lt_min hε (lt_min (norm_pos_iff.2 hy₀) (sub_pos.2 hy₀r))
    have h1 := min_le_left ε (min ‖y₀‖ (D.r 0 - ‖y₀‖))
    have h2 := (min_le_right ε _).trans (min_le_left ‖y₀‖ (D.r 0 - ‖y₀‖))
    have h3 := (min_le_right ε _).trans (min_le_right ‖y₀‖ (D.r 0 - ‖y₀‖))
    exact ⟨min ε (min ‖y₀‖ (D.r 0 - ‖y₀‖)) / 2, by positivity, by linarith, by linarith,
      by linarith⟩
  have hH : IsClosed {y : (D.B 0).stable | y - y₀ ∈ H₀} :=
    H₀.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  refine ⟨closedBall y₀ δ ∩ {y | y - y₀ ∈ H₀}, (isCompact_closedBall y₀ δ).inter_right hH,
    inter_subset_right,
    mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, closedBall_mem_nhds y₀ hδ, subset_rfl⟩,
    fun h0 ↦ ?_, fun y hy ↦ ?_, δ, hδ, fun y hy w hw ↦ hball ?_⟩
  · have := mem_closedBall'.1 h0.1
    rw [dist_zero_right] at this
    linarith
  · rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' y y₀, mem_closedBall_iff_norm.1 hy.1]
  · refine (closedBall_subset_ball hδε) ?_
    rw [← closedBall_prod_same]
    exact ⟨hy.1, mem_closedBall_zero_iff.2 hw⟩

variable {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- **The first point of a chain from a maximum.** Let the entrance disc of box `0` be
`BoxChainData.baseDisc`, and let every point read in box `0` from `(y, w)`, with `y ∈ S` and
`‖w‖ ≤ ρ`, lie in the unstable set of `x`, where `0 ≤ ρ` and the entrance radius `ρ₀ 0` is at
most `ρ`. Then every chain through the first `k + 1` boxes with box parameters in any set `I`
whose entrance point into box `0` has stable coordinate in `S` starts in the unstable set of
`x`. -/
theorem fst_mem_unstableSet_of_mem_paramChains {x : M} {S : Set (D.B 0).stable} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₀ : D.ρ₀ 0 ≤ ρ)
    (hSU : ∀ y ∈ S, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρ →
      (D.B 0).read (y, w) ∈ (negGradientFlow g hf).unstableSet x)
    (hΓ : Γ 0 = D.baseDisc) {I : Set ℝ} {k : ℕ} {c : Chains M (k + 1)}
    (hc : c ∈ D.paramChains Γ I (k + 1)) (hcS : (D.B 0).readStable (c.2.2 0).1 ∈ S) :
    c.1 ∈ (negGradientFlow g hf).unstableSet x := by
  obtain ⟨-, hpiece, hentr⟩ := D.mem_pieceChains_iff.1 hc 0
  simp only [Fin.val_zero, chainEnd_zero, hΓ] at hpiece hentr
  -- The entrance disc is constant, equal to the stable coordinate `y` of the entrance point.
  have hdisc : ∀ τ p t, D.baseDisc c.1 τ p t = fun _ ↦ (D.B 0).readStable (c.2.2 0).1 :=
    fun τ p t ↦ funext fun u ↦ by rw [baseDisc_apply, ← hentr]
  rw [hdisc] at hpiece
  -- The entrance point is read from `(y, w)` with `‖w‖ ≤ ρ`.
  have hmem : (c.2.2 0).1 ∈ (negGradientFlow g hf).unstableSet x := by
    rcases lt_or_ge 0 (c.2.1 0) with hτ | hτ
    · rw [D.boxPieces_of_pos hτ] at hpiece
      obtain ⟨w, hw, -, -, hq⟩ := D.mem_segmentPieces.1 hpiece
      rw [hq]
      exact hSU _ hcS w ((mem_closedBall_zero_iff.1 hw).trans hρ₀)
    · rw [D.boxPieces_of_nonpos hτ] at hpiece
      obtain ⟨v, -, -, hq⟩ := hpiece
      rw [hq]
      exact hSU _ hcS 0 (by rwa [norm_zero])
  -- The first point lies on the same orbit.
  rw [← Flow.map_neg_apply_map (negGradientFlow g hf) (D.T 0) c.1, ← hentr]
  exact Flow.isInvariant_unstableSet _ x _ hmem

variable {D} in
/-- **The chains of a chart at box `0` start from the maximum.** Let `P` be a chart at box `0`
over `S` (`BoxChainData.IsParamChart`), along the entrance disc `BoxChainData.baseDisc`, with
exit graphs whose member map is `(τ, y) ↦ y` on the cube and the stable coordinate of the entrance
point on chains (`BoxChainData.HasChainExitGraphs`), as for the chart of
`BoxChainData.exists_isParamChart_zero`. If every point read in box `0` from `(y, w)`, with
`y ∈ S` and `‖w‖ ≤ ρ`, lies in the unstable set of `x`, where `0 ≤ ρ` and `ρ₀ 0 ≤ ρ`, then the
first point of `P q` lies in the unstable set of `x` for every point `q` of the cube. -/
theorem IsParamChart.fst_mem_unstableSet {x : M} {S : Set (D.B 0).stable} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₀ : D.ρ₀ 0 ≤ ρ)
    (hSU : ∀ y ∈ S, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρ →
      (D.B 0).read (y, w) ∈ (negGradientFlow g hf).unstableSet x)
    (hΓ : Γ 0 = D.baseDisc) {a : ℝ} {G : Set (Chains M 1)}
    {P : (Fin 1 → ℝ) × (D.B 0).stable × (D.B 0).unstable → Chains M 1}
    (hP : D.IsParamChart Γ 0 a S G P) {γ : (D.B 0).stable → (D.B 0).unstable → (D.B 0).stable}
    {h : (D.B 0).stable → ℝ → (D.B 0).unstable → (D.B 0).stable} {T₀ : ℝ}
    (hE : D.HasChainExitGraphs 0 a S P S (fun q ↦ q.2) (fun c ↦ (D.B 0).readStable (c.2.2 0).1)
      γ h T₀) :
    ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r 0)),
      (P q).1 ∈ (negGradientFlow g hf).unstableSet x := by
  rintro ⟨τ, y, v⟩ hq
  refine D.fst_mem_unstableSet_of_mem_paramChains hρ hρ₀ hSU hΓ (hP.mem_paramChains _ hq) ?_
  rw [hE.apply_eq τ hq.1 y hq.2.1 v hq.2.2]
  exact hq.2.1

end BoxChainData

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)

open TauCeti.Manifold

/-- **The partner at box `0` of a chain from a maximum.** Let `y₀` be a stable vector of box `0`
with `(D.B 0).addL (y₀, 0)` in the target of the chart, `e` the point read from `(y₀, 0)`, and
`d` the velocity at time `0` of the stable coordinate along the orbit of `e` under the negative
gradient flow `φ`. Let `d ≠ 0`, and let `H₀` be a complement of the line `ℝ ∙ d` in the stable
space. Then there are `ε > 0`, an open neighbourhood `U` of `e` and a time `t₀ : M → ℝ`,
continuous on `U`, with `t₀ e = 0`, such that for every chain `c` through `k + 1` boxes whose
entrance point `p` into box `0` lies in `U`, `|t₀ p| < ε`, and for all times `t` with
`|t 0| < ε`, the chain `c.flowMove φ t` (`BoxChainData.Chains.flowMove`) enters box `0` at a
point whose stable coordinate lies in `y₀ + H₀` if and only if `t 0 = t₀ p`. The times `t j` for
`j > 0` play no role. -/
theorem exists_continuousOn_readStable_flowMove_mem_iff {y₀ : (D.B 0).stable}
    (hy₀t : (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target)
    (hd : deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠
      0)
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦
      (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ (D.B 0).read (y₀, 0) ∈ U ∧ ∃ t₀ : M → ℝ,
      t₀ ((D.B 0).read (y₀, 0)) = 0 ∧ ContinuousOn t₀ U ∧
      ∀ {k : ℕ} (c : Chains M (k + 1)), (c.2.2 0).1 ∈ U → |t₀ (c.2.2 0).1| < ε ∧
        ∀ t : ℕ → ℝ, |t 0| < ε →
          ((D.B 0).readStable ((c.flowMove (negGradientFlow g hf) t).2.2 0).1 - y₀ ∈ H₀ ↔
            t 0 = t₀ (c.2.2 0).1) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set e := (D.B 0).read (y₀, 0)
  -- The shifted stable coordinate `π = readStable - y₀` is `C¹` near `e` and vanishes at `e`.
  have hπ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (D.B 0).stable) 1 (fun p ↦ (D.B 0).readStable p - y₀) e := by
    have h := ((D.B 0).stableEquivRange.symm.contDiff.contMDiff.contMDiffAt.comp e
      (((D.B 0).contMDiffOn_stableEquivRange_readStable.of_le one_le_two).contMDiffAt
        ((D.B 0).q.open_source.mem_nhds ((D.B 0).read_mem_source hy₀t))))
    simp only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.sub contMDiffAt_const
  have hπe : (D.B 0).readStable e - y₀ = 0 := by
    rw [(D.B 0).readStable_read hy₀t, sub_self]
  -- Its derivative along `-∇f` is the velocity `d` of the stable coordinate along the orbit.
  have hderiv : mvfderiv 𝓘(ℝ, E) (fun p ↦ (D.B 0).readStable p - y₀) e
      (-mgradient 𝓘(ℝ, E) f e) =
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t e)) 0 := by
    rw [mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
      (hπ.mdifferentiableAt one_ne_zero), deriv_sub_const]
  obtain ⟨ε, hε, U, hU, heU, t₀, ht₀e, ht₀U, ht₀⟩ :=
    Flow.exists_continuousOn_apply_flow_mem_of_isCompl (Manifold.contMDiff_neg_mgradient_one hf)
      (flowOf_neg_mgradient_eq_negGradientFlow g hf) hπ (hπe ▸ H₀.zero_mem) (hderiv ▸ hd)
      (hderiv ▸ hH₀)
  refine ⟨ε, hε, U, hU, heU, t₀, ht₀e, ht₀U, fun c hc ↦ ⟨(ht₀ _ hc).1, fun t ht ↦ ?_⟩⟩
  -- The move changes the entrance point into box `0` by the flow for the time `t 0`.
  simp only [Chains.flowMove_snd_snd, Fin.val_zero]
  exact ⟨(ht₀ _ hc).2.2 _ ht, fun h ↦ h ▸ (ht₀ _ hc).2.1⟩

end BoxChainData

end SymplecticGeometry

end
