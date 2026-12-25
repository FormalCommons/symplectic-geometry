/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.BoxFlow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainBase
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Succ
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Geometry.Manifold.Flow.TransverseSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TransportedTangent
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainPartner

/-!
# The gluing through several boxes: the step at one box and the induction over the boxes

The gluing through several boxes of `SymplecticGeometry.BoxChainData` is built by induction on
the number of boxes, by the step `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ`. At
each box the induction keeps only a compact part of the slices that the step produces: a
parametrization restricts to a compact set `S₀ ⊆ S` of slices by
`SymplecticGeometry.BoxChainData.IsParamChart.mono`, and so do exit graphs by
`SymplecticGeometry.BoxChainData.HasChainExitGraphs.mono`. This file puts the step together
with the choices that the induction makes at one box:
the radius of the new box after the slope bound, the transition time after the radius, the
cut of the slices to a complement of the direction of the flow. Last, it iterates the step from
the chart at box `0` of `SymplecticGeometry.BoxChainData.exists_isParamChart_zero`, choosing at
each box the exit vector on the next orbit of the broken trajectory inside the radius just chosen.
The maps that it builds have their first pieces determined by the entrance point of their last
piece, and independent of its exit when the last box parameter vanishes: at box `0` by
`SymplecticGeometry.BoxChainData.isDeterminedByLastEntrance_zero` and
`SymplecticGeometry.BoxChainData.isIndependentOfExitAtBrokenLast_zero`, and at each later box
by the step.

## Main results

* `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ_of_brokenChain`: from a
  parametrization with exit graphs through the first `k + 1` boxes and an exit vector of box `k`
  on the broken trajectory, the same through the first `k + 2` boxes, with the slices cut
  to a complement of the line of the velocity of the slice coordinate along the orbit, and with
  the slice coordinate, the exit coordinate of the new discs and the reachability clause of
  `BoxChainData.IsParamChart.exists_succ`, and with the entrance points of the new chains into
  the new box in any neighbourhood of the entrance point given in advance. The slice coordinate,
  cut to that complement, is a section transverse to the flow at the entrance point of the new
  box, in the form that
  `Flow.exists_continuousOn_apply_flow_mem_of_isCompl` asks for. The step also gives the
  properties of the new box at the radius it picks, and of the new chart, that
  `BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds` asks for.
* `SymplecticGeometry.NegGradientBoxChart.contMDiffAt_readStable_and_isCompl_span_mvfderiv`: the
  four hypotheses of `Flow.exists_continuousOn_apply_flow_mem_of_isCompl` for the slice
  coordinate at the entrance point, from the data of one transition between two box charts. It
  puts together `NegGradientBoxChart.contMDiffOn_readStable`,
  `NegGradientBoxChart.apply_readStable_eq_zero_of_forall_eq_projectionOnto` (the slice coordinate
  vanishes at the entrance point), `mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow` and
  `NegGradientBoxChart.deriv_comp_readStable_negGradientFlow_ne_zero`.
* `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain`: for every `n`, a
  parametrization with exit graphs of chains through the first `n + 1` boxes, for the data with
  the radii and transition times of the boxes `1, …, n` changed, whose chains at the parameter
  `τ = 0` are broken along the given trajectory. It is the chart of the induction
  (`SymplecticGeometry.BoxChainData.IsGluingTower`), so it has the properties of
  `SymplecticGeometry.BoxChainData.IsGluingChart`, and the charts through fewer boxes and the
  steps between them that produced it come with what
  `BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds` asks of them, apart from
  the reading of the flow, which follows from that of `D`; so that lemma applies at every box.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_mem_of_mem_paramChains`:
  there are neighbourhoods of the points at which the steps of the induction enter the boxes
  `1, …, k` such that the member map of a chart of the induction sends into its set of members
  every chain whose entrance points into these boxes lie in them and whose entrance point into
  box `0` has its stable reading in the base set; `HasChainExitGraphs.apply_eq` gives this
  only on the values of the chart.
* `SymplecticGeometry.BoxChainData.IsGluingTower.isBoxFlow`,
  `SymplecticGeometry.BoxChainData.IsGluingTower.mapsTo_addL`: every box `j ≤ k` of the
  induction, not only the last, has a flow on its box of radius `r j` and a chart that reads
  that box.
* `SymplecticGeometry.BoxChainData.IsGluingTower.readStable_mem_of_mem`: every value of a chart
  of the induction on its cube enters box `0` at a point whose stable reading lies in the base
  set. The member maps of the steps keep that reading, which gives the induction.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_eq_of_mem_paramChains_zero`: at box `0`,
  every chain through box `0` with box parameter in `[0, a]` whose entrance point has its stable
  reading in the base set is a value of the chart, broken ones included.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`:
  every chain near the broken chain, with small box parameters, has a partner among the values
  of a chart of the induction: the chain with each entrance point into the boxes `1, …, k` and
  the exit point before it moved along their orbit by a small time, and the box parameters
  changed to match (`SymplecticGeometry.BoxChainData.Chains.flowMove`). It is proved by
  induction on the tower: the partner of the first `k + 1` pieces, from the chart before the
  step, is carried through box `k + 1` by
  `BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_snd_last_eq`, with the member
  condition from `BoxChainData.IsGluingTower.exists_forall_mem_of_mem_paramChains` and the bound
  on the exit coordinate from
  `BoxChainData.HasChainExitGraphs.exists_mem_nhds_norm_sub_lt_of_le_exp`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_eq_zero_of_apply_eq`: if a chain
  near the broken chain and the chain obtained from it by moving its entrance points into the
  boxes `1, …, k` along their orbits by small times both have members given by the member map
  of the chart, then all these times vanish. The members record the slice coordinates of the
  entrance points, which lie in the complements `H` of the steps, and at each box
  `Flow.exists_forall_eq_zero_of_apply_flow_mem_of_isCompl` makes the time vanish.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow`: the
  uniqueness of the partner: two values of the chart on its cube, near the broken chain, one of
  which is the other moved along its orbits by small times, are at the same parameter.
* `SymplecticGeometry.BoxChainData.IsGluingTower.eq_of_apply_eq_flowMove`: the uniqueness of
  the partner for any times at the boxes `1, …, k` and anywhere on the cube of the chart. Each
  step of the induction records a set that holds the entrance points of its chart into the new
  box and on which an orbit meets the slice of the step only once
  (`SymplecticGeometry.BoxChainData.IsGluingTower.forall_eq_zero_of_apply_eq_flowMove`).

## Main definitions

* `SymplecticGeometry.BoxChainData.IsGluingChart`: a chart through the first `k + 1` boxes with
  exit graphs, with the properties of the chart and of box `k` that the partner lemma
  `BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds` asks for.
* `SymplecticGeometry.BoxChainData.IsGluingTower`: the invariant of the induction, a chart
  reached from a chart at box `0` by steps through the next boxes, each recorded with what the
  partner lemma asks of it.

The moves of the step's output along the orbits of its chains are in
`ParamChainMove/Succ/Basic.lean`.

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

namespace NegGradientBoxChart

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M}

/-- **The slice coordinate vanishes at the point it is centred at.** Let `x` be a point whose chart
value `z₀` in the box chart `B` lies in the range of `B.P`, `W` and `C` complementary subspaces of
that range, and `pr` the projection of `w - z₀` onto `W` along `C`. Then `pr` vanishes at the
stable coordinate of `x`. -/
theorem apply_readStable_eq_zero_of_forall_eq_projectionOnto (B : NegGradientBoxChart g hf c)
    {x : M} {hP : B.q x ∈ range B.P} {W C : Submodule ℝ (LinearMap.range (B.P : E →ₗ[ℝ] E))}
    (hC : IsCompl W C) {pr : B.stable → W}
    (hpr : ∀ w, pr w = Submodule.projectionOnto W C hC (B.stableEquivRange w - ⟨_, hP⟩)) :
    pr (B.readStable x) = 0 := by
  rw [hpr, ← B.stableEquivRange_symm_mk_eq_readStable hP, ContinuousLinearEquiv.apply_symm_apply,
    sub_self, map_zero]

/-- **The slice coordinate at the entrance point is a transverse section of the flow.** Let `B`
and `B'` be box charts at `c ≠ c'`, `φ` the negative gradient flow and `T` a time. Let `z` be
a point of the target of `B.q` with `‖z‖ < ρ`, such that `x₀ = B.q.symm z` lies in the unstable
set of `c` and has its forward orbit tending to `c'`, and such that every point `w`
of the closed ball of radius `ρ` with `B.q.symm w` in that unstable set has `B.P w = 0`. Let every
point `w` of the closed ball of radius `ρ'` with `B'.q.symm w` in the stable set of `c'` lie in
the range of `B'.P`, and let `x₁ = φ T x₀` lie in the source of `B'.q`, with chart value `z₀` in
the range of `B'.P` and of norm less than `ρ'`. For the slice space `W`, the pullback along
`LinearMap.inl` of `B.transportedTangent B' T z`, a complement `C` of `W` and the slice coordinate
`pr`, the projection of `w - z₀` onto `W` along `C`, let `H` be a complement in `W` of the line
spanned by the velocity at time `0` of `π = pr ∘ B'.readStable` along the orbit of `x₁`.

Then `π` is `C¹` at `x₁`, `π x₁ ∈ H`, the derivative of `π` at `x₁` along `-∇f` is nonzero, and
the line it spans is complementary to `H`: these are the hypotheses of
`Flow.exists_continuousOn_apply_flow_mem_of_isCompl` for `π`, `x₁`, `H` and the field `-∇f`. -/
theorem contMDiffAt_readStable_and_isCompl_span_mvfderiv (B : NegGradientBoxChart g hf c)
    {c' : M} (B' : NegGradientBoxChart g hf c') (hcc : c ≠ c') {T ρ ρ' : ℝ} {z : E}
    (hz : z ∈ B.q.target) (hzρ : ‖z‖ < ρ)
    (hzU : B.q.symm z ∈ Flow.unstableSet (negGradientFlow g hf) c)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      B'.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' → w ∈ range B'.P)
    (hx₀ : Tendsto (fun t ↦ negGradientFlow g hf t (B.q.symm z)) atTop (𝓝 c'))
    (hT : negGradientFlow g hf T (B.q.symm z) ∈ B'.q.source)
    (hPT : B'.q (negGradientFlow g hf T (B.q.symm z)) ∈ range B'.P)
    (hTρ : ‖B'.q (negGradientFlow g hf T (B.q.symm z))‖ < ρ')
    {C : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E))}
    (hC : IsCompl ((B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _)) C)
    {pr : B'.stable → (B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _)}
    (hpr : ∀ w, pr w = Submodule.projectionOnto _ C hC (B'.stableEquivRange w - ⟨_, hPT⟩))
    {H : Submodule ℝ ((B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ pr (B'.readStable (negGradientFlow g hf t
      (negGradientFlow g hf T (B.q.symm z))))) 0) H) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _)) 1
        (fun x ↦ pr (B'.readStable x)) (negGradientFlow g hf T (B.q.symm z)) ∧
      pr (B'.readStable (negGradientFlow g hf T (B.q.symm z))) ∈ H ∧
      mvfderiv 𝓘(ℝ, E) (fun x ↦ pr (B'.readStable x)) (negGradientFlow g hf T (B.q.symm z))
        (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T (B.q.symm z))) ≠ 0 ∧
      IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) (fun x ↦ pr (B'.readStable x))
        (negGradientFlow g hf T (B.q.symm z))
        (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T (B.q.symm z)))) H := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set x₁ := negGradientFlow g hf T (B.q.symm z)
  -- `pr` is a continuous affine map of the stable coordinate.
  have hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _))
      1 (fun x ↦ pr (B'.readStable x)) x₁ := by
    simp only [hpr]
    exact ((LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ C hC)).contDiff.comp
      (B'.stableEquivRange.contDiff.sub contDiff_const)).contMDiff.contMDiffAt.comp x₁
      ((B'.contMDiffOn_readStable.of_le one_le_two).contMDiffAt (B'.q.open_source.mem_nhds hT))
  -- The derivative along `-∇f` is the velocity along the orbit.
  have hderiv := mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
    (hψ.mdifferentiableAt one_ne_zero)
  refine ⟨hψ, ?_, ?_, ?_⟩
  · rw [B'.apply_readStable_eq_zero_of_forall_eq_projectionOnto hC hpr]
    exact H.zero_mem
  · rw [hderiv]
    exact B.deriv_comp_readStable_negGradientFlow_ne_zero B' hcc hz hzρ hzU hU hS' hx₀ hT hPT hTρ
      hC hpr
  · rwa [hderiv]

end NegGradientBoxChart

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The point `B.q.symm v` of an exit vector `z` of box `k` (`v` its image in the kernel of `P`)
is not the critical point `c (k + 2)` at which the next box sits, when the two critical points
differ: it lies in the unstable set of `c (k + 1)`, and if it were `c (k + 2)`, a rest point,
then `c (k + 2)` would be `c (k + 1)`. -/
private theorem symm_unstableEquivKer_ne {k : ℕ} {ρ : ℝ}
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      ((D.B k).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) ↔
        (D.B k).P w = 0))
    (hcc : D.c (k + 1) ≠ D.c (k + 1 + 1))
    {z : (D.B k).unstable} (hzρ : ‖((D.B k).unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
      atTop (𝓝 (D.c (k + 1 + 1)))) :
    (D.B k).q.symm ((D.B k).unstableEquivKer z) ≠ D.c (k + 1 + 1) := by
  intro h
  have hu := (hU _ (mem_closedBall_zero_iff.2 hzρ.le)).2 ((D.B k).unstableEquivKer z).property
  have hfix := Flow.fixed_of_mem_stableSet (Flow.mem_stableSet.2 hz)
  rw [h] at hu
  exact hcc (Flow.eq_of_mem_unstableSet hfix hu).symm

/-- **The step of the gluing through several boxes at one box.** Let `P` parametrize chains
through the first `k + 1` boxes (`BoxChainData.IsParamChart`) with exit graphs along it
(`BoxChainData.HasChainExitGraphs`), and let `z` be an exit vector of box `k` on the orbit from
`c (k + 1)` to `c (k + 2)` of the broken trajectory, with the bounds `hzδ`, `hzρ` and the limit
`hz` of `BoxChainData.IsParamChart.exists_succ`. Assume the Morse data of that theorem, that
`c (k + 1) ≠ c (k + 2)`, that box `k + 1` reads its box and has its axes in the stable and
unstable sets of `c (k + 2)` at the radius `r (k + 1) > 0`, that on every small enough box
`Φ (k + 1)` is a flow on the box forward and backward in time (`SymplecticGeometry.IsBoxFlow`,
the hypothesis `hflow`), and that box `k + 1` has, for every slope bound `σ > 0`, constants
with slope bound `S₁ ≥ σ` such that on every small enough box `Φ (k + 1)` has the box estimates
for the slope bound `S₁` and its time-one map the slab estimates (the hypothesis `hest`). These
are the separate clauses of `exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`; the backward
clauses of `IsBoxFlow` are those that `NegGradientBoxChart.exists_isBoxRead`
gives, and do not follow from `BoxChainData.ReadsFlow`, which reads the flow only forward.

Write `x₀` for the point of the exit vector `z`. Then there are a radius `r' ∈ (0, r (k + 1)]`
and a transition time `T` of box `k + 1` such
that the entrance point `φ T x₀` is read by the chart of box `k + 1` in the range of its
projection, as the vector `z₀`, and, for the tangent space `V` that `T` gives
(`NegGradientBoxChart.transportedTangent`) and the slice space `W = V.comap inl`, there are a
complement `C` of `W` and the slice coordinate `pr`, the projection of `w - z₀` onto `W` along
`C`; a complement `H` in `W` of the line spanned by the velocity at time `0` of `pr` along the
orbit through `φ T x₀`, such that `π = pr ∘ readStable` (`readStable` of box `k + 1`) is `C¹`
at `φ T x₀` with `π (φ T x₀) ∈ H`, and its derivative there along `-∇f`, for the metric `g`, is
nonzero and spans a line complementary to `H` (the hypotheses of
`Flow.exists_continuousOn_apply_flow_mem_of_isCompl`); and, for every neighbourhood `O` of
`φ T x₀`, an entrance radius `ρ₂ ∈ (0, r')`, `δ₁' > 0`, `τ₁ > 0`, `a' ∈ (0, a]` with
`a' ≤ τ₁`, `T₁`, discs `Γ'`, exit graphs `h₁`, a map `P'`, `ε' > 0` and an exit coordinate `ν`
that form a step through box `k + 1` for `D' = D.updateBox (k + 1) ρ₂ r' T`
(`BoxChainData.IsSuccChart`), with the compact set `S' = S × (closedBall 0 δ₁' ∩ H)` of
parameters and, as the chains that `P'` parametrizes, the image of the positive part of its cube
over `S'`. So over `S'`, `P'` has the exit graphs `h₁` along it, and its first point and
first `k + 1` pieces are determined by the entrance point of its last piece and do not depend on
its exit when the last box parameter vanishes, and its first point and first `k + 1` pieces are
those of a chain `P (Fin.init τ', y, v)` with `‖v‖ ≤ r k` (the field `exists_init_eq`); its
other clauses are those of
`BoxChainData.IsParamChart.exists_succ`, over the whole ball `closedBall 0 δ₁'` of slices.

At the radius `r'`, box `k + 1` has what
`BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds` asks of box `k + 1`, and
what it asks of box `k`, so that the conclusion serves at the next step: `Φ (k + 1)` is a flow
on the box of radius `r'` forward and backward in time (`SymplecticGeometry.IsBoxFlow`; the
forms of its clauses that the partner lemma uses come from the lemmas of `IsBoxFlow`), and the
chart of box `k + 1` reads the box. Of the new chart: the discs `Γ'` map the closed ball of
radius `ρ₂` into the closed ball of radius `r'`, and its member map
`(τ', y, s) ↦ (τ' k, m (Fin.init τ', y), s)` does not depend on the last box parameter.
Finally, every chain `P' q`, for `q` in the cube
`[0, a'] ^ (k + 2) × (S × (closedBall 0 δ₁' ∩ H)) × closedBall 0 r'`, enters box `k + 1` at a
point of `O`.

The entrance radius is strictly below `r'`, so that the unstable coordinates `‖w‖ ≤ ρ₂` of
the entrance discs lie in the open ball of radius `r'`, as the room hypothesis of
`BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos_of_mem_ball`
asks.

So the output has the form of the input at box `k + 1`, once an exit vector of box `k + 1` on
the next orbit is chosen inside the radius `r'`
(`NegGradientBoxChart.exists_unstableEquivKer_eq_negGradientFlow`), and the step can be
iterated, as in `BoxChainData.exists_isParamChart_of_brokenChain`. -/
theorem IsParamChart.exists_succ_of_brokenChain (hMS : IsMorseSmaleGradient g f) {k : ℕ}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1)) = 0)
    (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1 + 1)) = 0)
    (hnd' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f (D.c (k + 1 + 1)) < Module.finrank ℝ E) {ρ ρ' : ℝ}
    (hρ' : 0 < ρ')
    (hρq : closedBall (0 : E) ρ ⊆ (D.B k).q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      ((D.B k).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) ↔
        (D.B k).P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ (D.B (k + 1)).q.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      ((D.B (k + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (k + 1 + 1)) ↔
        w ∈ range (D.B (k + 1)).P))
    (hcc : D.c (k + 1) ≠ D.c (k + 1 + 1))
    {z : (D.B k).unstable} (hzδ : ‖z‖ < D.r k) (hzρ : ‖((D.B k).unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
      atTop (𝓝 (D.c (k + 1 + 1))))
    (hΦ : D.ReadsFlow)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hr₁ : 0 < D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    (hSs : ∀ y : (D.B (k + 1)).stable, ‖y‖ ≤ D.r (k + 1) →
      (D.B (k + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)))
    (hUu : ∀ y : (D.B (k + 1)).unstable, ‖y‖ ≤ D.r (k + 1) →
      (D.B (k + 1)).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)))
    (hflow : ∀ᶠ δ in 𝓝[>] 0, IsBoxFlow (D.Φ (k + 1)) δ)
    (hest : ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
      (L : (D.B (k + 1)).unstable ≃L[ℝ] (D.B (k + 1)).unstable),
      κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
      θ + ε * (1 + S₁) ≤
        ‖(L.symm : (D.B (k + 1)).unstable →L[ℝ] (D.B (k + 1)).unstable)‖₊⁻¹ ∧
      κ * S₁ + ε ≤ θ * S₁ ∧
      ∀ᶠ δ in 𝓝[>] 0, FlowBoxEstimates (D.Φ (k + 1)) δ S₁ ∧
        SlabBoxEstimates (D.Φ (k + 1) 1) δ κ ε L)
    {Y : Type*} [TopologicalSpace Y] {a : ℝ} {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {X : Type*} [TopologicalSpace X] {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) :
    ∃ r' T : ℝ, ∃ C : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E)),
    ∃ hC : IsCompl (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) C,
    ∃ pr : (D.B (k + 1)).stable → (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)),
    (∃ hPT : (D.B (k + 1)).q (negGradientFlow g hf T
        ((D.B k).q.symm ((D.B k).unstableEquivKer z))) ∈ range (D.B (k + 1)).P,
      ∀ w, pr w = Submodule.projectionOnto _ C hC
        ((D.B (k + 1)).stableEquivRange w - ⟨_, hPT⟩)) ∧
    ∃ H : Submodule ℝ (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)),
      IsCompl (ℝ ∙ deriv (fun t ↦ pr ((D.B (k + 1)).readStable (negGradientFlow g hf t
        (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))))) 0) H ∧
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ((D.B k).transportedTangent (D.B (k + 1)) T
          ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) 1
          (fun x ↦ pr ((D.B (k + 1)).readStable x))
          (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z))) ∧
        pr ((D.B (k + 1)).readStable
          (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))) ∈ H ∧
        mvfderiv 𝓘(ℝ, E) (fun x ↦ pr ((D.B (k + 1)).readStable x))
          (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
          (-mgradient 𝓘(ℝ, E) f
            (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))) ≠ 0 ∧
        IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) (fun x ↦ pr ((D.B (k + 1)).readStable x))
          (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
          (-mgradient 𝓘(ℝ, E) f
            (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z))))) H) ∧
    ∀ O ∈ 𝓝 (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z))),
    ∃ ρ₂ : ℝ, ∃ δ₁' > (0 : ℝ), ∃ τ₁ > (0 : ℝ), ∃ a' ∈ Ioc 0 a, ∃ T₁ : ℝ,
    ∃ Γ' : ℝ → X → (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) → (D.B (k + 1)).unstable →
      (D.B (k + 1)).stable,
    ∃ h₁ : ℝ × X × (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) → ℝ → (D.B (k + 1)).unstable →
      (D.B (k + 1)).stable,
    ∃ P' : (Fin (k + 2) → ℝ) × (Y × (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _))) ×
      (D.B (k + 1)).unstable → Chains M (k + 2),
    ∃ ε' > (0 : ℝ),
    ∃ ν : ℝ → X → (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) → (D.B (k + 1)).unstable →
      (D.B k).unstable,
      ρ₂ ∈ Ioo 0 r' ∧ 0 < r' ∧ r' ≤ D.r (k + 1) ∧
      IsBoxFlow (D.Φ (k + 1)) r' ∧
      MapsTo (D.B (k + 1)).addL
        (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
        (D.B (k + 1)).q.target ∧
      D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr (S ×ˢ (closedBall 0 δ₁' ∩ H))
        (P' '' ((univ.pi fun _ ↦ Ioc 0 a') ×ˢ ((S ×ˢ (closedBall 0 δ₁' ∩ H)) ×ˢ
          closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).r (k + 1))))) δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν ∧
      (∀ p ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁',
        MapsTo (Γ' p.1 p.2.1 p.2.2) (closedBall 0 ρ₂) (closedBall 0 r')) ∧
      (∀ τ ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ s ∈ Icc 0 a',
        ∀ y : Y × (((D.B k).transportedTangent (D.B (k + 1)) T
          ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)),
        y ∈ S ×ˢ (closedBall 0 δ₁' ∩ H) →
        (Function.update τ (Fin.last (k + 1)) s (Fin.last k).castSucc,
            m (Fin.init (Function.update τ (Fin.last (k + 1)) s), y.1), y.2) =
          (τ (Fin.last k).castSucc, m (Fin.init τ, y.1), y.2)) ∧
      ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ ((S ×ˢ (closedBall 0 δ₁' ∩ H)) ×ˢ closedBall 0 r'),
        ((P' q).2.2 (Fin.last (k + 1))).1 ∈ O := by
  set x₀ := (D.B k).q.symm ((D.B k).unstableEquivKer z)
  -- The slope `L'` and the time `T₂`, from the step with the slope chosen first.
  obtain ⟨L', T₂, -, Hs⟩ := IsParamChart.exists_succ D hMS hc hc' hnd' hind hind' hρ' hρq hU hρq'
    hS' hzδ hzρ hz hΦ hread hP hE
  -- The constants of box `k + 1` for a slope bound above `L'`, and then the radius `r'`, small
  -- enough for the box estimates at that slope.
  obtain ⟨κ, θ, ε, S₁, L, hκ, hθ, hσ, hθS, hS, hev⟩ := hest (L' + 1) (by positivity)
  obtain ⟨r', ⟨hbox, hΦs, hΦ₁⟩, hr'⟩ :=
    ((hflow.and hev).and (Ioc_mem_nhdsGT hr₁)).exists
  have hLS : L' ≤ S₁ := le_self_add.trans hσ
  -- The time `T`, at which the entrance vector lies in the ball of radius `r'` and its chart value
  -- in the ball of radius `ρ'`.
  have hq0 : Tendsto (fun t ↦ ‖(D.B (k + 1)).q (negGradientFlow g hf t x₀)‖) atTop (𝓝 0) := by
    simpa [(D.B (k + 1)).apply_self] using
      (((D.B (k + 1)).q.continuousAt (D.B (k + 1)).mem_source).tendsto.comp hz).norm
  obtain ⟨T, ⟨hT, hPT, hR⟩, hTρ⟩ := (((eventually_ge_atTop T₂).and
    ((D.B (k + 1)).eventually_stableEquivRange_symm_mem_ball_diff hρ' (fun w hw ↦ (hS' w hw).1)
      hz (symm_unstableEquivKer_ne hU hcc hzρ hz) hr'.1)).and
    (hq0.eventually (gt_mem_nhds hρ'))).exists
  -- The step of `exists_succ` at `T`, with the complement `C` and the slice coordinate `pr`.
  obtain ⟨hsrc, hlt, -, Hs⟩ := Hs T hT
  have hTz : negGradientFlow g hf T x₀ =
      (D.B (k + 1)).q.symm ((D.B (k + 1)).q (negGradientFlow g hf T x₀)) :=
    ((D.B (k + 1)).q.left_inv hsrc).symm
  obtain ⟨C, hC, pr, hpr, Hs⟩ := Hs hlt hPT hTz rfl
  have hread'' := hread'.mono (prod_mono (closedBall_subset_closedBall hr'.2)
    (closedBall_subset_closedBall hr'.2)) subset_rfl
  -- The complement `H` of the line of the velocity of the slice coordinate; the cut to `H` is
  -- by `IsParamChart.mono` and `HasChainExitGraphs.mono`.
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (ℝ ∙ deriv (fun t ↦ pr ((D.B (k + 1)).readStable
    (negGradientFlow g hf t (negGradientFlow g hf T x₀)))) 0)
  -- The slice coordinate is a transverse section of the flow at the entrance point.
  have hzρ' := mem_closedBall_zero_iff.2 hzρ.le
  have hsl := (D.B k).contMDiffAt_readStable_and_isCompl_span_mvfderiv (D.B (k + 1)) hcc
    (hρq hzρ') hzρ ((hU _ hzρ').2 ((D.B k).unstableEquivKer z).property) (fun w hw ↦ (hU w hw).1)
    (fun w hw ↦ (hS' w hw).1) hz hsrc hPT hTρ hC hpr hH
  refine ⟨r', T, C, hC, pr, ⟨hPT, hpr⟩, H, hH, hsl, fun O hO ↦ ?_⟩
  obtain ⟨δ₁', hδ₁', δ₂', hδ₂', Hs⟩ := Hs r' hr'.2 hread'' hbox.isBoxSemiflow
    hbox.continuousOn_Icc_zero_one
    (fun y hy ↦ hSs y (hy.trans hr'.2)) (fun y hy ↦ hUu y (hy.trans hr'.2)) hR O hO
  -- The entrance radius `ρ₂`, strictly below `r'`, so that the entrance disc leaves room in the
  -- box of radius `r'`.
  set ρ₂ := min δ₂' (r' / 2)
  have hρ₂ : ρ₂ ∈ Ioo 0 r' :=
    ⟨lt_min hδ₂' (half_pos hr'.1), (min_le_right _ _).trans_lt (half_lt_self hr'.1)⟩
  obtain ⟨τ₁, hτ₁, a', ha', T₁, Γ', h₁, P', ε', hε', ν, hs, hO'⟩ :=
    Hs ρ₂ ⟨hρ₂.1, min_le_min le_rfl (half_le_self hr'.1.le)⟩ hLS hΦs hΦ₁ hκ hθ hθS hS
  refine ⟨ρ₂, δ₁', hδ₁', τ₁, hτ₁, a', ha', T₁, Γ', h₁, P', ε', hε', ν, hρ₂, hr'.1, hr'.2, hbox,
    hread'',
    { hs with
      isParamChart := hs.isParamChart.mono (hP.isCompact.prod
        ((isCompact_closedBall _ _).inter_right H.isClosed_of_finiteDimensional))
        (prod_mono subset_rfl inter_subset_left)
      hasChainExitGraphs := hs.hasChainExitGraphs.mono (prod_mono subset_rfl inter_subset_left)
      isDeterminedByLastEntrance :=
        hs.isDeterminedByLastEntrance.mono (prod_mono subset_rfl inter_subset_left)
      isIndependentOfExitAtBrokenLast :=
        hs.isIndependentOfExitAtBrokenLast.mono (prod_mono subset_rfl inter_subset_left)
      exists_init_eq := fun q hq ↦ hs.exists_init_eq q
        ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.1⟩, hq.2.2⟩ },
    hs.mapsTo_closedBall,
    fun τ _ s _ y _ ↦ by
      rw [Function.update_of_ne (Fin.castSucc_ne_last _), Fin.init_update_last],
    fun q hq ↦ hO' q ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.1⟩, hq.2.2⟩⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The fields of the data after a step of the induction: replacing the entrance radius, the
radius and the transition time of box `n + 1` by `ρ₂ ∈ (0, r'')`, `r'' ≤ r (n + 1)` and `T` keeps
the agreement with `D` away from the boxes `1, …, n + 1` and the bounds on the radii. -/
private theorem update_fields {n : ℕ} {ρ₀k rk Tk : ℕ → ℝ}
    (hagree : ∀ j, (j = 0 ∨ n < j) → ρ₀k j = D.ρ₀ j ∧ rk j = D.r j ∧ Tk j = D.T j)
    (hpos : ∀ j ≤ n, 0 < rk j) (hle : ∀ j, rk j ≤ D.r j)
    (hρ₀k : ∀ j, 0 < j → j ≤ n → ρ₀k j ∈ Ioc 0 (rk j)) {ρ₂ r'' T : ℝ} (hρ₂ : ρ₂ ∈ Ioo 0 r'')
    (hr'' : r'' ≤ D.r (n + 1)) :
    (∀ j, (j = 0 ∨ n + 1 < j) → Function.update ρ₀k (n + 1) ρ₂ j = D.ρ₀ j ∧
      Function.update rk (n + 1) r'' j = D.r j ∧ Function.update Tk (n + 1) T j = D.T j) ∧
    (∀ j ≤ n + 1, 0 < Function.update rk (n + 1) r'' j) ∧
    (∀ j, Function.update rk (n + 1) r'' j ≤ D.r j) ∧
    ∀ j, 0 < j → j ≤ n + 1 →
      Function.update ρ₀k (n + 1) ρ₂ j ∈ Ioc 0 (Function.update rk (n + 1) r'' j) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_, fun j hj hj' ↦ ?_⟩ <;>
    rcases eq_or_ne j (n + 1) with rfl | hne
  · omega
  · rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
    exact hagree j (by omega)
  · rw [Function.update_self]
    exact hρ₂.1.trans hρ₂.2
  · rw [Function.update_of_ne hne]
    exact hpos j (by omega)
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hne]
    exact hle j
  · rw [Function.update_self, Function.update_self]
    exact Ioo_subset_Ioc_self hρ₂
  · rw [Function.update_of_ne hne, Function.update_of_ne hne]
    exact hρ₀k j hj (by omega)

variable (D) in
/-- **A chart through the first `k + 1` boxes, with what the partner lemma asks of it.** The
map `P` parametrizes the set `G` of chains through the first `k + 1` boxes
(`BoxChainData.IsParamChart`), with exit graphs `h` of box `k` along it for the member maps `m`
and `μ` and the discs `γ` (`BoxChainData.HasChainExitGraphs`), and its first point and first `k`
pieces are determined by the entrance point of its last piece and do not depend on its exit when
the last box parameter vanishes. Moreover `a ≤ 1`, the member map `m` does not depend on the
last box parameter, the discs `γ p` map the closed ball of radius `ρ₀ k` into that of radius
`r k`, `ρ₀ k ≤ r k`, the flow `Φ k` is a flow on the box of radius `r k` forward and backward in
time (`SymplecticGeometry.IsBoxFlow`), and the chart of box `k` reads that box.

These are the hypotheses on the chart and on box `k` of
`BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds`. -/
structure IsGluingChart
    (Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ) (a : ℝ) (S : Set Y)
    (G : Set (Chains M (k + 1)))
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) (A : Set X)
    (m : (Fin (k + 1) → ℝ) × Y → X) (μ : Chains M (k + 1) → X)
    (γ : X → (D.B k).unstable → (D.B k).stable) (h : X → ℝ → (D.B k).unstable → (D.B k).stable)
    (T₀ : ℝ) : Prop where
  /-- `P` parametrizes `G`. -/
  isParamChart : D.IsParamChart Γ k a S G P
  /-- The exit graphs `h` of box `k` along `P`. -/
  hasChainExitGraphs : D.HasChainExitGraphs k a S P A m μ γ h T₀
  /-- The first point and pieces are determined by the entrance point of the last piece. -/
  isDeterminedByLastEntrance : D.IsDeterminedByLastEntrance k a S P
  /-- The first point and pieces do not depend on the exit at a broken last box. -/
  isIndependentOfExitAtBrokenLast : D.IsIndependentOfExitAtBrokenLast k a S P
  /-- The size of the cube of box parameters is at most `1`. -/
  le_one : a ≤ 1
  /-- The member map does not depend on the last box parameter. -/
  update_last : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
    m (Function.update τ (Fin.last k) s, y) = m (τ, y)
  /-- The discs map the entrance ball of box `k` into its box. -/
  mapsTo_disc : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))
  /-- The entrance radius of box `k` is at most its radius. -/
  ρ₀_le_r : D.ρ₀ k ≤ D.r k
  /-- The flow of box `k` is a flow on its box, forward and backward in time. -/
  isBoxFlow : IsBoxFlow (D.Φ k) (D.r k)
  /-- The chart of box `k` reads its box. -/
  mapsTo_addL : MapsTo (D.B k).addL
    (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
    (D.B k).q.target

variable (D) in
/-- **The charts of the induction through the boxes, each the step from the one before.** For a
broken trajectory with points `x j`, `D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀`
says that the chart `P` through the first `k + 1` boxes, for the data `D` with entrance radii
`ρ₀`, radii `r` and transition times `T`, is reached from the chart of `D` at box `0` by steps
through the boxes `1, …, k`, where the step through box `j + 1` starts from the exit point `w j`
of box `j`:
* at box `0`, it is a chart of `D` over a set `S₀` of stable vectors of box `0` with the
  properties of `BoxChainData.IsGluingChart`, with members in `S₀`, the member map `m` the
  projection to the stable vector and the member map `μ` the stable reading of the entrance
  point into box `0`, whose values on the cube cover every chain through box `0` with box
  parameter in `[0, a]` whose entrance point has its stable reading in `S₀`;
* from a chart through the first `k + 1` boxes, an exit vector `z` of box `k` with `‖z‖ < r k`
  whose point lies on the orbit through `x k`, recorded as `w k`, and a step from that chart
  through box `k + 1`
  (`BoxChainData.IsSuccChart`), with entrance radius `ρ₂ ∈ (0, r')`, radius `r' ≤ D.r (k + 1)`
  and transition time `T'` at box `k + 1`, `0 < a' ≤ a`, `ε' > 0` and the parameters
  `S × (closedBall 0 δ₁' ∩ H)`, `δ₁' > 0`, for a subspace `H` of a finite-dimensional slice
  space, such that the flow of box `k + 1` is a flow on its box of radius `r'` forward and
  backward in time, the chart of box `k + 1` reads that box, and the slice coordinate
  `pr ∘ readStable` of box `k + 1` is `C¹` at the entrance point `x₁` of the orbit of `z` into
  box `k + 1`, vanishes there, and has a nonzero derivative along `-∇f`, spanning a line
  complementary to `H`, and such that a set `N` of points contains the entrance point into box
  `k + 1` of every value of `P'` on its cube, while two points of `N` on one orbit, both with
  slice coordinate in `H`, are joined only by the time `0`, the chart `P'` of the step is the
  chart through the first `k + 2` boxes, with the discs `Γ` updated at box `k + 1` by the discs
  of the step, the parameters, cube size, members, discs and exit graphs of the step, and the
  fields `ρ₀`, `r`, `T` updated at box `k + 1` by `ρ₂`, `r'`, `T'`.

So the charts at the levels below `k` and the steps between them are those that produced `P`, and
each step provides the hypotheses of
`BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds` on its chart, its step and
its box `k + 1`, except the reading of the flow by the updated data. -/
inductive IsGluingTower (x : ℕ → M) (S₀ : Set (D.B 0).stable) : ∀ (_ : ℕ → M) (_ _ _ : ℕ → ℝ)
    (_ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable)
    (k : ℕ) (_ : ℝ) {Y : Type u} [TopologicalSpace Y] (_ : Set Y) (_ : Set (Chains M (k + 1)))
    (_ : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) {X : Type u}
    [TopologicalSpace X] (_ : Set X) (_ : (Fin (k + 1) → ℝ) × Y → X) (_ : Chains M (k + 1) → X)
    (_ : X → (D.B k).unstable → (D.B k).stable) (_ : X → ℝ → (D.B k).unstable → (D.B k).stable)
    (_ : ℝ), Prop
  /-- At box `0`, a chart of `D` over the set `S₀` of stable vectors of box `0` with the
  properties of `BoxChainData.IsGluingChart`, whose members are the stable readings of the
  entrance points of the chains into box `0`, and whose values on the cube include every chain
  through box `0` with box parameter in `[0, a]` and entrance point read in `S₀`. -/
  | zero {w : ℕ → M}
      {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
      {a : ℝ} {G : Set (Chains M (0 + 1))}
      {P : (Fin (0 + 1) → ℝ) × (D.B 0).stable × (D.B 0).unstable → Chains M (0 + 1)}
      {γ : (D.B 0).stable → (D.B 0).unstable → (D.B 0).stable}
      {h : (D.B 0).stable → ℝ → (D.B 0).unstable → (D.B 0).stable} {T₀ : ℝ}
      (hgc : D.IsGluingChart Γ 0 a S₀ G P S₀ (fun q ↦ q.2)
        (fun c ↦ (D.B 0).readStable (c.2.2 0).1) γ h T₀)
      (hcov : ∀ c ∈ D.paramChains Γ (Icc 0 a) 1, (D.B 0).readStable (c.2.2 0).1 ∈ S₀ →
        ∃ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S₀ ×ˢ closedBall 0 (D.r 0)), P q = c) :
      IsGluingTower x S₀ w D.ρ₀ D.r D.T Γ 0 a S₀ G P S₀ (fun q ↦ q.2)
        (fun c ↦ (D.B 0).readStable (c.2.2 0).1) γ h T₀
  /-- The step through box `k + 1` from a chart through the first `k + 1` boxes. -/
  | succ {w : ℕ → M} {ρ₀ r T : ℕ → ℝ}
      {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
      {k : ℕ} {a : ℝ} {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
      {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
      [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X}
      {μ : Chains M (k + 1) → X} {γ : X → (D.B k).unstable → (D.B k).stable}
      {h : X → ℝ → (D.B k).unstable → (D.B k).stable} {T₀ : ℝ}
      {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      {z : (D.B k).unstable} {pr : (D.B (k + 1)).stable → W} {H : Submodule ℝ W}
      {ρ₂ r' T' δ₁' τ₁ a' T₁ ε' : ℝ} {G' : Set (Chains M (k + 2))}
      {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
      {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
      {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
      {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable} {N : Set M}
      (hprev : IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) (hz : ‖z‖ < r k)
      (hzx : ∃ t : ℝ,
        (D.B k).q.symm ((D.B k).unstableEquivKer z) = negGradientFlow g hf t (x k))
      (hs : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsSuccChart Γ k ρ₂ r' T'
        z S P A m μ h pr (S ×ˢ (closedBall 0 δ₁' ∩ H)) G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν)
      (hρ₂ : 0 < ρ₂) (hρ₂r : ρ₂ < r') (hr' : r' ≤ D.r (k + 1)) (ha' : 0 < a') (ha'a : a' ≤ a)
      (hε' : 0 < ε') (hδ₁' : 0 < δ₁')
      (hπ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 (fun y ↦ pr ((D.B (k + 1)).readStable y))
        (negGradientFlow g hf T' ((D.B k).q.symm ((D.B k).unstableEquivKer z))))
      (hπ0 : pr ((D.B (k + 1)).readStable
        (negGradientFlow g hf T' ((D.B k).q.symm ((D.B k).unstableEquivKer z)))) = 0)
      (hK : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) (fun y ↦ pr ((D.B (k + 1)).readStable y))
          (negGradientFlow g hf T' ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
          (-mgradient 𝓘(ℝ, E) f
            (negGradientFlow g hf T' ((D.B k).q.symm ((D.B k).unstableEquivKer z))))) H)
      (hw : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        mvfderiv 𝓘(ℝ, E) (fun y ↦ pr ((D.B (k + 1)).readStable y))
          (negGradientFlow g hf T' ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
          (-mgradient 𝓘(ℝ, E) f
            (negGradientFlow g hf T' ((D.B k).q.symm ((D.B k).unstableEquivKer z)))) ≠ 0)
      (hbox : IsBoxFlow (D.Φ (k + 1)) r')
      (hread : MapsTo (D.B (k + 1)).addL (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r') (D.B (k + 1)).q.target)
      (hNP' : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ ((S ×ˢ (closedBall 0 δ₁' ∩ H)) ×ˢ
        closedBall 0 r'), ((P' q).2.2 (Fin.last (k + 1))).1 ∈ N)
      (hN : ∀ y ∈ N, ∀ s, negGradientFlow g hf s y ∈ N → pr ((D.B (k + 1)).readStable y) ∈ H →
        pr ((D.B (k + 1)).readStable (negGradientFlow g hf s y)) ∈ H → s = 0) :
      IsGluingTower x S₀ (Function.update w k ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
        (Function.update ρ₀ (k + 1) ρ₂) (Function.update r (k + 1) r')
        (Function.update T (k + 1) T')
        (Function.update Γ (k + 1)
          ((({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).updateBox (k + 1) ρ₂ r'
          T').succDisc μ Γ' pr))
        (k + 1) a' (S ×ˢ (closedBall 0 δ₁' ∩ H)) G' P' (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁')
        (fun q ↦ (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
        (fun c ↦ (c.2.1 (Fin.last k).castSucc, μ (c.1, Fin.init c.2.1, Fin.init c.2.2),
          pr ((D.B (k + 1)).readStable (c.2.2 (Fin.last (k + 1))).1)))
        (fun q ↦ Γ' q.1 q.2.1 q.2.2) h₁ T₁

namespace IsGluingTower

variable {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {k : ℕ} {a : ℝ}
  {Y : Type u} [TopologicalSpace Y]
  {S : Set Y} {G : Set (Chains M (k + 1))}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

/-- The radii of the charts of the induction are at most those of `D`. -/
theorem r_le (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) (j : ℕ) :
    r j ≤ D.r j := by
  induction ht generalizing j with
  | zero => exact le_rfl
  | succ _ _ _ _ _ _ hr' _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [Function.update_apply]
    split_ifs with hj
    · exact hj ▸ hr'
    · exact ih j

/-- The flow of each box `j ≤ k` of the induction is a flow on its box of radius `r j`, forward
and backward in time (`SymplecticGeometry.IsBoxFlow`). -/
theorem isBoxFlow (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {j : ℕ}
    (hj : j ≤ k) : IsBoxFlow (D.Φ j) (r j) := by
  induction ht generalizing j with
  | zero hgc _ => exact Nat.le_zero.1 hj ▸ hgc.isBoxFlow
  | succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbox _ _ _ ih =>
    rcases Nat.of_le_succ hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact ih hj
    · rwa [Function.update_self]

/-- The chart of each box `j ≤ k` of the induction reads its box of radius `r j`. -/
theorem mapsTo_addL (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {j : ℕ}
    (hj : j ≤ k) : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (r j) ×ˢ closedBall (0 : (D.B j).unstable) (r j))
      (D.B j).q.target := by
  induction ht generalizing j with
  | zero hgc _ => exact Nat.le_zero.1 hj ▸ hgc.mapsTo_addL
  | succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hread _ _ ih =>
    rcases Nat.of_le_succ hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact ih hj
    · rwa [Function.update_self]

/-- Each chart of the induction has the properties of `BoxChainData.IsGluingChart`. -/
theorem isGluingChart (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsGluingChart Γ k a S G P A m μ γ
      h T₀ := by
  induction ht with
  | zero hgc _ => exact hgc
  | succ _ _ _ hs _ hρ₂r _ _ ha'a _ _ _ _ _ _ hbox hread _ _ ih =>
    refine ⟨hs.isParamChart, hs.hasChainExitGraphs, hs.isDeterminedByLastEntrance,
      hs.isIndependentOfExitAtBrokenLast, ha'a.trans ih.le_one, fun τ _ s _ y _ ↦ ?_, ?_, ?_, ?_,
      ?_⟩
    · dsimp only
      rw [Function.update_of_ne (Fin.castSucc_ne_last _), Fin.init_update_last]
    · simpa only [Function.update_self] using hs.mapsTo_closedBall
    · simpa only [Function.update_self] using hρ₂r.le
    · simpa only [Function.update_self] using hbox
    · simpa only [Function.update_self] using hread

/-- The exit points `w j` of the boxes `j < k` from which the steps of the induction start lie on
the orbits through the points `x j` of the broken trajectory. -/
theorem exists_eq_negGradientFlow (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    {j : ℕ} (hj : j < k) : ∃ t : ℝ, w j = negGradientFlow g hf t (x j) := by
  induction ht with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ _ _ hzx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne hj.ne]
      exact ih hj
    · rwa [Function.update_self]

/-- The exit points `w j` of the boxes `j < k` from which the steps of the induction start lie on
the orbits of the points `x j` of the broken trajectory. -/
theorem mem_orbit (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {j : ℕ}
    (hj : j < k) : w j ∈ (negGradientFlow g hf).orbit (x j) := by
  obtain ⟨t, ht'⟩ := ht.exists_eq_negGradientFlow hj
  exact (Flow.mem_orbit_iff _).2 ⟨t, ht'.symm⟩

/-- The steps of the induction change only the boxes after `0`: the entrance radius of box `0`
is that of `D`. -/
theorem ρ₀_zero (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ρ₀ 0 = D.ρ₀ 0 := by
  induction ht with
  | zero => rfl
  | succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rwa [Function.update_of_ne (by omega)]

/-- The steps of the induction change only the boxes after `0`: the transition time of box `0`
is that of `D`. -/
theorem T_zero (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    T 0 = D.T 0 := by
  induction ht with
  | zero => rfl
  | succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rwa [Function.update_of_ne (by omega)]

/-- The member map of a chart of the induction remembers the stable reading of the entrance point
into box `0`, and on the cube its members give back points of the base set `S₀`. -/
private theorem exists_readStable_eq_and_mem
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ∃ ψ : X → (D.B 0).stable, (∀ c, ψ (μ c) = (D.B 0).readStable (c.2.2 0).1) ∧
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S, ψ (m (τ, y)) ∈ S₀ := by
  induction ht with
  | zero => exact ⟨id, fun _ ↦ rfl, fun _ _ _ hy ↦ hy⟩
  | succ _ _ _ _ _ _ _ _ ha'a _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨ψ, hμ, hm⟩ := ih
    refine ⟨fun p ↦ ψ p.2.1, fun c ↦ ?_, fun τ hτ y hy ↦ hm _ (fun j _ ↦ ?_) _ hy.1⟩
    · simpa only [Fin.init, Fin.castSucc_zero] using hμ (c.1, Fin.init c.2.1, Fin.init c.2.2)
    · exact Icc_subset_Icc_right ha'a (hτ j.castSucc trivial)

/-- **The chains of a chart of the induction enter box `0` over the base set.** For a chart `P` of
the induction through the first `k + 1` boxes over the set `S₀` of stable vectors of box `0`, the
entrance point into box `0` of `P q` has its stable reading in `S₀` for every point `q` of the
cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)`. -/
theorem readStable_mem_of_mem
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
      (D.B 0).readStable ((P q).2.2 0).1 ∈ S₀ := by
  obtain ⟨ψ, hμ, hm⟩ := ht.exists_readStable_eq_and_mem
  rintro ⟨τ, y, v⟩ ⟨hτ, hy, hv⟩
  rw [← hμ, ht.isGluingChart.hasChainExitGraphs.apply_eq τ hτ y hy v hv]
  exact hm τ hτ y hy

/-- **Chains near the broken chain have their members in the set of members.** For a chart of
the induction through the first `k + 1` boxes over the set `S₀` of stable vectors of box `0`,
whose steps start from the exit points `w j`, there are sets `N j` of points, for `1 ≤ j ≤ k` a
neighbourhood of the point `φ (T j) (w (j - 1))`, `φ` the negative gradient flow, at which the
orbit of `w (j - 1)` enters box `j`, such that the member map `μ` sends into the set `A` of
members every chain through the first `k + 1` boxes, for the data with the fields `ρ₀`, `r`, `T`
and the discs `Γ` of the chart and with box parameters in `[0, a]`, whose piece `j` enters box `j`
at a point of `N j` for `1 ≤ j ≤ k` and whose entrance point into box `0` has its stable reading
in `S₀`.

So the member condition of `BoxChainData.HasChainExitGraphs`, which
`BoxChainData.HasChainExitGraphs.apply_eq` gives only on the values of the chart, holds for all
chains near the broken chain. -/
theorem exists_forall_mem_of_mem_paramChains
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ∃ N : ℕ → Set M, (∀ j < k, N (j + 1) ∈ 𝓝 (negGradientFlow g hf (T (j + 1)) (w j))) ∧
      ∀ c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a)
          (k + 1),
        (∀ j : Fin (k + 1), 0 < (j : ℕ) → (c.2.2 j).1 ∈ N j) →
        (D.B 0).readStable (c.2.2 0).1 ∈ S₀ → μ c ∈ A := by
  induction ht with
  | zero => exact ⟨fun _ ↦ univ, fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ _ h0 ↦ h0⟩
  | @succ w ρ₀ r T Γ k a Y _ S G P X _ A m μ γ h T₀ W _ _ _ z pr H ρ₂ r' T' δ₁' τ₁ a' T₁ ε' G' Γ'
      h₁ P' ν _ _ _ _ hs _ _ _ _ ha'a _ hδ₁' hπ hπ0 _ _ _ _ _ _ ih =>
    obtain ⟨N, hN, hmem⟩ := ih
    refine ⟨Function.update N (k + 1)
      ((fun y ↦ pr ((D.B (k + 1)).readStable y)) ⁻¹' closedBall 0 δ₁'), fun j hj ↦ ?_,
      fun c hc hcN h0 ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega : j + 1 ≠ k + 1),
          Function.update_of_ne (by omega : j + 1 ≠ k + 1), Function.update_of_ne hj.ne]
        exact hN j hj
      · rw [Function.update_self, Function.update_self, Function.update_self]
        refine hπ.continuousAt.preimage_mem_nhds ?_
        rw [hπ0]
        exact closedBall_mem_nhds _ hδ₁'
    -- At box `k + 1` the members are the parameter of box `k`, which lies in
    -- `[0, a'] ⊆ [0, τ₁]`, the member of the first `k + 1` pieces, a chain of the data before
    -- the step, and the slice coordinate of the entrance point into box `k + 1`, which is
    -- continuous at `φ (T (k + 1)) (w k)` and vanishes there.
    -- The first `k + 1` pieces form a chain of the data before the step.
    have hτ : ∀ j, c.2.1 j ∈ Icc 0 a' := param_mem_of_mem_pieceChains _ hc
    have hpre' := mem_paramChains_of_snoc_mem_paramChains_updateBox
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf) (Γ := Γ)
      (x₀ := c.1) (b := c.2.1 (Fin.last _)) (q := c.2.2 (Fin.last _))
      (by rwa [Fin.snoc_init_self, Fin.snoc_init_self])
    refine ⟨⟨(hτ _).1, (hτ _).2.trans hs.le_τ₁⟩,
      hmem _ (pieceChains_mono _ (Icc_subset_Icc_right ha'a) _ hpre') (fun j hj ↦ ?_) ?_, ?_⟩
    · have := hcN j.castSucc hj
      rwa [Function.update_of_ne (by simp only [Fin.val_castSucc]; omega)] at this
    · simpa only [Fin.init, Fin.castSucc_zero] using h0
    · have := hcN (Fin.last (k + 1)) (by simp)
      rwa [Fin.val_last, Function.update_self] at this

/-- **At box `0`, every chain through box `0` is a value of the chart.** For a chart of the
induction through box `0` alone over the set `S₀` of stable vectors of box `0`, every chain
through box `0`, for the data with the fields `ρ₀`, `r`, `T` and the discs `Γ` of the chart
and with box parameter in `[0, a]`, whose entrance point into box `0` has its stable reading in
`S₀`, is `P q` for a point `q` of the cube `[0, a] × S × closedBall 0 (r 0)`; partially
broken chains, with box parameter `0`, included. -/
theorem exists_eq_of_mem_paramChains_zero {G : Set (Chains M (0 + 1))}
    {P : (Fin (0 + 1) → ℝ) × Y × (D.B 0).unstable → Chains M (0 + 1)}
    {m : (Fin (0 + 1) → ℝ) × Y → X} {μ : Chains M (0 + 1) → X}
    {γ : X → (D.B 0).unstable → (D.B 0).stable} {h : X → ℝ → (D.B 0).unstable → (D.B 0).stable}
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ 0 a S G P A m μ γ h T₀) {c : Chains M 1}
    (hc : c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ
      (Icc 0 a) 1)
    (h0 : (D.B 0).readStable (c.2.2 0).1 ∈ S₀) :
    ∃ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (r 0)), P q = c := by
  cases ht with
  | zero _ hcov => exact hcov c hc h0

/-- **Every chain near the broken chain has a partner among the values of the chart.** For a
chart `P` of the induction through the first `k + 1` boxes over the set `S₀` of stable vectors of
box `0`, whose steps start from the exit points `w j`, and for `ε > 0`, there are `δ > 0`, sets
`N j` of points, for `1 ≤ j ≤ k` a neighbourhood of the point `φ (T j) (w (j - 1))` at which the
orbit of `w (j - 1)` enters box `j` (`φ` the negative gradient flow), and sets `V j`, for `j < k` a
neighbourhood of `w j`, with the following property. Let `c` be a chain through the first `k + 1`
boxes, for the data with the fields `ρ₀`, `r`, `T` and the discs `Γ` of the chart, with box
parameters in `[0, a]` and below `δ`, whose piece `j` enters box `j` at a point of `N j` for
`1 ≤ j ≤ k` and leaves box `j` at a point of `V j` for `j < k`, and whose entrance point into
box `0` has its stable reading in `S₀`. Then there are times `t j`, with `|t j| < ε`, `t 0 = 0`
and `t j = 0` for `j > k`, such that the chain `c.flowMove φ t`
(`BoxChainData.Chains.flowMove`), with the same first point, the box parameters
`c.2.1 j * exp (t j - t (j + 1))` and the pieces `(φ (t j) (c.2.2 j).1, φ (t (j + 1)) (c.2.2 j).2)`,
is `P (τ', y, v)` for its box parameters `τ'`, which lie in `[0, a]`, some `y ∈ S` and `‖v‖ ≤ r k`:
the entrance point of each box `j ≥ 1` and the exit point of the box before it are moved along
their common orbit by the time `t j`. -/
theorem exists_eq_negGradientFlow_of_mem_paramChains (hΦ : D.ReadsFlow)
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ → Set M,
      (∀ j < k, N (j + 1) ∈ 𝓝 (negGradientFlow g hf (T (j + 1)) (w j))) ∧
      ∃ V : ℕ → Set M, (∀ j < k, V j ∈ 𝓝 (w j)) ∧
      ∀ c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a)
          (k + 1),
        (∀ j, c.2.1 j < δ) → (∀ j : Fin (k + 1), 0 < (j : ℕ) → (c.2.2 j).1 ∈ N j) →
        (∀ j : Fin (k + 1), (j : ℕ) < k → (c.2.2 j).2 ∈ V j) →
        (D.B 0).readStable (c.2.2 0).1 ∈ S₀ →
        ∃ t : ℕ → ℝ, t 0 = 0 ∧ (∀ j, k < j → t j = 0) ∧ (∀ j, |t j| < ε) ∧
          (c.flowMove (negGradientFlow g hf) t).2.1 ∈ univ.pi (fun _ ↦ Icc 0 a) ∧
          ∃ y ∈ S, ∃ v ∈ closedBall (0 : (D.B k).unstable) (r k),
            P ((c.flowMove (negGradientFlow g hf) t).2.1, y, v) =
              c.flowMove (negGradientFlow g hf) t := by
  induction ht with
  | zero hgc hcov =>
    refine ⟨1, one_pos, fun _ ↦ univ, fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun _ ↦ univ,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun c hc _ _ _ h0 ↦ ?_⟩
    obtain ⟨⟨τ, y, v⟩, ⟨hτ, hy, hv⟩, rfl⟩ := hcov c hc h0
    have h1 := hgc.isParamChart.snd_fst _ ⟨hτ, hy, hv⟩
    refine ⟨0, rfl, fun _ _ ↦ rfl, fun _ ↦ by simpa using hε, ?_, y, hy, v, hv, ?_⟩ <;>
      rw [Chains.flowMove_zero, h1]
    exact hτ
  | @succ w ρ₀ r T Γ k a Y _ S G P X _ A m μ γ h T₀ W _ _ _ z pr H ρ₂ r' T' δ₁' τ₁ a' T₁ ε' G' Γ'
      h₁ P' ν NS hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw hbox hread hNP'
      hNS ih =>
    have ht' := IsGluingTower.succ hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw
      hbox hread hNP' hNS
    have hgc := hprev.isGluingChart
    obtain ⟨δ, hδ, N, hN, V, hV, hpart⟩ := ih
    obtain ⟨N', hN', hmem⟩ := ht'.exists_forall_mem_of_mem_paramChains
    -- The partner at box `k + 1`, from that of the first `k + 1` pieces.
    obtain ⟨ε₀, hε₀, a₀, ha₀, U, hU, hnext⟩ :=
      hs.exists_eq_negGradientFlow_snoc_of_snd_last_eq hgc.isParamChart hgc.hasChainExitGraphs
        hgc.isDeterminedByLastEntrance hgc.isIndependentOfExitAtBrokenLast hρ₂.le hρ₂r ha' ha'a
        (hΦ.of_le ht'.r_le) hgc.isBoxFlow hgc.ρ₀_le_r hgc.mapsTo_disc hgc.le_one hgc.update_last
        hgc.mapsTo_addL hbox hread hz hε' hπ (hπ0 ▸ H.zero_mem) hK hε
    -- Exit points of box `k` near that of the broken chain have exit coordinate near `z`.
    obtain ⟨Vk, hVk, hVkv⟩ := hgc.hasChainExitGraphs.exists_mem_nhds_norm_sub_lt_of_le_exp
      hgc.mapsTo_addL (mem_closedBall_zero_iff.2 hz.le) hε₀
    -- The bound on the box parameters, so that the moved parameters stay below `δ`, `a₀`, `a'`
    -- and `exp (-T₀)`.
    set C := min δ (min a₀ (min a' (Real.exp (-T₀))))
    have hC0 : 0 < C := lt_min hδ (lt_min ha₀ (lt_min ha' (Real.exp_pos _)))
    have hCδ : C ≤ δ := min_le_left _ _
    have hCa₀ : C ≤ a₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hCa' : C ≤ a' := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hCT : C ≤ Real.exp (-T₀) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hexp : 0 < Real.exp (2 * ε) := Real.exp_pos _
    have hsub : ∀ {u v : ℝ}, |u| < ε → |v| < ε → u - v ≤ 2 * ε := fun {u v} hu hv ↦ by
      linarith [le_abs_self u, neg_abs_le v]
    have hδ'C : C / Real.exp (2 * ε) ≤ C :=
      div_le_self hC0.le (Real.one_le_exp (by positivity))
    refine ⟨C / Real.exp (2 * ε), div_pos hC0 hexp,
      fun j ↦ N' j ∩ Function.update N (k + 1) U j, fun j hj ↦ inter_mem (hN' j hj) ?_,
      Function.update V k Vk, fun j hj ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega : j + 1 ≠ k + 1),
          Function.update_of_ne (by omega : j + 1 ≠ k + 1), Function.update_of_ne hj.ne]
        exact hN j hj
      · rwa [Function.update_self, Function.update_self, Function.update_self]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne hj.ne, Function.update_of_ne hj.ne]
        exact hV j hj
      · rw [Function.update_self, Function.update_self, ← NegGradientBoxChart.read_zero_left]
        exact hVk
    rintro ⟨x₀, τc, pc⟩ hc hcδ hcN hcV h0
    obtain ⟨τ, b, rfl⟩ : ∃ τ b, τc = Fin.snoc τ b :=
      ⟨Fin.init τc, τc (Fin.last _), (Fin.snoc_init_self τc).symm⟩
    obtain ⟨p, q, rfl⟩ : ∃ p q, pc = Fin.snoc p q :=
      ⟨Fin.init pc, pc (Fin.last _), (Fin.snoc_init_self pc).symm⟩
    dsimp only at hcδ hcN hcV h0 ⊢
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc] at h0
    -- The first `k + 1` pieces form a chain of the data before the step, which has a partner.
    have hpre := ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf)
      |>.mem_paramChains_of_snoc_mem_paramChains_updateBox (Γ := Γ) hc
    have hτ0 : ∀ j, 0 ≤ τ j := fun j ↦ (param_mem_of_mem_pieceChains _ hpre j).1
    have hτδ : ∀ j, τ j < C / Real.exp (2 * ε) := fun j ↦ by
      simpa only [Fin.snoc_castSucc] using hcδ j.castSucc
    obtain ⟨t, ht0, htk, htε, -, y, hy, v, hv, hPv⟩ :=
      hpart (x₀, τ, p) (pieceChains_mono _ (Icc_subset_Icc_right ha'a) _ hpre)
        (fun j ↦ (hτδ j).trans_le (hδ'C.trans hCδ))
        (fun j hj ↦ by
          have := (hcN j.castSucc hj).2
          rwa [Fin.snoc_castSucc, Fin.val_castSucc,
            Function.update_of_ne (by omega : (j : ℕ) ≠ k + 1)] at this)
        (fun j hj ↦ by
          have := hcV j.castSucc (by simp only [Fin.val_castSucc]; omega)
          rwa [Fin.snoc_castSucc, Fin.val_castSucc, Function.update_of_ne hj.ne] at this)
        h0
    -- The member of the chain for the step's exit graphs lies in the step's set of members.
    have hμ := hmem _ hc (fun j hj ↦ (hcN j hj).1) (by
      dsimp only; rwa [← Fin.castSucc_zero, Fin.snoc_castSucc])
    simp only [Fin.snoc_castSucc, Fin.init_snoc, Fin.snoc_last] at hμ
    -- The partner of the first `k + 1` pieces, and its box parameters.
    set c' := Chains.flowMove (negGradientFlow g hf) t ((x₀, τ, p) : Chains M (k + 1))
    have hτ' : ∀ j, c'.2.1 j < C := fun j ↦ by
      rw [Chains.flowMove_snd_fst]
      exact Real.mul_exp_sub_lt_of_lt_div_exp (hτ0 j) (hτδ j) (hsub (htε _) (htε _))
    have hτ'a : c'.2.1 ∈ univ.pi fun _ ↦ Icc 0 a' := fun j _ ↦
      ⟨by rw [Chains.flowMove_snd_fst]; exact mul_nonneg (hτ0 j) (Real.exp_pos _).le,
        ((hτ' j).trans_le hCa').le⟩
    -- The partner of the first `k + 1` pieces has the same last exit point as the chain.
    have hend : (c'.2.2 (Fin.last k)).2 = (p (Fin.last k)).2 := by
      rw [Chains.flowMove_snd_snd]
      dsimp only
      rw [htk _ (by simp), Flow.map_zero_apply]
    have hpk : (p (Fin.last k)).2 ∈ Vk := by
      have := hcV (Fin.last k).castSucc (by simp)
      rwa [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, Function.update_self] at this
    have hvz : ‖v - z‖ < ε₀ := hVkv _ (fun j _ ↦ ⟨(hτ'a j trivial).1,
        (hτ'a j trivial).2.trans ha'a⟩)
      ((hτ' _).le.trans hCT) y hy v hv (by rwa [hPv, hend])
    obtain ⟨tn, htn, -, -, -, s, hs', v', hv', heq⟩ :=
      hnext hc hμ
        (lt_of_lt_of_le (by simpa only [Fin.snoc_last] using hcδ (Fin.last _))
          (hδ'C.trans hCa₀))
        (by simpa only [Fin.snoc_last, Fin.val_last, Function.update_self] using
          (hcN (Fin.last _) (by simp)).2)
        hτ'a ((hτ' _).trans_le hCa₀) y hy v hvz hPv hend
    -- The times of the partner: those of the first pieces, and `tn` at box `k + 1`, where `t`
    -- vanishes. So the partner is the chain moved by `t`, then at the passage into box `k + 1`
    -- by `tn`.
    have htn' : Function.update t (k + 1) tn = t + Pi.single (k + 1) tn := by
      rw [Pi.update_eq_sub_add_single, htk _ (by omega), Pi.single_zero, sub_zero]
    have hmove : Chains.flowMove (negGradientFlow g hf) (Function.update t (k + 1) tn)
          ((x₀, Fin.snoc τ b, Fin.snoc p q) : Chains M (k + 2)) =
        Chains.flowMove (negGradientFlow g hf) (Pi.single (k + 1) tn)
          ((x₀, Fin.snoc c'.2.1 b, Fin.snoc c'.2.2 q) : Chains M (k + 2)) := by
      rw [htn', ← Chains.flowMove_flowMove, Chains.flowMove_snoc, htk (k + 1) (by omega),
        htk (k + 2) (by omega), sub_zero, Real.exp_zero, mul_one, Flow.map_zero_apply,
        Flow.map_zero_apply]
    have htε' : ∀ j, |Function.update t (k + 1) tn j| < ε := fun j ↦ by
      rw [Function.update_apply]
      split_ifs
      exacts [htn, htε j]
    refine ⟨Function.update t (k + 1) tn, by rw [Function.update_of_ne (by omega), ht0],
      fun j hj ↦ by rw [Function.update_of_ne (by omega), htk j (by omega)], htε',
      fun j _ ↦ ?_, (y, s), ⟨hy, hs'⟩, v', by rwa [Function.update_self], ?_⟩
    · rw [Chains.flowMove_snd_fst]
      exact ⟨mul_nonneg (param_mem_of_mem_pieceChains _ hc j).1 (Real.exp_pos _).le,
        (Real.mul_exp_sub_lt_of_lt_div_exp (param_mem_of_mem_pieceChains _ hc j).1 (hcδ j)
          (hsub (htε' _) (htε' _))).le.trans hCa'⟩
    rw [Chains.flowMove_fst] at heq
    rw [hmove]
    conv_lhs => rw [Chains.flowMove_single_snoc]
    exact heq.symm

/-- **The times of a move between two members of the chart vanish.** For a chart of the
induction through the first `k + 1` boxes, whose steps start from the exit points `w j`, there are
`ε > 0` and sets `N j` of points, for `1 ≤ j ≤ k` a neighbourhood of the point
`φ (T j) (w (j - 1))` at which the orbit of `w (j - 1)` enters box `j` (`φ` the negative gradient
flow), with the following property. Let `c` be a chain through the first `k + 1` boxes whose
member is `m (c.2.1, y)` for some `y ∈ S`, and whose piece `j` enters box `j` at a point of `N j`
for `1 ≤ j ≤ k`. Let `t j` be times with `|t j| < ε` and `t j = 0` for `j > k`, and let `c'` be the
chain `c.flowMove φ t` (`BoxChainData.Chains.flowMove`), with the same first point, the box
parameters `c.2.1 j * exp (t j - t (j + 1))` and the pieces
`(φ (t j) (c.2.2 j).1, φ (t (j + 1)) (c.2.2 j).2)`. If the member of `c'` is
`m (c'.2.1, y')` for some `y' ∈ S`, then `t j = 0` for every `j ≥ 1`.

The members of a chart of the induction record the slice coordinates of the entrance points into
the boxes `1, …, k`, and its parameters keep each of them in the complement `H` of its step. At
box `j`, the slice coordinate is transverse to the flow at the point where the step enters the box,
so by `Flow.exists_forall_eq_zero_of_apply_flow_mem_of_isCompl` an orbit near that point meets
the slice `pr ⁻¹' H` at most once in a time `|t| < ε`. -/
theorem exists_forall_eq_zero_of_apply_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ∃ ε > (0 : ℝ), ∃ N : ℕ → Set M,
      (∀ j < k, N (j + 1) ∈ 𝓝 (negGradientFlow g hf (T (j + 1)) (w j))) ∧
      ∀ c : Chains M (k + 1), ∀ y ∈ S, μ c = m (c.2.1, y) →
        (∀ j : Fin (k + 1), 0 < (j : ℕ) → (c.2.2 j).1 ∈ N j) →
        ∀ t : ℕ → ℝ, (∀ j, k < j → t j = 0) → (∀ j, |t j| < ε) → ∀ y' ∈ S,
        μ (c.flowMove (negGradientFlow g hf) t) =
          m ((c.flowMove (negGradientFlow g hf) t).2.1, y') →
        ∀ j, 0 < j → t j = 0 := by
  induction ht with
  | zero =>
    exact ⟨1, one_pos, fun _ ↦ univ, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ htk _ _ _ _ j hj ↦ htk j hj⟩
  | @succ w ρ₀ r T Γ k a Y _ S G P X _ A m μ γ h T₀ W _ _ _ z pr H ρ₂ r' T' δ₁' τ₁ a' T₁ ε' G' Γ'
      h₁ P' ν _ _ _ _ _ _ _ _ _ _ _ _ hπ hπ0 hK hw _ _ _ _ ih =>
    obtain ⟨ε, hε, N, hN, huniq⟩ := ih
    -- At box `k + 1`, the orbits near the entrance point of the step meet the slice
    -- `pr ∘ readStable ∈ H` at most once in a small time.
    obtain ⟨ε₁, hε₁, U, hU, hxU, hτ⟩ := by
      let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      exact Flow.exists_forall_eq_zero_of_apply_flow_mem_of_isCompl
        (contMDiff_neg_mgradient_one hf)
        (flowOf_neg_mgradient_eq_negGradientFlow g hf) hπ (hπ0 ▸ H.zero_mem) hw hK
    refine ⟨min ε ε₁, lt_min hε hε₁, Function.update N (k + 1) U, fun j hj ↦ ?_,
      fun ⟨x₀, τc, pc⟩ y hy hμ hcN t htk htε y' hy' hμ' ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega : j + 1 ≠ k + 1),
          Function.update_of_ne (by omega : j + 1 ≠ k + 1), Function.update_of_ne hj.ne]
        exact hN j hj
      · rw [Function.update_self, Function.update_self, Function.update_self]
        exact hU.mem_nhds hxU
    obtain ⟨τ, b, rfl⟩ : ∃ τ b, τc = Fin.snoc τ b :=
      ⟨Fin.init τc, τc (Fin.last _), (Fin.snoc_init_self τc).symm⟩
    obtain ⟨p, q, rfl⟩ : ∃ p q, pc = Fin.snoc p q :=
      ⟨Fin.init pc, pc (Fin.last _), (Fin.snoc_init_self pc).symm⟩
    dsimp only at hcN
    -- The members give the member of the first `k + 1` pieces and the slice coordinate of the
    -- entrance point into box `k + 1`, which lies in `H`; for the moved chain, by
    -- `Chains.flowMove_snoc`, those of the first `k + 1` pieces moved by `t`.
    set c' := Chains.flowMove (negGradientFlow g hf) t ((x₀, τ, p) : Chains M (k + 1))
    simp only [Prod.mk.injEq, Chains.flowMove_snoc, Fin.init_snoc, Fin.snoc_last] at hμ hμ'
    obtain ⟨-, hμ₁, hμ₂⟩ := hμ
    obtain ⟨-, hμ₁', hμ₂'⟩ := hμ'
    have hc' : ((x₀, c'.2.1, c'.2.2) : Chains M (k + 1)) = c' :=
      Prod.ext (Chains.flowMove_fst (negGradientFlow g hf) t (x₀, τ, p)).symm rfl
    rw [hc'] at hμ₁'
    have he : q.1 ∈ U := by
      simpa only [Fin.snoc_last, Fin.val_last, Function.update_self] using
        hcN (Fin.last (k + 1)) (by simp)
    -- So the time of the move at box `k + 1`, at which the orbit is again on the slice, is `0`.
    have htk1 : t (k + 1) = 0 := by
      refine hτ _ he (by rw [hμ₂]; exact hy.2.2) _ ((htε _).trans_le (min_le_right _ _)) ?_
      rw [hμ₂']
      exact hy'.2.2
    -- The first `k + 1` pieces, moved by the same times, by induction: their member is that of
    -- the data before the step, and the time at box `k + 1` vanishes.
    refine huniq (x₀, τ, p) y.1 hy.1 hμ₁ (fun i hi ↦ ?_) t
      (fun i hi ↦ ?_) (fun i ↦ (htε i).trans_le (min_le_left _ _)) y'.1 hy'.1 hμ₁'
    · have := hcN i.castSucc hi
      rwa [Fin.snoc_castSucc, Fin.val_castSucc, Function.update_of_ne (by omega)] at this
    · rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | hi
      · exact htk1
      · exact htk i hi

/-- **Uniqueness of the partner.** For a chart `P` of the induction through the first `k + 1`
boxes, whose steps start from the exit points `w j`, there are `ε > 0` and sets `N j` of points,
for `1 ≤ j ≤ k` a neighbourhood of the point `φ (T j) (w (j - 1))` at which the orbit of
`w (j - 1)` enters box `j` (`φ` the negative gradient flow), with the following property. Let `q`
and `q'` be points of the cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` of the chart, such that
the piece `j` of `P q` enters box `j` at a point of `N j` for `1 ≤ j ≤ k`, and let `t j` be times
with `|t j| < ε`, `t 0 = 0` and `t j = 0` for `j > k`. If `P q'` is the chain `P q` moved by these
times, `(P q).flowMove φ t` (`BoxChainData.Chains.flowMove`), with the same first point, the box
parameters `(P q).2.1 j * exp (t j - t (j + 1))` and the pieces
`(φ (t j) ((P q).2.2 j).1, φ (t (j + 1)) ((P q).2.2 j).2)`, then `q' = q`.

So the partner that `BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`
gives to a chain near the broken chain is unique for small times: it is one point of the cube. -/
theorem exists_forall_eq_of_apply_eq_negGradientFlow
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ∃ ε > (0 : ℝ), ∃ N : ℕ → Set M,
      (∀ j < k, N (j + 1) ∈ 𝓝 (negGradientFlow g hf (T (j + 1)) (w j))) ∧
      ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
      ∀ q' ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
        (∀ j : Fin (k + 1), 0 < (j : ℕ) → ((P q).2.2 j).1 ∈ N j) →
        ∀ t : ℕ → ℝ, t 0 = 0 → (∀ j, k < j → t j = 0) → (∀ j, |t j| < ε) →
        P q' = (P q).flowMove (negGradientFlow g hf) t → q' = q := by
  obtain ⟨ε, hε, N, hN, huniq⟩ := ht.exists_forall_eq_zero_of_apply_eq
  have hgc := ht.isGluingChart
  refine ⟨ε, hε, N, hN, fun q hq q' hq' hqN t ht0 htk htε hPq ↦ ?_⟩
  have hμ : μ (P q) = m ((P q).2.1, q.2.1) := by
    rw [hgc.isParamChart.snd_fst q hq]
    exact hgc.hasChainExitGraphs.apply_eq q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2
  have hμ' := hgc.hasChainExitGraphs.apply_eq q'.1 hq'.1 q'.2.1 hq'.2.1 q'.2.2 hq'.2.2
  have hτ' := hgc.isParamChart.snd_fst q' hq'
  rw [hPq] at hμ' hτ'
  rw [← hτ'] at hμ'
  -- All the times vanish, so the move is the identity.
  have h0 : t = 0 := funext fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ht0
    · exact huniq (P q) q.2.1 hq.2.1 hμ hqN t htk htε q'.2.1 hq'.2.1 hμ' j hj
  rw [h0, Chains.flowMove_zero] at hPq
  exact hgc.isParamChart.injOn hq' hq hPq

/-- **The times of a move between two values of the chart vanish, for any times.** For a chart
`P` of the induction through the first `k + 1` boxes, let `q` and `q'` be points of its cube
`[0, a] ^ (k + 1) × S × closedBall 0 (r k)` and `t j` times with `t j = 0` for `j > k`. If `P q'`
is the chain `P q` moved by these times, `(P q).flowMove φ t` (`BoxChainData.Chains.flowMove`,
`φ` the negative gradient flow), then `t j = 0` for every `j ≥ 1`.

No bound on the times and no condition on where the chains enter the boxes is needed: at the
step through box `j`, the entrance points into box `j` of all values of the chart on its cube
lie in a set where two points of one orbit with slice coordinates in the complement `H` of the
step are joined only by the time `0`. The first `j` pieces of a value of the chart are those of
a value of the chart before the step (`BoxChainData.IsSuccChart.exists_init_eq`), which gives
the induction. -/
theorem forall_eq_zero_of_apply_eq_flowMove
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
    ∀ q' ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
    ∀ t : ℕ → ℝ, (∀ j, k < j → t j = 0) →
      P q' = (P q).flowMove (negGradientFlow g hf) t → ∀ j, 0 < j → t j = 0 := by
  induction ht with
  | zero => exact fun _ _ _ _ _ htk _ j hj ↦ htk j hj
  | @succ w ρ₀ r T Γ k a Y _ S G P X _ A m μ γ h T₀ W _ _ _ z pr H ρ₂ r' T' δ₁' τ₁ a' T₁ ε' G' Γ'
      h₁ P' ν N hprev _ _ hs _ _ _ _ ha'a _ _ _ _ _ _ _ _ hNP' hN ih =>
    simp only [Function.update_self]
    intro q hq q' hq' t htk hPq
    -- The slice coordinate of the entrance point into box `k + 1` of a value of `P'` is recorded
    -- by its member, and lies in `H`.
    have hslice : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ ((S ×ˢ (closedBall 0 δ₁' ∩ H)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r'),
        pr ((D.B (k + 1)).readStable ((P' q).2.2 (Fin.last (k + 1))).1) ∈ H := fun q hq ↦ by
      have := congrArg (fun p ↦ p.2.2)
        (hs.hasChainExitGraphs.apply_eq q.1 hq.1 q.2.1 hq.2.1 q.2.2
          (by rw [r_updateBox_self]; exact hq.2.2))
      simp only at this
      rw [this]
      exact hq.2.1.2.2
    -- The entrance point of `P' q'` is that of `P' q` moved by `t (k + 1)`; so that time is `0`.
    have he : ((P' q').2.2 (Fin.last (k + 1))).1 =
        negGradientFlow g hf (t (k + 1)) ((P' q).2.2 (Fin.last (k + 1))).1 := by
      simp only [hPq, Chains.flowMove_snd_snd, Fin.val_last]
    have htk1 : t (k + 1) = 0 :=
      hN _ (hNP' q hq) _ (he ▸ hNP' q' hq') (hslice q hq) (he ▸ hslice q' hq')
    -- The first `k + 1` pieces are values of `P` on its cube, one moved from the other by `t`.
    obtain ⟨v, hv, hf₁, hp₁⟩ := hs.exists_init_eq q hq
    obtain ⟨v', hv', hf₁', hp₁'⟩ := hs.exists_init_eq q' hq'
    have hgc := hprev.isGluingChart
    have hq₁ : (Fin.init q.1, q.2.1.1, v) ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ
        (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)) :=
      ⟨fun j _ ↦ Icc_subset_Icc_right ha'a (hq.1 j.castSucc trivial), hq.2.1.1, hv⟩
    have hq₁' : (Fin.init q'.1, q'.2.1.1, v') ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ
        (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)) :=
      ⟨fun j _ ↦ Icc_subset_Icc_right ha'a (hq'.1 j.castSucc trivial), hq'.2.1.1, hv'⟩
    refine ih _ hq₁ _ hq₁' t (fun j hj ↦ ?_) ?_
    · rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | hj
      exacts [htk1, htk j hj]
    have hτ := hs.isParamChart.snd_fst q (by rwa [r_updateBox_self])
    have hτ' := hs.isParamChart.snd_fst q' (by rwa [r_updateBox_self])
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Chains.flowMove_fst, ← hf₁', ← hf₁, hPq, Chains.flowMove_fst]
    · rw [hgc.isParamChart.snd_fst _ hq₁', Chains.flowMove_snd_fst,
        hgc.isParamChart.snd_fst _ hq₁, ← hτ', hPq, Chains.flowMove_snd_fst, hτ]
      funext j
      simp only [Fin.init, Fin.val_castSucc]
    · rw [← hp₁', hPq, Chains.flowMove_snd_snd, Chains.flowMove_snd_snd, ← hp₁]
      funext j
      simp only [Fin.init, Fin.val_castSucc]

/-- **Uniqueness of the partner, for any times.** For a chart `P` of the induction through the
first `k + 1` boxes, let `q` and `q'` be points of its cube
`[0, a] ^ (k + 1) × S × closedBall 0 (r k)` and `t j` times with `t 0 = 0` and `t j = 0` for
`j > k`. If `P q'` is the chain `P q` moved by these times, `(P q).flowMove φ t`
(`BoxChainData.Chains.flowMove`, `φ` the negative gradient flow), then `q' = q`.

Unlike `BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow`, there is no
bound on the times and no condition on where the chains enter the boxes. -/
theorem eq_of_apply_eq_flowMove (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    {q q' : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable}
    (hq : q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)))
    (hq' : q' ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)))
    {t : ℕ → ℝ} (ht0 : t 0 = 0) (htk : ∀ j, k < j → t j = 0)
    (hPq : P q' = (P q).flowMove (negGradientFlow g hf) t) : q' = q := by
  have h0 : t = 0 := funext fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ht0
    · exact ht.forall_eq_zero_of_apply_eq_flowMove q hq q' hq' t htk hPq j hj
  rw [h0, Chains.flowMove_zero] at hPq
  exact ht.isGluingChart.isParamChart.injOn hq' hq hPq

end IsGluingTower

/-- **The gluing through the first `n + 1` boxes.** Let the critical points `c 1, …, c (n + 1)`
of `D` be joined by the orbits of a broken trajectory: for `j < n`, the point `x j` lies in the
unstable set of `c (j + 1)` and its forward orbit tends to `c (j + 2)`. Assume at box `0` the
hypotheses of the base chart `BoxChainData.exists_isParamChart_zero`, for a compact set `S` of
nonzero stable vectors of norm at most `r 0` and the base disc `Γ 0 = D.baseDisc`, with `Φ 0` a
flow on the box of radius `r 0` forward and backward in time (`SymplecticGeometry.IsBoxFlow`),
and at each step `j < n` the hypotheses of `BoxChainData.IsParamChart.exists_succ_of_brokenChain`:
the Morse data at `c (j + 1)` and `c (j + 2)`, the chart radii `ρ j` and `ρ' j > 0`,
`r (j + 1) > 0`, the reading of the boxes `j` and `j + 1`, that `Φ (j + 1)` is a flow on every
small enough box forward and backward in time (`SymplecticGeometry.IsBoxFlow`, the hypothesis
`hflow`), and, for every slope bound, the box estimates and the slab estimates on every small
enough box (the hypothesis `hest`). The radius `ρ j > 0` is the one inside which the exit vector
of box `j` on the orbit through `x j` is chosen.

Then there are new entrance radii `ρ₀'`, radii `r'` and transition times `T'`, equal to those of
`D` at box `0` and at the boxes after `n`, with `0 < r' j` for `j ≤ n`, `r' j ≤ r j` for all `j`
and `ρ₀' j ∈ (0, r' j]` for `1 ≤ j ≤ n`, discs `Γ'` with `Γ' 0 = Γ 0`, a type `Y` of
parameters in the universe of `E` with a compact set `S'`, a map `ι` from the stable vectors of
box `0` to `Y`, points `w j`, a map `P` and exit graphs such that `P` is the chart of the
induction through the first `n + 1`
boxes for the data `D'` of `D` with these fields, over the base set `S`
(`BoxChainData.IsGluingTower`): it is reached from a chart of `D` at box `0` by steps through
the boxes `1, …, n`, the step through box `j + 1` from the point `w j` of an exit vector of box
`j`, which lies on the orbit through `x j`
(`BoxChainData.IsGluingTower.exists_eq_negGradientFlow`). In particular `P` has the properties
of `BoxChainData.IsGluingChart`
(`BoxChainData.IsGluingTower.isGluingChart`), and each of these steps gives the hypotheses of
`BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds` on its chart, the step and
its new box, but the reading of the flow by the updated data, which follows from
`BoxChainData.ReadsFlow.of_le` and `BoxChainData.IsGluingTower.r_le`. For `y ∈ S` and
`‖v‖ ≤ r' n`, `ι y ∈ S'` and the chain `P (0, ι y, v)` is broken along the given trajectory: it
starts at the point that the transition into box `0` carries to the point read from `(y, 0)` and
enters box `0` there, its piece `j < n` leaves box `j` at `w j`, and its last piece leaves box
`n` at the point read from `(0, v)`. By
`BoxChainData.IsGluingTower.exists_forall_mem_of_mem_paramChains`, the member map of `P` sends
into its set of members every chain of `D'` near the broken chain whose entrance point into box
`0` has its stable reading in `S`, and by
`BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`, such a chain with small
box parameters, its entrance points and the exit points before them moved along their orbits by
small times, is a value of `P` at box parameters in the cube of the tower; by
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow`, that value is unique for
small times, and by `BoxChainData.IsGluingTower.eq_of_apply_eq_flowMove` it is unique
whatever the times. -/
theorem exists_isParamChart_of_brokenChain (hMS : IsMorseSmaleGradient g f) (n : ℕ)
    (hc : ∀ j ≤ n, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (j + 1)) = 0)
    (hnd : ∀ j < n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1 + 1)))
    (hind : ∀ j < n, 0 < manifoldMorseIndex 𝓘(ℝ, E) f (D.c (j + 1 + 1)))
    (hind' : ∀ j < n, manifoldMorseIndex 𝓘(ℝ, E) f (D.c (j + 1 + 1)) < Module.finrank ℝ E)
    {ρ ρ' : ℕ → ℝ} (hρ : ∀ j < n, 0 < ρ j) (hρ' : ∀ j < n, 0 < ρ' j)
    (hρq : ∀ j < n, closedBall (0 : E) (ρ j) ⊆ (D.B j).q.target)
    (hU : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ j),
      ((D.B j).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)) ↔
        (D.B j).P w = 0))
    (hρq' : ∀ j < n, closedBall (0 : E) (ρ' j) ⊆ (D.B (j + 1)).q.target)
    (hS' : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ' j),
      ((D.B (j + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (j + 1 + 1)) ↔
        w ∈ range (D.B (j + 1)).P))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hΦ : D.ReadsFlow) (hr : ∀ j < n, 0 < D.r (j + 1))
    (hread : ∀ j ≤ n, MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hSs : ∀ j ≤ n, ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hUu : ∀ j ≤ n, ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hΦ₀ : IsBoxFlow (D.Φ 0) (D.r 0))
    {σ : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ 0) (D.r 0) σ)
    {κ ε : ℝ≥0} {L : (D.B 0).unstable ≃L[ℝ] (D.B 0).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ 0 1) (D.r 0) κ ε L)
    {θ : ℝ≥0} (hκ : κ < 1) (hθ : 1 < θ)
    (hθσ : θ + ε * (1 + σ) ≤ ‖(L.symm : (D.B 0).unstable →L[ℝ] (D.B 0).unstable)‖₊⁻¹)
    (hσ : κ * σ + ε ≤ θ * σ) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hflow : ∀ j < n, ∀ᶠ δ in 𝓝[>] 0, IsBoxFlow (D.Φ (j + 1)) δ)
    (hest : ∀ j < n, ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
      (L : (D.B (j + 1)).unstable ≃L[ℝ] (D.B (j + 1)).unstable),
      κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
      θ + ε * (1 + S₁) ≤
        ‖(L.symm : (D.B (j + 1)).unstable →L[ℝ] (D.B (j + 1)).unstable)‖₊⁻¹ ∧
      κ * S₁ + ε ≤ θ * S₁ ∧
      ∀ᶠ δ in 𝓝[>] 0, FlowBoxEstimates (D.Φ (j + 1)) δ S₁ ∧
        SlabBoxEstimates (D.Φ (j + 1) 1) δ κ ε L)
    {x : ℕ → M} (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    {S : Set (D.B 0).stable} (hSc : IsCompact S) (hS0 : (0 : (D.B 0).stable) ∉ S)
    (hSr : S ⊆ closedBall 0 (D.r 0)) (hΓ : Γ 0 = D.baseDisc) :
    ∃ ρ₀' r' T' : ℕ → ℝ,
      (∀ j, (j = 0 ∨ n < j) → ρ₀' j = D.ρ₀ j ∧ r' j = D.r j ∧ T' j = D.T j) ∧
      (∀ j ≤ n, 0 < r' j) ∧ (∀ j, r' j ≤ D.r j) ∧
      (∀ j, 0 < j → j ≤ n → ρ₀' j ∈ Ioc 0 (r' j)) ∧
      ∃ Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable →
        (D.B j).stable, Γ' 0 = Γ 0 ∧
      ∃ (w : ℕ → M) (Y : Type u) (_ : TopologicalSpace Y) (S' : Set Y) (ι : (D.B 0).stable → Y)
        (a : ℝ) (G : Set (Chains M (n + 1)))
        (P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1))
        (X : Type u) (_ : TopologicalSpace X) (A : Set X) (m : (Fin (n + 1) → ℝ) × Y → X)
        (μ : Chains M (n + 1) → X) (γ : X → (D.B n).unstable → (D.B n).stable)
        (h : X → ℝ → (D.B n).unstable → (D.B n).stable) (T₀ : ℝ),
        D.IsGluingTower x S w ρ₀' r' T' Γ' n a S' G P A m μ γ h T₀ ∧
        (∀ y ∈ S, ι y ∈ S' ∧ ∀ v ∈ closedBall (0 : (D.B n).unstable) (r' n),
          (P (0, ι y, v)).1 = negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)) ∧
          ((P (0, ι y, v)).2.2 0).1 = (D.B 0).read (y, 0) ∧
          (∀ j : Fin n, ((P (0, ι y, v)).2.2 j.castSucc).2 = w j) ∧
          ((P (0, ι y, v)).2.2 (Fin.last n)).2 = (D.B n).read (0, v)) := by
  induction n with
  | zero =>
    obtain ⟨T, hT, P, h, hP, hE, hbr, hcov⟩ := D.exists_isParamChart_zero hΦ (hread 0 le_rfl)
      hΦ₀.isBoxSemiflow hΦ₀.continuousOn_Icc_zero_one hΦs hΦ₁ hκ hθ hθσ hσ hρ₀ hρ₀r (hSs 0 le_rfl)
      (hUu 0 le_rfl) hSc hS0 hSr hΓ
    refine ⟨D.ρ₀, D.r, D.T, fun _ _ ↦ ⟨rfl, rfl, rfl⟩,
      fun j hj ↦ (Nat.le_zero.1 hj).symm ▸ hρ₀.trans_le hρ₀r, fun _ ↦ le_rfl,
      fun j hj hj' ↦ absurd hj' (by omega), Γ, rfl, x, _, _, S, id, _, _, P, _, _, _, _, _, _, _,
      _,
      .zero ⟨hP, hE, D.isDeterminedByLastEntrance_zero hP.mem_paramChains,
        D.isIndependentOfExitAtBrokenLast_zero hbr, Real.exp_le_one_iff.2 (neg_nonpos.2 hT),
        fun _ _ _ _ _ _ ↦ rfl, fun _ hp _ _ ↦ hSr hp, hρ₀r, hΦ₀, hread 0 le_rfl⟩ hcov,
      fun y hy ↦ ⟨hy, fun v hv ↦ ?_⟩⟩
    rw [id, hbr y hy v hv]
    exact ⟨rfl, rfl, fun j ↦ j.elim0, rfl⟩
  | succ k ih =>
    -- The induction through the boxes `0, …, k`, from the families restricted to `j < k`.
    obtain ⟨ρ₀k, rk, Tk, hagree, hpos, hle, hρ₀k, Γk, hΓk, wk, Y, _, S', ι, a, G, P, X, _, A, m, μ,
      γ, h, T₀, ht, hbr⟩ :=
      ih (fun j _ ↦ hc j (by omega)) (fun j _ ↦ hnd j (by omega)) (fun j _ ↦ hind j (by omega))
        (fun j _ ↦ hind' j (by omega)) (fun j _ ↦ hρ j (by omega)) (fun j _ ↦ hρ' j (by omega))
        (fun j _ ↦ hρq j (by omega)) (fun j _ ↦ hU j (by omega)) (fun j _ ↦ hρq' j (by omega))
        (fun j _ ↦ hS' j (by omega)) (fun j _ ↦ hcc j (by omega)) (fun j _ ↦ hr j (by omega))
        (fun j _ ↦ hread j (by omega)) (fun j _ ↦ hSs j (by omega)) (fun j _ ↦ hUu j (by omega))
        (fun j _ ↦ hflow j (by omega)) (fun j _ ↦ hest j (by omega)) (fun j _ ↦ hx j (by omega))
        (fun j _ ↦ hx' j (by omega))
    have hgc := ht.isGluingChart
    have hk1 : rk (k + 1) = D.r (k + 1) := (hagree (k + 1) (Or.inr (by omega))).2.1
    -- The exit vector `z` of box `k` on the orbit through `x k`, reached from `x k` at time `t₀`.
    obtain ⟨z, t₀, hzr, hzρ, hzx, hz⟩ :=
      (D.B k).exists_unstableEquivKer_tendsto_negGradientFlow (hρ k (by omega))
        (fun w hw ↦ (hU k (by omega) w hw).1) (hx k (by omega)) (hx' k (by omega))
        (hpos k (by omega))
    -- The step at box `k + 1`, applied to the data with the boxes `1, …, k` already changed.
    obtain ⟨r'', T, C, hC, pr, ⟨_, hpr⟩, H, -, ⟨hπ, -, hw, hK⟩, Hs⟩ :=
      IsParamChart.exists_succ_of_brokenChain (D := { D with ρ₀ := ρ₀k, r := rk, T := Tk }) hMS
        (hc k (by omega)) (hc (k + 1) le_rfl) (hnd k (by omega)) (hind k (by omega))
        (hind' k (by omega)) (hρ' k (by omega)) (hρq k (by omega)) (hU k (by omega))
        (hρq' k (by omega)) (hS' k (by omega)) (hcc k (by omega)) hzr hzρ hz (hΦ.of_le hle)
        hgc.mapsTo_addL ((hr k (by omega)).trans_eq hk1.symm)
        ((hread (k + 1) le_rfl).mono (prod_mono (closedBall_subset_closedBall hk1.le)
          (closedBall_subset_closedBall hk1.le)) subset_rfl)
        (fun y hy ↦ hSs (k + 1) le_rfl y (hy.trans hk1.le))
        (fun y hy ↦ hUu (k + 1) le_rfl y (hy.trans hk1.le)) (hflow k (by omega))
        (hest k (by omega)) hgc.isParamChart hgc.hasChainExitGraphs
    have hπ0 := (D.B (k + 1)).apply_readStable_eq_zero_of_forall_eq_projectionOnto hC hpr
    -- Near the entrance point into box `k + 1`, an orbit meets the slice `pr ∘ readStable ∈ H` at
    -- most once in a time `|t| < ε₁`, and two points of one orbit are joined by such a time, as
    -- the entrance point is not critical.
    obtain ⟨ε₁, hε₁, U, hU, hxU, hτ⟩ := by
      let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      exact Flow.exists_forall_eq_zero_of_apply_flow_mem_of_isCompl
        (contMDiff_neg_mgradient_one hf)
        (flowOf_neg_mgradient_eq_negGradientFlow g hf) hπ (hπ0 ▸ H.zero_mem) hw hK
    have hcrit : negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)) ∉
        criticalPoints 𝓘(ℝ, E) f := by
      let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      exact fun hcr ↦ hw (by
        rw [mgradient_eq_zero_iff.2 (mem_criticalPoints.1 hcr), neg_zero, map_zero])
    obtain ⟨V, hV, hVε⟩ :=
      exists_mem_nhds_forall_abs_lt_of_negGradientFlow_mem (g := g) hf hcrit hε₁
    obtain ⟨ρ₂, δ₁', hδ₁', τ₁, -, a', ha', T₁, Γ', h₁, P', ε', hε', ν, hρ₂, -, hr''le, hbox,
      hread₁, hs, -, -, hO⟩ := Hs (U ∩ V) (inter_mem (hU.mem_nhds hxU) hV)
    obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ :=
      update_fields (T := T) hagree hpos hle hρ₀k hρ₂ (hr''le.trans_eq hk1)
    refine ⟨Function.update ρ₀k (k + 1) ρ₂, Function.update rk (k + 1) r'',
      Function.update Tk (k + 1) T, hf₁, hf₂, hf₃, hf₄,
      _, (Function.update_of_ne (by omega) _ _).trans hΓk, _, _, _, _, fun y ↦ (ι y, 0), _, _,
      P', _, _, _, _, _, _, _, _,
      .succ ht hzr ⟨t₀, hzx⟩ hs hρ₂.1 hρ₂.2 (hr''le.trans_eq hk1) ha'.1 ha'.2 hε' hδ₁' hπ
        hπ0 hK hw hbox hread₁ hO (fun y hy s hys hyH hsH ↦
          hτ y hy.1 hyH s (hVε y hy.2 s hys.2) hsH), fun y hy ↦ ?_⟩
    -- The broken chain at `τ = 0`: its first `k + 1` pieces are those of `P (0, ι y, z)`.
    obtain ⟨hyS, hyv⟩ := hbr y hy
    refine ⟨⟨hyS, mem_closedBall_self hδ₁'.le, H.zero_mem⟩, fun v hv ↦ ?_⟩
    have hv' : v ∈ closedBall 0 r'' := by rwa [Function.update_self] at hv
    obtain ⟨e₁, e₂⟩ := hs.broken (ι y) hyS v hv'
    obtain ⟨f₁, f₂, f₃, f₄⟩ := hyv z (mem_closedBall_zero_iff.2 hzr.le)
    have hpiece : ∀ j : Fin (k + 1),
        (P' (0, (ι y, 0), v)).2.2 j.castSucc = (P (0, ι y, z)).2.2 j :=
      congrFun e₂
    refine ⟨e₁.trans f₁, by rw [← Fin.castSucc_zero, hpiece, f₂], fun j ↦ ?_,
      hs.hasChainExitGraphs.snd_last_eq_read_zero (τ := 0) (fun _ _ ↦ ⟨le_rfl, ha'.1.le⟩)
        (Pi.zero_apply _)
        ⟨hyS, mem_closedBall_self hδ₁'.le, H.zero_mem⟩ hv⟩
    -- Piece `j ≤ k` leaves box `j` at `w j`; for `j = k`, at the point of `z`.
    rw [hpiece]
    induction j using Fin.lastCases with
    | last =>
      rw [f₄, NegGradientBoxChart.read_zero_left, Fin.val_last, Function.update_self]
    | cast i =>
      rw [f₃ i, Fin.val_castSucc, Function.update_of_ne i.isLt.ne]

end BoxChainData

end SymplecticGeometry

end
