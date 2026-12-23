/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainBase
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Succ
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Icc
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainPassage
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TransportedTangent
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field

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
  `BoxChainData.IsParamChart.exists_succ`. The slice coordinate, cut to that complement, is a
  section transverse to the flow at the entrance point of the new box, in the form that
  `Flow.exists_continuousOn_apply_flow_mem_of_isCompl` asks for.
* `SymplecticGeometry.NegGradientBoxChart.contMDiffAt_readStable_and_isCompl_span_mvfderiv`: the
  four hypotheses of `Flow.exists_continuousOn_apply_flow_mem_of_isCompl` for the slice
  coordinate at the entrance point, from the data of one transition between two box charts. It
  puts together `NegGradientBoxChart.contMDiffOn_stableEquivRange_readStable`,
  `NegGradientBoxChart.apply_readStable_eq_zero_of_forall_eq_projectionOnto` (the slice coordinate
  vanishes at the entrance point), `mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow` and
  `NegGradientBoxChart.deriv_comp_readStable_negGradientFlow_ne_zero`.
* `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain`: for every `n`, a
  parametrization with exit graphs of chains through the first `n + 1` boxes, for the data with
  the radii and transition times of the boxes `1, …, n` changed, whose chains at the parameter
  `τ = 0` are broken along the given trajectory.
* `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg`,
  `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos`:
  for the output of the step, moving the entrance point of the new box `k + 1` of a chain of the
  updated data along its orbit, for all box parameters, gives again such a chain, whose first
  `k + 1` pieces are again a value of the input parametrization with the same slice parameter
  `y`. These are the moves of `ParamChainMove/Icc.lean` for the step's data, discs and bound.
  `BoxChainData.IsSuccChart.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg_of_mem_ball`
  is the forward move for all short times, with no orbit hypothesis left, when the exit
  coordinate of box `k` and the disc of box `k + 1` leave room in their boxes.
* `BoxChainData.eventually_forall_flow_mem_of_read_eq_negGradientFlow_of_pos`,
  `BoxChainData.eventually_exists_flow_eq_of_read_eq_of_zero`: the orbit conditions in the last
  box that the backward move asks for, at a positive last parameter and at the parameter `0`,
  hold for all small times `t ≤ 0` when the entrance disc of the last box lies in the open box.
  They rest on
  `SymplecticGeometry.eventually_forall_flow_mem_and_flow_neg_flow_eq_of_mem_ball`.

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
  -- `pr` is a continuous affine map of the stable coordinate read in the range of `B'.P`.
  have hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _))
      1 (fun x ↦ pr (B'.readStable x)) x₁ := by
    simp only [hpr]
    exact ((LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ C hC)).contDiff.comp
      (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp x₁
      ((B'.contMDiffOn_stableEquivRange_readStable.of_le one_le_two).contMDiffAt
        (B'.q.open_source.mem_nhds hT))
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
unstable sets of `c (k + 2)` at the radius `r (k + 1) > 0`, and that it has, for every slope
bound `σ > 0`, constants with slope bound `S₁ ≥ σ` for which the flow `Φ (k + 1)` is a
continuous box semiflow with the box estimates on every small enough box, in the form of
`exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`.

Write `x₀` for the point of the exit vector `z`. Then there are an entrance radius
`ρ₂ ∈ (0, r']`, a radius `r' ∈ (0, r (k + 1)]` and a transition time `T` of box `k + 1` such
that the entrance point `φ T x₀` is read by the chart of box `k + 1` in the range of its
projection, as the vector `z₀`, and, for the tangent space `V` that `T` gives
(`NegGradientBoxChart.transportedTangent`) and the slice space `W = V.comap inl`, there are a
complement `C` of `W` and the slice coordinate `pr`, the projection of `w - z₀` onto `W` along
`C`; a complement `H` in `W` of the line spanned by the velocity at time `0` of `pr` along the
orbit through `φ T x₀`, such that `π = pr ∘ readStable` (`readStable` of box `k + 1`) is `C¹`
at `φ T x₀` with `π (φ T x₀) ∈ H`, and its derivative there along `-∇f`, for the metric `g`, is
nonzero and spans a line complementary to `H` (the hypotheses of
`Flow.exists_continuousOn_apply_flow_mem_of_isCompl`); and `δ₁' > 0`, `τ₁ > 0`, `a' ∈ (0, a]` with
`a' ≤ τ₁`, `T₁`, discs `Γ'`, exit graphs `h₁`, a map `P'`, `ε' > 0` and an exit coordinate `ν`
that form a step through box `k + 1` for `D' = D.updateBox (k + 1) ρ₂ r' T`
(`BoxChainData.IsSuccChart`), with the compact set `S' = S × (closedBall 0 δ₁' ∩ H)` of
parameters and, as the chains that `P'` parametrizes, the image of the positive part of its cube
over `S'`. So over `S'`, `P'` has the exit graphs `h₁` along it, and its first point and
first `k + 1` pieces are determined by the entrance point of its last piece and do not depend on
its exit when the last box parameter vanishes; its other clauses are those of
`BoxChainData.IsParamChart.exists_succ`, over the whole ball `closedBall 0 δ₁'` of slices.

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
    (hest : ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
      (L : (D.B (k + 1)).unstable ≃L[ℝ] (D.B (k + 1)).unstable),
      κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
      θ + ε * (1 + S₁) ≤
        ‖(L.symm : (D.B (k + 1)).unstable →L[ℝ] (D.B (k + 1)).unstable)‖₊⁻¹ ∧
      κ * S₁ + ε ≤ θ * S₁ ∧
      ∀ᶠ δ in 𝓝[>] 0, IsBoxSemiflow (D.Φ (k + 1)) δ ∧
        ContinuousOn
          (fun q : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) q.1 q.2)
          (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) δ ×ˢ
            closedBall (0 : (D.B (k + 1)).unstable) δ)) ∧
        FlowBoxEstimates (D.Φ (k + 1)) δ S₁ ∧ SlabBoxEstimates (D.Φ (k + 1) 1) δ κ ε L)
    {Y : Type*} [TopologicalSpace Y] {a : ℝ} {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {X : Type*} [TopologicalSpace X] {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) :
    ∃ ρ₂ r' T : ℝ, ∃ C : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E)),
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
    ∃ δ₁' > (0 : ℝ), ∃ τ₁ > (0 : ℝ), ∃ a' ∈ Ioc 0 a, ∃ T₁ : ℝ,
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
      ρ₂ ∈ Ioc 0 r' ∧ 0 < r' ∧ r' ≤ D.r (k + 1) ∧
      D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr (S ×ˢ (closedBall 0 δ₁' ∩ H))
        (P' '' ((univ.pi fun _ ↦ Ioc 0 a') ×ˢ ((S ×ˢ (closedBall 0 δ₁' ∩ H)) ×ˢ
          closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).r (k + 1))))) δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν := by
  set x₀ := (D.B k).q.symm ((D.B k).unstableEquivKer z)
  -- The slope `L'` and the time `T₂`, from the step with the slope chosen first.
  obtain ⟨L', T₂, -, Hs⟩ := IsParamChart.exists_succ D hMS hc hc' hnd' hind hind' hρ' hρq hU hρq'
    hS' hzδ hzρ hz hΦ hread hP hE
  -- The constants of box `k + 1` for a slope bound above `L'`, and then the radius `r'`, small
  -- enough for the box estimates at that slope.
  obtain ⟨κ, θ, ε, S₁, L, hκ, hθ, hσ, hθS, hS, hev⟩ := hest (L' + 1) (by positivity)
  obtain ⟨r', ⟨hΦ', hΦc', hΦs, hΦ₁⟩, hr'⟩ :=
    (hev.and (Ioc_mem_nhdsGT hr₁)).exists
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
  obtain ⟨δ₁', hδ₁', δ₂', hδ₂', Hs⟩ := Hs r' hr'.2
    (hread'.mono (prod_mono (closedBall_subset_closedBall hr'.2)
      (closedBall_subset_closedBall hr'.2)) subset_rfl) hΦ' hΦc'
    (fun y hy ↦ hSs y (hy.trans hr'.2)) (fun y hy ↦ hUu y (hy.trans hr'.2)) hR
  -- The entrance radius `ρ₂`.
  set ρ₂ := min δ₂' r'
  obtain ⟨τ₁, hτ₁, a', ha', T₁, Γ', h₁, P', ε', hε', ν, hs⟩ :=
    Hs ρ₂ ⟨lt_min hδ₂' hr'.1, le_rfl⟩ hLS hΦs hΦ₁ hκ hθ hθS hS
  -- The complement `H` of the line of the velocity of the slice coordinate; the cut to `H` is
  -- by `IsParamChart.mono` and `HasChainExitGraphs.mono`.
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (ℝ ∙ deriv (fun t ↦ pr ((D.B (k + 1)).readStable
    (negGradientFlow g hf t (negGradientFlow g hf T x₀)))) 0)
  -- The slice coordinate is a transverse section of the flow at the entrance point.
  have hzρ' := mem_closedBall_zero_iff.2 hzρ.le
  have hsl := (D.B k).contMDiffAt_readStable_and_isCompl_span_mvfderiv (D.B (k + 1)) hcc
    (hρq hzρ') hzρ ((hU _ hzρ').2 ((D.B k).unstableEquivKer z).property) (fun w hw ↦ (hU w hw).1)
    (fun w hw ↦ (hS' w hw).1) hz hsrc hPT hTρ hC hpr hH
  refine ⟨ρ₂, r', T, C, hC, pr, ⟨hPT, hpr⟩, H, hH, hsl, δ₁', hδ₁', τ₁, hτ₁, a', ha', T₁, Γ', h₁, P',
    ε', hε', ν, ⟨lt_min hδ₂' hr'.1, min_le_right _ _⟩, hr'.1, hr'.2,
    { hs with
      isParamChart := hs.isParamChart.mono (hP.isCompact.prod
        ((isCompact_closedBall _ _).inter_right H.isClosed_of_finiteDimensional))
        (prod_mono subset_rfl inter_subset_left)
      hasChainExitGraphs := hs.hasChainExitGraphs.mono (prod_mono subset_rfl inter_subset_left)
      isDeterminedByLastEntrance :=
        hs.isDeterminedByLastEntrance.mono (prod_mono subset_rfl inter_subset_left)
      isIndependentOfExitAtBrokenLast :=
        hs.isIndependentOfExitAtBrokenLast.mono (prod_mono subset_rfl inter_subset_left) }⟩

/-- **The gluing through the first `n + 1` boxes.** Let the critical points `c 1, …, c (n + 1)`
of `D` be joined by the orbits of a broken trajectory: for `j < n`, the point `x j` lies in the
unstable set of `c (j + 1)` and its forward orbit tends to `c (j + 2)`. Assume at box `0` the
hypotheses of the base chart `BoxChainData.exists_isParamChart_zero`, for a compact set `S` of
nonzero stable vectors of norm at most `r 0` and the base disc `Γ 0 = D.baseDisc`, and at each
step `j < n` the hypotheses of `BoxChainData.IsParamChart.exists_succ_of_brokenChain`: the Morse
data at `c (j + 1)` and `c (j + 2)`, the chart radii `ρ j` and `ρ' j > 0`, `r (j + 1) > 0`, the
reading of the boxes `j` and `j + 1`, and the box estimates of box `j + 1` for every slope bound
on every small enough box. The radius `ρ j > 0` is the one inside which the exit vector of box
`j` on the orbit through `x j` is chosen.

Then there are new entrance radii `ρ₀'`, radii `r'` and transition times `T'`, equal to those of
`D` at box `0` and at the boxes after `n`, with `0 < r' j` for `j ≤ n`, `r' j ≤ r j` for all `j`
and `ρ₀' j ∈ (0, r' j]` for `1 ≤ j ≤ n`, and, for the data `D'` of `D` with these fields, discs
`Γ'`, a type `Y` of parameters in the universe of `E` with a compact set `S'`, a map `ι` from the
stable vectors of box `0` to `Y`, a map `P` and exit graphs such that `P` parametrizes chains of
`D'` through the first `n + 1` boxes (`BoxChainData.IsParamChart`) with exit graphs along it
(`BoxChainData.HasChainExitGraphs`), whose first point and first `n` pieces are determined by
the entrance point of the last piece (`BoxChainData.IsDeterminedByLastEntrance`) and do not
depend on the exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`). For
`y ∈ S`
and `‖v‖ ≤ r' n`, `ι y ∈ S'` and the chain
`P (0, ι y, v)` is broken along the given trajectory: it starts at the point that the transition
into box `0` carries to the point read from `(y, 0)` and enters box `0` there, its piece `j < n`
leaves box `j` at a point of the orbit through `x j`, and its last piece leaves box `n` at the
point read from `(0, v)`. -/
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
    (hΦb : IsBoxSemiflow (D.Φ 0) (D.r 0))
    (hΦc : ContinuousOn (fun q : ℝ × ((D.B 0).stable × (D.B 0).unstable) ↦ D.Φ 0 q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0))))
    {σ : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ 0) (D.r 0) σ)
    {κ ε : ℝ≥0} {L : (D.B 0).unstable ≃L[ℝ] (D.B 0).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ 0 1) (D.r 0) κ ε L)
    {θ : ℝ≥0} (hκ : κ < 1) (hθ : 1 < θ)
    (hθσ : θ + ε * (1 + σ) ≤ ‖(L.symm : (D.B 0).unstable →L[ℝ] (D.B 0).unstable)‖₊⁻¹)
    (hσ : κ * σ + ε ≤ θ * σ) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hest : ∀ j < n, ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
      (L : (D.B (j + 1)).unstable ≃L[ℝ] (D.B (j + 1)).unstable),
      κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
      θ + ε * (1 + S₁) ≤
        ‖(L.symm : (D.B (j + 1)).unstable →L[ℝ] (D.B (j + 1)).unstable)‖₊⁻¹ ∧
      κ * S₁ + ε ≤ θ * S₁ ∧
      ∀ᶠ δ in 𝓝[>] 0, IsBoxSemiflow (D.Φ (j + 1)) δ ∧
        ContinuousOn
          (fun q : ℝ × ((D.B (j + 1)).stable × (D.B (j + 1)).unstable) ↦ D.Φ (j + 1) q.1 q.2)
          (Icc 0 1 ×ˢ (closedBall (0 : (D.B (j + 1)).stable) δ ×ˢ
            closedBall (0 : (D.B (j + 1)).unstable) δ)) ∧
        FlowBoxEstimates (D.Φ (j + 1)) δ S₁ ∧ SlabBoxEstimates (D.Φ (j + 1) 1) δ κ ε L)
    {x : ℕ → M} (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    {S : Set (D.B 0).stable} (hSc : IsCompact S) (hS0 : (0 : (D.B 0).stable) ∉ S)
    (hSr : S ⊆ closedBall 0 (D.r 0)) (hΓ : Γ 0 = D.baseDisc) :
    ∃ ρ₀' r' T' : ℕ → ℝ,
      (∀ j, (j = 0 ∨ n < j) → ρ₀' j = D.ρ₀ j ∧ r' j = D.r j ∧ T' j = D.T j) ∧
      (∀ j ≤ n, 0 < r' j) ∧ (∀ j, r' j ≤ D.r j) ∧
      (∀ j, 0 < j → j ≤ n → ρ₀' j ∈ Ioc 0 (r' j)) ∧
      ∃ Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable →
        (D.B j).stable,
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (S' : Set Y) (ι : (D.B 0).stable → Y) (a : ℝ)
        (G : Set (Chains M (n + 1)))
        (P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1))
        (X : Type u) (_ : TopologicalSpace X) (A : Set X) (m : (Fin (n + 1) → ℝ) × Y → X)
        (μ : Chains M (n + 1) → X) (γ : X → (D.B n).unstable → (D.B n).stable)
        (h : X → ℝ → (D.B n).unstable → (D.B n).stable) (T₀ : ℝ),
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsParamChart Γ' n a S' G P ∧
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).HasChainExitGraphs
          n a S' P A m μ γ h T₀ ∧
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsDeterminedByLastEntrance
          n a S' P ∧
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsIndependentOfExitAtBrokenLast
          n a S' P ∧
        ∀ y ∈ S, ι y ∈ S' ∧ ∀ v ∈ closedBall (0 : (D.B n).unstable) (r' n),
          (P (0, ι y, v)).1 = negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)) ∧
          ((P (0, ι y, v)).2.2 0).1 = (D.B 0).read (y, 0) ∧
          (∀ j : Fin n, ∃ t : ℝ,
            ((P (0, ι y, v)).2.2 j.castSucc).2 = negGradientFlow g hf t (x j)) ∧
          ((P (0, ι y, v)).2.2 (Fin.last n)).2 = (D.B n).read (0, v) := by
  induction n with
  | zero =>
    obtain ⟨T, -, P, h, hP, hE, hbr⟩ := D.exists_isParamChart_zero hΦ (hread 0 le_rfl) hΦb hΦc
      hΦs hΦ₁ hκ hθ hθσ hσ hρ₀ hρ₀r (hSs 0 le_rfl) (hUu 0 le_rfl) hSc hS0 hSr hΓ
    refine ⟨D.ρ₀, D.r, D.T, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun j hj ↦ ?_, fun _ ↦ le_rfl,
      fun j hj hj' ↦ absurd hj' (by omega), Γ, _, _, S, id, _, _, P, _, _, _, _, _, _, _, _, hP,
      hE, D.isDeterminedByLastEntrance_zero hP.mem_paramChains,
      D.isIndependentOfExitAtBrokenLast_zero hbr, fun y hy ↦ ⟨hy, fun v hv ↦ ?_⟩⟩
    · rw [Nat.le_zero.1 hj]
      exact hρ₀.trans_le hρ₀r
    · rw [id, hbr y hy v hv]
      exact ⟨rfl, rfl, fun j ↦ j.elim0, rfl⟩
  | succ k ih =>
    -- The chart through the boxes `0, …, k`, from the families restricted to `j < k`.
    obtain ⟨ρ₀k, rk, Tk, hagree, hpos, hle, hρ₀k, Γk, Y, _, S', ι, a, G, P, X, _, A, m, μ, γ, h,
      T₀, hP, hE, -, -, hbr⟩ := ih (fun j hj ↦ hc j (by omega)) (fun j hj ↦ hnd j (by omega))
        (fun j hj ↦ hind j (by omega)) (fun j hj ↦ hind' j (by omega))
        (fun j hj ↦ hρ j (by omega)) (fun j hj ↦ hρ' j (by omega)) (fun j hj ↦ hρq j (by omega))
        (fun j hj ↦ hU j (by omega)) (fun j hj ↦ hρq' j (by omega))
        (fun j hj ↦ hS' j (by omega)) (fun j hj ↦ hcc j (by omega)) (fun j hj ↦ hr j (by omega))
        (fun j hj ↦ hread j (by omega)) (fun j hj ↦ hSs j (by omega))
        (fun j hj ↦ hUu j (by omega)) (fun j hj ↦ hest j (by omega))
        (fun j hj ↦ hx j (by omega)) (fun j hj ↦ hx' j (by omega))
    have hk1 : rk (k + 1) = D.r (k + 1) := (hagree (k + 1) (Or.inr (by omega))).2.1
    -- The exit vector `z` of box `k` on the orbit through `x k`, reached from `x k` at time `t₀`.
    obtain ⟨z, t₀, hzr, hzρ, hzx, hz⟩ :=
      (D.B k).exists_unstableEquivKer_tendsto_negGradientFlow (hρ k (by omega))
        (fun w hw ↦ (hU k (by omega) w hw).1) (hx k (by omega)) (hx' k (by omega))
        (hpos k (by omega))
    -- The step at box `k + 1`, applied to the data with the boxes `1, …, k` already changed.
    obtain ⟨ρ₂, r'', T, C, hC, pr, -, H, -, -, δ₁', hδ₁', τ₁, -, a', ha', T₁, Γ', h₁, P', ε', -, ν,
      hρ₂, hr''0, hr''le, hs⟩ :=
      IsParamChart.exists_succ_of_brokenChain (D := { D with ρ₀ := ρ₀k, r := rk, T := Tk }) hMS
        (hc k (by omega)) (hc (k + 1) le_rfl) (hnd k (by omega)) (hind k (by omega))
        (hind' k (by omega)) (hρ' k (by omega)) (hρq k (by omega)) (hU k (by omega))
        (hρq' k (by omega)) (hS' k (by omega)) (hcc k (by omega)) hzr hzρ hz (hΦ.of_le hle)
        ((hread k (by omega)).mono (prod_mono (closedBall_subset_closedBall (hle k))
          (closedBall_subset_closedBall (hle k))) subset_rfl)
        ((hr k (by omega)).trans_eq hk1.symm)
        ((hread (k + 1) le_rfl).mono (prod_mono (closedBall_subset_closedBall hk1.le)
          (closedBall_subset_closedBall hk1.le)) subset_rfl)
        (fun y hy ↦ hSs (k + 1) le_rfl y (hy.trans hk1.le))
        (fun y hy ↦ hUu (k + 1) le_rfl y (hy.trans hk1.le)) (hest k (by omega)) hP hE
    refine ⟨Function.update ρ₀k (k + 1) ρ₂, Function.update rk (k + 1) r'',
      Function.update Tk (k + 1) T, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_, fun j hj hj' ↦ ?_,
      _, _, _, _, fun y ↦ (ι y, 0), _, _, P', _, _, _, _, _, _, _, _, hs.isParamChart,
      hs.hasChainExitGraphs, hs.isDeterminedByLastEntrance, hs.isIndependentOfExitAtBrokenLast,
      fun y hy ↦ ?_⟩
    -- The new fields: they agree with the old ones away from box `k + 1`, and their bounds.
    · have hne : j ≠ k + 1 := by omega
      rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
      exact hagree j (by omega)
    · rcases eq_or_ne j (k + 1) with rfl | hne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hne]
        exact hpos j (by omega)
    · rcases eq_or_ne j (k + 1) with rfl | hne
      · rw [Function.update_self, ← hk1]
        exact hr''le
      · rw [Function.update_of_ne hne]
        exact hle j
    · rcases eq_or_ne j (k + 1) with rfl | hne
      · rwa [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact hρ₀k j hj (by omega)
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
    -- Piece `j ≤ k` leaves box `j` on the orbit through `x j`; for `j = k`, at the point of `z`.
    rw [hpiece]
    induction j using Fin.lastCases with
    | last =>
      refine ⟨t₀, ?_⟩
      rw [f₄, NegGradientBoxChart.read_eq_symm_add, map_zero, Submodule.coe_zero, zero_add, hzx,
        Fin.val_last]
    | cast i => exact f₃ i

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
`P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`, `τ k ≤ Real.exp (-T₀)`, `0 ≤ b`, `‖v‖ ≤ r k`
and `‖v - z‖ < ε'`. Let `ε > 0`.

Then for every time `t ≥ 0` close enough to `0` such that the new parameters
`τ k * Real.exp (-t)` and `b * Real.exp t` lie in `[0, a']`, `b * Real.exp t ≤ 1`, the orbit of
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
    (hPx : P (τ, y, v) = (x₀, τ, p)) (hb : 0 ≤ b) (hvz : ‖v - z‖ < ε') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → b * Real.exp t ≤ 1 →
      τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a' → b * Real.exp t ∈ Icc 0 a' →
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
  have hk : k < k + 1 := k.lt_succ_self
  have hrk : (D.updateBox (k + 1) ρ₂ r' T).r k = D.r k := D.r_updateBox_of_ne hk.ne _ _ _
  have hρk : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ k = D.ρ₀ k := D.ρ₀_updateBox_of_ne hk.ne _ _ _
  have hr₁ : (D.updateBox (k + 1) ρ₂ r' T).r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hρ₁ : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  have hT₁ : (D.updateBox (k + 1) ρ₂ r' T).T (k + 1) = T := D.T_updateBox_self _ _ _ _
  have hmA : m (τ, y) ∈ A := hE.mapsTo ⟨hτ, hy⟩
  have H := HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonneg hΦ
    (hE.updateBox hk ρ₂ r' T) ((hP.updateBox hk ρ₂ r' T).update_of_lt hk _)
    (hdet.updateBox hk ρ₂ r' T) (hind.updateBox hk ρ₂ r' T) (by rwa [hrk]) (by rwa [hrk])
    (by rwa [hρk, hrk]) (by rwa [hρk, hrk]) ha₁ hm (by rwa [hrk]) (by rwa [hr₁])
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
      exact ⟨s, u, by rwa [hρ₁], ⟨⟨hs₀.2.1, hs₀.2.2.trans hs.le_τ₁⟩, hmA, hs'⟩, he⟩) hε
  rw [hrk, hr₁, hρ₁] at H
  exact H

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
`b * Real.exp t ≤ 1`, so its conclusion holds with none of them left: for every such `t` for
which `τ k * Real.exp (-t)` and `b * Real.exp t` lie in `[0, a']`, the moved chain is again a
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
    (hPx : P (τ, y, v) = (x₀, τ, p)) (hb : 0 ≤ b) (hvz : ‖v - z‖ < ε') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → b * Real.exp t ≤ 1 →
      τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a' → b * Real.exp t ∈ Icc 0 a' →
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
    (mem_closedBall_zero_iff.2 hv.le) hPx hb hvz hε, H₁, H₃] with t H h₁ h₃ ht hbt htI hbtI
  refine H ht hbt htI hbtI h₁ (fun hb0 w hw z₁ hz₁ he ↦ ?_) h₃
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
point and first `k + 1` pieces are those of `P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`,
`0 ≤ b ≤ 1`, `‖v‖ < r k` and `‖v - z‖ < ε'`, and let `a' ≤ a`. Let `ε > 0`.

Then for every time `t ≤ 0` close enough to `0` such that `τ k * Real.exp (-t)` is at most
`Real.exp (-T₀)` and the new parameters `τ k * Real.exp (-t)` and `b * Real.exp t` lie in
`[0, a']`, and the orbit condition in box `k + 1` of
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
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : ‖v‖ < D.r k) (hPx : P (τ, y, v) = (x₀, τ, p)) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hvz : ‖v - z‖ < ε')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀) →
      τ (Fin.last k) * Real.exp (-t) ∈ Icc 0 a' → b * Real.exp t ∈ Icc 0 a' →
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
  have hk : k < k + 1 := k.lt_succ_self
  have hrk : (D.updateBox (k + 1) ρ₂ r' T).r k = D.r k := D.r_updateBox_of_ne hk.ne _ _ _
  have hρk : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ k = D.ρ₀ k := D.ρ₀_updateBox_of_ne hk.ne _ _ _
  have hr₁ : (D.updateBox (k + 1) ρ₂ r' T).r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hρ₁ : (D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  have hT₁ : (D.updateBox (k + 1) ρ₂ r' T).T (k + 1) = T := D.T_updateBox_self _ _ _ _
  have hmA : m (τ, y) ∈ A := hE.mapsTo ⟨hτ, hy⟩
  have H := HasChainExitGraphs.exists_snoc_negGradientFlow_mem_paramChains_of_nonpos hΦ
    (hE.updateBox hk ρ₂ r' T) ((hP.updateBox hk ρ₂ r' T).update_of_lt hk _)
    (hdet.updateBox hk ρ₂ r' T) (hind.updateBox hk ρ₂ r' T) (by rwa [hrk]) (by rwa [hrk])
    (by rwa [hrk]) (by rwa [hrk]) (by rwa [hrk]) (by rwa [hρk, hrk]) (by rwa [hρk, hrk]) ha₁ hm
    (by rwa [hrk]) (Function.update_self _ _ _) (Q := Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁')
    (fun q hq u hu ↦ by
      rw [hρ₁] at hu
      exact ⟨by rw [hT₁]; exact hs.negGradientFlow_read_eq q hq u hu, hs.pr_disc q hq u hu⟩)
    (fun q hq ↦ by
      rw [hρ₁, hr₁]
      exact (hs.mapsTo_disc q hq).mono_right (sdiff_subset.trans ball_subset_closedBall))
    (by rwa [hρ₁, hr₁]) (by rwa [hr₁]) hx hτ hy (by rwa [hrk]) hPx hb hb₁ hvz
    (fun s₀ hs₀ v'' hv'' ↦ by
      obtain ⟨s, hs', u, hu, he⟩ := hs.exists_exit_eq s₀ hs₀.2 _ hmA v'' hv''
      exact ⟨s, u, by rwa [hρ₁], ⟨⟨hs₀.2.1, hs₀.2.2.trans hs.le_τ₁⟩, hmA, hs'⟩, he⟩) hε
  rw [hrk, hr₁, hρ₁] at H
  filter_upwards [H] with t H ht htT htI hbtI
  exact H ht (htI.2.trans ha') htT htI hbtI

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
radii `r j` in place of `ρ₂ ≤ r'`. -/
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
  obtain ⟨-, -, hq, -⟩ := D.mem_pieceChains_snoc.1 hx
  rw [D.boxPieces_of_pos hb] at hq
  obtain ⟨w₀, hw₀, hseg, -, rfl⟩ := D.mem_segmentPieces.1 hq
  have hy₀ := hroom w₀ hw₀
  have hy₀K : (Γ j x₀ τ p b w₀, w₀) ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j) :=
    ⟨ball_subset_closedBall hy₀.1, ball_subset_closedBall hy₀.2⟩
  filter_upwards [eventually_forall_flow_mem_and_flow_neg_flow_eq_of_mem_ball
    (hΦj.map_zero _ hy₀K) (fun a b ↦ hadd a b _ hy₀K) (hcont _ hy₀K 0 ⟨le_rfl, zero_le_one⟩)
    hy₀] with t ht ht0 y hy hyq u hu
  obtain ⟨hback, hfwd, hret, hT⟩ := ht ht0
  have htK := hback t ⟨le_rfl, ht0⟩
  -- Box `j` reads `Φ j t` of the entrance coordinate as the flow of the entrance point.
  have hr := D.read_eq_negGradientFlow_read_of_nonpos hΦ ht0 hfwd
  rw [hret] at hr
  obtain rfl := (D.B j).injOn_read hread hy htK (hyq.trans hr.symm)
  exact hT _ hseg u hu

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
  obtain ⟨-, -, hq, -⟩ := D.mem_pieceChains_snoc.1 hx
  rw [D.boxPieces_of_nonpos le_rfl] at hq
  obtain ⟨-, -, -, rfl⟩ := hq
  have hy₀K : (Γ j x₀ τ p 0 0, (0 : (D.B j).unstable)) ∈
      closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j) :=
    ⟨ball_subset_closedBall hroom.1, ball_subset_closedBall hroom.2⟩
  filter_upwards [eventually_forall_flow_mem_and_flow_neg_flow_eq_of_mem_ball
    (hΦj.map_zero _ hy₀K) (fun a b ↦ hadd a b _ hy₀K) (hcont _ hy₀K 0 ⟨le_rfl, zero_le_one⟩)
    hroom, Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht ht1 ht0 z₁ hz₁ hzq
  obtain ⟨hback, hfwd, hret, -⟩ := ht ht0
  have htK := hback t ⟨le_rfl, ht0⟩
  -- The chart reads only one point of the box as `q.1`.
  rw [(D.B j).injOn_read hread
    (show (z₁, (0 : (D.B j).unstable)) ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j) from ⟨hz₁, ball_subset_closedBall hroom.2⟩)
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

end BoxChainData

end SymplecticGeometry

end
