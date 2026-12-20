/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.LevelCrossing
import SymplecticGeometry.Algebra.Order.Ring.Canonical
import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.TransitTime
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.LevelTransit

/-!
# Gluing through one box for the negative gradient flow

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric, whose Morse index is neither `0` nor the dimension, and read the negative
gradient flow on `Eₛ × Eᵤ` in a box chart at `c`, as in `Box/LambdaLemma.lean`. This file applies
the one-box gluing of `SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear` to that flow:
for a compact family `Q` of pairs of an entrance disc, a Lipschitz graph over `Eᵤ`, and an exit
disc, a Lipschitz graph over `Eₛ`, the closure of the pairs of an entrance and an exit point
joined by an orbit segment through a small box, of transit time at least `T`, is homeomorphic to
`[0, e ^ (-T)] × Q`, with the broken pairs at `0`. It also applies the exit graphs of
`SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph` to that flow: for a continuous
family of entrance discs alone, the exits after a long transit time form Lipschitz graphs over
`Eᵤ`, continuous in the transit parameter and the disc, and they are points of the negative
gradient flow on `M` reached from the entrance discs by orbit segments inside the chart.

## Main results

* `SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow`:
  the negative gradient flow read in the box chart is, on every small box, a semiflow `Φ` that
  satisfies the hypotheses of `SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs`
  and of `SymplecticGeometry.exists_graph_eq_exits` for a slope bound of the entrance discs as
  large as wanted. So, for one and the same `Φ`, slope bound and box, the exits of a continuous
  family of entrance discs form a continuous family of Lipschitz graphs over `Eᵤ` whose
  constants tend to `0` with `e ^ (-t)`, each exit is the time-`t` point of the negative
  gradient flow on `M` from a point of the entrance disc along an orbit segment in the chart,
  and, given exit discs too, the closure of the glued pairs is homeomorphic to
  `[0, e ^ (-T)] × Q`, and the time between two levels along the glued orbit of transit time `t`
  grows with slope near `1` in `t` for large `t` and differs from `t` by a bounded correction
  that is continuous along the glued pairs; read as `e ^ (-T')`, that time `T'` is again a
  gluing coordinate, by a homeomorphism of `[0, e ^ (-T)] × Q` onto a compact neighbourhood of
  `{0} × Q` in `[0, ∞) × Q`.

## Implementation notes

The hypotheses on the flow come from
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`. That theorem gives
for every `σ > 0` a slope bound `L ≥ σ` of the forward box estimates, which is the Lipschitz
constant of the entrance discs; the exit discs then need a constant `S'` with `L * S' < 1`.

The glued pairs are those of the semiflow `Φ` on `Eₛ × Eᵤ`, whose time-`s` maps, `|s| ≤ 1`, are
on the box the time-`s` maps of the negative gradient flow read in the chart. At every real time
`t` at which `Φ t x` lies in a small box, the orbit of the negative gradient flow on `M` from the
point read in the chart is in the source of the chart and is at the point that `Φ t` gives, by
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`, so the glued pairs
are pairs of points joined by orbit segments of the negative gradient flow.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **Gluing through one box for the negative gradient flow in the box chart, with its exits.**
With the hypotheses and notation of
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm` (a nondegenerate
critical point `c` of index neither `0` nor `finrank ℝ E`, a box chart `B` at `c` with chart
`q = B.q`, and `Eₛ = B.stable`, `Eᵤ = B.unstable` the images in the tangent space at `c` of the
range and the kernel of its projection `B.P`),
there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`s` maps, `s ∈ [-1, 1]`, are on
every small box the time-`s` maps of the negative gradient flow `φ` read in the chart through
`(x, y) ↦ x + y`, and such that on every small box, for every real `t` and every `x` in the box
with `Φ t x` in the box, the orbit of `φ` on `M` from `q.symm (x.1 + x.2)` is at time `t` in the
source of `q` and equal to `q.symm ((Φ t x).1 + (Φ t x).2)`. Moreover, for
every `σ > 0` there is a slope bound `L ≥ σ` with the following property on every small box of
radius `δ`.

Let `0 < ρ₀ ≤ δ`, and for `p` in a set `Q` of a topological space let the entrance disc be the
graph `{(γ p w, w)}` of an `L`-Lipschitz map `γ p` on the ball of radius `ρ₀` of `Eᵤ` with values
in the ball of radius `δ`, continuous in `p` at each point. Then there are `T₀ ≥ 0` and maps
`h p τ : Eᵤ → Eₛ` such that, for `p ∈ Q`:

* for `0 < τ ≤ e ^ (-T₀)` and `t = -log τ`, the graph `{(h p τ z, z)}` over the ball of radius
  `δ` is exactly the set of points `Φ t (γ p w, w)`, `‖w‖ ≤ ρ₀`, whose orbit segment over
  `[0, t]` stays in the box;
* `h p 0 = 0`, so that at `τ = 0` the graph is the unstable factor;
* for every `δ' > 0` and all `τ ≥ 0` close enough to `0`, `h p τ` is `δ'`-Lipschitz with sup
  norm at most `δ'` on the ball of radius `δ`, for every `p ∈ Q` at once;
* `(τ, p, z) ↦ h p τ z` is continuous on `[0, e ^ (-T₀)] × Q × closedBall 0 δ`, and so `h p τ`
  tends to `h p₀ τ₀` uniformly on the ball as `(τ, p)` tends to `(τ₀, p₀)` in
  `[0, e ^ (-T₀)] × Q`;
* for every exit disc `h'` and every `t ≥ T₀`, the exit point of a glued pair of `p` of transit
  time `t` (`SymplecticGeometry.boxGluingPairs`) lies on the graph of `h p (e ^ (-t))`;
* for `0 < τ ≤ e ^ (-T₀)`, `t = -log τ` and `‖z‖ ≤ δ`, there is `w` with `‖w‖ ≤ ρ₀` such that,
  for every `u ∈ [0, t]`, `Φ u (γ p w, w)` lies in the box and the orbit of `φ` on `M` from the
  entrance point `q.symm (γ p w + w)` is at time `u` in the source of `q` and equal to the point
  read from `Φ u (γ p w, w)`; at time `t` this orbit is at the exit `q.symm (h p τ z + z)`;
* let moreover `ρ₀' > 0`, `S'` any constant, and for `p ∈ Q` let the exit disc be the graph
  `{(z, η p z)}` of an `S'`-Lipschitz map `η p` on the ball of radius `ρ₀'` of `Eₛ` with values in
  the ball of radius `δ`, continuous in `p`. Suppose that `Q` is compact, and let `a` and `a'` be
  levels such that for every `p ∈ Q` the ends `q.symm (γ p 0)` and `q.symm (η p 0)` of the broken
  pair are not critical points of `f` and their orbits meet the level `{f = a}` and the level
  `{f = a'}` respectively. Write `ℓ = Flow.levelCrossingTime φ f a`,
  `ℓ' = Flow.levelCrossingTime φ f a'`, and for a glued pair `x` of transit time `t` let
  `T(t) = t + ℓ' (q.symm (x.2.1 + x.2.2)) - ℓ (q.symm (x.1.1 + x.1.2))`, the time from the level
  `a` to the level `a'` along its orbit on `M`. Then for every `θ > 0` there is `T₁` such that
  `|T(t) - T(s) - (t - s)| ≤ θ * |t - s|` for every `p ∈ Q`, all transit times `s, t ≥ T₁` and
  all glued pairs of `p` of transit times `s` and `t`. Moreover there are `T₁` and `R` such that
  the correction `κ x = ℓ' (q.symm (x.2.1 + x.2.2)) - ℓ (q.symm (x.1.1 + x.1.2))`, so that
  `T(t) = t + κ x`, is continuous on the glued pairs of transit time at least `T₁` of all
  `p ∈ Q`, and `|κ x| ≤ R` there;
* let moreover `ρ₀' > 0`, `S'` with `L * S' < 1`, and for `p ∈ Q` let the exit disc be the graph
  `{(z, η p z)}` of an `S'`-Lipschitz map `η p` on the ball of radius `ρ₀'` of `Eₛ` with values in
  the ball of radius `δ`, continuous in `p`. Suppose that `Q` is compact, that two distinct
  members have disjoint entrance discs or disjoint exit discs, and that no exit disc passes
  through `0`. Then there is `T₁` such that for every `T ≥ T₁` the closure of the glued pairs of
  `Φ` through the box of transit time at least `T` of all `p ∈ Q` is homeomorphic to
  `[0, e ^ (-T)] × Q`, by a homeomorphism sending `(τ, p)`, `τ > 0`, to a glued pair of `p` of
  transit time `-log τ` and `(0, p)` to the broken pair `((γ p 0, 0), (0, η p 0))`. If moreover
  `X` is Hausdorff and `a`, `a'` are levels as in the previous point, there is also `T₁` such
  that for every `T ≥ T₁` there are such a homeomorphism `e`, a continuous function `r > 0` on
  `Q` and a homeomorphism `G` of `[0, e ^ (-T)] × Q` onto the region
  `{(s, p) | p ∈ Q, 0 ≤ s ≤ r p}`, which is compact and a neighbourhood of each `(0, p)` within
  `[0, ∞) × Q`, such that `G` fixes each `(0, p)` and sends `(τ, p)`, `τ > 0`, to
  `(e ^ (-(t + κ (e (τ, p)))), p)` with `t = -log τ`: the time between the two levels along the
  glued orbit replaces the transit time through the box as gluing coordinate.

This is `SymplecticGeometry.exists_graph_eq_exits` and
`SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs` for the negative gradient
flow, and the estimates of the transit time between the levels are
`NegGradientBoxChart.eventually_exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs`
and `NegGradientBoxChart.eventually_exists_continuousOn_sub_and_abs_le_of_mem_boxGluingPairs`
for `Φ`, which give the last homeomorphism by
`SymplecticGeometry.exists_homeomorph_exp_neg_of_mem_boxGluingPairs`. -/
theorem exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable,
      (∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Icc (-1 : ℝ) 1,
        ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
          ((Φ s x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s x).2 =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((B.q ∘ negGradientFlow g hf s ∘ B.q.symm)
              (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ t : ℝ, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
          Φ t x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
          negGradientFlow g hf t (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
              ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) ∈ B.q.source ∧
            negGradientFlow g hf t (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
              ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) =
              B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                (((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2))) ∧
      ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
        ∀ (X : Type*) [TopologicalSpace X] (Q : Set X) (γ : X → B.unstable → B.stable),
          (∀ p ∈ Q, LipschitzOnWith L (γ p) (closedBall 0 ρ₀)) →
          (∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 δ)) →
          (∀ w ∈ closedBall (0 : B.unstable) ρ₀, ContinuousOn (fun p ↦ γ p w) Q) →
          ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∃ h : X → ℝ → B.unstable → B.stable,
            (∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)),
              (fun z ↦ (h p τ z, z)) '' closedBall 0 δ = boxExits Φ δ ρ₀ (-Real.log τ) (γ p)) ∧
            (∀ p, h p 0 = 0) ∧
            (∀ δ' : ℝ≥0, 0 < δ' → ∀ᶠ τ in 𝓝[≥] 0, ∀ p ∈ Q,
              LipschitzOnWith δ' (h p τ) (closedBall 0 δ) ∧
                ∀ z ∈ closedBall (0 : B.unstable) δ, ‖h p τ z‖ ≤ δ') ∧
            ContinuousOn (fun x : (ℝ × X) × B.unstable ↦ h x.1.2 x.1.1 x.2)
              ((Icc 0 (Real.exp (-T₀)) ×ˢ Q) ×ˢ closedBall 0 δ) ∧
            (∀ x ∈ Icc 0 (Real.exp (-T₀)) ×ˢ Q, TendstoUniformlyOn
              (fun x' : ℝ × X ↦ h x'.2 x'.1) (h x.2 x.1)
              (𝓝[Icc 0 (Real.exp (-T₀)) ×ˢ Q] x) (closedBall 0 δ)) ∧
            (∀ p ∈ Q, ∀ t ≥ T₀, ∀ (ρ₀' : ℝ) (h' : B.stable → B.unstable),
              ∀ x ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {t} (γ p) h',
                x.2 = (h p (Real.exp (-t)) x.2.2, x.2.2)) ∧
            (∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)), ∀ z ∈ closedBall (0 : B.unstable) δ,
              ∃ w ∈ closedBall (0 : B.unstable) ρ₀,
                (∀ u ∈ Icc 0 (-Real.log τ),
                  Φ u (γ p w, w) ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ ∧
                  negGradientFlow g hf u (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((γ p w : TangentSpace 𝓘(ℝ, E) c) + w))) ∈ B.q.source ∧
                  negGradientFlow g hf u (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((γ p w : TangentSpace 𝓘(ℝ, E) c) + w))) =
                    B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      (((Φ u (γ p w, w)).1 : TangentSpace 𝓘(ℝ, E) c) +
                        (Φ u (γ p w, w)).2))) ∧
                negGradientFlow g hf (-Real.log τ) (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                    ((γ p w : TangentSpace 𝓘(ℝ, E) c) + w))) =
                  B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                    ((h p τ z : TangentSpace 𝓘(ℝ, E) c) + z))) ∧
            (∀ (S' : ℝ≥0) (ρ₀' : ℝ), 0 < ρ₀' → ∀ η : X → B.stable → B.unstable,
              (∀ p ∈ Q, LipschitzOnWith S' (η p) (closedBall 0 ρ₀')) →
              (∀ p ∈ Q, MapsTo (η p) (closedBall 0 ρ₀') (closedBall 0 δ)) →
              (∀ z ∈ closedBall (0 : B.stable) ρ₀', ContinuousOn (fun p ↦ η p z) Q) → IsCompact Q →
              ∀ a a' : ℝ,
              (∀ p ∈ Q, B.q.symm (B.addL (γ p 0, 0)) ∉ criticalPoints 𝓘(ℝ, E) f ∧
                ∃ u, f (negGradientFlow g hf u (B.q.symm (B.addL (γ p 0, 0)))) = a) →
              (∀ p ∈ Q, B.q.symm (B.addL (0, η p 0)) ∉ criticalPoints 𝓘(ℝ, E) f ∧
                ∃ u, f (negGradientFlow g hf u (B.q.symm (B.addL (0, η p 0)))) = a') →
              (∀ θ : ℝ, 0 < θ → ∃ T₁ : ℝ, ∀ p ∈ Q, ∀ s ≥ T₁, ∀ t ≥ T₁,
                ∀ x ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {s} (γ p) (η p),
                ∀ y ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {t} (γ p) (η p),
                  |(t + Flow.levelCrossingTime (negGradientFlow g hf) f a'
                        (B.q.symm (B.addL y.2)) -
                      Flow.levelCrossingTime (negGradientFlow g hf) f a (B.q.symm (B.addL y.1))) -
                    (s + Flow.levelCrossingTime (negGradientFlow g hf) f a'
                        (B.q.symm (B.addL x.2)) -
                      Flow.levelCrossingTime (negGradientFlow g hf) f a (B.q.symm (B.addL x.1))) -
                    (t - s)| ≤ θ * |t - s|) ∧
              ∃ T₁ R : ℝ,
                ContinuousOn (fun x : (B.stable × B.unstable) × (B.stable × B.unstable) ↦
                    Flow.levelCrossingTime (negGradientFlow g hf) f a' (B.q.symm (B.addL x.2)) -
                      Flow.levelCrossingTime (negGradientFlow g hf) f a (B.q.symm (B.addL x.1)))
                  (⋃ p ∈ Q, boxGluingPairs Φ δ ρ₀ ρ₀' (Ici T₁) (γ p) (η p)) ∧
                ∀ x ∈ ⋃ p ∈ Q, boxGluingPairs Φ δ ρ₀ ρ₀' (Ici T₁) (γ p) (η p),
                  |Flow.levelCrossingTime (negGradientFlow g hf) f a' (B.q.symm (B.addL x.2)) -
                      Flow.levelCrossingTime (negGradientFlow g hf) f a (B.q.symm (B.addL x.1))| ≤
                    R) ∧
            ∀ S' : ℝ≥0, L * S' < 1 → ∀ (ρ₀' : ℝ), 0 < ρ₀' → ∀ η : X → B.stable → B.unstable,
              (∀ p ∈ Q, LipschitzOnWith S' (η p) (closedBall 0 ρ₀')) →
              (∀ p ∈ Q, MapsTo (η p) (closedBall 0 ρ₀') (closedBall 0 δ)) →
              (∀ z ∈ closedBall (0 : B.stable) ρ₀', ContinuousOn (fun p ↦ η p z) Q) → IsCompact Q →
              (∀ p ∈ Q, ∀ p' ∈ Q, ∀ w ∈ closedBall (0 : B.unstable) ρ₀,
                ∀ z ∈ closedBall (0 : B.stable) ρ₀',
                γ p w = γ p' w → η p z = η p' z → p = p') →
              (∀ p ∈ Q, η p 0 ≠ 0) →
              (∃ T₁ : ℝ, ∀ T ≥ T₁, ∃ e : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)) ≃ₜ
                  closure (⋃ p ∈ Q, boxGluingPairs Φ δ ρ₀ ρ₀' (Ici T) (γ p) (η p)),
                (∀ x : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 →
                  (e x).val ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {-Real.log (x : ℝ × X).1}
                    (γ (x : ℝ × X).2) (η (x : ℝ × X).2)) ∧
                ∀ p (hp : p ∈ Q), (e ⟨(0, p), left_mem_Icc.2 (Real.exp_pos _).le, hp⟩).val =
                  ((γ p 0, 0), (0, η p 0))) ∧
              (T2Space X →
              ∀ a a' : ℝ,
              (∀ p ∈ Q, B.q.symm (B.addL (γ p 0, 0)) ∉ criticalPoints 𝓘(ℝ, E) f ∧
                ∃ u, f (negGradientFlow g hf u (B.q.symm (B.addL (γ p 0, 0)))) = a) →
              (∀ p ∈ Q, B.q.symm (B.addL (0, η p 0)) ∉ criticalPoints 𝓘(ℝ, E) f ∧
                ∃ u, f (negGradientFlow g hf u (B.q.symm (B.addL (0, η p 0)))) = a') →
              ∃ T₁ : ℝ, ∀ T ≥ T₁, ∃ e : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)) ≃ₜ
                  closure (⋃ p ∈ Q, boxGluingPairs Φ δ ρ₀ ρ₀' (Ici T) (γ p) (η p)),
                (∀ x : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 →
                  (e x).val ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {-Real.log (x : ℝ × X).1}
                    (γ (x : ℝ × X).2) (η (x : ℝ × X).2)) ∧
                (∀ p (hp : p ∈ Q), (e ⟨(0, p), left_mem_Icc.2 (Real.exp_pos _).le, hp⟩).val =
                  ((γ p 0, 0), (0, η p 0))) ∧
                ∃ r : X → ℝ, ContinuousOn r Q ∧ (∀ p ∈ Q, 0 < r p) ∧
                  IsCompact {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r y.2)} ∧
                  (∀ p ∈ Q,
                    {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r y.2)} ∈ 𝓝[Ici 0 ×ˢ Q] (0, p)) ∧
                  ∃ G : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)) ≃ₜ
                      {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r y.2)},
                    (∀ x : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 →
                      (G x : ℝ × X) = (Real.exp (-(-Real.log (x : ℝ × X).1 +
                        (Flow.levelCrossingTime (negGradientFlow g hf) f a'
                            (B.q.symm (B.addL (e x).val.2)) -
                          Flow.levelCrossingTime (negGradientFlow g hf) f a
                            (B.q.symm (B.addL (e x).val.1))))), (x : ℝ × X).2)) ∧
                    ∀ p (hp : p ∈ Q),
                      (G ⟨(0, p), left_mem_Icc.2 (Real.exp_pos _).le, hp⟩ : ℝ × X) = (0, p)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hsum, hchart, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g
    hf hc hind hind' B
  -- The points of `Φ` in a small box are those of the flow on `M`, read back through the chart.
  replace hchart : ∀ᶠ δ in 𝓝[>] 0, ∀ t : ℝ,
      ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        Φ t x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
        negGradientFlow g hf t (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
            ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) ∈ B.q.source ∧
          negGradientFlow g hf t (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
            ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) =
            B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
              (((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2)) := by
    filter_upwards [hchart] with δ hδ t x hx hxt
    obtain ⟨hmem, heq⟩ := hδ t x hx hxt
    refine ⟨hmem, ?_⟩
    rw [heq, ContinuousLinearEquiv.apply_symm_apply, comp_apply, comp_apply, B.q.left_inv hmem]
  refine ⟨Φ, hsum, hchart, fun σ hσ ↦ ?_⟩
  obtain ⟨k, m, ε, L, T, -, hk, hm, hσL, hmL, hL, hev⟩ := hfwd σ hσ
  refine ⟨L, hσL, ?_⟩
  have hlev :=
    B.eventually_exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs
      hc.mem_criticalPoints
  have hcorr := B.eventually_exists_continuousOn_sub_and_abs_le_of_mem_boxGluingPairs
  filter_upwards [hev, hchart, hsum, hlev, hcorr] with δ ⟨hΦ, hcont, hΦs, hΦ₁⟩ hδ hδsum hδlev
    hδcorr ρ₀ hρ₀ hρ₀δ X _ Q γ hγ hγr hγc
  obtain ⟨T₀, hT₀, h, hgraph, h0, hsmall, hjoint, hunif, hglue⟩ :=
    exists_graph_eq_exits hΦ hcont hΦs hΦ₁ hk hm hmL hL hρ₀ hρ₀δ hγ hγr hγc
  have h0ρ₀ : (0 : B.unstable) ∈ closedBall 0 ρ₀ := mem_closedBall_self hρ₀.le
  refine ⟨T₀, hT₀, h, hgraph, h0, hsmall, hjoint, hunif, hglue, fun p hp τ hτ z hz ↦ ?_,
    fun S' ρ₀' hρ₀' η hη hηr hηc hQ a a' hin hout ↦
      ⟨hδlev Φ (fun s hs x hx ↦ by
          simpa only [NegGradientBoxChart.addL_apply] using
            hδsum s ⟨by linarith [hs.1], hs.2⟩ x hx)
        hΦ (fun x hx ↦ hcont.uncurry_right (f := Φ) x hx) hΦs hΦ₁ hk hm hmL hL ρ₀ hρ₀ hρ₀δ S' ρ₀'
        hρ₀' X Q γ η hQ hγ hγr hγc hη hηr hηc a a' hin hout,
      hδcorr Φ hΦ hΦ₁.toBoxEstimates hk hm (add_le_of_add_mul_one_add_le hmL) L ρ₀ hρ₀ hρ₀δ S'
        ρ₀' hρ₀' X Q γ η hQ hγ hγr (hγc 0 h0ρ₀) hη hηr (hηc 0 (mem_closedBall_self hρ₀'.le)) a a'
        hin hout⟩,
    fun S' hLS' ρ₀' hρ₀' η hη hηr hηc hQ hinj hη0 ↦
      ⟨exists_homeomorph_closure_biUnion_boxGluingPairs hΦ hcont hΦs hΦ₁ hk hm hmL hL hρ₀ hρ₀δ
        hLS' hρ₀' hγ hγr hη hηr hγc hηc hQ hinj hη0, fun _ a a' hin hout ↦ ?_⟩⟩
  · -- The exit over `z` is reached from a point `w` of the entrance disc inside the box.
    have hexit : (h p τ z, z) ∈ (fun z ↦ (h p τ z, z)) '' closedBall 0 δ := mem_image_of_mem _ hz
    rw [hgraph p hp τ hτ] at hexit
    obtain ⟨w, hw, hseg, heq⟩ := mem_boxExits.1 hexit
    have hw₀ : (γ p w, w) ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ :=
      ⟨hγr p hp hw, closedBall_subset_closedBall hρ₀δ hw⟩
    have ht : 0 ≤ -Real.log τ := hT₀.trans (le_neg.2 ((Real.log_le_iff_le_exp hτ.1).2 hτ.2))
    refine ⟨w, hw, fun u hu ↦ ⟨hseg u hu, hδ u _ hw₀ (hseg u hu)⟩, ?_⟩
    rw [(hδ _ _ hw₀ (hseg _ ⟨ht, le_rfl⟩)).2, heq]
  · -- The level transit time as gluing coordinate: the corrected gluing parameter of
    -- `exists_homeomorph_mul_exp_neg`, corrected by the difference of the crossing times.
    obtain ⟨T₁, hT₁⟩ := exists_homeomorph_closure_biUnion_boxGluingPairs hΦ hcont hΦs hΦ₁ hk hm
      hmL hL hρ₀ hρ₀δ hLS' hρ₀' hγ hγr hη hηr hγc hηc hQ hinj hη0
    obtain ⟨T₂, hT₂⟩ := hδlev Φ (fun s hs x hx ↦ by
        simpa only [NegGradientBoxChart.addL_apply] using
          hδsum s ⟨by linarith [hs.1], hs.2⟩ x hx)
      hΦ (fun x hx ↦ hcont.uncurry_right (f := Φ) x hx) hΦs hΦ₁ hk hm hmL hL ρ₀ hρ₀ hρ₀δ S' ρ₀'
      hρ₀' X Q γ η hQ hγ hγr hγc hη hηr hηc a a' hin hout (1 / 2) (by norm_num)
    obtain ⟨T₃, R, hκc, hκR⟩ := hδcorr Φ hΦ hΦ₁.toBoxEstimates hk hm
      (add_le_of_add_mul_one_add_le hmL) L ρ₀ hρ₀ hρ₀δ S' ρ₀' hρ₀' X Q γ η hQ hγ hγr (hγc 0 h0ρ₀)
      hη hηr (hηc 0 (mem_closedBall_self hρ₀'.le)) a a' hin hout
    refine ⟨max T₁ (max T₂ T₃), fun T hT ↦ ?_⟩
    obtain ⟨e, he, he0⟩ := hT₁ T (le_of_max_le_left hT)
    have hT₂T : T₂ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    obtain ⟨r, hr, hr0, hrc, hrn, G, hG, hG0⟩ := exists_homeomorph_exp_neg_of_mem_boxGluingPairs
      (ℓ := fun x ↦ Flow.levelCrossingTime (negGradientFlow g hf) f a (B.q.symm (B.addL x)))
      (ℓ' := fun x ↦ Flow.levelCrossingTime (negGradientFlow g hf) f a' (B.q.symm (B.addL x)))
      hQ (continuous_subtypeVal.comp e.continuous) he
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT)) hκc hκR
      (by norm_num : (1 / 2 : ℝ) < 1)
      fun p hp s hs t ht ↦ hT₂ p hp s (hT₂T.trans hs) t (hT₂T.trans ht)
    exact ⟨e, he, he0, r, hr, hr0, hrc, hrn, G, hG, hG0⟩

end SymplecticGeometry

end
