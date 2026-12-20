/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph
public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma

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
  for a slope bound of the entrance discs as large as wanted, so the closure of its glued pairs
  is homeomorphic to `[0, e ^ (-T)] × Q`.
* `SymplecticGeometry.exists_graph_eq_exits_comp_negGradientFlow`: for the same semiflow and
  slope bound, the exits of a continuous family of entrance discs through a small box form a
  continuous family of Lipschitz graphs over `Eᵤ` whose constants tend to `0` with `e ^ (-t)`,
  and each of these exits is the time-`t` point of the negative gradient flow on `M` from a point
  of the entrance disc, along an orbit segment that stays in the chart.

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

/-- **Gluing through one box for the negative gradient flow in the box chart.** With the
hypotheses and notation of
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm` (a nondegenerate
critical point `c` of index neither `0` nor `finrank ℝ E`, a box chart `q` at `c`, and `Eₛ`,
`Eᵤ` the images in the tangent space at `c` of the range and the kernel of the projection `P`),
there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`s` maps, `s ∈ [-1, 1]`, are on
every small box the time-`s` maps of the negative gradient flow `φ` read in the chart through
`(x, y) ↦ x + y`, and such that on every small box, for every real `t` and every `x` in the box
with `Φ t x` in the box, the orbit of `φ` on `M` from `q.symm (x.1 + x.2)` is at time `t` in the
source of `q` and equal to `q.symm ((Φ t x).1 + (Φ t x).2)`. Moreover, for
every `σ > 0` there is a slope bound `L ≥ σ` with the following property on every small box of
radius `δ`.

Let `0 < ρ₀ ≤ δ`, `ρ₀' > 0`, and `S'` with `L * S' < 1`. Let `Q` be a compact set of
parameters, and for `p ∈ Q` let the entrance disc be the graph `{(γ p w, w)}` of an `L`-Lipschitz
map `γ p` on the ball of radius `ρ₀` of `Eᵤ`, and the exit disc the graph `{(z, η p z)}` of an
`S'`-Lipschitz map `η p` on the ball of radius `ρ₀'` of `Eₛ`, both with values in the ball of
radius `δ` and continuous in `p`. Suppose that two distinct members have disjoint entrance discs
or disjoint exit discs, and that no exit disc passes through `0`. Then there is `T₀` such that for
every `T ≥ T₀` the closure of the glued pairs of `Φ` through the box
(`SymplecticGeometry.boxGluingPairs`) of transit time at least `T` of all `p ∈ Q` is homeomorphic
to `[0, e ^ (-T)] × Q`, by a homeomorphism sending `(τ, p)`, `τ > 0`, to a glued pair of `p` of
transit time `-log τ` and `(0, p)` to the broken pair `((γ p 0, 0), (0, η p 0))`.

This is `SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs` for the negative
gradient flow. -/
theorem exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Icc (-1 : ℝ) 1,
          ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
            ((Φ s x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s x).2 =
              (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf s ∘ q.symm)
                (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))) ∧
        (∀ᶠ δ in 𝓝[>] 0, ∀ t : ℝ, ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
            Φ t x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ →
            negGradientFlow g hf t (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) ∈ q.source ∧
              negGradientFlow g hf t (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) =
                q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                  (((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2))) ∧
        ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
          ∀ S' : ℝ≥0, L * S' < 1 → ∀ ρ₀' : ℝ, 0 < ρ₀' →
          ∀ (X : Type*) [TopologicalSpace X] (Q : Set X) (γ : X → Eᵤ → Eₛ) (η : X → Eₛ → Eᵤ),
            (∀ p ∈ Q, LipschitzOnWith L (γ p) (closedBall 0 ρ₀)) →
            (∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 δ)) →
            (∀ p ∈ Q, LipschitzOnWith S' (η p) (closedBall 0 ρ₀')) →
            (∀ p ∈ Q, MapsTo (η p) (closedBall 0 ρ₀') (closedBall 0 δ)) →
            (∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ γ p w) Q) →
            (∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ η p z) Q) → IsCompact Q →
            (∀ p ∈ Q, ∀ p' ∈ Q, ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ∀ z ∈ closedBall (0 : Eₛ) ρ₀',
              γ p w = γ p' w → η p z = η p' z → p = p') →
            (∀ p ∈ Q, η p 0 ≠ 0) →
            ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ e : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)) ≃ₜ
                closure (⋃ p ∈ Q, boxGluingPairs Φ δ ρ₀ ρ₀' (Ici T) (γ p) (η p)),
              (∀ x : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 →
                (e x).val ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {-Real.log (x : ℝ × X).1}
                  (γ (x : ℝ × X).2) (η (x : ℝ × X).2)) ∧
              ∀ p (hp : p ∈ Q), (e ⟨(0, p), left_mem_Icc.2 (Real.exp_pos _).le, hp⟩).val =
                ((γ p 0, 0), (0, η p 0)) := by
  intro Eₛ Eᵤ hEₛ hEᵤ
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hsum, hchart, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g
    hf hc hind hind' hA hP hAP hα hs hu hq hcq hqc hqd hρ hr hPq Eₛ Eᵤ hEₛ hEᵤ
  refine ⟨Φ, hsum, ?_, fun σ hσ ↦ ?_⟩
  · filter_upwards [hchart] with δ hδ t x hx hxt
    obtain ⟨hmem, heq⟩ := hδ t x hx hxt
    refine ⟨hmem, ?_⟩
    rw [heq, ContinuousLinearEquiv.apply_symm_apply, comp_apply, comp_apply, q.left_inv hmem]
  obtain ⟨k, m, ε, L, T, -, hk, hm, hσL, hmL, hL, hev⟩ := hfwd σ hσ
  exact ⟨L, hσL, hev.mono fun δ ⟨hΦ, hcont, hΦs, hΦ₁⟩ ρ₀ hρ₀ hρ₀δ S' hLS' ρ₀' hρ₀' X _ Q γ η
    hγ hγr hη hηr hγc hηc hQ hinj hη0 ↦
    exists_homeomorph_closure_biUnion_boxGluingPairs hΦ hcont hΦs hΦ₁ hk hm hmL hL hρ₀ hρ₀δ hLS'
      hρ₀' hγ hγr hη hηr hγc hηc hQ hinj hη0⟩

/-- **The exits of one box for the negative gradient flow in the box chart.** With the
hypotheses and notation of
`SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow`, there
is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`s` maps, `s ∈ [-1, 1]`, are on every small box the
time-`s` maps of the negative gradient flow `φ` read in the chart, and whose points in a small box
at every real time `t`, from a point of the box, are those of `φ` read in the chart, as there.
Moreover, for every `σ > 0` there is a slope bound `L ≥ σ` with the following property on every
small box of radius `δ`.

Let `0 < ρ₀ ≤ δ`, and for `p` in a set `Q` of a topological space let `γ p` be an `L`-Lipschitz
map on the ball of radius `ρ₀` of `Eᵤ` with values in the ball of radius `δ`, continuous in `p` at
each point. Then there are `T₀ ≥ 0` and maps `h p τ : Eᵤ → Eₛ` such that, for `p ∈ Q`:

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
  read from `Φ u (γ p w, w)`; at time `t` this orbit is at the exit `q.symm (h p τ z + z)`.

This is `SymplecticGeometry.exists_graph_eq_exits` for the negative gradient flow. -/
theorem exists_graph_eq_exits_comp_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Icc (-1 : ℝ) 1,
          ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
            ((Φ s x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s x).2 =
              (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf s ∘ q.symm)
                (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))) ∧
        (∀ᶠ δ in 𝓝[>] 0, ∀ t : ℝ, ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
            Φ t x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ →
            negGradientFlow g hf t (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) ∈ q.source ∧
              negGradientFlow g hf t (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) =
                q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                  (((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2))) ∧
        ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
          ∀ (X : Type*) [TopologicalSpace X] (Q : Set X) (γ : X → Eᵤ → Eₛ),
            (∀ p ∈ Q, LipschitzOnWith L (γ p) (closedBall 0 ρ₀)) →
            (∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 δ)) →
            (∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ γ p w) Q) →
            ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∃ h : X → ℝ → Eᵤ → Eₛ,
              (∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)),
                (fun z ↦ (h p τ z, z)) '' closedBall 0 δ =
                  {x | ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
                    (∀ u ∈ Icc 0 (-Real.log τ),
                      Φ u (γ p w, w) ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ) ∧
                    Φ (-Real.log τ) (γ p w, w) = x}) ∧
              (∀ p, h p 0 = 0) ∧
              (∀ δ' : ℝ≥0, 0 < δ' → ∀ᶠ τ in 𝓝[≥] 0, ∀ p ∈ Q,
                LipschitzOnWith δ' (h p τ) (closedBall 0 δ) ∧
                  ∀ z ∈ closedBall (0 : Eᵤ) δ, ‖h p τ z‖ ≤ δ') ∧
              ContinuousOn (fun x : (ℝ × X) × Eᵤ ↦ h x.1.2 x.1.1 x.2)
                ((Icc 0 (Real.exp (-T₀)) ×ˢ Q) ×ˢ closedBall 0 δ) ∧
              (∀ x ∈ Icc 0 (Real.exp (-T₀)) ×ˢ Q, TendstoUniformlyOn
                (fun x' : ℝ × X ↦ h x'.2 x'.1) (h x.2 x.1)
                (𝓝[Icc 0 (Real.exp (-T₀)) ×ˢ Q] x) (closedBall 0 δ)) ∧
              (∀ p ∈ Q, ∀ t ≥ T₀, ∀ (ρ₀' : ℝ) (h' : Eₛ → Eᵤ),
                ∀ x ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {t} (γ p) h',
                  x.2 = (h p (Real.exp (-t)) x.2.2, x.2.2)) ∧
              ∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)), ∀ z ∈ closedBall (0 : Eᵤ) δ,
                ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
                  (∀ u ∈ Icc 0 (-Real.log τ),
                    Φ u (γ p w, w) ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ ∧
                    negGradientFlow g hf u (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                        ((γ p w : TangentSpace 𝓘(ℝ, E) c) + w))) ∈ q.source ∧
                    negGradientFlow g hf u (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                        ((γ p w : TangentSpace 𝓘(ℝ, E) c) + w))) =
                      q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                        (((Φ u (γ p w, w)).1 : TangentSpace 𝓘(ℝ, E) c) +
                          (Φ u (γ p w, w)).2))) ∧
                  negGradientFlow g hf (-Real.log τ) (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((γ p w : TangentSpace 𝓘(ℝ, E) c) + w))) =
                    q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((h p τ z : TangentSpace 𝓘(ℝ, E) c) + z)) := by
  intro Eₛ Eᵤ hEₛ hEᵤ
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hsum, hchart, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g
    hf hc hind hind' hA hP hAP hα hs hu hq hcq hqc hqd hρ hr hPq Eₛ Eᵤ hEₛ hEᵤ
  -- The points of `Φ` in a small box are those of the flow on `M`, read back through the chart.
  replace hchart : ∀ᶠ δ in 𝓝[>] 0, ∀ t : ℝ,
      ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
        Φ t x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ →
        negGradientFlow g hf t (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
            ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) ∈ q.source ∧
          negGradientFlow g hf t (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
            ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) =
            q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
              (((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2)) := by
    filter_upwards [hchart] with δ hδ t x hx hxt
    obtain ⟨hmem, heq⟩ := hδ t x hx hxt
    refine ⟨hmem, ?_⟩
    rw [heq, ContinuousLinearEquiv.apply_symm_apply, comp_apply, comp_apply, q.left_inv hmem]
  refine ⟨Φ, hsum, hchart, fun σ hσ ↦ ?_⟩
  obtain ⟨k, m, ε, L, T, -, hk, hm, hσL, hmL, hL, hev⟩ := hfwd σ hσ
  refine ⟨L, hσL, ?_⟩
  filter_upwards [hev, hchart] with δ ⟨hΦ, hcont, hΦs, hΦ₁⟩ hδ ρ₀ hρ₀ hρ₀δ X _ Q γ hγ hγr hγc
  obtain ⟨T₀, hT₀, h, hgraph, h0, hsmall, hjoint, hunif, hglue⟩ :=
    exists_graph_eq_exits hΦ hcont hΦs hΦ₁ hk hm hmL hL hρ₀ hρ₀δ hγ hγr hγc
  refine ⟨T₀, hT₀, h, hgraph, h0, hsmall, hjoint, hunif, hglue, fun p hp τ hτ z hz ↦ ?_⟩
  -- The exit over `z` is reached from a point `w` of the entrance disc inside the box.
  have hexit : (h p τ z, z) ∈ (fun z ↦ (h p τ z, z)) '' closedBall 0 δ := mem_image_of_mem _ hz
  rw [hgraph p hp τ hτ] at hexit
  obtain ⟨w, hw, hseg, heq⟩ := hexit
  have hw₀ : (γ p w, w) ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ :=
    ⟨hγr p hp hw, closedBall_subset_closedBall hρ₀δ hw⟩
  have ht : 0 ≤ -Real.log τ := hT₀.trans (le_neg.2 ((Real.log_le_iff_le_exp hτ.1).2 hτ.2))
  refine ⟨w, hw, fun u hu ↦ ⟨hseg u hu, hδ u _ hw₀ (hseg u hu)⟩, ?_⟩
  rw [(hδ _ _ hw₀ (hseg _ ⟨ht, le_rfl⟩)).2, heq]

end SymplecticGeometry

end
