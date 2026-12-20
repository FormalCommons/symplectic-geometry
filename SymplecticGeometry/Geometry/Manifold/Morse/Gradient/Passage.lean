/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Dynamics.Flow.Tube

/-!
# Gluing through one box for the negative gradient flow

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric, whose Morse index is neither `0` nor the dimension, and read the negative
gradient flow on `Eₛ × Eᵤ` in a box chart at `c`, as in `Box/LambdaLemma.lean`. This file applies
the one-box gluing of `SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear` to that flow:
for a compact family `Q` of pairs of an entrance disc, a Lipschitz graph over `Eᵤ`, and an exit
disc, a Lipschitz graph over `Eₛ`, the closure of the pairs of an entrance and an exit point
joined by an orbit segment through a small box, of transit time at least `T`, is homeomorphic to
`[0, e ^ (-T)] × Q`, with the broken pairs at `0`.

## Main results

* `SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow`:
  the negative gradient flow read in the box chart is, on every small box, a semiflow `Φ` that
  satisfies the hypotheses of `SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs`
  for a slope bound of the entrance discs as large as wanted, so the closure of its glued pairs
  is homeomorphic to `[0, e ^ (-T)] × Q`.

## Implementation notes

The hypotheses on the flow come from
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`. That theorem gives
for every `σ > 0` a slope bound `L ≥ σ` of the forward box estimates, which is the Lipschitz
constant of the entrance discs; the exit discs then need a constant `S'` with `L * S' < 1`.

The glued pairs are those of the semiflow `Φ` on `Eₛ × Eᵤ`, whose time-`s` maps, `|s| ≤ 1`, are
on the box the time-`s` maps of the negative gradient flow read in the chart. Along an orbit
segment of `Φ` in a small box, of any length `t`, the orbit of the negative gradient flow on `M`
from the point read in the chart stays in the source of the chart and reaches at time `t` the
point that `Φ t` gives, by
`SymplecticGeometry.IsBoxSemiflow.flow_mem_source_and_apply_eq_comp_flow_comp_symm`
(`SymplecticGeometry.Dynamics.Flow.Chart`), so the glued pairs are pairs of points joined by orbit
segments of the negative gradient flow. On a small box, the orbits over `[0, 1]` of the points
read in the chart stay in its source, by `Flow.eventually_forall_apply_mem_of_isCompact`.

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
`(x, y) ↦ x + y`, and such that on every small box, for every `t ≥ 0` and every `x` whose orbit
segment under `Φ` over `[0, t]` lies in the box, the orbit of `φ` on `M` from `q.symm (x.1 + x.2)`
is at time `t` in the source of `q` and equal to `q.symm ((Φ t x).1 + (Φ t x).2)`. Moreover, for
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
        (∀ᶠ δ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t →
          ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
            (∀ u ∈ Icc 0 t, Φ u x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ) →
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
  obtain ⟨Φ, hsum, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc
    hind hind' hA hP hAP hα hs hu hq hcq hqc hqd hρ hr hPq Eₛ Eᵤ hEₛ hEᵤ
  set φ := negGradientFlow g hf
  set ι := tangentSpaceCastModel 𝓘(ℝ, E) c
  -- Read the box in `E` through `j`; near `0`, `j` lands in the target of `q`, and the orbits of
  -- the corresponding points over `[0, 1]` stay in the source of `q`.
  let j : Eₛ × Eᵤ → E := fun x ↦ ι ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)
  have hjc : Continuous j := ι.continuous.comp
    ((continuous_subtypeVal.comp continuous_fst).add (continuous_subtypeVal.comp continuous_snd))
  have hj0 : j 0 = 0 := by simp [j]
  have hcs : q.symm 0 = c := by rw [← hqc, q.left_inv hcq]
  have hU : {z : E | z ∈ q.target ∧ ∀ s ∈ Icc (0 : ℝ) 1, φ s (q.symm z) ∈ q.source} ∈ 𝓝 0 :=
    inter_mem (q.open_target.mem_nhds (hqc ▸ q.map_source hcq))
      ((q.continuousAt_symm (hqc ▸ q.map_source hcq)).eventually
        (φ.eventually_forall_apply_mem_of_isCompact isCompact_Icc fun s _ ↦ by
          rw [hcs, negGradientFlow_eq_self g hf hc.mem_criticalPoints]
          exact q.open_source.mem_nhds hcq))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1
    (hjc.continuousAt.preimage_mem_nhds (hj0 ▸ hU) : j ⁻¹' _ ∈ 𝓝 (0 : Eₛ × Eᵤ))
  have hbox : ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
      j x ∈ q.target ∧ ∀ s ∈ Icc (0 : ℝ) 1, φ s (q.symm (j x)) ∈ q.source := by
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ x hx
    rw [closedBall_prod_same, Prod.mk_zero_zero] at hx
    exact hεU (closedBall_subset_ball hδ.2 hx)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hev₁⟩ := hfwd 1 one_pos
  refine ⟨Φ, hsum, ?_, fun σ hσ ↦ ?_⟩
  · filter_upwards [hsum, hbox, hev₁] with δ hδ hδj hδΦ t ht x hx hxt
    obtain ⟨hmem, heq⟩ := hδΦ.1.flow_mem_source_and_apply_eq_comp_flow_comp_symm (j := j)
      (fun x hx ↦ (hδj x hx).2) (fun s hs x hx ↦ by
        have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
        simp only [j, hδ s hs' x hx, ι, ContinuousLinearEquiv.apply_symm_apply, comp_apply])
      ht hx (hδj x hx).1 hxt
    simp only [j] at hmem heq
    exact ⟨hmem, by rw [heq, q.left_inv hmem]⟩
  obtain ⟨k, m, ε, L, T, -, hk, hm, hσL, hmL, hL, hev⟩ := hfwd σ hσ
  exact ⟨L, hσL, hev.mono fun δ ⟨hΦ, hcont, hΦs, hΦ₁⟩ ρ₀ hρ₀ hρ₀δ S' hLS' ρ₀' hρ₀' X _ Q γ η
    hγ hγr hη hηr hγc hηc hQ hinj hη0 ↦
    exists_homeomorph_closure_biUnion_boxGluingPairs hΦ hcont hΦs hΦ₁ hk hm hmL hL hρ₀ hρ₀δ hLS'
      hρ₀' hγ hγr hη hηr hγc hηc hQ hinj hη0⟩

end SymplecticGeometry

end
