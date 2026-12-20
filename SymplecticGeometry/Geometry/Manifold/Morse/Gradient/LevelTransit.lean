/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.LevelCrossing
import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.TransitTime
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Displacement
import SymplecticGeometry.Topology.MetricSpace.Lipschitz

/-!
# The level transit time of the one-box glued orbits of the negative gradient flow

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric, whose Morse index is neither `0` nor the dimension, and read the negative
gradient flow `φ` on `Eₛ × Eᵤ` in a box chart `B` at `c`, as in `Box/LambdaLemma.lean`. For
entrance discs `γ p`, Lipschitz graphs over `Eᵤ`, and exit discs `η p`, Lipschitz graphs over
`Eₛ`, the one-box glued pairs `(x_t, y_t)` of box time `t`
(`SymplecticGeometry.boxGluingPairs`) are joined by orbit segments of `φ` of time `t`
(`SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow`).
Given two levels `a` and `a'` met by the orbits of the two ends of the broken pairs, the time
from the level `a` to the level `a'` along the orbit of `x_t` on `M` is
`T(t) = t + ℓ' (y_t) - ℓ (x_t)`, where `ℓ` and `ℓ'` are the crossing times
`Flow.levelCrossingTime φ f a` and `Flow.levelCrossingTime φ f a'` read in the chart. This file
shows that `T` grows with slope near `1`: for every `θ > 0` and all box times `T₀ ≤ s ≤ t` with
`T₀` large, `(1 - θ) * (t - s) ≤ T(t) - T(s) ≤ (1 + θ) * (t - s)`, uniformly over a compact
family of discs. For `θ < 1` this makes `T` strictly increasing in the box time, and it tends to
`∞` with it.

## Main results

* `SymplecticGeometry.exists_forall_levelTransitTime_sub_le_comp_negGradientFlow`: the estimate
  above.

## Implementation notes

The estimate is `SymplecticGeometry.exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs`
for the flow of `SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`, with
the displacement bounds of `SymplecticGeometry.exists_norm_sub_le_comp_negGradientFlow_comp_symm`.
The crossing times read in the chart are Lipschitz near each end of a broken pair, by
`SymplecticGeometry.NegGradientBoxChart.exists_lipschitzOnWith_levelCrossingTime`; the ends of the
broken pairs of a compact family form compact sets, so one constant and one radius serve for all
of them (`IsCompact.exists_forall_lipschitzOnWith_closedBall`).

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

/-- Small boxes of a box chart lie, through `(x, y) ↦ x + y`, in the target of its chart. -/
private theorem NegGradientBoxChart.eventually_add_mem_target {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}
    {c : M} (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2) ∈ B.q.target := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let L : B.stable × B.unstable →L[ℝ] E :=
    (tangentSpaceCastModel 𝓘(ℝ, E) c).toContinuousLinearMap.comp
      (B.stable.subtypeL.coprod B.unstable.subtypeL)
  have hL (x : B.stable × B.unstable) :
      L x = tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2) := by
    simp [L]
  have h0 : L 0 ∈ B.q.target := by
    rw [map_zero, ← B.apply_self]
    exact B.q.map_source B.mem_source
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (L.continuous.continuousAt.preimage_mem_nhds (B.q.open_target.mem_nhds h0))
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x hx
  rw [← hL]
  refine hrt (mem_ball_zero_iff.2 ?_)
  rw [Prod.norm_def]
  exact (max_le (mem_closedBall_zero_iff.1 hx.1) (mem_closedBall_zero_iff.1 hx.2)).trans_lt hδ.2

/-- **The level transit time of the one-box glued orbits grows with slope near `1`.** With the
hypotheses and notation of
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm` (a nondegenerate
critical point `c` of index neither `0` nor `finrank ℝ E`, a box chart `B` at `c` with chart
`q = B.q`, and `Eₛ = B.stable`, `Eᵤ = B.unstable`), there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose
time-`s` maps, `s ∈ [-1, 1]`, are on every small box the time-`s` maps of the negative gradient
flow `φ` read in the chart through `(x, y) ↦ x + y`, whose points `Φ t x` in a small box are those
of `φ` read in the chart, and such that for every `σ > 0` there is a slope bound `L ≥ σ` with the
following property on every small box of radius `δ`.

Let `0 < ρ₀ ≤ δ` and `0 < ρ₀'`, let `Q` be a compact set of a topological space, and for `p ∈ Q`
let `γ p` be an `L`-Lipschitz map on the ball of radius `ρ₀` of `Eᵤ` and `η p` an `S'`-Lipschitz
map on the ball of radius `ρ₀'` of `Eₛ`, both with values in the ball of radius `δ` and
continuous in `p` at each point: the entrance disc `{(γ p w, w)}` and the exit disc
`{(z, η p z)}`. Let `a` and `a'` be levels such that, for every `p ∈ Q`, the ends
`q.symm (γ p 0)` and `q.symm (η p 0)` of the broken pair are not critical points of `f` and their
orbits meet the level `{f = a}` and the level `{f = a'}` respectively. Write
`ℓ = Flow.levelCrossingTime φ f a` and `ℓ' = Flow.levelCrossingTime φ f a'`. Then for every
`θ > 0` there is `T₀` such that for every `p ∈ Q`, all box times `T₀ ≤ s ≤ t`, every glued pair
`x` of `p` of box time `s` and every glued pair `y` of `p` of box time `t`
(`SymplecticGeometry.boxGluingPairs`), the times
`T(s) = s + ℓ' (q.symm (x.2.1 + x.2.2)) - ℓ (q.symm (x.1.1 + x.1.2))` and
`T(t) = t + ℓ' (q.symm (y.2.1 + y.2.2)) - ℓ (q.symm (y.1.1 + y.1.2))` satisfy
`(1 - θ) * (t - s) ≤ T(t) - T(s) ≤ (1 + θ) * (t - s)`.

The orbit of `q.symm (x.1.1 + x.1.2)` reaches `q.symm (x.2.1 + x.2.2)` at time `s`, by the second
property of `Φ`, so `T(s)` is the time from the level `a` to the level `a'` along it. -/
theorem exists_forall_levelTransitTime_sub_le_comp_negGradientFlow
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
          ((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2 =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((B.q ∘ negGradientFlow g hf t ∘ B.q.symm)
              (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))) ∧
      ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
        ∀ (S' : ℝ≥0) (ρ₀' : ℝ), 0 < ρ₀' →
        ∀ (X : Type*) [TopologicalSpace X] (Q : Set X) (γ : X → B.unstable → B.stable)
          (η : X → B.stable → B.unstable), IsCompact Q →
          (∀ p ∈ Q, LipschitzOnWith L (γ p) (closedBall 0 ρ₀)) →
          (∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 δ)) →
          (∀ w ∈ closedBall (0 : B.unstable) ρ₀, ContinuousOn (fun p ↦ γ p w) Q) →
          (∀ p ∈ Q, LipschitzOnWith S' (η p) (closedBall 0 ρ₀')) →
          (∀ p ∈ Q, MapsTo (η p) (closedBall 0 ρ₀') (closedBall 0 δ)) →
          (∀ z ∈ closedBall (0 : B.stable) ρ₀', ContinuousOn (fun p ↦ η p z) Q) →
          ∀ a a' : ℝ,
          (∀ p ∈ Q,
            B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c (γ p 0)) ∉ criticalPoints 𝓘(ℝ, E) f ∧
              ∃ u, f (negGradientFlow g hf u
                (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c (γ p 0)))) = a) →
          (∀ p ∈ Q,
            B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c (η p 0)) ∉ criticalPoints 𝓘(ℝ, E) f ∧
              ∃ u, f (negGradientFlow g hf u
                (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c (η p 0)))) = a') →
          ∀ θ : ℝ, 0 < θ → ∃ T₀ : ℝ, ∀ p ∈ Q, ∀ s ≥ T₀, ∀ t ≥ s,
            ∀ x ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {s} (γ p) (η p),
            ∀ y ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {t} (γ p) (η p),
              (1 - θ) * (t - s) ≤
                (t + Flow.levelCrossingTime (negGradientFlow g hf) f a'
                    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((y.2.1 : TangentSpace 𝓘(ℝ, E) c) + y.2.2))) -
                  Flow.levelCrossingTime (negGradientFlow g hf) f a
                    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((y.1.1 : TangentSpace 𝓘(ℝ, E) c) + y.1.2)))) -
                (s + Flow.levelCrossingTime (negGradientFlow g hf) f a'
                    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((x.2.1 : TangentSpace 𝓘(ℝ, E) c) + x.2.2))) -
                  Flow.levelCrossingTime (negGradientFlow g hf) f a
                    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((x.1.1 : TangentSpace 𝓘(ℝ, E) c) + x.1.2)))) ∧
              (t + Flow.levelCrossingTime (negGradientFlow g hf) f a'
                    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((y.2.1 : TangentSpace 𝓘(ℝ, E) c) + y.2.2))) -
                  Flow.levelCrossingTime (negGradientFlow g hf) f a
                    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((y.1.1 : TangentSpace 𝓘(ℝ, E) c) + y.1.2)))) -
                (s + Flow.levelCrossingTime (negGradientFlow g hf) f a'
                    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((x.2.1 : TangentSpace 𝓘(ℝ, E) c) + x.2.2))) -
                  Flow.levelCrossingTime (negGradientFlow g hf) f a
                    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
                      ((x.1.1 : TangentSpace 𝓘(ℝ, E) c) + x.1.2)))) ≤
                (1 + θ) * (t - s) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hsum, hchart, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g
    hf hc hind hind' B
  obtain ⟨K, r₁, hr₁, hK⟩ := exists_norm_sub_le_comp_negGradientFlow_comp_symm g hf
    hc.mem_criticalPoints B
  refine ⟨Φ, hsum, hchart, fun σ hσ ↦ ?_⟩
  obtain ⟨k, m, ε, L, T, -, hk, hm, hσL, hmL, hL, hev⟩ := hfwd σ hσ
  refine ⟨L, hσL, ?_⟩
  filter_upwards [hev, hsum, B.eventually_add_mem_target, Ioc_mem_nhdsGT hr₁] with δ
    ⟨hΦ, hcont, hΦs, hΦ₁⟩ hδsum hδt hδr ρ₀ hρ₀ hρ₀δ S' ρ₀' hρ₀' X _ Q γ η hQ hγ hγr hγc hη hηr
    hηc a a' hin hout θ hθ
  -- The displacement bounds of the time-`h` maps on the box.
  obtain ⟨hKu, hKs⟩ := hK δ hδr.2 Φ fun h hh p hp ↦ hδsum h ⟨by linarith [hh.1], hh.2⟩ p hp
  -- The crossing times read in the chart, and one Lipschitz constant and radius around the ends
  -- of all broken pairs.
  set ℓ : B.stable × B.unstable → ℝ := fun x ↦ Flow.levelCrossingTime (negGradientFlow g hf) f a
    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))
  set ℓ' : B.stable × B.unstable → ℝ := fun x ↦ Flow.levelCrossingTime (negGradientFlow g hf) f a'
    (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))
  have h0ρ₀ : (0 : B.unstable) ∈ closedBall 0 ρ₀ := mem_closedBall_self hρ₀.le
  have h0ρ₀' : (0 : B.stable) ∈ closedBall 0 ρ₀' := mem_closedBall_self hρ₀'.le
  have h0δ : (0 : B.stable) ∈ closedBall 0 δ := mem_closedBall_self (hρ₀.le.trans hρ₀δ)
  have hKin : IsCompact ((fun p ↦ ((γ p 0, 0) : B.stable × B.unstable)) '' Q) :=
    hQ.image_of_continuousOn ((hγc 0 h0ρ₀).prodMk continuousOn_const)
  have hKout : IsCompact ((fun p ↦ ((0, η p 0) : B.stable × B.unstable)) '' Q) :=
    hQ.image_of_continuousOn (continuousOn_const.prodMk (hηc 0 h0ρ₀'))
  obtain ⟨C, ρ, hρ, hC⟩ := hKin.exists_forall_lipschitzOnWith_closedBall (f := ℓ) <| by
    rintro _ ⟨p, hp, rfl⟩
    have hx₀ := hδt (γ p 0, 0) ⟨hγr p hp h0ρ₀, mem_closedBall_self (hρ₀.le.trans hρ₀δ)⟩
    exact B.exists_lipschitzOnWith_levelCrossingTime (x₀ := (γ p 0, 0)) (by simpa using hx₀)
      (by simpa using (hin p hp).1) (by simpa using (hin p hp).2)
  obtain ⟨C', ρ', hρ', hC'⟩ := hKout.exists_forall_lipschitzOnWith_closedBall (f := ℓ') <| by
    rintro _ ⟨p, hp, rfl⟩
    have hx₀ := hδt (0, η p 0) ⟨h0δ, hηr p hp h0ρ₀'⟩
    exact B.exists_lipschitzOnWith_levelCrossingTime (x₀ := (0, η p 0)) (by simpa using hx₀)
      (by simpa using (hout p hp).1) (by simpa using (hout p hp).2)
  obtain ⟨T₀, hT₀⟩ := exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs hΦ
    (fun x hx ↦ hcont.uncurry_right (f := Φ) x hx) hΦs hΦ₁ hk hm hmL hL hρ₀ hρ₀δ S' ρ₀' hKu hKs
    ℓ ℓ' (max C C') (lt_min hρ hρ') hθ
  refine ⟨T₀, fun p hp s hs t hts x hx y hy ↦ ?_⟩
  have hb := hT₀ (γ p) (hγ p hp) (hγr p hp) (η p) (hη p hp)
    (((hC _ ⟨p, hp, rfl⟩).mono (closedBall_subset_closedBall (min_le_left _ _))).weaken
      (le_max_left _ _))
    (((hC' _ ⟨p, hp, rfl⟩).mono (closedBall_subset_closedBall (min_le_right _ _))).weaken
      (le_max_right _ _)) s hs t (hs.trans hts) x hx y hy
  rw [abs_of_nonneg (sub_nonneg.2 hts), abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

end SymplecticGeometry

end
