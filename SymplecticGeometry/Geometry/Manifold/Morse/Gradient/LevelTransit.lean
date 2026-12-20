/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.LevelCrossing
import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.TransitTime
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Displacement
import SymplecticGeometry.Topology.MetricSpace.Lipschitz
/-!
# The level transit time of the one-box glued orbits of the negative gradient flow

Let `c` be a critical point of a `C²` function `f` on a compact manifold with a Riemannian metric,
and read the negative gradient flow `φ` on `Eₛ × Eᵤ` in a box chart `B` at `c`, through
`(x, y) ↦ B.q.symm (x + y)` (`SymplecticGeometry.NegGradientBoxChart.addL`). Let `Φ` be a box
semiflow on a small box of `Eₛ × Eᵤ` whose time-`h` maps, `h ∈ [0, 1]`, are those of `φ` read in
the chart, with the forward box estimates of the continuous-time λ-lemma, such as the semiflow
of `SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`. For entrance discs
`γ p`, Lipschitz graphs over `Eᵤ`, and exit discs `η p`, Lipschitz graphs over `Eₛ`, consider the
one-box glued pairs `(x_t, y_t)` of `Φ` of box time `t` (`SymplecticGeometry.boxGluingPairs`).
Given two levels `a` and `a'` met by the orbits of the two ends of the broken pairs, put
`T(t) = t + ℓ' (y_t) - ℓ (x_t)`, where `ℓ` and `ℓ'` are the crossing times
`Flow.levelCrossingTime φ f a` and `Flow.levelCrossingTime φ f a'` read in the chart. This file
shows that `T` grows with slope near `1`: for every `θ > 0` and all box times `s, t ≥ T₀` with
`T₀` large, `|T(t) - T(s) - (t - s)| ≤ θ * |t - s|`, uniformly over a compact family of discs.
For `θ < 1` this makes `T` strictly increasing in the box time, and it tends to `∞` with it.

When the points of `Φ` in the box are those of `φ`, as for the semiflow above, `y_t` is the
point at time `t` of the orbit on `M` of `x_t`, and `T(t)` is the time from the level `a` to the
level `a'` along it.

## Main results

* `NegGradientBoxChart.eventually_exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs`:
  the estimate above, on every small box.

## Implementation notes

The estimate is `SymplecticGeometry.exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs`
for `Φ`, with the displacement bounds of
`SymplecticGeometry.exists_norm_sub_le_comp_negGradientFlow_comp_symm`. The crossing times read in
the chart are Lipschitz near each end of a broken pair, by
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
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace NegGradientBoxChart

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **The level transit time of the one-box glued orbits grows with slope near `1`.** Let `c` be
a critical point of `f`, `B` a box chart at `c` with chart `q = B.q`, `Eₛ = B.stable`,
`Eᵤ = B.unstable`, and `φ` the negative gradient flow. On every small box of radius `δ`, let
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` be a box semiflow whose time-`h` maps, `h ∈ [0, 1]`, are those of `φ`
read in the chart through `(x, y) ↦ x + y` (`B.addL`), continuous in the time on `[0, 1]`, with
the forward box estimates of slope bound `L` and the time-one slab estimates, under the
inequalities on their constants of
`SymplecticGeometry.exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs`.

Let `0 < ρ₀ ≤ δ` and `0 < ρ₀'`, let `Q` be a compact set of a topological space, and for `p ∈ Q`
let `γ p` be an `L`-Lipschitz map on the ball of radius `ρ₀` of `Eᵤ` and `η p` an `S'`-Lipschitz
map on the ball of radius `ρ₀'` of `Eₛ`, both with values in the ball of radius `δ` and
continuous in `p` at each point: the entrance disc `{(γ p w, w)}` and the exit disc
`{(z, η p z)}`. Let `a` and `a'` be levels such that, for every `p ∈ Q`, the ends
`q.symm (γ p 0)` and `q.symm (η p 0)` of the broken pair are not critical points of `f` and their
orbits meet the level `{f = a}` and the level `{f = a'}` respectively, and write
`ℓ = Flow.levelCrossingTime φ f a` and `ℓ' = Flow.levelCrossingTime φ f a'`. Then for every
`θ > 0` there is `T₀` such that for every `p ∈ Q`, all box times `s, t ≥ T₀`, every glued pair
`x` of `p` of box time `s` and every glued pair `y` of `p` of box time `t`
(`SymplecticGeometry.boxGluingPairs`), the times
`T(s) = s + ℓ' (q.symm (x.2.1 + x.2.2)) - ℓ (q.symm (x.1.1 + x.1.2))` and
`T(t) = t + ℓ' (q.symm (y.2.1 + y.2.2)) - ℓ (q.symm (y.1.1 + y.1.2))` satisfy
`|T(t) - T(s) - (t - s)| ≤ θ * |t - s|`. -/
theorem eventually_exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs
    (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0, ∀ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable,
      (∀ h ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        ((Φ h x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ h x).2 =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            ((B.q ∘ negGradientFlow g hf h ∘ B.q.symm) (B.addL x))) →
      IsBoxSemiflow Φ δ →
      (∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        ContinuousOn (fun t ↦ Φ t x) (Icc 0 1)) →
      ∀ {L : ℝ≥0}, FlowBoxEstimates Φ δ L →
      ∀ {k ε : ℝ≥0} {T : B.unstable ≃L[ℝ] B.unstable}, SlabBoxEstimates (Φ 1) δ k ε T →
      ∀ {m : ℝ≥0}, k < 1 → 1 < m →
        m + ε * (1 + L) ≤ ‖(T.symm : B.unstable →L[ℝ] B.unstable)‖₊⁻¹ → k * L + ε ≤ m * L →
      ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ → ∀ (S' : ℝ≥0) (ρ₀' : ℝ), 0 < ρ₀' →
      ∀ (X : Type*) [TopologicalSpace X] (Q : Set X) (γ : X → B.unstable → B.stable)
        (η : X → B.stable → B.unstable), IsCompact Q →
        (∀ p ∈ Q, LipschitzOnWith L (γ p) (closedBall 0 ρ₀)) →
        (∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 δ)) →
        (∀ w ∈ closedBall (0 : B.unstable) ρ₀, ContinuousOn (fun p ↦ γ p w) Q) →
        (∀ p ∈ Q, LipschitzOnWith S' (η p) (closedBall 0 ρ₀')) →
        (∀ p ∈ Q, MapsTo (η p) (closedBall 0 ρ₀') (closedBall 0 δ)) →
        (∀ z ∈ closedBall (0 : B.stable) ρ₀', ContinuousOn (fun p ↦ η p z) Q) →
        ∀ a a' : ℝ,
        (∀ p ∈ Q, B.q.symm (B.addL (γ p 0, 0)) ∉ criticalPoints 𝓘(ℝ, E) f ∧
          ∃ u, f (negGradientFlow g hf u (B.q.symm (B.addL (γ p 0, 0)))) = a) →
        (∀ p ∈ Q, B.q.symm (B.addL (0, η p 0)) ∉ criticalPoints 𝓘(ℝ, E) f ∧
          ∃ u, f (negGradientFlow g hf u (B.q.symm (B.addL (0, η p 0)))) = a') →
        ∀ θ : ℝ, 0 < θ → ∃ T₀ : ℝ, ∀ p ∈ Q, ∀ s ≥ T₀, ∀ t ≥ T₀,
          ∀ x ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {s} (γ p) (η p),
          ∀ y ∈ boxGluingPairs Φ δ ρ₀ ρ₀' {t} (γ p) (η p),
            |(t + Flow.levelCrossingTime (negGradientFlow g hf) f a' (B.q.symm (B.addL y.2)) -
                Flow.levelCrossingTime (negGradientFlow g hf) f a (B.q.symm (B.addL y.1))) -
              (s + Flow.levelCrossingTime (negGradientFlow g hf) f a' (B.q.symm (B.addL x.2)) -
                Flow.levelCrossingTime (negGradientFlow g hf) f a (B.q.symm (B.addL x.1))) -
              (t - s)| ≤ θ * |t - s| := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨K, r₁, hr₁, hK⟩ := exists_norm_sub_le_comp_negGradientFlow_comp_symm g hf hc B
  filter_upwards [B.eventually_addL_mem_target, Ioc_mem_nhdsGT hr₁] with δ hδt hδr Φ hsum hΦ
    hcont L hΦs k ε T hΦ₁ m hk hm hmL hL ρ₀ hρ₀ hρ₀δ S' ρ₀' hρ₀' X _ Q γ η hQ hγ hγr hγc hη hηr
    hηc a a' hin hout θ hθ
  -- The displacement bounds of the time-`h` maps on the box.
  obtain ⟨hKu, hKs⟩ := hK δ hδr.2 Φ (by simpa only [addL_apply] using hsum)
  -- The crossing times read in the chart, and one Lipschitz constant and radius around the ends
  -- of all broken pairs.
  set ℓ : B.stable × B.unstable → ℝ := fun x ↦
    Flow.levelCrossingTime (negGradientFlow g hf) f a (B.q.symm (B.addL x)) with hℓ
  set ℓ' : B.stable × B.unstable → ℝ := fun x ↦
    Flow.levelCrossingTime (negGradientFlow g hf) f a' (B.q.symm (B.addL x)) with hℓ'
  have h0ρ₀ : (0 : B.unstable) ∈ closedBall 0 ρ₀ := mem_closedBall_self hρ₀.le
  have h0ρ₀' : (0 : B.stable) ∈ closedBall 0 ρ₀' := mem_closedBall_self hρ₀'.le
  have hKin : IsCompact ((fun p ↦ ((γ p 0, 0) : B.stable × B.unstable)) '' Q) :=
    hQ.image_of_continuousOn ((hγc 0 h0ρ₀).prodMk continuousOn_const)
  have hKout : IsCompact ((fun p ↦ ((0, η p 0) : B.stable × B.unstable)) '' Q) :=
    hQ.image_of_continuousOn (continuousOn_const.prodMk (hηc 0 h0ρ₀'))
  obtain ⟨C, ρ, hρ, hC⟩ := hKin.exists_forall_lipschitzOnWith_closedBall (f := ℓ) <| by
    rintro _ ⟨p, hp, rfl⟩
    have hx₀ := hδt (γ p 0, 0) ⟨hγr p hp h0ρ₀, mem_closedBall_self (hρ₀.le.trans hρ₀δ)⟩
    rw [addL_apply] at hx₀
    simpa only [hℓ, addL_apply] using B.exists_lipschitzOnWith_levelCrossingTime hx₀
      (by simpa only [addL_apply] using (hin p hp).1)
      (by simpa only [addL_apply] using (hin p hp).2)
  obtain ⟨C', ρ', hρ', hC'⟩ := hKout.exists_forall_lipschitzOnWith_closedBall (f := ℓ') <| by
    rintro _ ⟨p, hp, rfl⟩
    have hx₀ := hδt (0, η p 0) ⟨mem_closedBall_self (hρ₀.le.trans hρ₀δ), hηr p hp h0ρ₀'⟩
    rw [addL_apply] at hx₀
    simpa only [hℓ', addL_apply] using B.exists_lipschitzOnWith_levelCrossingTime hx₀
      (by simpa only [addL_apply] using (hout p hp).1)
      (by simpa only [addL_apply] using (hout p hp).2)
  obtain ⟨T₀, hT₀⟩ := exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs hΦ hcont hΦs
    hΦ₁ hk hm hmL hL hρ₀ hρ₀δ S' ρ₀' hKu hKs ℓ ℓ' (max C C') (lt_min hρ hρ') hθ
  refine ⟨T₀, fun p hp s hs t ht x hx y hy ↦ ?_⟩
  exact hT₀ (γ p) (hγ p hp) (hγr p hp) (η p) (hη p hp)
    (((hC _ ⟨p, hp, rfl⟩).mono (closedBall_subset_closedBall (min_le_left _ _))).weaken
      (le_max_left _ _))
    (((hC' _ ⟨p, hp, rfl⟩).mono (closedBall_subset_closedBall (min_le_right _ _))).weaken
      (le_max_right _ _)) s hs t ht x hx y hy

end NegGradientBoxChart

end SymplecticGeometry

end
