/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.End
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
import SymplecticGeometry.Geometry.Manifold.TangentCone.Basic

/-!
# The gluing through several boxes: the tangent cone of the level slice before box `0`

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`), and
let `e` be a continuous chart of the chains of the ends over it
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) whose chains start at a maximum `xs`
(`bs = false`). Let `q₀` be a point of its cube with box parameters `0` whose chain enters box `0`
at `o = (D.B 0).read (x₀, 0)`, and let `z₀ = φ (-t₀) o` lie on a regular level `lv i`.

For `R q` the point of `e q` on the level, read in the extended chart at `z₀`, this file bounds
the distance of `R q - R q'` to the tangent cone at the point of `z₀` of the level slice
`W^u(xs) ∩ W^s(D.c 1) ∩ {f = lv i}`, read in that chart, by `C` times the distance of the normal
coordinates `SymplecticGeometry.NegGradientBoxChart.firstLevelNormalCoord` of the level at `R q`
and `R q'`, plus `δ ‖R q - R q'‖`, uniformly for small box parameters and the other parameters
near those of `q₀`.

This is `NegGradientBoxChart.exists_infDist_sub_tangentConeAt_firstLevelNormalCoord_le`
(`ParamChainNear/LevelNormal/End.lean`) for box `D.B 0`, which holds on a neighbourhood `V` of the
point of `z₀`. The point `z₀` lies in `W^u(xs)`, since the chart's chains start there
(`BoxChainData.IsBrokenEndChainsChart.ends`) and follow the flow into box `0`, and in `W^s(D.c 1)`,
since `o` does. So `xs ≠ D.c 1`, because a point of `W^u(c) ∩ W^s(c)` is `c` itself
(`SymplecticGeometry.eq_of_mem_unstableSet_inter_stableSet_negGradientFlow`) and `z₀` lies on a
regular level. The points `R q` lie in `V` for `q` near `q₀`, since they tend to `z₀`
(`BoxChainData.IsGluingTower.tendsto_chainLevelPoints_of_entrance`), and
`Filter.Eventually.exists_forall_le_of_nhds_subtype` turns a neighbourhood of `q₀` into small box
parameters and a neighbourhood of the other parameters, as in
`BoxChainData.IsGluingTower.exists_forall_norm_readStable_entrance_zero_sub_le`
(`ParamChainNear/LevelNormal/Chain/Free.lean`).

## Main results

* `BoxChainData.IsGluingTower.negGradientFlow_entrance_mem_unstableSet_inter_stableSet`: the
  trajectory through the entrance into box `0` lies in `W^u(xs) ∩ W^s(D.c 1)`.
* `BoxChainData.IsGluingTower.exists_forall_infDist_sub_mtangentConeAt_firstLevelNormalCoord_le`:
  the bound above.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2, §6.
-/

public section

universe u

open Bundle Filter Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ}
  {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {μ' : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
  {K : Set (D.B n).unstable}

namespace IsGluingTower

/-- **The trajectory through the entrance into box `0` lies in `W^u(xs) ∩ W^s(D.c 1)`.** Let the
chains of a chart `e` of the chains of the ends over the tower start in the unstable set of `xs`
(`bs = false`), and let the chain `e q₀` enter box `0` at `o = (D.B 0).read (x₀, 0)`, where
`‖x₀‖ ≤ r₁` and box `0` reads the points of its stable factor in the ball of radius `r₁` in
`W^s(D.c 1)`. Then every point `φ t o` of the trajectory through `o` lies in
`W^u(xs) ∩ W^s(D.c 1)`. -/
theorem negGradientFlow_entrance_mem_unstableSet_inter_stableSet
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hbs : bs = false) {r₁ : ℝ} (hS' : (D.B 0).StableFactorInStableSet r₁)
    {x₀ : (D.B 0).stable} (hx₀ : ‖x₀‖ ≤ r₁)
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (x₀, 0)) (t : ℝ) :
    negGradientFlow g hf t ((D.B 0).read (x₀, 0)) ∈
      (negGradientFlow g hf).unstableSet xs ∩ (negGradientFlow g hf).stableSet (D.c 1) :=
  -- The chain `e q₀` starts in `W^u(xs)` and follows the flow into box `0`; the point `o` of the
  -- stable factor of box `0` lies in `W^s(D.c 1)`.
  ⟨Flow.isInvariant_unstableSet _ xs t (hq₀ ▸ ((BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q₀)).entrance_zero_mem_iff
        (Flow.isInvariant_unstableSet _ _)).2 ((he.ends _ (e q₀).property).1 hbs)),
    Flow.isInvariant_stableSet _ _ t (hS'.read_mem (mem_closedBall_zero_iff.2 hx₀))⟩

/-- **The tangent cone of the level slice before box `0`, for the chains of a chart of the
ends.** Let `ht`, `D`, a continuous chart `e` of the chains of the ends and the regular level
`lv i` be as in `BoxChainData.IsGluingTower.tendsto_chainLevelPoints_of_entrance`, with
`bs = false`, so that the chains of `e` start in the unstable set of `xs`, and let `xs` be a
nondegenerate critical point of `f` of Morse index `finrank ℝ E`, a maximum. Let the box chart
`D.B 0` read its box of radius `r₁` inside its chart, with the points of the box whose reading
lies in `W^s(D.c 1)` those on its stable factor, and the points of that factor in `W^s(D.c 1)`.
Let `o = (D.B 0).read (x₀, 0)` with `‖x₀‖ < r₁`, let `z₀ = φ (-t₀) o` lie on the level `lv i`, and
let `q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose chain enters box
`0` at `o`. Let `σ : M → ℝ` be any function, and `δ > 0`.

Then there are `C ≥ 0`, `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points
`q = (τ, w')` and `q' = (τ', w'')` of the cube of `e` with `τ, τ' ∈ [0, a₁] ^ k` and
`w', w'' ∈ N`, with `R q` and `R q'` the points of `e q` and `e q'` on the level `lv i` read in
the extended chart at `z₀`, the distance of `R q - R q'` to the tangent cone at the point of `z₀`
of the slice `W^u(xs) ∩ W^s(D.c 1) ∩ {f = lv i}` read in that chart is at most
`C * ‖ν (R q) - ν (R q')‖ + δ * ‖R q - R q'‖`, where
`ν = (D.B 0).firstLevelNormalCoord σ t₀ z₀ (lv i)`.

The tower gives the first hypothesis on the box at `r₁ = r 0` (`IsGluingTower.mapsTo_addL`); the
radius is left free so that a strict bound `‖x₀‖ < r₁` can be had at a radius slightly larger
than the one at which a broken chain gives `‖x₀‖ ≤ r 0`. The balls of the box and `‖x₀‖` are
measured in the norm that the given `RiemannianBundle` instance puts on the tangent space at
`D.c 1`; the transition in `ν` and the norm on its target are those of `g`. -/
theorem exists_forall_infDist_sub_mtangentConeAt_firstLevelNormalCoord_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) (hbs : bs = false)
    (hxs : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E) {r₁ : ℝ}
    (hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) r₁ ×ˢ closedBall (0 : (D.B 0).unstable) r₁)
      (D.B 0).q.target)
    (hS : (D.B 0).StableSetOnFactor r₁)
    (hS' : (D.B 0).StableFactorInStableSet r₁)
    {x₀ : (D.B 0).stable} (hx₀ : ‖x₀‖ < r₁)
    {t₀ : ℝ} (hi : lv i = f (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0))))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (x₀, 0)) (σ : M → ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      infDist
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) i) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) i))
          (mtangentConeAt 𝓘(ℝ, E)
            ((negGradientFlow g hf).unstableSet xs ∩
              (negGradientFlow g hf).stableSet (D.c 1) ∩ f ⁻¹' {lv i})
            (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0)))) ≤
        C * ‖(D.B 0).firstLevelNormalCoord σ t₀
              (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0))) (lv i)
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0)))
                (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) i)) -
            (D.B 0).firstLevelNormalCoord σ t₀
              (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0))) (lv i)
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0)))
                (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) i))‖ +
          δ * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) i) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (x₀, 0)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) i)‖ := by
  -- The point `z₀` lies in `W^u(xs) ∩ W^s(D.c 1)`.
  obtain ⟨hza, hzs⟩ :=
    ht.negGradientFlow_entrance_mem_unstableSet_inter_stableSet he hbs hS' hx₀.le hq₀ (-t₀)
  set o := (D.B 0).read (x₀, 0)
  set z₀ := negGradientFlow g hf (-t₀) o
  -- `xs ≠ D.c 1`, since otherwise `z₀ = D.c 1` would be a critical point on a regular level.
  have hac : xs ≠ D.c 1 := fun hxc ↦ hlv (D.c 1) (hcrit 0 (Nat.zero_le n))
    ((congrArg f (eq_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf
      ⟨hxc ▸ hza, hzs⟩)).symm.trans hi.symm)
  -- The bound of the box chart `D.B 0` on a neighbourhood `V` of the point of `z₀`.
  obtain ⟨C, hC, V, hV, hCV⟩ := (D.B 0).exists_infDist_sub_tangentConeAt_firstLevelNormalCoord_le
    hac hxs hind hread hS hS' hx₀ rfl hza hi.symm σ hδ
  -- The points on the level tend to `z₀`, so their chart images eventually lie in `V`.
  have hR := ht.tendsto_chainLevelPoints_of_entrance hΦ hcrit he hec hlv hi hq₀
  obtain ⟨a₁, ha₁, N, hN, hqN⟩ := (((continuousAt_extChartAt z₀).tendsto.comp hR).eventually_mem
    hV).exists_forall_le_of_nhds_subtype (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ
  -- The tangent cone of Tau Ceti is that of the chart preimage, in which the lemma is stated.
  simp only [mtangentConeAt_eq_tangentConeAt_preimage]
  exact ⟨C, hC, a₁, ha₁, N, hN, fun q q' hqτ hqN' hq'τ hq'N ↦
    hCV _ (hqN q hqτ hqN') _ (hqN q' hq'τ hq'N)⟩

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
