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
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import SymplecticGeometry.Geometry.Manifold.TangentCone.Basic

/-!
# The gluing through several boxes: the tangent cone of the level after the last box

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`), and
let `e` be a continuous chart of the chains of the ends over it
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) whose end `ye` is a minimum
(`be = false`). Let `q₀ = (0, w₀)` be a point of its cube whose chain leaves box `n` at the point
`o = (D.B n).read (0, z₀)` of the unstable factor of box `n`, and let `z₁ = φ t₁ o` lie on a
regular level `lv i` between the values of `f` at the ends.

On that level, the slice `Σ = W^u(D.c (n + 1)) ∩ W^s(ye) ∩ {f = lv i}` is cut out near `z₁` by
the normal coordinates `SymplecticGeometry.NegGradientBoxChart.lastLevelNormalCoord` of box `n`,
which gives a bound on the distance to its tangent cone at `z₁`
(`SymplecticGeometry.NegGradientBoxChart.exists_infDist_sub_tangentConeAt_lastLevelNormalCoord_le`,
`ParamChainNear/LevelNormal/End.lean`). This file reads that bound at the points `R q` of the
chains `e q` on the level, for all `q` with small box parameters and other parameters near `w₀`.

The hypotheses of the one-box bound come from the setting: the tower reads the box of radius `r n`
of box `n` in its chart (`BoxChainData.IsGluingTower.mapsTo_addL`); the chains of `e` leave the
last box in `W^s(ye)` (`BoxChainData.IsBrokenEndChainsChart.ends`), so `z₁ ∈ W^s(ye)`; and
`D.c (n + 1) ≠ ye`, since `z₁` lies in `W^u(D.c (n + 1))` strictly above `f ye`
(`SymplecticGeometry.eq_of_mem_unstableSet_of_le_negGradientFlow`). The points `R q` tend to `z₁`
(`BoxChainData.IsGluingTower.tendsto_chainLevelPoints_of_exit`), so they lie in the neighbourhood
of the one-box bound for `q` near `q₀`, and
`Filter.Eventually.exists_forall_le_of_nhds_subtype` turns that neighbourhood of `q₀` into small
box parameters and a neighbourhood of `w₀`, as in
`BoxChainData.IsGluingTower.exists_forall_norm_readUnstable_exit_last_sub_le`
(`ParamChainNear/LevelNormal/Chain/Free.lean`).

## Main results

* `BoxChainData.IsBrokenEndChainsChart.negGradientFlow_exit_mem_unstableSet_inter_stableSet`:
  the trajectory through the exit from box `n` lies in `W^u(D.c (n + 1)) ∩ W^s(ye)`.
* `BoxChainData.IsGluingTower.exists_forall_infDist_sub_mtangentConeAt_lastLevelNormalCoord_le`:
  the bound on the distance to the tangent cone of the level slice after box `n`, at the points of
  the chains of `e` on that level.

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

omit [TopologicalSpace Y] in
/-- **The trajectory through the exit from box `n` lies in `W^u(D.c (n + 1)) ∩ W^s(ye)`.** Let the
chains of a chart `e` of the chains of the ends end in the stable set of `ye` (`be = false`), and
let the chain `e q₀` leave box `n` at `o = (D.B n).read (0, z₀)`, where `‖z₀‖ ≤ r₁` and box `n`
reads the points of its unstable factor in the ball of radius `r₁` in `W^u(D.c (n + 1))`. Then every
point `φ t o` of the trajectory through `o` lies in `W^u(D.c (n + 1)) ∩ W^s(ye)`. -/
theorem IsBrokenEndChainsChart.negGradientFlow_exit_mem_unstableSet_inter_stableSet {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hbe : be = false) {r₁ : ℝ} (hU' : (D.B n).UnstableFactorInUnstableSet r₁)
    {z₀ : (D.B n).unstable} (hz₀ : ‖z₀‖ ≤ r₁)
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, z₀)) (t : ℝ) :
    negGradientFlow g hf t ((D.B n).read (0, z₀)) ∈
      (negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩ (negGradientFlow g hf).stableSet ye :=
  ⟨Flow.isInvariant_unstableSet _ _ t (hU'.read_mem (mem_closedBall_zero_iff.2 hz₀)),
    Flow.isInvariant_stableSet _ _ t (hq₀ ▸ ((he.ends _ (e q₀).property).2 hbe))⟩

namespace IsGluingTower

/-- **The tangent cone of the level after box `n`, at the chains of the ends.** Let `ht`, `D` and
a continuous chart `e` of the chains of the ends be as in
`BoxChainData.IsGluingTower.tendsto_chainLevelPoints_of_exit`, with the end `ye` a nondegenerate
critical point of `f` of Morse index `0`, a minimum, and `be = false`. Let box `n` read the
unstable set of `D.c (n + 1)` on its unstable factor in its box of radius `r n`, in both
directions: the points of the box in `W^u(D.c (n + 1))` lie on the unstable factor, and the
points of that factor lie in `W^u(D.c (n + 1))`. Let `z₀` be an unstable vector of box `n` with
`‖z₀‖ < r n`, let `z₁ = φ t₁ ((D.B n).read (0, z₀))` lie on the regular level `lv i`, and let
`q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose chain leaves box `n`
at `(D.B n).read (0, z₀)`. Let `σ : M → ℝ` and `δ > 0`.

Then there are `C ≥ 0`, `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points
`q = (τ, w')` and `q' = (τ', w'')` of the cube of `e` with `τ, τ' ∈ [0, a₁] ^ k` and
`w', w'' ∈ N`, with `R q` and `R q'` the points of `e q` and `e q'` on the level `lv i` read in
the extended chart at `z₁`, the distance of `R q - R q'` to the tangent cone at the point of `z₁`
of the slice `W^u(D.c (n + 1)) ∩ W^s(ye) ∩ {f = lv i}` read in that chart is at most
`C * ‖Nₗ (R q) - Nₗ (R q')‖ + δ * ‖R q - R q'‖`, with
`Nₗ = (D.B n).lastLevelNormalCoord σ t₁ z₁ (lv i)`.

The strict bound `‖z₀‖ < r n` is that of
`NegGradientBoxChart.exists_infDist_sub_tangentConeAt_lastLevelNormalCoord_le`: the level slice
is cut out by the normal coordinates only near a point inside the box. The radii, `‖z₀‖` and the
hypotheses on the tower are measured in the norm that the given `RiemannianBundle` instance puts
on the tangent spaces; the normal coordinates, and the norm in `‖Nₗ (R q) - Nₗ (R q')‖`, are
those of `g`. -/
theorem exists_forall_infDist_sub_mtangentConeAt_lastLevelNormalCoord_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (hbe : be = false)
    (hye : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f ye = 0) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (hU : (D.B n).UnstableSetOnFactor (r n))
    (hU' : (D.B n).UnstableFactorInUnstableSet (r n))
    {z₀ : (D.B n).unstable} (hz₀ : ‖z₀‖ < r n) (σ : M → ℝ) {t₁ : ℝ}
    (hi : lv i = f (negGradientFlow g hf t₁ ((D.B n).read (0, z₀))))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, z₀))
    {δ : ℝ} (hδ : 0 < δ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      infDist
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) i) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) i))
          (mtangentConeAt 𝓘(ℝ, E)
            ((negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩
              (negGradientFlow g hf).stableSet ye ∩ f ⁻¹' {lv i})
            (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))) ≤
        C * ‖(D.B n).lastLevelNormalCoord σ t₁ (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
              (lv i) (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
                (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) i)) -
            (D.B n).lastLevelNormalCoord σ t₁ (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
              (lv i) (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
                (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) i))‖ +
          δ * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
                (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) i) -
              extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
                (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) i)‖ := by
  -- The point `z₁` lies in `W^u(D.c (n + 1))`, and in `W^s(ye)` since the chains end there.
  obtain ⟨hzu, hzs⟩ := he.negGradientFlow_exit_mem_unstableSet_inter_stableSet hbe hU' hz₀.le hq₀ t₁
  set o₀ := (D.B n).read (0, z₀)
  set z₁ := negGradientFlow g hf t₁ o₀
  -- It lies strictly above `f ye`, so not in `W^u(ye)`: the two ends differ.
  have hlt : f ye < f z₁ := by
    have := i.property.1
    simp only [hbe, Bool.cond_false] at this
    exact hi ▸ this
  have hca : D.c (n + 1) ≠ ye := by
    rintro hc
    rw [hc] at hzu
    have := eq_of_mem_unstableSet_of_le_negGradientFlow g hf hzu hlt.le
    rw [this] at hlt
    exact lt_irrefl _ hlt
  -- The bound for box `n` near the point of `z₁`.
  obtain ⟨C, hC, V, hV, hCV⟩ :=
    (D.B n).exists_infDist_sub_tangentConeAt_lastLevelNormalCoord_le hca hye hind
      (ht.mapsTo_addL le_rfl) hU hU' hz₀ rfl hzs hi.symm σ hδ
  -- The points of the chains on the level tend to `z₁`.
  have hR := ht.tendsto_chainLevelPoints_of_exit hΦ hcrit he hec hlv hi hq₀
  obtain ⟨a₁, ha₁, N, hN, hqN⟩ :=
    (((continuousAt_extChartAt z₁).tendsto.comp hR).eventually_mem
      hV).exists_forall_le_of_nhds_subtype (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ
  -- The tangent cone of Tau Ceti is that of the chart preimage, in which the lemma is stated.
  simp only [mtangentConeAt_eq_tangentConeAt_preimage]
  exact ⟨C, hC, a₁, ha₁, N, hN, fun q q' hqτ hqN' hq'τ hq'N ↦
    hCV _ (hqN q hqτ hqN') _ (hqN q' hq'τ hq'N)⟩

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
