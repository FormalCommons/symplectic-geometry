/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
import SymplecticGeometry.Analysis.Normed.Group.Pi

/-!
# The gluing through several boxes: the tangent cones of the level slices at the breaks

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`) with
exit points `w` and transition times `T`, let `P (0, s, v₀)` be its chain broken along the
trajectory, and let `e` be a continuous chart of the chains of the ends over it
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), with a point `q₀ = (0, w₀)` of its
cube whose chain leaves box `j` at `w j` for every break `j < n`.

At a break `j < n`, let `z = φ t₁ (w j)` lie on a regular level `lv i`, let `R q` be the point of
`e q` on that level, read in the extended chart at `z`, and let `N` be the normal coordinates
`SymplecticGeometry.NegGradientBoxChart.levelNormalCoord` of the level at `z` for the boxes `j`
and `j + 1`. This file shows that the distance of `R q - R q'` to the tangent cone at `z` of the
level slice `W^u(D.c (j + 1)) ∩ W^s(D.c (j + 2)) ∩ {f = lv i}`, read in the chart, is at most
`C ‖N (R q) - N (R q')‖ + δ ‖R q - R q'‖`, for `q`, `q'` near `q₀`, and then, for all breaks at
once, for box parameters at most some `a₁ > 0` and the other parameters near `w₀`.

At one break this is `NegGradientBoxChart.exists_infDist_sub_tangentConeAt_levelNormalCoord_le`
for the boxes `D.B j` and `D.B (j + 1)`, with the base points that the broken chain reads on the
unstable factor of box `j` (`BoxChainData.IsGluingTower.exists_norm_lt_and_eq_read`) and on the
stable factor of box `j + 1`
(`BoxChainData.IsGluingTower.IsBrokenChain.exists_entrance_succ_eq_read`), together with the
limit of the level points at `q₀`
(`BoxChainData.IsGluingTower.tendsto_chainLevelPoints_of_exit`), which puts `R q` in the
neighbourhood that the lemma gives. That lemma wants these base points strictly inside the balls
on which the boxes read their charts and their invariant sets. On the exit side the tower gives
this: the step from box `j` starts at an exit vector of norm less than `r j`, so box `j` may
read in any ball of radius `R j ≥ r j`. On the entrance side the tower gives only the closed ball
of radius `r (j + 1)`, so box `j + 1` is asked to read in a ball of radius `R (j + 1) > r (j + 1)`.
The setting `BoxChainData.IsBrokenEndChainsSetup` gives these readings for `R = D.r`
(`BoxChainData.IsBrokenChainSetup.mapsTo_target`,
`BoxChainData.IsBrokenChainSetup.read_mem_stableSet`,
`BoxChainData.IsBrokenChainSetup.read_mem_unstableSet` and
`BoxChainData.stableSetOnFactor_and_unstableSetOnFactor`), and `r j ≤ D.r j`
(`BoxChainData.IsGluingTower.r_le`); the strict inequality `r (j + 1) < D.r (j + 1)` at the boxes
after `0` is a hypothesis, which holds when the steps of the tower choose their radii below those
of `D`.

For all breaks, the constant is the sum of the constants of the finitely many breaks, and the
neighbourhood of `q₀` the intersection of theirs, which
`Filter.Eventually.exists_forall_le_of_nhds_subtype` turns into a bound on the box parameters and
a neighbourhood of `w₀`, as in the proof of
`IsGluingTower.exists_forall_norm_readUnstable_exit_sub_le_and_readStable_entrance_sub_le`.

## Main results

* `BoxChainData.IsGluingTower.exists_nhds_infDist_sub_tangentConeAt_levelNormalCoord_le`: at one
  break, the bound for all `q`, `q'` in a neighbourhood of `q₀`.
* `BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_levelNormalCoord_le`: the
  bound at every break, for box parameters at most some `a₁ > 0` and the other parameters in a
  neighbourhood of those of `q₀`.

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

/-- **The tangent cone of the level slice at a break, near a point.** Let `ht`, `D`, a continuous
chart `e` of the chains of the ends, the broken chain `P (0, s, v₀)`, the regular level `lv i`,
`j < n` and `t₁` be as in
`IsGluingTower.exists_nhds_norm_readUnstable_exit_sub_le_and_readStable_entrance_sub_le`, so that
`z = φ t₁ (w j)` lies on the level `lv i`, and let `q₀` be a point at which the chain `e q₀`
leaves box `j` at `w j`. The functions `hEx` and `hEnt`, whose levels the normal coordinates use
as sections, are arbitrary;
`BoxChainData.IsGluingTower.exists_forall_levelNormalCoord_chainLevelPoints_eq` takes
`hEnt = ℓ ∘ pr ∘ (D.B (j + 1)).readStable` and `hEx = hEnt ∘ φ (T (j + 1))`. Let the negative
gradient of `f` for `g` be Morse–Smale, let `D.c (j + 1) ≠ D.c (j + 2)` be nondegenerate critical
points, and let the boxes `j` and `j + 1` read their charts, and their
unstable and stable sets on their factors, in the boxes of radii `R₁ ≥ r j` and `R₁' > r (j + 1)`,
as in `NegGradientBoxChart.exists_infDist_sub_tangentConeAt_levelNormalCoord_le`. The first
inequality may be an equality because the tower reads `w j` strictly inside the radius `r j`
(`BoxChainData.IsGluingTower.exists_norm_lt_and_eq_read`); the second is strict because the
tower gives the entrance into box `j + 1` only in the closed ball of radius `r (j + 1)`.

Then for every `δ > 0` there are `C ≥ 0` and a neighbourhood `U` of `q₀` such that for all
`q, q' ∈ U`, with `R q` and `R q'` the points of `e q` and `e q'` on the level `lv i` read in the
extended chart at `z`, the distance of `R q - R q'` to the tangent cone at the point of `z` of the
level slice `W^u(D.c (j + 1)) ∩ W^s(D.c (j + 2)) ∩ {f = lv i}` read in the chart is at most
`C * ‖N (R q) - N (R q')‖ + δ * ‖R q - R q'‖`, where `N` is
`(D.B j).levelNormalCoord (D.B (j + 1)) hEx hEnt t₁ (T (j + 1) - t₁) z (lv i)`.

The radii of the tower and of the boxes are measured in the norms that the given
`RiemannianBundle` instance puts on the tangent spaces; the normal coordinates, and the norm in
`‖N (R q) - N (R q')‖`, are those of `g`. -/
theorem exists_nhds_infDist_sub_tangentConeAt_levelNormalCoord_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    {j : ℕ} (hj : j < n) (hEx hEnt : M → ℝ)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    (hms : IsMorseSmaleGradient g f)
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hc' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1 + 1)))
    (hcc' : D.c (j + 1) ≠ D.c (j + 1 + 1)) {R₁ R₁' : ℝ} (hR₁ : r j ≤ R₁)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) R₁ ×ˢ closedBall (0 : (D.B j).unstable) R₁)
      (D.B j).q.target)
    (hU : (D.B j).UnstableSetOnFactor R₁)
    (hU' : ∀ y ∈ closedBall (0 : (D.B j).unstable) R₁,
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hR₁' : r (j + 1) < R₁')
    (hread' : MapsTo (D.B (j + 1)).addL
      (closedBall (0 : (D.B (j + 1)).stable) R₁' ×ˢ closedBall (0 : (D.B (j + 1)).unstable) R₁')
      (D.B (j + 1)).q.target)
    (hS : (D.B (j + 1)).StableSetOnFactor R₁')
    (hS' : ∀ y ∈ closedBall (0 : (D.B (j + 1)).stable) R₁',
      (D.B (j + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 q₀, ∀ q ∈ U, ∀ q' ∈ U,
      infDist (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i) -
          extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i))
        (tangentConeAt ℝ ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
            (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)) ∩ f ⁻¹' {lv i}))
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
            (negGradientFlow g hf t₁ (w j)))) ≤
        C * ‖(D.B j).levelNormalCoord (D.B (j + 1))
              hEx hEnt t₁ (T (j + 1) - t₁)
              (negGradientFlow g hf t₁ (w j)) (lv i)
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
                (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) i)) -
            (D.B j).levelNormalCoord (D.B (j + 1))
              hEx hEnt t₁ (T (j + 1) - t₁)
              (negGradientFlow g hf t₁ (w j)) (lv i)
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
                (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) i))‖ +
          δ * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) i) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) i)‖ := by
  set z := negGradientFlow g hf t₁ (w j)
  -- The broken chain reads `w j` on the unstable factor of box `j`, and its image at the
  -- entrance of box `j + 1` on the stable factor of that box, strictly inside the balls of
  -- radii `R₁` and `R₁'`.
  obtain ⟨v₁, hv₁, hwj⟩ := ht.exists_norm_lt_and_eq_read hj
  obtain ⟨y₁, hy₁, hentr⟩ := hb.exists_entrance_succ_eq_read (k := j) (by omega)
  have hent' : negGradientFlow g hf (T (j + 1)) (w j) = (D.B (j + 1)).read (y₁, 0) :=
    (hb.entrance_succ_eq ⟨j, hj⟩).symm.trans hentr
  have hv₁R : ‖v₁‖ < R₁ := hv₁.trans_le hR₁
  have hy₁R : ‖y₁‖ < R₁' := hy₁.trans_lt hR₁'
  -- The point on the level tends to `z`.
  have hR := ht.tendsto_chainLevelPoints_of_exit hΦ hcrit he hec hlv hi hq₀
  -- The bound of the tangent-cone lemma at the boxes `j` and `j + 1`.
  obtain ⟨C, hC, V, hV, hCV⟩ :=
    (D.B j).exists_infDist_sub_tangentConeAt_levelNormalCoord_le (D.B (j + 1)) hms hc hc' hcc'
      hread hU hU' hread' hS hS' hv₁R hy₁R (t := t₁) (t' := T (j + 1) - t₁) (z := z)
      (by rw [← hwj]) (by rw [← hent', ← Flow.map_add, neg_sub, sub_add_cancel]) hi.symm
      hEx hEnt hδ
  -- Near `q₀`, the point on the level lies in the neighbourhood that the lemma gives.
  exact ⟨C, hC, _, ((continuousAt_extChartAt z).tendsto.comp hR) hV,
    fun q hq q' hq' ↦ hCV _ hq _ hq'⟩

/-- **The tangent cones of the level slices at every break.** Let `ht`, `D`, a continuous chart
`e` of the chains of the ends and the broken chain `P (0, s, v₀)` be as in
`IsGluingTower.exists_nhds_infDist_sub_tangentConeAt_levelNormalCoord_le`, take at every break
`j < n` a time `t j` such that `z j = φ (t j) (w j)` lies on the regular level `lv (i j)`, and
functions `hEx j` and `hEnt j`, arbitrary, whose levels the normal coordinates use as sections, such
as `hEnt j = ℓ j ∘ pr j ∘ (D.B (j + 1)).readStable` and `hEx j = hEnt j ∘ φ (T (j + 1))` for the
section data of `BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoord_sub_le`. Let
`q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose chain leaves box `j` at
`w j` for every `j < n`. Let the negative gradient of `f` for
`g` be Morse–Smale, let the critical points `D.c (j + 1)` of the boxes `j ≤ n` be nondegenerate,
with `D.c (j + 1) ≠ D.c (j + 2)` for `j < n`, let every box `j ≤ n` read its chart in its box of
radius `R j`, let every box `j < n` read its unstable set on its unstable factor in the ball of
radius `R j ≥ r j`, and let every box `j + 1`, `j < n`, read its stable set on its stable factor
in the ball of radius `R (j + 1) > r (j + 1)`, as in
`NegGradientBoxChart.exists_infDist_sub_tangentConeAt_levelNormalCoord_le`. Box `0` thus needs
no strict inequality, and box `n` no reading of its unstable set. For `R = D.r`, the setting
`BoxChainData.IsBrokenEndChainsSetup` gives the readings of the charts and of the invariant sets
(`BoxChainData.IsBrokenChainSetup.mapsTo_target`,
`BoxChainData.IsBrokenChainSetup.read_mem_stableSet`,
`BoxChainData.IsBrokenChainSetup.read_mem_unstableSet` and
`BoxChainData.stableSetOnFactor_and_unstableSetOnFactor`), and `r j ≤ D.r j`
(`BoxChainData.IsGluingTower.r_le`), but not `r (j + 1) < D.r (j + 1)`; that strict inequality
is needed because that lemma wants the entrance of the broken chain into box `j + 1`, which the
tower gives in the closed ball of radius `r (j + 1)`, strictly inside the ball. The setting gives
neither the Morse–Smale condition nor the nondegeneracy of `D.c 1`: these are hypotheses of their
own.

Then for every `δ > 0` there are `C ≥ 0`, `a₁ > 0` and a neighbourhood `N` of `w₀` such that for
all points `q = (τ, w')` and `q' = (τ', w'')` of the cube of `e` with `τ, τ' ∈ [0, a₁] ^ k` and
`w', w'' ∈ N`, and every break `j < n`, with `R_j q` and `R_j q'` the points of `e q` and `e q'`
on the level `lv (i j)` read in the extended chart at `z j`, the distance of `R_j q - R_j q'` to
the tangent cone at the point of `z j` of the level slice
`W^u(D.c (j + 1)) ∩ W^s(D.c (j + 2)) ∩ {f = lv (i j)}` read in the chart is at most
`C * ‖N_j (R_j q) - N_j (R_j q')‖ + δ * ‖R_j q - R_j q'‖`, where `N_j` is
`(D.B j).levelNormalCoord (D.B (j + 1)) (hEx j) (hEnt j) (t j) (T (j + 1) - t j) (z j)
(lv (i j))`. The constants do not depend on `τ`, `τ'` or `j`.

The radii of the tower and of the boxes are measured in the norms that the given
`RiemannianBundle` instance puts on the tangent spaces; the normal coordinates, and the norm in
`‖N_j (R_j q) - N_j (R_j q')‖`, are those of `g`. -/
theorem exists_forall_infDist_sub_tangentConeAt_levelNormalCoord_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    {y₀ : (D.B 0).stable} {s : Y} {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀)
    {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : ℕ → lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ j < n, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv (i j))
    (hEx hEnt : ℕ → M → ℝ)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    (hms : IsMorseSmaleGradient g f)
    (hc : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hcc' : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1)) {R : ℕ → ℝ} (hrR : ∀ j < n, r j ≤ R j)
    (hrR' : ∀ j < n, r (j + 1) < R (j + 1))
    (hread : ∀ j ≤ n, MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (R j) ×ˢ closedBall (0 : (D.B j).unstable) (R j))
      (D.B j).q.target)
    (hU : ∀ j < n, (D.B j).UnstableSetOnFactor (R j))
    (hU' : ∀ j < n, ∀ y ∈ closedBall (0 : (D.B j).unstable) (R j),
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hS : ∀ j < n, (D.B (j + 1)).StableSetOnFactor (R (j + 1)))
    (hS' : ∀ j < n, ∀ y ∈ closedBall (0 : (D.B (j + 1)).stable) (R (j + 1)),
      (D.B (j + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N → ∀ j (_ : j < n),
      infDist (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j)) -
          extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j)))
        (tangentConeAt ℝ ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
            (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)) ∩ f ⁻¹' {lv (i j)}))
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (negGradientFlow g hf (t j) (w j)))) ≤
        C * ‖(D.B j).levelNormalCoord (D.B (j + 1))
              (hEx j) (hEnt j) (t j) (T (j + 1) - t j)
              (negGradientFlow g hf (t j) (w j)) (lv (i j))
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
                (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) (i j))) -
            (D.B j).levelNormalCoord (D.B (j + 1))
              (hEx j) (hEnt j) (t j) (T (j + 1) - t j)
              (negGradientFlow g hf (t j) (w j)) (lv (i j))
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
                (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) (i j)))‖ +
          δ * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j)) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j))‖ := by
  have hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f :=
    fun j hj ↦ (hc j hj).mem_criticalPoints
  -- The bound at every break, each with its own constant and neighbourhood of `q₀`.
  choose C hC U hU hCU using fun j : Fin n ↦
    ht.exists_nhds_infDist_sub_tangentConeAt_levelNormalCoord_le hΦ hcrit hb he hec
      (hlv j j.isLt) j.isLt (hEx j) (hEnt j) (hi j j.isLt) (hq₀ j j.isLt) hms
      (hc j j.isLt.le) (hc (j + 1) j.isLt) (hcc' j j.isLt) (hrR j j.isLt)
      (hread j j.isLt.le) (hU j j.isLt) (hU' j j.isLt) (hrR' j j.isLt)
      (hread (j + 1) j.isLt) (hS j j.isLt) (hS' j j.isLt) hδ
  -- The sum of the constants, and the box parameters and other parameters for which `q` lies
  -- in every neighbourhood.
  have hUq : ∀ᶠ q in 𝓝 q₀, q ∈ ⋂ j, U j := iInter_mem.2 hU
  obtain ⟨a₁, ha₁, N, hN, hqN⟩ :=
    hUq.exists_forall_le_of_nhds_subtype (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ ↦ hC j, a₁, ha₁, N, hN,
    fun q q' hqτ hq'τ hqN' hq'N' j hj ↦ ?_⟩
  have hq := mem_iInter.1 (hqN q hqτ hqN') ⟨j, hj⟩
  have hq' := mem_iInter.1 (hqN q' hq'τ hq'N') ⟨j, hj⟩
  refine (hCU ⟨j, hj⟩ q hq q' hq').trans ?_
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ _)) (norm_nonneg _)) le_rfl

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
