/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BoundaryData
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
import SymplecticGeometry.Analysis.Calculus.FDeriv.ConeLowerBound
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.Joint
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPointsEq
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.TangentBreak
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.TangentFirst
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.TangentConeLast

/-!
# The gluing through several boxes: the records on the levels and the level coordinates

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`) with
exit points `w` and transition times `T`, and let `e` be a continuous chart of the chains of the
ends over it (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), with a point
`q₀ = (0, w₀)` of its cube whose chain leaves box `j` at `w j` for every break `j < n`.

The levels of the chains are the regular levels at the breaks `j < n`, the level before box `0`
when `bs = false` (the start `xs` a maximum) and the level after box `n` when `be = false` (the end
`ye` a minimum). On each level `l`, let `R_l q` be the point of the chain `e q` on it, read in the
extended chart at the point `z_l` of the broken chain `e q₀` on it, and let `Σ_l` be the
intersection of that level with the unstable set of the critical point before it and the stable
set of the critical point after it.

The main result of this file says that the records `R_l` of the chains on all levels together form
a graph of small slope over the tangent cones of the strata: for every `δ > 0`, once the box
parameters are at most some `a₁ > 0` and the other parameters lie near `w₀`, for two chains `e q`
and `e q'` with the same box parameters and every `c` that bounds `‖R_l q - R_l q'‖` on all
levels, the distance of `R_l q - R_l q'` to the tangent cone (`tangentConeAt`) of the chart image
of `Σ_l` at the point of `z_l` is at most `δ c`, on every level. The constants do not depend on
the box parameters, and the statement covers chains broken at any number of boxes, `k = 0`
included.

The proof puts two halves together, level by level. The tangent-cone half
(`BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_levelNormalCoord_le`,
`BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_firstLevelNormalCoord_le` and
`BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_lastLevelNormalCoord_le`),
applied with `δ / 2`, bounds that distance by `C ‖N_l (R_l q) - N_l (R_l q')‖ + δ / 2 · c`, where
`N_l` are the normal coordinates of the level. The normal-coordinate half
(`BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoords_sub_le`), which comes from the
equal-time boundary estimate box by box, bounds `‖N_l (R_l q) - N_l (R_l q')‖` by `ε c` at equal
box parameters for every `ε > 0`; the choice `ε = δ / (2 C + 1)` gives the bound.

This is the estimate behind the injectivity of the level charts near a broken trajectory, in the
gluing of broken gradient trajectories ([Wehrheim2012], §2), which the second result of the file
proves. On each level `l`, read the record `R_l q` through a map `φ_l` whose strict derivative at
the chart point of `z_l` is bounded below by `c > 0` on the tangent cone of the stratum. At equal
box parameters near `0` and other parameters near `w₀`, the joint record `(φ_l (R_l q))_l` then
determines `q`. Take the level on which `‖R_l q - R_l q'‖` is largest: the slope bound, with a `δ`
small for all the `φ_l`, puts that difference within `δ‖R_l q - R_l q'‖` of the tangent cone, so
`HasStrictFDerivAt.exists_eq_of_infDist_le_of_apply_eq` makes it vanish when the values of `φ_l`
agree. Then the records agree on every level, and
`BoxChainData.IsGluingTower.exists_forall_eq_of_chainLevelPoints_eq` gives `q = q'`.

## Main results

* `BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_le`: the bound above on
  every level.
* `BoxChainData.IsBrokenEndChainsChart.exists_injOn_levelCoords`: the records on all levels, read
  through maps whose derivatives are bounded below on the tangent cones of the strata, are
  injective near `q₀` at fixed box parameters.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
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

/-- **The records on the levels form a graph of small slope.** Let `ht`, `D`, a continuous chart
`e` of the chains of the ends, the point `q₀ = (0, w₀)` of its cube, the section data `pr j`,
`H j`, `ℓ j`, the times `t j` and the regular levels `lv (i j)` at the breaks `j < n`, and the
data `yₛ`, `σₛ`, `tₛ`, `lv iₛ` of the level before box `0` (when `bs = false`) and `zₑ`, `σₑ`, `tₑ`,
`lv iₑ` of the level after box `n` (when `be = false`) be as in
`BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoords_sub_le`, with the equal-time
estimate at every box with a free parameter, for every `θ > 0`, and with the metric of `g` as the
Riemannian structure. Let `g` be Morse–Smale, the critical points `D.c (j + 1)`, `j ≤ n`,
nondegenerate, any two consecutive ones distinct, and the boxes read their charts and their
invariant sets in balls of radii `R j` as in
`BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_levelNormalCoord_le`. When
`bs = false`, let `xs` be a nondegenerate maximum and box `0` read its chart and the stable set
of `D.c 1` in a ball of radius `r₁ > ‖yₛ‖`; when `be = false`, let `ye` be a nondegenerate minimum
and box `n` read the unstable set of `D.c (n + 1)` in the ball of radius `r n > ‖zₑ‖`.

Then for every `δ > 0` there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all
points `q = (τ, w')` and `q' = (τ, w'')` of the cube of `e` with the same box parameters
`τ ∈ [0, a₁] ^ k` and `w', w'' ∈ N`, and every `c` that bounds the distance of the points of
`e q` and `e q'` on every level, read in the extended chart at the point of `e q₀` on it, the
distance of their difference to the tangent cone, at the point of `e q₀`, of the chart image of the
stratum of that level is at most `δ c`, on every level. The strata are
`W^u(D.c (j + 1)) ∩ W^s(D.c (j + 2)) ∩ {f = lv (i j)}` at the break `j`,
`W^u(xs) ∩ W^s(D.c 1) ∩ {f = lv iₛ}` before box `0` and
`W^u(D.c (n + 1)) ∩ W^s(ye) ∩ {f = lv iₑ}` after box `n`. -/
theorem exists_forall_infDist_sub_tangentConeAt_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hΓ : Γ 0 = D.baseDisc) (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (hc : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : ℕ → lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ j < n, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv (i j))
    {W : ℕ → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {pr : ∀ j, (D.B (j + 1)).stable → W j} {H : ∀ j, Submodule ℝ (W j)}
    {ℓ : ∀ j, W j →L[ℝ] ℝ}
    (hℓH : ∀ j < n, ∀ y,
      ℓ j (pr j ((D.B (j + 1)).readStable y)) = 0 ↔ pr j ((D.B (j + 1)).readStable y) ∈ H j)
    (hℓ0 : ∀ j < n,
      ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ∀ j < n, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : ∀ j < n, deriv (fun s ↦ ℓ j (pr j ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ j (hj : j < n), ∀ q ∈ paramCube (Icc 0 a₀) S (r n),
      pr j ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    {iₛ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {yₛ : (D.B 0).stable} {σₛ : M → ℝ} {tₛ : ℝ}
    (hfirst : bs = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₛ) ∧ ‖yₛ‖ ≤ r 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((D.B 0).read (yₛ, 0)) ∧
      deriv (fun s ↦ σₛ (negGradientFlow g hf s ((D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
      lv iₛ = f (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (yₛ, 0) ∧
      ∀ᶠ q in 𝓝 q₀, σₛ ((e q : Chains M (n + 1)).2.2 0).1 = σₛ ((D.B 0).read (yₛ, 0)))
    {iₑ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {zₑ : (D.B n).unstable} {σₑ : M → ℝ} {tₑ : ℝ}
    (hlast : be = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₑ) ∧ ‖zₑ‖ ≤ r n ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((D.B n).read (0, zₑ)) ∧
      deriv (fun s ↦ σₑ (negGradientFlow g hf s ((D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
      lv iₑ = f (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, zₑ) ∧
      ∀ᶠ q in 𝓝 q₀,
        σₑ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((D.B n).read (0, zₑ)))
    (hest : ∀ θ > 0, ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B m).HasEqualTimeEstimate (r m) θ T₁)
    (hms : IsMorseSmaleGradient g f) (hcc' : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    {R : ℕ → ℝ} (hrR : ∀ j < n, r j ≤ R j) (hrR' : ∀ j < n, r (j + 1) < R (j + 1))
    (hread : ∀ j ≤ n, MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (R j) ×ˢ closedBall (0 : (D.B j).unstable) (R j))
      (D.B j).q.target)
    (hU : ∀ j < n, (D.B j).UnstableSetOnFactor (R j))
    (hU' : ∀ j < n, (D.B j).UnstableFactorInUnstableSet (R j))
    (hS : ∀ j < n, (D.B (j + 1)).StableSetOnFactor (R (j + 1)))
    (hS' : ∀ j < n, (D.B (j + 1)).StableFactorInStableSet (R (j + 1)))
    {r₁ : ℝ}
    (hfirst' : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
      manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
      MapsTo (D.B 0).addL
        (closedBall (0 : (D.B 0).stable) r₁ ×ˢ closedBall (0 : (D.B 0).unstable) r₁)
        (D.B 0).q.target ∧
      (D.B 0).StableSetOnFactor r₁ ∧
      (D.B 0).StableFactorInStableSet r₁ ∧
      ‖yₛ‖ < r₁)
    (hlast' : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
      manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
      (D.B n).UnstableSetOnFactor (r n) ∧
      (D.B n).UnstableFactorInUnstableSet (r n) ∧
      ‖zₑ‖ < r n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N → ∀ c : ℝ,
        (∀ j < n,
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j)) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j))‖ ≤ c) →
        (bs = false →
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ)‖ ≤ c) →
        (be = false →
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ)‖ ≤ c) →
        (∀ j < n,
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
                (negGradientFlow g hf (t j) (w j)))) ≤ δ * c) ∧
        (bs = false →
          infDist
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
                  (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                    (f (cond bs (D.c 1) xs)) iₛ) -
                extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
                  (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                    (f (cond bs (D.c 1) xs)) iₛ))
              (tangentConeAt ℝ
                ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))).symm ⁻¹'
                  ((negGradientFlow g hf).unstableSet xs ∩
                    (negGradientFlow g hf).stableSet (D.c 1) ∩ f ⁻¹' {lv iₛ}))
                (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
                  (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))))) ≤ δ * c) ∧
        (be = false →
          infDist
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
                  (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                    (f (cond bs (D.c 1) xs)) iₑ) -
                extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
                  (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                    (f (cond bs (D.c 1) xs)) iₑ))
              (tangentConeAt ℝ
                ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))).symm ⁻¹'
                  ((negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩
                    (negGradientFlow g hf).stableSet ye ∩ f ⁻¹' {lv iₑ}))
                (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
                  (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))))) ≤ δ * c) := by
  -- `hg` makes the instance that of `g`; the bounds used below take it as an instance.
  subst hg
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f :=
    fun j hj ↦ (hc j hj).mem_criticalPoints
  -- A bound at an end level holds only when that level exists; when it does not, any constants
  -- do, so the constants can be chosen before knowing which case holds.
  have hcases : ∀ {p : Prop} {Q : ℝ → ℝ → Set (Y × (D.B n).unstable) → Prop},
      (p → ∃ C : ℝ, 0 ≤ C ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
        Q C a₁ N) →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
        p → Q C a₁ N := fun {p} _ hpQ ↦ by
    by_cases hp : p
    · obtain ⟨C, hC, a₁, ha₁, N, hN, hQ⟩ := hpQ hp; exact ⟨C, hC, a₁, ha₁, N, hN, fun _ ↦ hQ⟩
    · exact ⟨0, le_rfl, 1, one_pos, univ, univ_mem, fun hp' ↦ absurd hp' hp⟩
  -- The tangent-cone bounds with `δ / 2`: at the breaks, before box `0` and after box `n`.
  obtain ⟨C₁, hC₁, a₁, ha₁, N₁, hN₁, hB⟩ :=
    ht.exists_forall_infDist_sub_tangentConeAt_levelNormalCoord_le hΦ hb he hec hlv
      (fun j y ↦ ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
      (fun j y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y))) hi hq₀τ hq₀ hms hc hcc' hrR hrR'
      hread hU hU' hS hS' (half_pos hδ)
  obtain ⟨C₂, hC₂, a₂, ha₂, N₂, hN₂, hF⟩ := hcases fun hbs : bs = false ↦
    ht.exists_forall_infDist_sub_tangentConeAt_firstLevelNormalCoord_le hΦ hcrit he hec
      (hfirst hbs).1 hbs (hfirst' hbs).1 (hfirst' hbs).2.1 (hfirst' hbs).2.2.1
      (hfirst' hbs).2.2.2.1 (hfirst' hbs).2.2.2.2.1 (hfirst' hbs).2.2.2.2.2
      (hfirst hbs).2.2.2.2.1 hq₀τ (hfirst hbs).2.2.2.2.2.1 σₛ (half_pos hδ)
  obtain ⟨C₃, hC₃, a₃, ha₃, N₃, hN₃, hL⟩ := hcases fun hbe : be = false ↦
    ht.exists_forall_infDist_sub_tangentConeAt_lastLevelNormalCoord_le hΦ hcrit he hec hbe
      (hlast' hbe).1 (hlast' hbe).2.1 (hlast hbe).1 (hlast' hbe).2.2.1 (hlast' hbe).2.2.2.1
      (hlast' hbe).2.2.2.2 σₑ (hlast hbe).2.2.2.2.1 hq₀τ (hlast hbe).2.2.2.2.2.1 (half_pos hδ)
  -- The normal coordinates, with `ε = δ / (2 C + 1)` for the sum `C` of the three constants,
  -- so that `C ε ≤ δ / 2`.
  set C := C₁ + C₂ + C₃
  have h2C : 0 < 2 * C + 1 := by positivity
  have hCε : C * (δ / (2 * C + 1)) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h2C two_pos]
    nlinarith
  obtain ⟨a₄, ha₄, N₄, hN₄, hJ⟩ :=
    ht.exists_forall_norm_levelNormalCoords_sub_le rfl hΓ hS₀ hΦ hcrit hb he hec hlv hℓH hℓ0 hℓ
      hv hPk hi hq₀τ hq₀ hfirst hlast hest (div_pos hδ h2C)
  refine ⟨min (min a₁ a₂) (min a₃ a₄), lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),
    N₁ ∩ N₂ ∩ N₃ ∩ N₄, inter_mem (inter_mem (inter_mem hN₁ hN₂) hN₃) hN₄,
    fun q q' hqq' hqτ hqN hq'N c hcb hcₛ hcₑ ↦ ?_⟩
  -- On each level: a distance at most `C' u + δ / 2 · v`, with `C' ≤ C`, `u ≤ ε c` and `v ≤ c`,
  -- is at most `δ c`.
  have step : ∀ {d u v C' : ℝ}, 0 ≤ C' → C' ≤ C → 0 ≤ u → 0 ≤ v →
      d ≤ C' * u + δ / 2 * v → u ≤ δ / (2 * C + 1) * c → v ≤ c → d ≤ δ * c :=
    fun hC' hC'C hu hv _ hu' hv' ↦ by
      nlinarith [mul_le_mul hC'C hu' hu (hC'.trans hC'C),
        mul_le_mul_of_nonneg_right hCε (hv.trans hv')]
  have hτ := fun l ↦ And.imp le_min_iff.1 le_min_iff.1 (le_min_iff.1 (hqτ l))
  have key := hJ q q' hqq' (fun l ↦ (hτ l).2.2) hqN.2 hq'N.2 c hcb hcₛ hcₑ
  refine ⟨fun j hj ↦ ?_, fun hbs ↦ ?_, fun hbe ↦ ?_⟩
  · exact step hC₁ (by linarith) (norm_nonneg _) (norm_nonneg _)
      (hB q q' (fun l ↦ (hτ l).1.1) (hqq' ▸ fun l ↦ (hτ l).1.1) hqN.1.1.1 hq'N.1.1.1 j hj)
      (key.1 j hj) (hcb j hj)
  · exact step hC₂ (by linarith) (norm_nonneg _) (norm_nonneg _)
      (hF hbs q q' (fun l ↦ (hτ l).1.2) hqN.1.1.2 (hqq' ▸ fun l ↦ (hτ l).1.2) hq'N.1.1.2)
      (key.2.1 hbs) (hcₛ hbs)
  · exact step hC₃ (by linarith) (norm_nonneg _) (norm_nonneg _)
      (hL hbe q q' (fun l ↦ (hτ l).2.1) hqN.1.2 (hqq' ▸ fun l ↦ (hτ l).2.1) hq'N.1.2)
      (key.2.2 hbe) (hcₑ hbe)

end IsGluingTower

/-- **The level coordinates are injective at fixed box parameters.** Let `ht`, `D`, the continuous
chart `e` of the chains of the ends, the point `q₀ = (0, w₀)` of its cube, the levels and their
data be as in `BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_le`, and as in
`BoxChainData.IsGluingTower.exists_forall_eq_of_chainLevelPoints_eq`: `q ↦ e q` is injective as a
map to the chains, `S₀` is a point when `bs`, and `K = {0}` when `be`. Write `z_l` for the point
of `e q₀` on the level `l`, `Σ_l` for the stratum of that level, and `R_l q` for the point of the
chain `e q` on it, read in the extended chart at `z_l`.

On each level `l`, let `φ_l` be a map from the model space `E` to a normed space that has a strict
derivative `φ'_l` at the chart point of `z_l` with `c * ‖u‖ ≤ ‖φ'_l u‖` on the tangent cone, at
that point, of the chart image of `Σ_l`, for one constant `c > 0`. Then the joint record
`q ↦ (φ_l (R_l q))_l` on all levels is injective near `q₀` at fixed box parameters: there are
`a₁ > 0` and a neighbourhood `N` of `w₀` such that two points `q = (τ, w')` and `q' = (τ, w'')`
of the cube with the same box parameters `τ ∈ [0, a₁] ^ k` and `w', w'' ∈ N` are equal as soon
as `φ_l (R_l q) = φ_l (R_l q')` on every level. No single `φ_l` need be injective on the points of
its level. -/
theorem IsBrokenEndChainsChart.exists_injOn_levelCoords
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hΓ : Γ 0 = D.baseDisc) (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (hc : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {y₀' : (D.B 0).stable}
    (hS₀' : bs = true → S₀ = {y₀'}) (hK : be = true → K = {0}) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (hinj : Function.Injective fun q ↦ (e q : Chains M (n + 1)))
    {ι : Type*} {lv : ι → ℝ}
    {i : ℕ → lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ j < n, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv (i j))
    {W : ℕ → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {pr : ∀ j, (D.B (j + 1)).stable → W j} {H : ∀ j, Submodule ℝ (W j)}
    {ℓ : ∀ j, W j →L[ℝ] ℝ}
    (hℓH : ∀ j < n, ∀ y,
      ℓ j (pr j ((D.B (j + 1)).readStable y)) = 0 ↔ pr j ((D.B (j + 1)).readStable y) ∈ H j)
    (hℓ0 : ∀ j < n,
      ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ∀ j < n, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : ∀ j < n, deriv (fun s ↦ ℓ j (pr j ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ j (hj : j < n), ∀ q ∈ paramCube (Icc 0 a₀) S (r n),
      pr j ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    {iₛ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {yₛ : (D.B 0).stable} {σₛ : M → ℝ} {tₛ : ℝ}
    (hfirst : bs = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₛ) ∧ ‖yₛ‖ ≤ r 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((D.B 0).read (yₛ, 0)) ∧
      deriv (fun s ↦ σₛ (negGradientFlow g hf s ((D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
      lv iₛ = f (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (yₛ, 0) ∧
      ∀ᶠ q in 𝓝 q₀, σₛ ((e q : Chains M (n + 1)).2.2 0).1 = σₛ ((D.B 0).read (yₛ, 0)))
    {iₑ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {zₑ : (D.B n).unstable} {σₑ : M → ℝ} {tₑ : ℝ}
    (hlast : be = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₑ) ∧ ‖zₑ‖ ≤ r n ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((D.B n).read (0, zₑ)) ∧
      deriv (fun s ↦ σₑ (negGradientFlow g hf s ((D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
      lv iₑ = f (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, zₑ) ∧
      ∀ᶠ q in 𝓝 q₀,
        σₑ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((D.B n).read (0, zₑ)))
    (hest : ∀ θ > 0, ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B m).HasEqualTimeEstimate (r m) θ T₁)
    (hms : IsMorseSmaleGradient g f) (hcc' : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    {R : ℕ → ℝ} (hrR : ∀ j < n, r j ≤ R j) (hrR' : ∀ j < n, r (j + 1) < R (j + 1))
    (hread : ∀ j ≤ n, MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (R j) ×ˢ closedBall (0 : (D.B j).unstable) (R j))
      (D.B j).q.target)
    (hU : ∀ j < n, (D.B j).UnstableSetOnFactor (R j))
    (hU' : ∀ j < n, (D.B j).UnstableFactorInUnstableSet (R j))
    (hS : ∀ j < n, (D.B (j + 1)).StableSetOnFactor (R (j + 1)))
    (hS' : ∀ j < n, (D.B (j + 1)).StableFactorInStableSet (R (j + 1)))
    {r₁ : ℝ}
    (hfirst' : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
      manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
      MapsTo (D.B 0).addL
        (closedBall (0 : (D.B 0).stable) r₁ ×ˢ closedBall (0 : (D.B 0).unstable) r₁)
        (D.B 0).q.target ∧
      (D.B 0).StableSetOnFactor r₁ ∧
      (D.B 0).StableFactorInStableSet r₁ ∧
      ‖yₛ‖ < r₁)
    (hlast' : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
      manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
      (D.B n).UnstableSetOnFactor (r n) ∧
      (D.B n).UnstableFactorInUnstableSet (r n) ∧
      ‖zₑ‖ < r n)
    {c : ℝ} (hc₀ : 0 < c)
    {F : ℕ → Type*} [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    {φ : ∀ j, E → F j} {φ' : ∀ j, E →L[ℝ] F j}
    (hφ : ∀ j < n, HasStrictFDerivAt (φ j) (φ' j)
      (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j)) (negGradientFlow g hf (t j) (w j))))
    (hφc : ∀ j < n, ∀ u ∈ tangentConeAt ℝ
      ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))).symm ⁻¹'
        ((negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
          (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)) ∩ f ⁻¹' {lv (i j)}))
      (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j)) (negGradientFlow g hf (t j) (w j))),
      c * ‖u‖ ≤ ‖φ' j u‖)
    {Fₛ : Type*} [NormedAddCommGroup Fₛ] [NormedSpace ℝ Fₛ] {φₛ : E → Fₛ} {φₛ' : E →L[ℝ] Fₛ}
    (hφₛ : bs = false →
      HasStrictFDerivAt φₛ φₛ' (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
        (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))) ∧
      ∀ u ∈ tangentConeAt ℝ
        ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet xs ∩
            (negGradientFlow g hf).stableSet (D.c 1) ∩ f ⁻¹' {lv iₛ}))
        (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
          (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))),
        c * ‖u‖ ≤ ‖φₛ' u‖)
    {Fₑ : Type*} [NormedAddCommGroup Fₑ] [NormedSpace ℝ Fₑ] {φₑ : E → Fₑ} {φₑ' : E →L[ℝ] Fₑ}
    (hφₑ : be = false →
      HasStrictFDerivAt φₑ φₑ' (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
        (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))) ∧
      ∀ u ∈ tangentConeAt ℝ
        ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩
            (negGradientFlow g hf).stableSet ye ∩ f ⁻¹' {lv iₑ}))
        (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
          (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))),
        c * ‖u‖ ≤ ‖φₑ' u‖) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (∀ j < n,
          φ j (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j))) =
            φ j (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j)))) →
        (bs = false →
          φₛ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ)) =
            φₛ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ))) →
        (be = false →
          φₑ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ)) =
            φₑ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ))) →
        q = q' := by
  have hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f :=
    fun j hj ↦ (hc j hj).mem_criticalPoints
  set L := fun (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) ↦
    D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) with hL
  -- The tangent cone of a set at the chart image of one of its points contains `0`.
  have hne : ∀ {z : M} {s : Set M}, z ∈ s →
      (tangentConeAt ℝ ((extChartAt 𝓘(ℝ, E) z).symm ⁻¹' s) (extChartAt 𝓘(ℝ, E) z z)).Nonempty :=
    fun hz ↦ ⟨0, zero_mem_tangentConeAt (subset_closure (by
      rw [mem_preimage, extChartAt_to_inv]; exact hz))⟩
  -- On each level, the derivative bound gives `δ > 0` and a neighbourhood `U` of the chart point
  -- of `e q₀` on which `φ` separates points whose difference is `δ`-close to the tangent cone.
  have hB : ∀ j < n, ∃ δ > 0, ∃ U ∈ 𝓝 (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
      (negGradientFlow g hf (t j) (w j))), ∀ x ∈ U, ∀ y ∈ U,
      infDist (x - y) (tangentConeAt ℝ
        ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
            (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)) ∩ f ⁻¹' {lv (i j)}))
        (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
          (negGradientFlow g hf (t j) (w j)))) ≤ δ * ‖x - y‖ → φ j x = φ j y → x = y := by
    intro j hj
    -- The point of `e q₀` on the level lies on the stratum: `w j` is read on the unstable
    -- factor of box `j`, and its image at the entrance of box `j + 1` on the stable factor.
    obtain ⟨v₁, hv₁, hwj⟩ := ht.exists_norm_lt_and_eq_read hj
    obtain ⟨y₁, hy₁, hent⟩ := hb.exists_negGradientFlow_w_eq_read hj
    have hzu : negGradientFlow g hf (t j) (w j) ∈
        (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
      rw [hwj]
      exact Flow.isInvariant_unstableSet _ _ (t j)
        ((hU' j hj).read_mem (mem_closedBall_zero_iff.2 (hv₁.le.trans (hrR j hj))))
    have hzs : negGradientFlow g hf (t j) (w j) ∈
        (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)) := by
      rw [← sub_add_cancel (t j) (T (j + 1)), Flow.map_add, hent]
      exact Flow.isInvariant_stableSet _ _ _
        ((hS' j hj).read_mem (mem_closedBall_zero_iff.2 (hy₁.trans (hrR' j hj).le)))
    exact (hφ j hj).exists_eq_of_infDist_le_of_apply_eq
      (hne ⟨⟨hzu, hzs⟩, (hi j hj).symm⟩) (hφc j hj) hc₀
  choose! δb hδb Ub hUb hBU using hB
  -- The same before box `0` and after box `n`, when these levels exist.
  obtain ⟨δₛ, hδₛ, Uₛ, hUₛ, hₛ⟩ : ∃ δ > 0, ∃ U ∈ 𝓝 (extChartAt 𝓘(ℝ, E)
      (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
      (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))), bs = false → ∀ x ∈ U, ∀ y ∈ U,
      infDist (x - y) (tangentConeAt ℝ
        ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet xs ∩
            (negGradientFlow g hf).stableSet (D.c 1) ∩ f ⁻¹' {lv iₛ}))
        (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
          (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))))) ≤ δ * ‖x - y‖ →
      φₛ x = φₛ y → x = y := by
    by_cases hbs : bs = false
    · -- The chain `e q₀` starts in `W^u(xs)` and enters box `0` on its stable factor.
      have hfol := BoxChainData.followsFlow_of_mem_pieceChains _
        (ht.mem_paramChains_of_isBrokenEndChainsChart he q₀)
      have hza : negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)) ∈
          (negGradientFlow g hf).unstableSet xs :=
        Flow.isInvariant_unstableSet _ xs (-tₛ) ((hfirst hbs).2.2.2.2.2.1 ▸
          (hfol.entrance_zero_mem_iff (Flow.isInvariant_unstableSet _ _)).2
            ((he.ends _ (e q₀).property).1 hbs))
      have hzs : negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)) ∈
          (negGradientFlow g hf).stableSet (D.c 1) :=
        Flow.isInvariant_stableSet _ _ (-tₛ) ((hfirst' hbs).2.2.2.2.1.read_mem
          (mem_closedBall_zero_iff.2 (hfirst' hbs).2.2.2.2.2.le))
      obtain ⟨δ, hδ, U, hU, hUδ⟩ := (hφₛ hbs).1.exists_eq_of_infDist_le_of_apply_eq
        (hne (show _ ∈ (negGradientFlow g hf).unstableSet xs ∩
          (negGradientFlow g hf).stableSet (D.c 1) ∩ f ⁻¹' {lv iₛ} from
            ⟨⟨hza, hzs⟩, (hfirst hbs).2.2.2.2.1.symm⟩)) (hφₛ hbs).2 hc₀
      exact ⟨δ, hδ, U, hU, fun _ ↦ hUδ⟩
    · exact ⟨1, one_pos, univ, univ_mem, fun h ↦ absurd h hbs⟩
  obtain ⟨δₑ, hδₑ, Uₑ, hUₑ, hₑ⟩ : ∃ δ > 0, ∃ U ∈ 𝓝 (extChartAt 𝓘(ℝ, E)
      (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
      (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))), be = false → ∀ x ∈ U, ∀ y ∈ U,
      infDist (x - y) (tangentConeAt ℝ
        ((extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩
            (negGradientFlow g hf).stableSet ye ∩ f ⁻¹' {lv iₑ}))
        (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
          (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))))) ≤ δ * ‖x - y‖ →
      φₑ x = φₑ y → x = y := by
    by_cases hbe : be = false
    · -- The exit of box `n` lies on its unstable factor, and the chains end at `ye`.
      have hzu : negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)) ∈
          (negGradientFlow g hf).unstableSet (D.c (n + 1)) :=
        Flow.isInvariant_unstableSet _ _ tₑ ((hlast' hbe).2.2.2.1.read_mem
          (mem_closedBall_zero_iff.2 (hlast' hbe).2.2.2.2.le))
      have hzs : negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)) ∈
          (negGradientFlow g hf).stableSet ye :=
        Flow.isInvariant_stableSet _ _ tₑ
          ((hlast hbe).2.2.2.2.2.1 ▸ ((he.ends _ (e q₀).property).2 hbe))
      obtain ⟨δ, hδ, U, hU, hUδ⟩ := (hφₑ hbe).1.exists_eq_of_infDist_le_of_apply_eq
        (hne (show _ ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩
          (negGradientFlow g hf).stableSet ye ∩ f ⁻¹' {lv iₑ} from
            ⟨⟨hzu, hzs⟩, (hlast hbe).2.2.2.2.1.symm⟩)) (hφₑ hbe).2 hc₀
      exact ⟨δ, hδ, U, hU, fun _ ↦ hUδ⟩
    · exact ⟨1, one_pos, univ, univ_mem, fun h ↦ absurd h hbe⟩
  -- One `δ` for all levels.
  obtain ⟨δ, hδb', hδ⟩ : ∃ δ, (∀ j < n, δ ≤ δb j) ∧ 0 < δ :=
    (((eventually_all_finite (finite_lt_nat n)).2 fun j hj ↦
      eventually_of_mem (Ioo_mem_nhdsGT (hδb j hj)) fun _ h ↦ h.2.le).and
      (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ)).exists
  set δ' := min δ (min δₛ δₑ)
  have hδ' : 0 < δ' := lt_min hδ (lt_min hδₛ hδₑ)
  -- Near `q₀`, the points on the levels lie in the chart sources and their chart images in the
  -- neighbourhoods `U`.
  have hnear : ∀ᶠ q in 𝓝 q₀,
      (∀ j < n, L q (i j) ∈ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))).source ∧
        extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j)) (L q (i j)) ∈ Ub j) ∧
      (bs = false →
        L q iₛ ∈ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))).source ∧
        extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) (L q iₛ) ∈ Uₛ) ∧
      (be = false →
        L q iₑ ∈ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))).source ∧
        extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) (L q iₑ) ∈ Uₑ) := by
    have hpt : ∀ {z : M} {U : Set E} {l}, Tendsto (fun q ↦ L q l) (𝓝 q₀) (𝓝 z) →
        U ∈ 𝓝 (extChartAt 𝓘(ℝ, E) z z) → ∀ᶠ q in 𝓝 q₀,
          L q l ∈ (extChartAt 𝓘(ℝ, E) z).source ∧ extChartAt 𝓘(ℝ, E) z (L q l) ∈ U :=
      fun {z} _ _ hR hU ↦ (hR.eventually_mem (extChartAt_source_mem_nhds z)).and
        (((continuousAt_extChartAt z).tendsto.comp hR).eventually_mem hU)
    have hend : ∀ {p : Prop} {Q : _ → Prop}, (p → ∀ᶠ q in 𝓝 q₀, Q q) →
        ∀ᶠ q in 𝓝 q₀, p → Q q := fun {p} _ h ↦ by
      by_cases hp : p
      · exact (h hp).mono fun _ hq _ ↦ hq
      · exact Eventually.of_forall fun _ h ↦ absurd h hp
    refine ((eventually_all_finite (finite_lt_nat n)).2 fun j hj ↦ ?_).and
      ((hend fun hbs ↦ ?_).and (hend fun hbe ↦ ?_))
    · exact hpt (ht.tendsto_chainLevelPoints_of_exit hΦ hcrit he hec (hlv j hj) (hi j hj)
        (hq₀ j hj)) (hUb j hj)
    · exact hpt (ht.tendsto_chainLevelPoints_of_entrance hΦ hcrit he hec (hfirst hbs).1
        (hfirst hbs).2.2.2.2.1 (hfirst hbs).2.2.2.2.2.1) hUₛ
    · exact hpt (ht.tendsto_chainLevelPoints_of_exit hΦ hcrit he hec (hlast hbe).1
        (hlast hbe).2.2.2.2.1 (hlast hbe).2.2.2.2.2.1) hUₑ
  obtain ⟨a₂, ha₂, N₂, hN₂, hqN₂⟩ := hnear.exists_forall_le_of_nhds_subtype
    (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ
  -- The slope bound with `δ'`, and the recovery of the point of the cube from its level points.
  obtain ⟨a₃, ha₃, N₃, hN₃, hslope⟩ := ht.exists_forall_infDist_sub_tangentConeAt_le hg hΓ hS₀ hΦ
    hc hb he hec hlv hℓH hℓ0 hℓ hv hPk hi hq₀τ hq₀ hfirst hlast hest hms hcc' hrR hrR' hread hU
    hU' hS hS' hfirst' hlast' hδ'
  obtain ⟨a₄, ha₄, N₄, hN₄, hrec⟩ := ht.exists_forall_eq_of_chainLevelPoints_eq hΓ hΦ hcrit hS₀'
    hK he hec hinj hlv hℓH hℓ0 hℓ hv hPk hi hq₀τ hq₀
    (fun hbs ↦ ⟨(hfirst hbs).1, (hfirst hbs).2.2⟩) (fun hbe ↦ ⟨(hlast hbe).1, (hlast hbe).2.2⟩)
  refine ⟨min a₂ (min a₃ a₄), lt_min ha₂ (lt_min ha₃ ha₄), N₂ ∩ (N₃ ∩ N₄),
    inter_mem hN₂ (inter_mem hN₃ hN₄), fun q q' hqq' hqτ hqN hq'N hφb hφs hφe ↦ ?_⟩
  have hτ₂ : ∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₂ :=
    fun l ↦ (hqτ l).trans (min_le_left _ _)
  have hτ₃ : ∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₃ :=
    fun l ↦ (hqτ l).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₄ : ∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₄ :=
    fun l ↦ (hqτ l).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq := hqN₂ q hτ₂ hqN.1
  have hq' := hqN₂ q' (hqq' ▸ hτ₂) hq'N.1
  -- The largest difference `c₀` of the chart images over all levels.
  set vb := fun j ↦ extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j)) (L q (i j)) -
    extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j)) (L q' (i j)) with hvb
  set vₛ := extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) (L q iₛ) -
    extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) (L q' iₛ) with hvₛ
  set vₑ := extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) (L q iₑ) -
    extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) (L q' iₑ) with hvₑ
  obtain ⟨Ab, hAb⟩ : ∃ Ab : ℝ, Ab = ((Finset.range n).sup fun j ↦ ‖vb j‖₊ : NNReal) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = max Ab (max (cond bs 0 ‖vₛ‖) (cond be 0 ‖vₑ‖)) :=
    ⟨_, rfl⟩
  have hA : ∀ j < n, ‖vb j‖ ≤ Ab := fun j hj ↦ hAb ▸
    NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j ↦ ‖vb j‖₊) (Finset.mem_range.2 hj))
  have hcb : ∀ j < n, ‖vb j‖ ≤ c₀ := fun j hj ↦ hc₀def ▸ (hA j hj).trans (le_max_left _ _)
  have hcₛ : bs = false → ‖vₛ‖ ≤ c₀ := fun hbs ↦ by
    rw [hc₀def, hbs, Bool.cond_false]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hcₑ : be = false → ‖vₑ‖ ≤ c₀ := fun hbe ↦ by
    rw [hc₀def, hbe, Bool.cond_false]
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hsb, hss, hse⟩ := hslope q q' hqq' hτ₃ hqN.2.1 hq'N.2.1 c₀ hcb hcₛ hcₑ
  -- On a level where the difference is `c₀`, the bound on the tangent cone and the equal values
  -- of `φ` make it `0`.
  have hc₀0 : 0 ≤ c₀ := hc₀def ▸ (le_max_left _ _).trans' (hAb ▸ NNReal.coe_nonneg _)
  have hδc : ∀ {d δ₁ : ℝ}, d = c₀ → δ' ≤ δ₁ → δ' * c₀ ≤ δ₁ * d := fun hd hδ₁ ↦ by
    rw [hd]; exact mul_le_mul_of_nonneg_right hδ₁ hc₀0
  have hzero : c₀ = 0 := by
    rcases max_choice Ab (max (cond bs 0 ‖vₛ‖) (cond be 0 ‖vₑ‖)) with h | h <;>
      rw [← hc₀def] at h <;> rw [h]
    · rcases (Finset.range n).eq_empty_or_nonempty with hn | hn
      · simp [hAb, hn]
      obtain ⟨j, hj, hjA⟩ := Finset.exists_mem_eq_sup _ hn fun j ↦ ‖vb j‖₊
      have hj' := Finset.mem_range.1 hj
      have hjc : ‖vb j‖ = c₀ := by rw [h, hAb, hjA, coe_nnNorm]
      have := hBU j hj' _ (hq.1 j hj').2 _ (hq'.1 j hj').2
        ((hsb j hj').trans (hδc hjc ((min_le_left _ _).trans (hδb' j hj')))) (hφb j hj')
      rw [hAb, hjA, coe_nnNorm, hvb]
      simp only [this, sub_self, norm_zero]
    · rcases max_choice (cond bs 0 ‖vₛ‖) (cond be 0 ‖vₑ‖) with h' | h' <;> rw [h'] at h ⊢
      · cases hbs : bs
        · rw [hbs, Bool.cond_false] at h
          have := hₛ hbs _ (hq.2.1 hbs).2 _ (hq'.2.1 hbs).2
            ((hss hbs).trans (hδc h.symm ((min_le_right _ _).trans (min_le_left _ _))))
            (hφs hbs)
          rw [Bool.cond_false, hvₛ, this, sub_self, norm_zero]
        · rfl
      · cases hbe : be
        · rw [hbe, Bool.cond_false] at h
          have := hₑ hbe _ (hq.2.2 hbe).2 _ (hq'.2.2 hbe).2
            ((hse hbe).trans (hδc h.symm ((min_le_right _ _).trans (min_le_right _ _))))
            (hφe hbe)
          rw [Bool.cond_false, hvₑ, this, sub_self, norm_zero]
        · rfl
  -- So the points on all levels agree, and they give the same point of the cube.
  have heq : ∀ {z p p' : M}, p ∈ (extChartAt 𝓘(ℝ, E) z).source →
      p' ∈ (extChartAt 𝓘(ℝ, E) z).source →
      ‖extChartAt 𝓘(ℝ, E) z p - extChartAt 𝓘(ℝ, E) z p'‖ ≤ c₀ → p = p' :=
    fun {z _ _} hp hp' hpc ↦ by
      rw [hzero, norm_le_zero_iff, sub_eq_zero] at hpc
      rw [← (extChartAt 𝓘(ℝ, E) z).left_inv hp, hpc, (extChartAt 𝓘(ℝ, E) z).left_inv hp']
  exact hrec q q' hqq' hτ₄ hqN.2.2 hq'N.2.2
    (fun j hj ↦ heq (hq.1 j hj).1 (hq'.1 j hj).1 (hcb j hj))
    (fun hbs ↦ heq (hq.2.1 hbs).1 (hq'.2.1 hbs).1 (hcₛ hbs))
    (fun hbe ↦ heq (hq.2.2 hbe).1 (hq'.2.2 hbe).1 (hcₑ hbe))

end BoxChainData

end SymplecticGeometry

end
