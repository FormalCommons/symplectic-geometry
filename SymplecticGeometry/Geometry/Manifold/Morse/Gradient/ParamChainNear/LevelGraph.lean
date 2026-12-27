/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BoundaryData
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.Joint
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.TangentBreak
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.TangentFirst
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.TangentConeLast

/-!
# The gluing through several boxes: the records on the levels form a graph of small slope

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
gluing of broken gradient trajectories ([Wehrheim2012], §2).

## Main results

* `BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_le`: the bound above on
  every level.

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
    (hU' : ∀ j < n, ∀ y ∈ closedBall (0 : (D.B j).unstable) (R j),
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hS : ∀ j < n, (D.B (j + 1)).StableSetOnFactor (R (j + 1)))
    (hS' : ∀ j < n, ∀ y ∈ closedBall (0 : (D.B (j + 1)).stable) (R (j + 1)),
      (D.B (j + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)))
    {r₁ : ℝ}
    (hfirst' : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
      manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
      MapsTo (D.B 0).addL
        (closedBall (0 : (D.B 0).stable) r₁ ×ˢ closedBall (0 : (D.B 0).unstable) r₁)
        (D.B 0).q.target ∧
      (D.B 0).StableSetOnFactor r₁ ∧
      (∀ y ∈ closedBall (0 : (D.B 0).stable) r₁,
        (D.B 0).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c 1)) ∧
      ‖yₛ‖ < r₁)
    (hlast' : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
      manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
      (D.B n).UnstableSetOnFactor (r n) ∧
      (∀ y ∈ closedBall (0 : (D.B n).unstable) (r n),
        (D.B n).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1))) ∧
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

end BoxChainData

end SymplecticGeometry

end
