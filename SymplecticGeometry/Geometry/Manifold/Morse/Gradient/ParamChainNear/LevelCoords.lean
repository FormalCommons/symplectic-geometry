/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BoundaryData
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Through
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.CornerCoords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelGraph
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainOrbitLimit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.Geometry.Manifold.TangentCone.LocalHomeomorph
import SymplecticGeometry.Topology.Constructions.Pi

/-!
# The gluing through several boxes: the level coordinates read on the chart levels

Let `e` be a continuous chart of the chains of the ends
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) over a tower of charts through `n + 1`
boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`), with box parameters in `[0, a] ^ k`,
and let `q₀ = (0, w₀)` be the point of its cube whose chain is the broken chain. The broken
trajectory that it records has `k + 1` segments. On each segment `s` pick a regular level `b s`;
the chains are read on the levels `Sum.elim lv b` on `ι ⊕ Fin (k + 1)`, and the point of a chain
`e q` at `inr s` is its point on the level `b s`
(`SymplecticGeometry.BoxChainData.chainLevelPoints_sumElim_inr`). Write `z s` for the point of
`e q₀` there, and `R_s q` for the point of `e q` there, read in the extended chart at `z s`.

Given maps `φ s` on the model space, the *joint record* of `q` is the family
`F q = (φ s (R_s q))_s`, in `∀ s, F s`. This file shows that the joint record is injective at
fixed box parameters near `q₀`, when each `φ s` has a strict derivative at the chart point of
`z s` bounded below on the tangent cone of the stratum of its level
(`BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords`). What is injective is the
joint record: no single `φ s` need be injective on the points of its level.

This is a restatement of
`BoxChainData.IsBrokenEndChainsChart.exists_injOn_levelCoords`, which reads the chains level by
level, at the levels of the breaks `j < n` and of the two ends, in charts at points on the orbits
of the exit points. Here the break `j < n` lies on the segment `j + 1 - bs.toNat`, the level
before box `0` (when `bs = false`) on the segment `0`, and the level after box `n` (when
`be = false`) on the segment `Fin.last k`, as in
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.CornerCoords`; the chart
points are the points `z s` of the broken chain
(`BoxChainData.IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits`), and two joint records
are equal exactly when they are equal on every segment. The conclusion has the form of the
injectivity that `TauCeti.exists_homeomorph_cornerBall_of_injOn` asks of a corner chart whose
first component is the box parameters.

The file also places the chart points. When `e q₀` records on the levels `lv` the broken
trajectory of the broken chain, through the critical points `c 0, …, c (k + 1)`, with `b s`
strictly between `f (c (s + 1))` and `f (c s)`, the point `z s` lies in the stratum
`Wᵘ(c s) ∩ Wˢ(c (s + 1)) ∩ f ⁻¹' {b s}`. By
`BoxChainData.IsBrokenEndChainsChart.`
`brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints`, `z s` is the point on
`b s` of that broken trajectory, which is the crossing point of the level on the orbit of the
broken chain that runs from `c s` to `c (s + 1)` (`BoxChainData.IsGluingTower.`
`brokenTrajectoryLevelPoint_chainLevelPoints_mem_unstableSet_inter_stableSet`): the
orbit of a point `x j` of the induction, of the entrance point into box `0` or of the exit
point from box `n`.

Finally, the points of the broken chains on the chart levels fill out a neighbourhood of `z` in
the product of the strata: for every neighbourhood `U` of `w₀`, the families of the points on the
levels `b s` of the chains `e (0, w)`, `w ∈ U`, form a neighbourhood of `z` within that product
(`BoxChainData.IsBrokenEndChainsChart.chainLevelPoints_sumElim_inr_image_mem_nhdsWithin`). For
`p` in the product near `z`, the broken trajectory through the points `p s`
(`Flow.brokenRecordThrough`) depends continuously on `p` and is the one recorded by `e q₀` at
`p = z`, so it is recorded by a chain `e q` with `q` near `q₀`: sending `q` to the record of `e q`
is a homeomorphism of the cube onto a neighbourhood of the record of `e q₀`
(`BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`). That
broken trajectory passes through every critical point of the chain, so the box parameters of `q`
vanish, and its point on the level `b s` is `p s`.

With maps `φ s : E → ℝ^(d s)` whose derivatives at the chart points are injective on the tangent
spaces of the strata, of dimension `d s`, the joint record at zero box parameters is then open at
`w₀`: it sends the points `(0, w)` of the cube with `w` in a neighbourhood of `w₀` onto a
neighbourhood of the joint record of `q₀`
(`BoxChainData.IsBrokenEndChainsChart.image_jointLevelCoords_zero_mem_nhds`). Each stratum is
flattened by the slice chart of
`SymplecticGeometry.IsMorseSmaleGradient.exists_isSliceChart_unstableSet_inter_stableSet_level`,
so `φ s` read in the extended chart at `z s` is a local homeomorphism of it near `z s`
(`TauCeti.IsSliceChart.image_mem_nhds_of_mem_nhdsWithin`), and the product of these finitely many
maps is open within the product of the strata (`nhds_piMap_le_map_nhdsWithin_univ_pi`).

Putting the two together gives what
`BoxChainData.IsBrokenEndChainsChart.exists_levelCoords_eq` asks of the reading `F (0, ·)` of the
broken chains, under the level-chart condition on the `φ s`
(`BoxChainData.IsBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero`): a compact
neighbourhood `W` of `w₀` in `S × K`, inside any given neighbourhood, on which `F (0, ·)` is
injective and whose image is a neighbourhood of `F (0, w₀)`. The lower bound of the derivatives on
the tangent cones comes from `LinearMap.exists_mul_norm_le_of_ker_inf_eq_bot`, and `S × K` is
Hausdorff, hence locally compact, because `w ↦ e (0, w)` is continuous and injective. Moreover the
points on the chart levels of the chains over `[0, a'] ^ k × W`, for some `a' > 0`, lie in given
neighbourhoods of the `z s`, such as the chart sources, by the continuity of these points
(`BoxChainData.IsGluingTower.continuous_chainLevelPoints`).

## Main results

* `BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords`: the joint record of the
  chains on the chart levels is injective near `q₀` at fixed box parameters.
* `BoxChainData.IsBrokenEndChainsChart.`
  `chainLevelPoints_sumElim_inr_mem_unstableSet_inter_stableSet`: the points `z s` of the broken
  chain lie in the strata of their levels.
* `BoxChainData.IsBrokenEndChainsChart.chainLevelPoints_sumElim_inr_image_mem_nhdsWithin`: the
  points on the chart levels of the chains at zero box parameters near `w₀` cover a
  neighbourhood of `z` in the product of the strata.
* `BoxChainData.IsBrokenEndChainsChart.image_jointLevelCoords_zero_mem_nhds`: the joint record
  of the chains at zero box parameters near `w₀` covers a neighbourhood of the joint record of
  `q₀`.
* `BoxChainData.IsBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero`: a compact
  neighbourhood of `w₀` on which the joint record at zero box parameters is injective and open
  at `w₀`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Set TauCeti TauCeti.Manifold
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

/-- **The joint record on the chart levels is injective at fixed box parameters.** Let `ht`, `D`,
the continuous injective chart `e` of the chains of the ends, the point `q₀ = (0, w₀)` of its
cube, the section data `pr j`, `H j`, `ℓ j` at the breaks `j < n`, the data `yₛ`, `σₛ`, `tₛ` of
the level before box `0` (when `bs = false`) and `zₑ`, `σₑ`, `tₑ` of the level after box `n`
(when `be = false`), and the other hypotheses be as in
`BoxChainData.IsBrokenEndChainsChart.exists_injOn_levelCoords`, with these levels taken among the
chart levels `b : Fin (k + 1) → ℝ` strictly between `f ye'` and `f xs'`, where
`xs' = cond bs (D.c 1) xs` and `ye' = cond be (D.c (n + 1)) ye`, none of them a critical value,
read as the levels `inr s` of `Sum.elim lv b`: the break `j < n` on the segment
`s = j + 1 - bs.toNat`, with `b s` the value of `f` at `negGradientFlow g hf (t j) (w j)`, the
level before box `0` on the segment `0` and the level after box `n` on the segment `Fin.last k`.
Let `z s` be the point of the broken chain `e q₀` on the level `b s`,
and `Σ_s` the stratum of that level, the intersection of the level with the unstable set of the
critical point before it and the stable set of the critical point after it.

Let each `φ s : E → F s` have a strict derivative `φ' s` at the chart point of `z s` with
`c * ‖u‖ ≤ ‖φ' s u‖` on the tangent cone (`TauCeti.mtangentConeAt`) of `Σ_s` at `z s`, for one
constant `c > 0`. Then the joint record `q ↦ (φ s (R_s q))_s`, where `R_s q` is the point of the
chain `e q` on the level `b s` read in the extended chart at `z s`, is injective near `q₀` at
fixed box parameters: there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that two points
`q = (τ, w')` and `q' = (τ, w'')` of the cube with the same box parameters `τ ∈ [0, a₁] ^ k` and
`w', w'' ∈ N` and the same joint record are equal. No single `φ s` need be injective on the
points of its level. -/
theorem IsBrokenEndChainsChart.exists_injOn_jointLevelCoords
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hΓ : Γ 0 = D.baseDisc) (hS₀ : S₀ ⊆ Metric.closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (hc : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {y₀' : (D.B 0).stable}
    (hS₀' : bs = true → S₀ = {y₀'}) (hK : be = true → K = {0}) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (hinj : Function.Injective fun q ↦ (e q : Chains M (n + 1)))
    {ι : Type*} {lv : ι → ℝ} {b : Fin (k + 1) → ℝ}
    (hbI : ∀ s, b s ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ s, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b s)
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
    {t : ℕ → ℝ}
    (hi : ∀ j < n, ∀ s : Fin (k + 1), (s : ℕ) = j + 1 - bs.toNat →
      b s = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    {yₛ : (D.B 0).stable} {σₛ : M → ℝ} {tₛ : ℝ}
    (hfirst : bs = false → ‖yₛ‖ ≤ r 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((D.B 0).read (yₛ, 0)) ∧
      deriv (fun s ↦ σₛ (negGradientFlow g hf s ((D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
      b 0 = f (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (yₛ, 0) ∧
      ∀ᶠ q in 𝓝 q₀, σₛ ((e q : Chains M (n + 1)).2.2 0).1 = σₛ ((D.B 0).read (yₛ, 0)))
    {zₑ : (D.B n).unstable} {σₑ : M → ℝ} {tₑ : ℝ}
    (hlast : be = false → ‖zₑ‖ ≤ r n ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((D.B n).read (0, zₑ)) ∧
      deriv (fun s ↦ σₑ (negGradientFlow g hf s ((D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
      b (Fin.last k) = f (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, zₑ) ∧
      ∀ᶠ q in 𝓝 q₀,
        σₑ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((D.B n).read (0, zₑ)))
    (hest : ∀ θ > 0, ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B m).HasEqualTimeEstimate (r m) θ T₁)
    (hms : IsMorseSmaleGradient g f) (hcc' : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    {R : ℕ → ℝ} (hrR : ∀ j < n, r j ≤ R j) (hrR' : ∀ j < n, r (j + 1) < R (j + 1))
    (hread : ∀ j ≤ n, MapsTo (D.B j).addL
      (Metric.closedBall (0 : (D.B j).stable) (R j) ×ˢ
        Metric.closedBall (0 : (D.B j).unstable) (R j))
      (D.B j).q.target)
    (hU : ∀ j < n, (D.B j).UnstableSetOnFactor (R j))
    (hU' : ∀ j < n, (D.B j).UnstableFactorInUnstableSet (R j))
    (hS : ∀ j < n, (D.B (j + 1)).StableSetOnFactor (R (j + 1)))
    (hS' : ∀ j < n, (D.B (j + 1)).StableFactorInStableSet (R (j + 1)))
    {r₁ : ℝ}
    (hfirst' : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
      manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
      MapsTo (D.B 0).addL
        (Metric.closedBall (0 : (D.B 0).stable) r₁ ×ˢ Metric.closedBall (0 : (D.B 0).unstable) r₁)
        (D.B 0).q.target ∧
      (D.B 0).StableSetOnFactor r₁ ∧
      (D.B 0).StableFactorInStableSet r₁ ∧
      ‖yₛ‖ < r₁)
    (hlast' : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
      manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
      (D.B n).UnstableSetOnFactor (r n) ∧
      (D.B n).UnstableFactorInUnstableSet (r n) ∧
      ‖zₑ‖ < r n)
    {z : Fin (k + 1) → M}
    (hz : ∀ s, z s = D.chainLevelPoints (e q₀ : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr s, hbI s⟩)
    {c : ℝ} (hc₀ : 0 < c)
    {F : Fin (k + 1) → Type*} [∀ s, NormedAddCommGroup (F s)] [∀ s, NormedSpace ℝ (F s)]
    {φ : ∀ s, E → F s} {φ' : ∀ s, E →L[ℝ] F s}
    (hφ : ∀ s, HasStrictFDerivAt (φ s) (φ' s) (extChartAt 𝓘(ℝ, E) (z s) (z s)))
    (hφc : ∀ j < n, ∀ s : Fin (k + 1), (s : ℕ) = j + 1 - bs.toNat →
      ∀ u ∈ mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
          (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)) ∩ f ⁻¹' {b s}) (z s),
        c * ‖u‖ ≤ ‖φ' s u‖)
    (hφₛ : bs = false →
      ∀ u ∈ mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet xs ∩
          (negGradientFlow g hf).stableSet (D.c 1) ∩ f ⁻¹' {b 0}) (z 0),
        c * ‖u‖ ≤ ‖φ' 0 u‖)
    (hφₑ : be = false →
      ∀ u ∈ mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩
          (negGradientFlow g hf).stableSet ye ∩ f ⁻¹' {b (Fin.last k)}) (z (Fin.last k)),
        c * ‖u‖ ≤ ‖φ' (Fin.last k) u‖) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z s)
            (D.chainLevelPoints (e q : Chains M (n + 1)) (Sum.elim lv b)
              (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr s, hbI s⟩))) =
          (fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z s)
            (D.chainLevelPoints (e q' : Chains M (n + 1)) (Sum.elim lv b)
              (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr s, hbI s⟩))) →
        q = q' := by
  have hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f :=
    fun j hj ↦ (hc j hj).mem_criticalPoints
  -- The segment of the break `j`, defined for every `j` so that the data of the breaks are
  -- families over `ℕ`; for `j < n` it is `j + 1 - bs.toNat`.
  let sg : ℕ → Fin (k + 1) := fun j ↦ ⟨min (j + 1 - bs.toNat) k, by omega⟩
  have hsg : ∀ j < n, ((sg j : Fin (k + 1)) : ℕ) = j + 1 - bs.toNat := fun j hj ↦ by
    have := be.toNat_le
    simp only [sg]
    omega
  -- The chart points are the points of the broken chain on the orbits of the exit points, of the
  -- entrance point into box `0` and of the exit point from box `n`.
  have hzb : ∀ j < n, z (sg j) = negGradientFlow g hf (t j) (w j) := fun j hj ↦ by
    rw [hz]
    exact IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits D ht hΦ hcrit he (hbc (sg j)) q₀
      (hq₀ j hj ▸ D.negGradientFlow_exit_mem_chainOrbits _ _ _) (hi j hj (sg j) (hsg j hj)).symm
  have hzₛ : bs = false → z 0 = negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)) := fun hbs ↦ by
    rw [hz]
    exact IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits D ht hΦ hcrit he (hbc 0) q₀
      ((hfirst hbs).2.2.2.2.1 ▸ D.negGradientFlow_entrance_mem_chainOrbits _ _ _)
      (hfirst hbs).2.2.2.1.symm
  have hzₑ : be = false →
      z (Fin.last k) = negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)) := fun hbe ↦ by
    rw [hz]
    exact IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits D ht hΦ hcrit he
      (hbc (Fin.last k)) q₀
      ((hlast hbe).2.2.2.2.1 ▸ D.negGradientFlow_exit_mem_chainOrbits _ _ _)
      (hlast hbe).2.2.2.1.symm
  -- The level-by-level injectivity on the levels `Sum.elim lv b`, at the levels `inr (sg j)`,
  -- `inr 0` and `inr (Fin.last k)`.
  obtain ⟨a₁, ha₁, N, hN, hrec⟩ := he.exists_injOn_levelCoords ht hg hΓ hS₀ hΦ hc hb hS₀' hK hec
    hinj (lv := Sum.elim lv b) (i := fun j ↦ ⟨.inr (sg j), hbI (sg j)⟩)
    (fun j _ ↦ hbc (sg j)) hℓH hℓ0 hℓ hv hPk (fun j hj ↦ hi j hj (sg j) (hsg j hj)) hq₀τ hq₀
    (iₛ := ⟨.inr 0, hbI 0⟩) (fun hbs ↦ ⟨hbc 0, hfirst hbs⟩)
    (iₑ := ⟨.inr (Fin.last k), hbI (Fin.last k)⟩) (fun hbe ↦ ⟨hbc (Fin.last k), hlast hbe⟩)
    hest hms hcc' hrR hrR' hread hU hU' hS hS' hfirst' hlast' hc₀ (φ := fun j ↦ φ (sg j))
    (fun j hj ↦ hzb j hj ▸ hφ (sg j)) (fun j hj ↦ hzb j hj ▸ hφc j hj (sg j) (hsg j hj))
    (fun hbs ↦ ⟨hzₛ hbs ▸ hφ 0, hzₛ hbs ▸ hφₛ hbs⟩)
    (fun hbe ↦ ⟨hzₑ hbe ▸ hφ (Fin.last k), hzₑ hbe ▸ hφₑ hbe⟩)
  refine ⟨a₁, ha₁, N, hN, fun q q' hqq' hqτ hqN hq'N hF ↦ hrec q q' hqq' hqτ hqN hq'N
    (fun j hj ↦ ?_) (fun hbs ↦ ?_) (fun hbe ↦ ?_)⟩
  -- Equal joint records are equal on every segment.
  · have := congrFun hF (sg j)
    rwa [hzb j hj] at this
  · have := congrFun hF 0
    rwa [hzₛ hbs] at this
  · have := congrFun hF (Fin.last k)
    rwa [hzₑ hbe] at this

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Let `c : Fin (k + 2) → M` have `c 0 = xs'`, `c (Fin.last (k + 1)) = ye'` and
`c (j + 1) = D.c (bs.toNat + j + 1)` for `j : Fin k`. Then `c i = D.c (bs.toNat + i)` for every `i`
except `i = 0` when `bs = false` and `i = Fin.last (k + 1)` when `be = false`. -/
private theorem eq_c_of_ne_zero_of_ne_last (hnk : n + 1 = bs.toNat + k + be.toNat)
    {c : Fin (k + 2) → M} {xs ye : M}
    (hc₀ : c 0 = cond bs (D.c 1) xs) (hcl : c (Fin.last (k + 1)) = cond be (D.c (n + 1)) ye)
    (hcj : ∀ j : Fin k, c j.succ.castSucc = D.c (bs.toNat + (j : ℕ) + 1)) (i : Fin (k + 2))
    (hi₀ : i ≠ 0 ∨ bs = true) (hil : i ≠ Fin.last (k + 1) ∨ be = true) :
    c i = D.c (bs.toNat + (i : ℕ)) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · obtain rfl : bs = true := hi₀.resolve_left (by simp)
    simpa using hc₀
  · rcases Fin.eq_castSucc_or_eq_last i' with ⟨j, rfl⟩ | rfl
    · rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl, hcj j]
      simp [add_assoc]
    · obtain rfl : be = true := hil.resolve_left (by simp)
      rw [Fin.succ_last, hcl]
      simp only [Bool.cond_true, Fin.val_last, Bool.toNat_true] at hnk ⊢
      exact congrArg D.c (by omega)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Under the hypotheses of `eq_c_of_ne_zero_of_ne_last`, the critical point at the start of a
segment `l` is `D.c (bs.toNat + l)`, unless `l = 0` and `bs = false`. -/
private theorem castSucc_eq_c (hnk : n + 1 = bs.toNat + k + be.toNat) {c : Fin (k + 2) → M}
    {xs ye : M} (hc₀ : c 0 = cond bs (D.c 1) xs)
    (hcl : c (Fin.last (k + 1)) = cond be (D.c (n + 1)) ye)
    (hcj : ∀ j : Fin k, c j.succ.castSucc = D.c (bs.toNat + (j : ℕ) + 1)) {l : Fin (k + 1)}
    (hl : ¬(l = 0 ∧ bs = false)) : c l.castSucc = D.c (bs.toNat + (l : ℕ)) := by
  refine eq_c_of_ne_zero_of_ne_last hnk hc₀ hcl hcj _ ?_ (Or.inl (Fin.castSucc_lt_last _).ne)
  by_cases hl0 : l = 0
  · exact Or.inr (by simpa [hl0] using hl)
  · exact Or.inl (by rwa [Ne, Fin.castSucc_eq_zero_iff])

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Under the hypotheses of `eq_c_of_ne_zero_of_ne_last`, the critical point at the end of a
segment `l` is `D.c (bs.toNat + l + 1)`, unless `l = Fin.last k` and `be = false`. -/
private theorem succ_eq_c (hnk : n + 1 = bs.toNat + k + be.toNat) {c : Fin (k + 2) → M}
    {xs ye : M} (hc₀ : c 0 = cond bs (D.c 1) xs)
    (hcl : c (Fin.last (k + 1)) = cond be (D.c (n + 1)) ye)
    (hcj : ∀ j : Fin k, c j.succ.castSucc = D.c (bs.toNat + (j : ℕ) + 1)) {l : Fin (k + 1)}
    (hl : ¬(l = Fin.last k ∧ be = false)) : c l.succ = D.c (bs.toNat + (l : ℕ) + 1) := by
  refine eq_c_of_ne_zero_of_ne_last hnk hc₀ hcl hcj _ (Or.inl (Fin.succ_ne_zero _)) ?_
  by_cases hll : l = Fin.last k
  · exact Or.inr (by simpa [hll] using hl)
  · exact Or.inl (by rwa [Ne, ← Fin.succ_last, Fin.succ_inj])

/-- The segment `0` before box `0` (when `bs = false`) and the segment `Fin.last k` after box
`n` (when `be = false`) are different: there are `n + 1 ≥ 1` boxes in between. -/
private theorem not_eq_zero_and_eq_last (hnk : n + 1 = bs.toNat + k + be.toNat)
    (l : Fin (k + 1)) : ¬((l = 0 ∧ bs = false) ∧ (l = Fin.last k ∧ be = false)) := by
  rintro ⟨⟨rfl, rfl⟩, h, rfl⟩
  have : k = 0 := by simpa [Fin.ext_iff, eq_comm] using h
  subst this
  simp at hnk

/-- On a segment `l` other than the segment `0` when `bs = false` and the segment `Fin.last k`
when `be = false`, the index `bs.toNat + l - 1` of the point `x` of the induction on it is that
of a break, below `n`, and `bs.toNat + l ≥ 1`. -/
private theorem one_le_and_sub_one_lt (hnk : n + 1 = bs.toNat + k + be.toNat) {l : Fin (k + 1)}
    (h₀ : ¬(l = 0 ∧ bs = false)) (hl : ¬(l = Fin.last k ∧ be = false)) :
    1 ≤ bs.toNat + (l : ℕ) ∧ bs.toNat + (l : ℕ) - 1 < n := by
  have h0 : bs.toNat = 0 → (l : ℕ) ≠ 0 := fun hb h ↦ h₀ ⟨Fin.ext h, by simpa using hb⟩
  have hlk : be.toNat = 0 → (l : ℕ) ≠ k := fun hb h ↦ hl ⟨Fin.ext (by simp [h]), by simpa using hb⟩
  have := l.isLt
  have := bs.toNat_le
  have := be.toNat_le
  omega

/-- **The points of the broken chain on the chart levels lie in the strata.** Let `P` be the
chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), where the maps `Φ j`
of `D` read the flow in their boxes, let `e` be a chart of the chains of the ends
(`BoxChainData.IsBrokenEndChainsChart`), and put `xs' = cond bs (D.c 1) xs` and
`ye' = cond be (D.c (n + 1)) ye`. Let the broken chain `P (0, s, v₀)` record a broken trajectory
`u₀` from `xs'` to `ye'` on the levels `lv` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`).
Let `c : Fin (k + 2) → M` be the
critical points of `u₀`: `c 0 = xs'`, `c (Fin.last (k + 1)) = ye'`, and
`c (j + 1) = D.c (bs.toNat + j + 1)` for `j : Fin k`. Let `b : Fin (k + 1) → ℝ` be chart levels
strictly between `f ye'` and `f xs'`, none of them a critical value of `f`, with `b l` strictly
between `f (c (l + 1))` and `f (c l)` for each segment `l`. If the points of the chain `e q₀`
on the levels `lv` are `u₀`, then for each segment `l`, the point of `e q₀` on the level `b l`
(at `inr l` on the levels `Sum.elim lv b`) lies in the stratum
`Wᵘ(c l) ∩ Wˢ(c (l + 1)) ∩ f ⁻¹' {b l}`. -/
theorem IsBrokenEndChainsChart.chainLevelPoints_sumElim_inr_mem_unstableSet_inter_stableSet
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    {ι : Type*} {lv : ι → ℝ} {y₀ : (D.B 0).stable} {s : Y} {v₀ : (D.B n).unstable}
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye))
    {b : Fin (k + 1) → ℝ}
    (hbI : ∀ l, b l ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ l, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b l)
    {c : Fin (k + 2) → M} (hc₀ : c 0 = cond bs (D.c 1) xs)
    (hcl : c (Fin.last (k + 1)) = cond be (D.c (n + 1)) ye)
    (hcj : ∀ j : Fin k, c j.succ.castSucc = D.c (bs.toNat + (j : ℕ) + 1))
    (hbs : ∀ l, b l ∈ Ioo (f (c l.succ)) (f (c l.castSucc)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : D.chainLevelPoints (e q₀ : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) = D.chainLevelPoints (P (0, s, v₀)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (l : Fin (k + 1)) :
    D.chainLevelPoints (e q₀ : Chains M (n + 1)) (Sum.elim lv b) (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩ ∈
      (negGradientFlow g hf).unstableSet (c l.castSucc) ∩
        (negGradientFlow g hf).stableSet (c l.succ) ∩ f ⁻¹' {b l} := by
  rw [chainLevelPoints_sumElim_inr,
    ← he.brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints ht hΦ
      hb.c_mem_criticalPoints (Flow.mem_brokenTrajectorySpace.1 hb.mem_brokenTrajectorySpace).1
      hb.dense hb.lv_ne q₀ (hbI l) (hbc l), hq₀]
  -- The point of `u₀` on the level `b l` is the crossing point of an orbit of the broken chain
  -- from `c l` to `c (l + 1)`, which lies in the stratum.
  by_cases h₀ : l = 0 ∧ bs = false
  · -- The segment `0` when `xs' = xs`: the orbit of the entrance point into box `0`.
    have hc₁ := succ_eq_c hk hc₀ hcl hcj (fun hl ↦ not_eq_zero_and_eq_last hk l ⟨h₀, hl⟩)
    obtain ⟨rfl, rfl⟩ := h₀
    have hc0 : c (0 : Fin (k + 1)).castSucc = xs := by simpa using hc₀
    simp only [Bool.toNat_false, Fin.val_zero, zero_add] at hc₁
    have hne : xs ≠ D.c 1 := by
      intro hx
      have := hbs 0
      rw [hc₁, hc0, hx] at this
      exact lt_irrefl _ (this.1.trans this.2)
    refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_mem_unstableSet_inter_stableSet
      hb (Or.inl (Flow.mem_orbit_self _ _)) ⟨?_, ?_⟩ (hbs 0) (Ioo_subset_Icc_self (hbI 0))
    · rw [hc0]
      simpa using hb.p_eq_or.resolve_left (by simpa using hne)
    · rw [hc₁]
      exact hb.read_mem_stableSet
  have hc₁ := castSucc_eq_c hk hc₀ hcl hcj h₀
  by_cases hl : l = Fin.last k ∧ be = false
  · -- The segment `Fin.last k` when `ye' = ye`: the orbit of the exit point from box `n`.
    obtain ⟨rfl, rfl⟩ := hl
    have hcn : c (Fin.last k).castSucc = D.c (n + 1) := by
      rw [hc₁]
      simp only [Fin.val_last, Bool.toNat_false] at hk ⊢
      exact congrArg D.c (by omega)
    have hcl' : c (Fin.last k).succ = ye := by simpa using hcl
    have hne : ye ≠ D.c (n + 1) := by
      intro hy
      have := hbs (Fin.last k)
      rw [hcn, hcl', hy] at this
      exact lt_irrefl _ (this.1.trans this.2)
    refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_mem_unstableSet_inter_stableSet
      hb (Or.inr (Or.inr (Flow.mem_orbit_self _ _))) ⟨?_, ?_⟩ (hbs _)
      (Ioo_subset_Icc_self (hbI _))
    · rw [hcn]
      exact hb.read_mem_unstableSet
    · rw [hcl']
      simpa using hb.q_eq_or.resolve_left (by simpa using hne)
  · -- An interior segment: the orbit of the point `x J` of the induction, `J = bs + l - 1`.
    obtain ⟨hpos, hJ⟩ := one_le_and_sub_one_lt hk h₀ hl
    have hx := hb.x_mem_unstableSet_inter_stableSet hJ
    rw [show bs.toNat + (l : ℕ) - 1 + 1 = bs.toNat + l by omega] at hx
    refine IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_mem_unstableSet_inter_stableSet
      hb (Or.inr (Or.inl ⟨_, hJ, Flow.mem_orbit_self _ _⟩)) ⟨?_, ?_⟩ (hbs l)
      (Ioo_subset_Icc_self (hbI l))
    · rw [hc₁]
      exact hx.1
    · rw [succ_eq_c hk hc₀ hcl hcj hl]
      exact hx.2

/-- **The points of the broken chains on the chart levels cover a neighbourhood in the product
of the strata.** Let the hypotheses of `BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords`
hold, with `xs' = cond bs (D.c 1) xs`, `ye' = cond be (D.c (n + 1)) ye`,
`L q = D.chainLevelPoints (e q) lv (f ye') (f xs')` the broken trajectory recorded by the chain
`e q`, and `u₀ = L` of the broken chain `P (0, s, v₀)`. Let `c : Fin (k + 2) → M` have
`c 0 = xs'`, `c (Fin.last (k + 1)) = ye'` and `c (j + 1) = D.c (bs.toNat + j + 1)` for
`j : Fin k`, and let `b : Fin (k + 1) → ℝ` be chart levels strictly between `f ye'` and `f xs'`,
none of them a critical value of `f`, with `b l` strictly between `f (c (l + 1))` and `f (c l)`.
Let `q₀` be a point of the cube with `L q₀ = u₀`, and write `z l` for the point of `e q₀` on the
level `b l` (at `inr l` on the levels `Sum.elim lv b`).

Then for every neighbourhood `U` of the component `w₀ ∈ S × K` of `q₀`, the families of the
points of `e (0, w)` on the levels `b l`, over the points `(0, w)` of the cube with `w ∈ U`, form
a neighbourhood of `z` within the product over `l` of the strata
`Wᵘ(c l) ∩ Wˢ(c (l + 1)) ∩ f ⁻¹' {b l}`. -/
theorem IsBrokenEndChainsChart.chainLevelPoints_sumElim_inr_image_mem_nhdsWithin
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (hes : Function.Surjective e) (ha : 0 < a) (hSc : IsCompact S)
    (hKc : IsCompact K)
    (huniq : ∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
      (e q' : Chains M (n + 1)) =
        (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
          ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q)
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    {ι : Type*} {lv : ι → ℝ} {y₀ : (D.B 0).stable} {s : Y} {v₀ : (D.B n).unstable}
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye))
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0)) (hΓ : Γ 0 = D.baseDisc)
    (hy₀ : y₀ ∈ S₀) (hS₀y₀ : bs = true → S₀ = {y₀}) (hS₀r : S₀ ⊆ Metric.closedBall 0 (D.r 0))
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : bs = false →
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦
        (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : bs = false → S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀)
    (hΦ : D.ReadsFlow) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hnd : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hSt : ∀ j ≤ n, (D.B j).StableSetOnFactor (r j))
    (hUn : ∀ j ≤ n, (D.B j).UnstableSetOnFactor (r j))
    (hv₀ : be = true → v₀ = 0) (hK0 : be = true → K = {0})
    (hK : be = false → ∃ (ρ : ℝ) (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
      (∀ v ∈ Metric.closedBall (0 : E) ρ, (D.B n).q.symm v ∈
        Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) → (D.B n).P v = 0) ∧
      ‖v₀‖ < r n ∧ ‖((D.B n).unstableEquivKer v₀ : E)‖ < ρ ∧ v₀ ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
        ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, v₀))) - v₀)) 0) H ∧
      ∃ ε > 0, K = {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ Metric.closedBall v₀ ε)
    {b : Fin (k + 1) → ℝ}
    (hbI : ∀ l, b l ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ l, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b l)
    {c : Fin (k + 2) → M} (hc₀ : c 0 = cond bs (D.c 1) xs)
    (hcl : c (Fin.last (k + 1)) = cond be (D.c (n + 1)) ye)
    (hcj : ∀ j : Fin k, c j.succ.castSucc = D.c (bs.toNat + (j : ℕ) + 1))
    (hbs : ∀ l, b l ∈ Ioo (f (c l.succ)) (f (c l.castSucc)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : D.chainLevelPoints (e q₀ : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) = D.chainLevelPoints (P (0, s, v₀)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    {U : Set (Y × (D.B n).unstable)} (hU : U ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2) :
    (fun q l ↦ D.chainLevelPoints (e q : Chains M (n + 1)) (Sum.elim lv b)
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩) ''
        {q | (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0 ∧
          (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ U} ∈
      𝓝[univ.pi fun l ↦ (negGradientFlow g hf).unstableSet (c l.castSucc) ∩
          (negGradientFlow g hf).stableSet (c l.succ) ∩ f ⁻¹' {b l}]
        fun l ↦ D.chainLevelPoints (e q₀ : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩ := by
  obtain ⟨hemb, hsub, hnhds⟩ :=
    IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin he hec hes ha hSc
      hKc huniq hxs hye hb hisol he₀ hΓ hy₀ hS₀y₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r hnd hSt hUn hv₀ hK0 hK
  have hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye :=
    (Flow.mem_brokenTrajectorySpace.1 hb.mem_brokenTrajectorySpace).1
  refine mem_of_superset (Flow.image_brokenTrajectoryLevelPoint_mem_nhdsWithin_pi_of_isEmbedding
    hf.continuous (fun y hy ↦ strictAnti_negGradientFlow g hf hy)
    (fun l h ↦ ((hbs l).1.trans (hbs l).2).ne' (congrArg f h)) hc₀ hcl hb.dense
    (fun i y hy ↦ (hb.lv_ne i y ((forall_negGradientFlow_eq_self_iff g hf).1 hy)).symm)
    hemb.isEmbedding (fun q ↦ hsub ⟨q, rfl⟩) (hq₀ ▸ hnhds) (b := b)
    (Z := fun q l ↦ D.chainLevelPoints (e q : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩) (fun q l ↦ ?_)
    (fun l ↦ he.chainLevelPoints_sumElim_inr_mem_unstableSet_inter_stableSet ht hΦ hb hbI hbc
      hc₀ hcl hcj hbs hq₀ l)
    ((continuous_snd.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds hU))
    (image_mono ?_)
  · -- The point of `L q` on the level `b l` is the point of `e q` there.
    rw [chainLevelPoints_sumElim_inr]
    exact he.brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints ht hΦ
      hb.c_mem_criticalPoints hne hb.dense hb.lv_ne q (hbI l) (hbc l)
  · -- A point of the cube whose broken trajectory passes through every `c j` has box
    -- parameters `0`.
    rintro q ⟨hqU, hq⟩
    refine ⟨funext fun j ↦ ?_, hqU⟩
    have h := hq j.succ.castSucc
    rw [hcj j] at h
    exact (he.param_eq_zero_iff_brokenTrajectoryLevelPoint_chainLevelPoints_eq ht hΦ hxs hye hb
      q j).2 h

/-- **The joint record at zero box parameters is open at `w₀`.** Let the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.chainLevelPoints_sumElim_inr_image_mem_nhdsWithin` hold, with
`xs' = cond bs (D.c 1) xs`, `ye' = cond be (D.c (n + 1)) ye`, the critical points
`c : Fin (k + 2) → M` and the chart levels `b : Fin (k + 1) → ℝ`, and let `z l` be the point of
`e q₀` on the level `b l`. Let the negative gradient of `f` be Morse–Smale, and let `xs` (when
`bs = false`) and `ye` (when `be = false`) be nondegenerate critical points, so that every `c i`
is one. Write `Σ_l = Wᵘ(c l) ∩ Wˢ(c (l + 1)) ∩ f ⁻¹' {b l}` for the
stratum of the level `b l`. For each `l`, let `φ l : E → ℝ^(d l)` be `C¹` at the chart point
`extChartAt 𝓘(ℝ, E) (z l) (z l)`, with derivative there injective on the tangent space of `Σ_l` at
`z l` (the span of `TauCeti.mtangentConeAt`), and `d l + ind (c (l + 1)) + 1 = ind (c l)`, so that
`d l` is the dimension of that tangent space.

Then for every neighbourhood `U` of the component `w₀ ∈ S × K` of `q₀`, the joint records
`(φ l (extChartAt 𝓘(ℝ, E) (z l) (R_l q)))_l`, where `R_l q` is the point of `e q` on the level
`b l`, over the points `q = (0, w)` of the cube with `w ∈ U`, form a neighbourhood of the joint
record `(φ l (extChartAt 𝓘(ℝ, E) (z l) (z l)))_l` of `q₀`. -/
theorem IsBrokenEndChainsChart.image_jointLevelCoords_zero_mem_nhds
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (hes : Function.Surjective e) (ha : 0 < a) (hSc : IsCompact S)
    (hKc : IsCompact K)
    (huniq : ∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
      (e q' : Chains M (n + 1)) =
        (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
          ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q)
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    {ι : Type*} {lv : ι → ℝ} {y₀ : (D.B 0).stable} {s : Y} {v₀ : (D.B n).unstable}
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye))
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0)) (hΓ : Γ 0 = D.baseDisc)
    (hy₀ : y₀ ∈ S₀) (hS₀y₀ : bs = true → S₀ = {y₀}) (hS₀r : S₀ ⊆ Metric.closedBall 0 (D.r 0))
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : bs = false →
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦
        (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : bs = false → S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀)
    (hΦ : D.ReadsFlow) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hnd : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hSt : ∀ j ≤ n, (D.B j).StableSetOnFactor (r j))
    (hUn : ∀ j ≤ n, (D.B j).UnstableSetOnFactor (r j))
    (hv₀ : be = true → v₀ = 0) (hK0 : be = true → K = {0})
    (hK : be = false → ∃ (ρ : ℝ) (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
      (∀ v ∈ Metric.closedBall (0 : E) ρ, (D.B n).q.symm v ∈
        Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) → (D.B n).P v = 0) ∧
      ‖v₀‖ < r n ∧ ‖((D.B n).unstableEquivKer v₀ : E)‖ < ρ ∧ v₀ ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
        ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, v₀))) - v₀)) 0) H ∧
      ∃ ε > 0, K = {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ Metric.closedBall v₀ ε)
    {b : Fin (k + 1) → ℝ}
    (hbI : ∀ l, b l ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ l, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b l)
    {c : Fin (k + 2) → M} (hc₀ : c 0 = cond bs (D.c 1) xs)
    (hcl : c (Fin.last (k + 1)) = cond be (D.c (n + 1)) ye)
    (hcj : ∀ j : Fin k, c j.succ.castSucc = D.c (bs.toNat + (j : ℕ) + 1))
    (hbs : ∀ l, b l ∈ Ioo (f (c l.succ)) (f (c l.castSucc)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : D.chainLevelPoints (e q₀ : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) = D.chainLevelPoints (P (0, s, v₀)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    {z : Fin (k + 1) → M}
    (hz : ∀ l, z l = D.chainLevelPoints (e q₀ : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩)
    (hms : IsMorseSmaleGradient g f)
    (hxsnd : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs)
    (hyend : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye)
    {d : Fin (k + 1) → ℕ} {φ : ∀ l, E → EuclideanSpace ℝ (Fin (d l))}
    (hφ : ∀ l, ContDiffAt ℝ 1 (φ l) (extChartAt 𝓘(ℝ, E) (z l) (z l)))
    (hker : ∀ l, (fderiv ℝ (φ l) (extChartAt 𝓘(ℝ, E) (z l) (z l))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c l.castSucc) ∩
          (negGradientFlow g hf).stableSet (c l.succ) ∩ f ⁻¹' {b l}) (z l)) = ⊥)
    (hd : ∀ l, d l + manifoldMorseIndex 𝓘(ℝ, E) f (c l.succ) + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f (c l.castSucc))
    {U : Set (Y × (D.B n).unstable)} (hU : U ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2) :
    (fun q l ↦ φ l (extChartAt 𝓘(ℝ, E) (z l)
        (D.chainLevelPoints (e q : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩))) ''
        {q | (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0 ∧
          (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ U} ∈
      𝓝 fun l ↦ φ l (extChartAt 𝓘(ℝ, E) (z l) (z l)) := by
  -- Every `c i` is nondegenerate: the ends by `hxsnd` and `hyend`, the others by `hnd`.
  have hcnd (i : Fin (k + 2)) : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (c i) := by
    by_cases hi₀ : i = 0 ∧ bs = false
    · obtain ⟨rfl, hbs⟩ := hi₀
      rw [hc₀, hbs]
      exact hxsnd hbs
    by_cases hil : i = Fin.last (k + 1) ∧ be = false
    · obtain ⟨rfl, hbe⟩ := hil
      rw [hcl, hbe]
      exact hyend hbe
    rw [eq_c_of_ne_zero_of_ne_last hk hc₀ hcl hcj i
      (or_iff_not_imp_right.2 fun h h0 ↦ hi₀ ⟨h0, Bool.eq_false_iff.2 h⟩)
      (or_iff_not_imp_right.2 fun h hl ↦ hil ⟨hl, Bool.eq_false_iff.2 h⟩)]
    have h0 : bs.toNat = 0 → (i : ℕ) ≠ 0 := fun hb h ↦ hi₀ ⟨Fin.ext h, by simpa using hb⟩
    have hl : be.toNat = 0 → (i : ℕ) ≠ k + 1 := fun hb h ↦
      hil ⟨Fin.ext (by simp [h]), by simpa using hb⟩
    have := i.isLt
    have := be.toNat_le
    obtain ⟨j, hj⟩ : ∃ j, bs.toNat + (i : ℕ) = j + 1 := ⟨bs.toNat + i - 1, by omega⟩
    rw [hj]
    exact hnd j (by omega)
  have hzS (l : Fin (k + 1)) : z l ∈ (negGradientFlow g hf).unstableSet (c l.castSucc) ∩
      (negGradientFlow g hf).stableSet (c l.succ) ∩ f ⁻¹' {b l} :=
    hz l ▸ he.chainLevelPoints_sumElim_inr_mem_unstableSet_inter_stableSet ht hΦ hb hbI hbc hc₀
      hcl hcj hbs hq₀ l
  -- Each `φ l` read in the extended chart at `z l` is open at `z l` within the stratum: a slice
  -- chart flattens the stratum onto a subspace of dimension `d l`.
  have hloc (l : Fin (k + 1)) (V : Set M)
      (hV : V ∈ 𝓝[(negGradientFlow g hf).unstableSet (c l.castSucc) ∩
        (negGradientFlow g hf).stableSet (c l.succ) ∩ f ⁻¹' {b l}] z l) :
      (fun x ↦ φ l (extChartAt 𝓘(ℝ, E) (z l) x)) '' V ∈
        𝓝 (φ l (extChartAt 𝓘(ℝ, E) (z l) (z l))) := by
    have hne : c l.castSucc ≠ c l.succ := fun hcc ↦ by
      have := hbs l
      rw [hcc] at this
      exact lt_irrefl _ (this.1.trans this.2)
    obtain ⟨p, hzp, hp, hsl⟩ := hms.exists_isSliceChart_unstableSet_inter_stableSet_level hf
      (hcnd _) (hcnd _) hne (hzS l).1 (hzS l).2
    have hlevel : {x | f x = b l} = f ⁻¹' {b l} := by
      ext
      simp
    rw [hlevel] at hsl
    have hdim := hms.finrank_inf_ker_add_manifoldMorseIndex_add_one hf (hcnd _) (hcnd _) hne
      (hzS l).1
    have hfin := hsl.finrank_span_mtangentConeAt (by simp) hp
      (Submodule.isClosed_of_finiteDimensional _) hzp (hzS l)
    refine hsl.image_mem_nhds_of_mem_nhdsWithin (by simp) hp hzp (hzS l)
      ((hφ l).hasStrictFDerivAt_fderiv one_ne_zero)
      (LinearMap.injOn_of_disjoint_ker subset_rfl (disjoint_iff.2 (by rw [inf_comm]; exact hker l)))
      ?_ hV
    rw [hfin, finrank_euclideanSpace_fin]
    have := hd l
    omega
  have hN := he.chainLevelPoints_sumElim_inr_image_mem_nhdsWithin ht hec hes ha hSc hKc huniq hxs
    hye hb hisol he₀ hΓ hy₀ hS₀y₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r hnd hSt hUn hv₀ hK0 hK hbI hbc hc₀ hcl
    hcj hbs hq₀ hU
  rw [← funext hz] at hN
  have himg := nhds_piMap_le_map_nhdsWithin_univ_pi
    (Y := fun l ↦ EuclideanSpace ℝ (Fin (d l)))
    (G := fun l x ↦ φ l (extChartAt 𝓘(ℝ, E) (z l) x))
    (fun l V hV ↦ mem_of_superset (hloc l _ hV) (image_preimage_subset _ _)) (image_mem_map hN)
  rwa [image_image] at himg


omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Under the hypotheses of `eq_c_of_ne_zero_of_ne_last`, a property `Q l (c l) (c (l + 1))` of
every segment `l` and its critical points gives it in the three forms in which
`BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords` reads the segments: at the
segment `j + 1 - bs.toNat` of a break `j < n`, at the segment `0` when `bs = false` and at the
segment `Fin.last k` when `be = false`. -/
private theorem forall_segment_of_forall_castSucc_succ (hnk : n + 1 = bs.toNat + k + be.toNat)
    {c : Fin (k + 2) → M} {xs ye : M} (hc₀ : c 0 = cond bs (D.c 1) xs)
    (hcl : c (Fin.last (k + 1)) = cond be (D.c (n + 1)) ye)
    (hcj : ∀ j : Fin k, c j.succ.castSucc = D.c (bs.toNat + (j : ℕ) + 1))
    {Q : Fin (k + 1) → M → M → Prop} (hQ : ∀ l, Q l (c l.castSucc) (c l.succ)) :
    (∀ j < n, ∀ l : Fin (k + 1), (l : ℕ) = j + 1 - bs.toNat → Q l (D.c (j + 1)) (D.c (j + 1 + 1)))
      ∧ (bs = false → Q 0 xs (D.c 1)) ∧ (be = false → Q (Fin.last k) (D.c (n + 1)) ye) := by
  refine ⟨fun j hj l hl ↦ ?_, fun hbs ↦ ?_, fun hbe ↦ ?_⟩
  · have := bs.toNat_le
    have := be.toNat_le
    have hl0 : ¬(l = 0 ∧ bs = false) := by
      rintro ⟨rfl, hbs⟩
      simp [hbs] at hl
    have hll : ¬(l = Fin.last k ∧ be = false) := by
      rintro ⟨rfl, hbe⟩
      simp only [hbe, Bool.toNat_false, add_zero] at hnk
      simp only [Fin.val_last] at hl
      omega
    have hjl : bs.toNat + (l : ℕ) = j + 1 := by omega
    simpa only [castSucc_eq_c hnk hc₀ hcl hcj hl0, succ_eq_c hnk hc₀ hcl hcj hll, hjl] using hQ l
  · simpa only [Fin.castSucc_zero, hc₀, hbs, succ_eq_c hnk hc₀ hcl hcj
      (fun h ↦ not_eq_zero_and_eq_last hnk 0 ⟨⟨rfl, hbs⟩, h⟩), Bool.toNat_false, Fin.val_zero,
      add_zero, zero_add, Bool.cond_false] using hQ 0
  · have hl0 : ¬(Fin.last k = 0 ∧ bs = false) := fun h ↦
      not_eq_zero_and_eq_last hnk _ ⟨h, rfl, hbe⟩
    have hkn : bs.toNat + k = n + 1 := by simp [hbe] at hnk; omega
    simpa only [Fin.succ_last, hcl, hbe, castSucc_eq_c hnk hc₀ hcl hcj hl0, Fin.val_last, hkn,
      Bool.cond_false] using hQ (Fin.last k)

/-- The points of the chains `e q` on the chart levels `b l` lie in given neighbourhoods `O l` of
those of `e q₀`, for every point `q` of the cube in `[0, a'] ^ k × B`, for some `a' ∈ (0, a]` and
some neighbourhood `B` of the component `w₀` of `q₀ = (0, w₀)`. -/
private theorem exists_pi_Icc_prod_chainLevelPoints_mem
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (ha : 0 < a) {ι : Type*} {lv : ι → ℝ}
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    {b : Fin (k + 1) → ℝ}
    (hbI : ∀ l, b l ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ l, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b l)
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0) {O : Fin (k + 1) → Set M}
    (hO : ∀ l, O l ∈ 𝓝 (D.chainLevelPoints (e q₀ : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩)) :
    ∃ a' > 0, a' ≤ a ∧ ∃ B ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable) ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ B →
        ∀ l, D.chainLevelPoints (e q : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩ ∈ O l := by
  have hlv' : ∀ i : Sum.elim lv b ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ Sum.elim lv b i := by
    rintro ⟨i | l, hi⟩ y hy
    · exact hlv ⟨i, hi⟩ y hy
    · exact hbc l y hy
  have hcont := IsGluingTower.continuous_chainLevelPoints D ht hΦ hcrit he hec hlv'
  -- The points of the cube whose points on the chart levels lie in the `O l` form a
  -- neighbourhood of `q₀`, which contains `A × B` for neighbourhoods `A` of `0` and `B` of `w₀`.
  have hQ : {q | ∀ l, D.chainLevelPoints (e q : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩ ∈ O l} ∈ 𝓝 q₀ := by
    rw [ofPred_forall]
    exact (Filter.iInter_mem (f := 𝓝 q₀)).2 fun l ↦
      ((continuous_apply _).comp hcont).continuousAt.preimage_mem_nhds (hO l)
  rw [nhds_subtype, mem_comap] at hQ
  obtain ⟨Q, hQn, hQ⟩ := hQ
  rw [← Prod.mk.eta (p := (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable)), hq₀τ, nhds_prod_eq] at hQn
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hQn
  -- `A` contains `[0, a'] ^ k`.
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  have ha' : 0 < min (ε / 2) a := lt_min (half_pos hε) ha
  have hpi : (univ.pi fun _ : Fin k ↦ Icc 0 (min (ε / 2) a)) ⊆ A := fun τ hτ ↦ hεA <| by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg ha'.le).2 fun l ↦ ?_)
      ((min_le_left _ _).trans_lt (half_lt_self hε))
    have := hτ l (mem_univ l)
    rw [Real.norm_of_nonneg this.1]
    exact this.2
  exact ⟨_, ha', min_le_right _ _, B, hB, fun q hq ↦ hQ (hAB ⟨hpi hq.1, hq.2⟩)⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- If the derivative of each `φ l` at the chart point of `z l` is injective on the span of the
tangent cone of the stratum `Wᵘ(c l) ∩ Wˢ(c (l + 1)) ∩ f ⁻¹' {b l}` at `z l`, there is one
constant `c₀ > 0` with `c₀ * ‖u‖ ≤ ‖φ' l u‖` on all these tangent cones. -/
private theorem exists_mul_norm_le_fderiv_of_ker_inf_eq_bot {k : ℕ} {c : Fin (k + 2) → M}
    {b : Fin (k + 1) → ℝ} {z : Fin (k + 1) → M} {d : Fin (k + 1) → ℕ}
    {φ : ∀ l, E → EuclideanSpace ℝ (Fin (d l))}
    (hker : ∀ l, (fderiv ℝ (φ l) (extChartAt 𝓘(ℝ, E) (z l) (z l))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c l.castSucc) ∩
          (negGradientFlow g hf).stableSet (c l.succ) ∩ f ⁻¹' {b l}) (z l)) = ⊥) :
    ∃ c₀ > 0, ∀ l, ∀ u ∈ mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet (c l.castSucc) ∩
        (negGradientFlow g hf).stableSet (c l.succ) ∩ f ⁻¹' {b l}) (z l),
      c₀ * ‖u‖ ≤ ‖fderiv ℝ (φ l) (extChartAt 𝓘(ℝ, E) (z l) (z l)) u‖ := by
  have hC (l : Fin (k + 1)) := LinearMap.exists_mul_norm_le_of_ker_inf_eq_bot
    (fderiv ℝ (φ l) (extChartAt 𝓘(ℝ, E) (z l) (z l))).toLinearMap (hker l)
  choose C hC0 hC using hC
  refine ⟨Finset.univ.inf' Finset.univ_nonempty C, (Finset.lt_inf'_iff _).2 fun l _ ↦ hC0 l,
    fun l u hu ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ l)) (norm_nonneg u)).trans
    (hC l u (Submodule.subset_span hu))

/-- **A compact neighbourhood of `w₀` on which the joint record at zero box parameters is
injective and open.** Assume the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.image_jointLevelCoords_zero_mem_nhds`, with `e` injective,
and those of `BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords` on the section
data, the equal-time estimates and the radii; `hfirst'` and `hlast'` make `xs` and `ye`
nondegenerate. Each `φ l : E → ℝ^(d l)` is `C¹` at the chart point of `z l`, with derivative
injective on the tangent space of `Σ_l = Wᵘ(c l) ∩ Wˢ(c (l + 1)) ∩ f ⁻¹' {b l}` at `z l`, of
dimension `d l`. Let `F (τ, w)` be the joint record `(φ l (extChartAt 𝓘(ℝ, E) (z l) (R_l q)))_l`
of each point `q = (τ, w)` of the cube, `R_l q` being the point of `e q` on the level `b l`.
Then for every neighbourhood `U` of `w₀ = q₀.2` and all neighbourhoods `O l` of the `z l`, there
are `a' ∈ (0, a]` and a compact `W ⊆ U ∩ (S × K)`, a neighbourhood of `w₀` within `S × K`, such
that `F (0, ·)` is injective on `W` and maps it onto a neighbourhood of `F (0, w₀)`, and `R_l q`
lies in `O l` for every `l` and every point `q` of the cube in `[0, a'] ^ k × W`. -/
theorem IsBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (hinj : Function.Injective fun q ↦ (e q : Chains M (n + 1)))
    (hes : Function.Surjective e) (ha : 0 < a) (hSc : IsCompact S) (hKc : IsCompact K)
    (huniq : ∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
      (e q' : Chains M (n + 1)) =
        (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
          ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q)
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    {ι : Type*} {lv : ι → ℝ} {y₀ : (D.B 0).stable} {s : Y} {v₀ : (D.B n).unstable}
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye))
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0)) (hΓ : Γ 0 = D.baseDisc)
    (hy₀ : y₀ ∈ S₀) (hS₀y₀ : bs = true → S₀ = {y₀}) (hS₀r : S₀ ⊆ Metric.closedBall 0 (D.r 0))
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : bs = false →
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦
        (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : bs = false → S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀)
    (hΦ : D.ReadsFlow) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hnd : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hSt : ∀ j ≤ n, (D.B j).StableSetOnFactor (r j))
    (hUn : ∀ j ≤ n, (D.B j).UnstableSetOnFactor (r j))
    (hv₀ : be = true → v₀ = 0) (hK0 : be = true → K = {0})
    (hK : be = false → ∃ (ρ : ℝ) (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
      (∀ v ∈ Metric.closedBall (0 : E) ρ, (D.B n).q.symm v ∈
        Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) → (D.B n).P v = 0) ∧
      ‖v₀‖ < r n ∧ ‖((D.B n).unstableEquivKer v₀ : E)‖ < ρ ∧ v₀ ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
        ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, v₀))) - v₀)) 0) H ∧
      ∃ ε > 0, K = {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ Metric.closedBall v₀ ε)
    {b : Fin (k + 1) → ℝ}
    (hbI : ∀ l, b l ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ l, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b l)
    {c : Fin (k + 2) → M} (hc₀ : c 0 = cond bs (D.c 1) xs)
    (hcl : c (Fin.last (k + 1)) = cond be (D.c (n + 1)) ye)
    (hcj : ∀ j : Fin k, c j.succ.castSucc = D.c (bs.toNat + (j : ℕ) + 1))
    (hbs : ∀ l, b l ∈ Ioo (f (c l.succ)) (f (c l.castSucc)))
    {W' : ℕ → Type*} [∀ j, NormedAddCommGroup (W' j)] [∀ j, NormedSpace ℝ (W' j)]
    {pr : ∀ j, (D.B (j + 1)).stable → W' j} {H : ∀ j, Submodule ℝ (W' j)}
    {ℓ : ∀ j, W' j →L[ℝ] ℝ}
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
    {t : ℕ → ℝ}
    (hi : ∀ j < n, ∀ s : Fin (k + 1), (s : ℕ) = j + 1 - bs.toNat →
      b s = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀w : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    (hq₀ : D.chainLevelPoints (e q₀ : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) = D.chainLevelPoints (P (0, s, v₀)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    {yₛ : (D.B 0).stable} {σₛ : M → ℝ} {tₛ : ℝ}
    (hfirst : bs = false → ‖yₛ‖ ≤ r 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((D.B 0).read (yₛ, 0)) ∧
      deriv (fun s ↦ σₛ (negGradientFlow g hf s ((D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
      b 0 = f (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (yₛ, 0) ∧
      ∀ᶠ q in 𝓝 q₀, σₛ ((e q : Chains M (n + 1)).2.2 0).1 = σₛ ((D.B 0).read (yₛ, 0)))
    {zₑ : (D.B n).unstable} {σₑ : M → ℝ} {tₑ : ℝ}
    (hlast : be = false → ‖zₑ‖ ≤ r n ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((D.B n).read (0, zₑ)) ∧
      deriv (fun s ↦ σₑ (negGradientFlow g hf s ((D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
      b (Fin.last k) = f (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, zₑ) ∧
      ∀ᶠ q in 𝓝 q₀,
        σₑ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((D.B n).read (0, zₑ)))
    (hest : ∀ θ > 0, ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B m).HasEqualTimeEstimate (r m) θ T₁)
    (hms : IsMorseSmaleGradient g f)
    {R : ℕ → ℝ} (hrR : ∀ j < n, r j ≤ R j) (hrR' : ∀ j < n, r (j + 1) < R (j + 1))
    (hread : ∀ j ≤ n, MapsTo (D.B j).addL
      (Metric.closedBall (0 : (D.B j).stable) (R j) ×ˢ
        Metric.closedBall (0 : (D.B j).unstable) (R j))
      (D.B j).q.target)
    (hUR : ∀ j < n, (D.B j).UnstableSetOnFactor (R j))
    (hUR' : ∀ j < n, (D.B j).UnstableFactorInUnstableSet (R j))
    (hSR : ∀ j < n, (D.B (j + 1)).StableSetOnFactor (R (j + 1)))
    (hSR' : ∀ j < n, (D.B (j + 1)).StableFactorInStableSet (R (j + 1)))
    {r₁ : ℝ}
    (hfirst' : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
      manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
      MapsTo (D.B 0).addL
        (Metric.closedBall (0 : (D.B 0).stable) r₁ ×ˢ Metric.closedBall (0 : (D.B 0).unstable) r₁)
        (D.B 0).q.target ∧
      (D.B 0).StableSetOnFactor r₁ ∧
      (D.B 0).StableFactorInStableSet r₁ ∧
      ‖yₛ‖ < r₁)
    (hlast' : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
      manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
      (D.B n).UnstableSetOnFactor (r n) ∧
      (D.B n).UnstableFactorInUnstableSet (r n) ∧
      ‖zₑ‖ < r n)
    {z : Fin (k + 1) → M}
    (hz : ∀ l, z l = D.chainLevelPoints (e q₀ : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩)
    {d : Fin (k + 1) → ℕ} {φ : ∀ l, E → EuclideanSpace ℝ (Fin (d l))}
    (hφ : ∀ l, ContDiffAt ℝ 1 (φ l) (extChartAt 𝓘(ℝ, E) (z l) (z l)))
    (hker : ∀ l, (fderiv ℝ (φ l) (extChartAt 𝓘(ℝ, E) (z l) (z l))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c l.castSucc) ∩
          (negGradientFlow g hf).stableSet (c l.succ) ∩ f ⁻¹' {b l}) (z l)) = ⊥)
    (hd : ∀ l, d l + manifoldMorseIndex 𝓘(ℝ, E) f (c l.succ) + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f (c l.castSucc))
    {F : (Fin k → ℝ) × Y × (D.B n).unstable → ∀ l, EuclideanSpace ℝ (Fin (d l))}
    (hF : ∀ τ w (hq : (τ, w) ∈ (univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K)),
      F (τ, w) = fun l ↦ φ l (extChartAt 𝓘(ℝ, E) (z l)
        (D.chainLevelPoints (e ⟨(τ, w), hq⟩ : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩)))
    {O : Fin (k + 1) → Set M} (hO : ∀ l, O l ∈ 𝓝 (z l))
    {U : Set (Y × (D.B n).unstable)} (hU : U ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2) :
    ∃ a' > 0, a' ≤ a ∧ ∃ W ⊆ U, IsCompact W ∧ W ⊆ S ×ˢ K ∧
      W ∈ 𝓝[S ×ˢ K] (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∧
      (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ W ∧ InjOn (fun w ↦ F (0, w)) W ∧
      (fun w ↦ F (0, w)) '' W ∈ 𝓝 (F (0, (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2)) ∧
      ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable) ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ W →
        ∀ l, D.chainLevelPoints (e q : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⟨.inr l, hbI l⟩ ∈ O l := by
  set w₀ := (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2
  -- Every stratum gets one lower bound `c₀` of the derivative of `φ l` on its tangent cone.
  obtain ⟨c₀, hc₀pos, hcone⟩ := exists_mul_norm_le_fderiv_of_ker_inf_eq_bot hker
  -- The three forms of the lower bound that the injectivity asks for, by the kind of segment.
  obtain ⟨hφc, hφₛ, hφₑ⟩ := forall_segment_of_forall_castSucc_succ hk hc₀ hcl hcj
    (Q := fun l x y ↦ ∀ u ∈ mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet x ∩
      (negGradientFlow g hf).stableSet y ∩ f ⁻¹' {b l}) (z l),
      c₀ * ‖u‖ ≤ ‖fderiv ℝ (φ l) (extChartAt 𝓘(ℝ, E) (z l) (z l)) u‖) hcone
  -- The injectivity of the joint record at fixed box parameters.
  obtain ⟨a₁, ha₁, N, hN, hrec⟩ := he.exists_injOn_jointLevelCoords ht hg hΓ hS₀r hΦ hnd
    hb.toIsBrokenChain hS₀y₀ hK0 hec hinj hbI hbc hℓH hℓ0 hℓ hv hPk hi hq₀τ hq₀w hfirst hlast
    hest hms hb.c_ne hrR hrR' hread hUR hUR' hSR hSR' hfirst' hlast' hz hc₀pos
    (fun l ↦ (hφ l).hasStrictFDerivAt_fderiv one_ne_zero) hφc hφₛ hφₑ
  -- The points on the chart levels over `[0, a'] ^ k × B` lie in the `O l`.
  obtain ⟨a', ha', ha'a, B, hB, hO'⟩ := exists_pi_Icc_prod_chainLevelPoints_mem ht hΦ
    (fun j hj ↦ (hnd j hj).mem_criticalPoints) he hec ha hb.lv_ne hbI hbc hq₀τ
    (fun l ↦ hz l ▸ hO l)
  -- The set `S × K` is Hausdorff, as `w ↦ e (0, w)` is continuous and injective, and compact:
  -- so `w₀` has a compact neighbourhood in it inside `U ∩ N ∩ B`.
  have h0 : (0 : Fin k → ℝ) ∈ univ.pi fun _ : Fin k ↦ Icc 0 a := fun _ _ ↦ ⟨le_rfl, ha.le⟩
  let ι₀ : (S ×ˢ K : Set (Y × (D.B n).unstable)) →
      ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) := fun w ↦ ⟨(0, w), h0, w.property⟩
  have : T2Space (S ×ˢ K : Set (Y × (D.B n).unstable)) :=
    T2Space.of_injective_continuous (f := fun w ↦ (e (ι₀ w) : Chains M (n + 1)))
      (fun w w' hww' ↦ Subtype.ext (congrArg (fun q ↦ (q.val : (Fin k → ℝ) × _).2) (hinj hww')))
      (continuous_subtypeVal.comp (hec.comp (by fun_prop : Continuous ι₀)))
  have : CompactSpace (S ×ˢ K : Set (Y × (D.B n).unstable)) :=
    isCompact_iff_compactSpace.1 (hSc.prod hKc)
  have hw₀ : w₀ ∈ S ×ˢ K := q₀.property.2
  obtain ⟨W₁, hW₁, hW₁s, hW₁c⟩ := local_compact_nhds (x := ⟨w₀, hw₀⟩)
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (inter_mem (inter_mem hU hN) hB))
  set W := Subtype.val '' W₁
  have hWSK : W ⊆ S ×ˢ K := image_subset_range _ _ |>.trans Subtype.range_coe.subset
  have hWU : W ⊆ U ∩ N ∩ B := image_subset_iff.2 hW₁s
  have hWn : W ∈ 𝓝[S ×ˢ K] w₀ := by
    rw [← Subtype.range_coe (s := S ×ˢ K), ← Topology.IsInducing.subtypeVal.map_nhds_eq ⟨w₀, hw₀⟩]
    exact image_mem_map hW₁
  refine ⟨a', ha', ha'a, W, fun w hw ↦ (hWU hw).1.1, hW₁c.image continuous_subtypeVal,
    hWSK, hWn, ⟨⟨w₀, hw₀⟩, mem_of_mem_nhds hW₁, rfl⟩, ?_, ?_, ?_⟩
  · -- Injectivity, by that of the joint record at `τ = 0`.
    intro w hw w' hw' hww'
    have := hrec ⟨(0, w), h0, hWSK hw⟩ ⟨(0, w'), h0, hWSK hw'⟩ rfl (fun _ ↦ ha₁.le)
      (hWU hw).1.2 (hWU hw').1.2 (by rwa [← hF 0 w ⟨h0, hWSK hw⟩, ← hF 0 w' ⟨h0, hWSK hw'⟩])
    exact congrArg (fun q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) ↦
      (q : (Fin k → ℝ) × Y × (D.B n).unstable).2) this
  · -- Openness: the joint records of the points `(0, w)` with `w` in a neighbourhood `G` of `w₀`
    -- with `G ∩ (S × K) ⊆ W`.
    obtain ⟨G, hG, hGW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hWn
    have himg := he.image_jointLevelCoords_zero_mem_nhds ht hec hes ha hSc hKc huniq hxs hye hb
      hisol he₀ hΓ hy₀ hS₀y₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r hnd hSt hUn hv₀ hK0 hK hbI hbc hc₀ hcl hcj
      hbs hq₀ hz hms (fun hbs ↦ (hfirst' hbs).1) (fun hbe ↦ (hlast' hbe).1) hφ hker hd hG
    have hq₀' : (⟨(0, w₀), h0, hw₀⟩ :
        ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) = q₀ :=
      Subtype.ext (Prod.ext hq₀τ.symm rfl)
    rw [hF 0 w₀ ⟨h0, hw₀⟩, hq₀']
    simp only [← hz]
    refine mem_of_superset himg ?_
    rintro _ ⟨q, ⟨hq0, hqG⟩, rfl⟩
    refine ⟨(q : (Fin k → ℝ) × Y × (D.B n).unstable).2, hGW ⟨hqG, q.property.2⟩, ?_⟩
    have hq : (⟨(0, (q : (Fin k → ℝ) × Y × (D.B n).unstable).2), h0, q.property.2⟩ :
        ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) = q :=
      Subtype.ext (Prod.ext hq0.symm rfl)
    dsimp only
    rw [hF 0 _ ⟨h0, q.property.2⟩, hq]
  · -- The points on the chart levels of the chains over `[0, a'] ^ k × W`.
    rintro q ⟨hqτ, hqW⟩
    exact hO' q ⟨hqτ, (hWU hqW).2⟩

end BoxChainData

end SymplecticGeometry

end
