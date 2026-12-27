/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BoundaryData
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelGraph
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainOrbitLimit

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

## Main results

* `BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords`: the joint record of the
  chains on the chart levels is injective near `q₀` at fixed box parameters.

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
chart levels `b : Fin (k + 1) → ℝ` strictly between `f ye'` and `f xs'`, none of them a critical
value, read as the levels `inr s` of
`Sum.elim lv b`: the break `j < n` on the segment `s = j + 1 - bs.toNat`, with `b s` the value of
`f` at `φ (t j) (w j)`, the level before box `0` on the segment `0` and the level after box `n` on
the segment `Fin.last k`. Let `z s` be the point of the broken chain `e q₀` on the level `b s`,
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
    have hm : negGradientFlow g hf (t j) (w j) ∈ (negGradientFlow g hf).orbit
        ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 := by
      rw [hq₀ j hj]
      exact Flow.mem_orbit _ _ _
    rw [hz]
    exact IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits D ht hΦ hcrit he (hbc (sg j)) q₀
      (D.orbit_exit_subset_chainOrbits _ _ hm) (hi j hj (sg j) (hsg j hj)).symm
  have hzₛ : bs = false → z 0 = negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)) := fun hbs ↦ by
    have hm : negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)) ∈ (negGradientFlow g hf).orbit
        ((e q₀ : Chains M (n + 1)).2.2 0).1 := by
      rw [(hfirst hbs).2.2.2.2.1]
      exact Flow.mem_orbit _ _ _
    rw [hz]
    exact IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits D ht hΦ hcrit he (hbc 0) q₀
      (D.orbit_entrance_subset_chainOrbits _ _ hm) (hfirst hbs).2.2.2.1.symm
  have hzₑ : be = false →
      z (Fin.last k) = negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)) := fun hbe ↦ by
    have hm : negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)) ∈ (negGradientFlow g hf).orbit
        ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 := by
      rw [(hlast hbe).2.2.2.2.1]
      exact Flow.mem_orbit _ _ _
    rw [hz]
    exact IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits D ht hΦ hcrit he
      (hbc (Fin.last k)) q₀ (D.orbit_exit_subset_chainOrbits _ _ hm) (hlast hbe).2.2.2.1.symm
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

end BoxChainData

end SymplecticGeometry

end
