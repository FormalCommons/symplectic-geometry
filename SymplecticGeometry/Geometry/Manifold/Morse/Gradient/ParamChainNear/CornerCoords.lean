/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRestPoints

/-!
# The gluing through several boxes: the broken trajectory recorded by any chain of a chart

Let `e` be a chart of the chains of the ends
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) over the chart of the induction
(`SymplecticGeometry.BoxChainData.IsGluingTower`), and put `xs' = cond bs (D.c 1) xs` and
`ye' = cond be (D.c (n + 1)) ye`. On levels `lv` that are dense in `Ioo (f ye') (f xs')` and none
of which is a critical value of `f`, the points of each chain `e q` record a broken trajectory
from `xs'` to `ye'` (`BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace`).
This file shows that this broken trajectory passes through the points of `e q`: its point on the
level of a point `z` of the orbits of `e q` that the flow moves, with `f z` strictly between
`f ye'` and `f xs'`, is `z`, and its point on the level of the critical point `D.c (j + 1)` of a
box `j` of box parameter `0`, with that level in `[f ye', f xs']`, is `D.c (j + 1)`.

Each chain `e q` follows the flow and runs along a broken trajectory between its ends, so these
are the statements `BoxChainData.RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_eq`
and `BoxChainData.RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq` of
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRestPoints` for it, which also
explains the two hypotheses on `z`.

## Main results

* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq` and
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`: the two statements for every chain `e q` of
  the chart, under the hypotheses of
  `BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace` and the density of `lv`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}
  {ι : Type*} {lv : ι → ℝ}

section GluingTower

open Topology

variable {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ}

/-- **The broken trajectory recorded by a chain of a chart passes through its moved points.** Let
`P` be the chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), where the
maps `Φ j` of `D` read the flow in their boxes and the points `D.c (j + 1)`, `j ≤ n`, are
critical, and let `e` be a chart of the chains of the ends of the data `D'` of `D` with the fields
`ρ₀`, `r` and `T` of the tower (`BoxChainData.IsBrokenEndChainsChart`). Put `xs' = D.c 1` if
`bs` and `xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise, with
`xs' ≠ ye'`, and let the levels `lv` be dense in `Ioo (f ye') (f xs')`, and none of them in
between a critical value of `f`. Then for every point `q` of the cube and every point `z` of the
orbits of the chain `e q` that the flow moves, with `f z` strictly between `f ye'` and `f xs'`,
the point on the level `f z` of the broken trajectory that the points of `e q` on the levels `lv`
record is `z`. -/
theorem IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {z : M}
    (hz : z ∈ D.chainOrbits (e q : Chains M (n + 1)))
    (hmove : ∃ s, negGradientFlow g hf s z ≠ z)
    (hfz : f z ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (f z) = z := by
  -- The orbits and the points of a chain depend on the data only through `D.c`.
  have hc : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).c = D.c := rfl
  rw [← D.chainOrbits_eq_of_c_eq hc] at hz
  rw [← D.chainLevelPoints_eq_of_c_eq hc]
  have hrun := he.runsAlongBroken ht.isGluingChart.le_one q
  exact hrun.brokenTrajectoryLevelPoint_chainLevelPoints_eq (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (fun j ↦ hcrit j (by omega)) hne hdense hlv hz hmove hfz

/-- **The broken trajectory recorded by a chain of a chart passes through its broken critical
points.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `j` be
a box of box parameter `0` of the chain `e q`, with `f (D.c (j + 1))` in `[f ye', f xs']`. Then
the point on the level `f (D.c (j + 1))` of the broken trajectory that the points of `e q` on the
levels `lv` record is `D.c (j + 1)`. -/
theorem IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {j : Fin (n + 1)}
    (hj : (e q : Chains M (n + 1)).2.1 j = 0)
    (hfj : f (D.c (j + 1)) ∈ Icc (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (f (D.c (j + 1))) = D.c (j + 1) := by
  -- The points of a chain depend on the data only through `D.c`.
  rw [← D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl]
  have hrun := he.runsAlongBroken ht.isGluingChart.le_one q
  exact hrun.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (fun j ↦ hcrit j (by omega)) hne hdense hlv hj hfj

end GluingTower

end BoxChainData

end SymplecticGeometry

end
