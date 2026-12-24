/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit

/-!
# The gluing through several boxes: entering box `0` on the slice, near the broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, `u₀` the broken trajectory from `p` to `q` that it records, and
`e = (D.B 0).read (y₀, 0)` the point where the given orbit enters box `0`. The charts of the
induction cover only chains whose entrance point into box `0` has its stable coordinate on the
slice `y₀ + H₀`, where `H₀` is a complement of the direction in which the flow moves that
coordinate at `e`, and in the base set `S₀` of the tower, a neighbourhood of `y₀` in that slice.

This file shows that a broken trajectory `u` near `u₀` enters box `0` on that slice near `e`: its
point on the level of `e` is moved by the flow, in a small time, to a point near `e` in the source
of the chart of box `0` whose stable coordinate lies in `S₀` and near `y₀`. The time is the one at
which the orbit crosses the slice, and the point near `e` comes from
`SymplecticGeometry.NegGradientBoxChart.eventually_exists_negGradientFlow_readStable_mem`
(`Morse/Gradient/Box/Orbit.lean`), since the point of `u` on the level of `e` tends to `e`
(`BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`).

## Main results

* `BoxChainData.IsGluingTower.eventually_exists_brokenTrajectoryLevelPoint_readStable_mem`:
  near the broken chain, the point of a broken trajectory on the level of the entrance point into
  box `0` is moved by the flow, in a small time, to a point near it that the chart of box `0`
  reads in the base set of the tower and near `y₀`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {ι : Type*} {lv : ι → ℝ}
  {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
  {v₀ : (D.B n).unstable} {p q : M}

/-- **Near the broken chain, broken trajectories enter box `0` on the slice.** Under the
hypotheses of `BoxChainData.IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints`,
let `e = (D.B 0).read (y₀, 0)` with `f e ∈ [f q, f p]` and `(D.B 0).addL (y₀, 0)` in the target of
the chart of box `0`, let the velocity `d` at time `0` of the stable coordinate along the orbit of
`e` under the negative gradient flow `φ` be nonzero, let `H₀` be a complement of the line `ℝ ∙ d`,
and let the base set `S₀` of the tower be a neighbourhood of `y₀` in the slice `y₀ + H₀`. Then
for every `ε > 0`, every neighbourhood `U` of `e` and every neighbourhood `N` of `y₀`, every broken
trajectory `u` from `p` to `q` near the one recorded by `P (0, s, v₀)` has a time `σ` with
`|σ| < ε` such that `φ σ` moves the point of `u` on the level of `e` into `U` and into the source
of the chart of box `0`, where its stable coordinate lies in `S₀ ∩ N`. -/
theorem IsGluingTower.eventually_exists_brokenTrajectoryLevelPoint_readStable_mem
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hfe : f ((D.B 0).read (y₀, 0)) ∈ Icc (f q) (f p))
    (hy₀t : (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target)
    (hd : deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠
      0)
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦
      (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀) {ε : ℝ} (hε : 0 < ε) {U : Set M}
    (hU : U ∈ 𝓝 ((D.B 0).read (y₀, 0))) {N : Set (D.B 0).stable} (hN : N ∈ 𝓝 y₀) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ σ : ℝ, |σ| < ε ∧
        negGradientFlow g hf σ ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((D.B 0).read (y₀, 0)))) ∈ U ∧
        negGradientFlow g hf σ ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((D.B 0).read (y₀, 0)))) ∈
          (D.B 0).q.source ∧
        (D.B 0).readStable (negGradientFlow g hf σ
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((D.B 0).read (y₀, 0))))) ∈
          S₀ ∩ N :=
  (IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints hb hisol
    (Or.inl (Flow.mem_orbit_self _ _)) hfe).eventually
    ((D.B 0).eventually_exists_negGradientFlow_readStable_mem hy₀t hd hH₀ hε hU
      (inter_mem hS₀ (mem_nhdsWithin_of_mem_nhds hN)))

end BoxChainData

end SymplecticGeometry

end
