/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
import TauCeti.Topology.Closure

/-!
# The gluing through several boxes: the broken trajectory recorded by the broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), and `P (0, s, v₀)` the chain broken along that
trajectory. Its points on levels `lv` dense between the levels of two points `p` and `q`
(`SymplecticGeometry.BoxChainData.chainLevelPoints`) record, when they lie in the space of broken
trajectories from `p` to `q`, a broken trajectory. This file shows that the point of that broken
trajectory on the level of each point of the orbits of the broken chain, and of each critical
point `D.c (j + 1)` of its boxes, is that point, as long as the level lies between `f q` and
`f p`.

The general fact behind it is `Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit`: a record
of a broken trajectory that agrees with a chain of orbits on the recorded levels passes through
every point of these orbits and through the rest points between them. Here the record agrees with
the orbits of the broken chain by
`SymplecticGeometry.BoxChainData.IsGluingTower.chainLevelPoints_eq_of_mem_orbit`, since no
recorded level is a critical value.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`:
  the point on the level of `z` of the broken trajectory recorded by the broken chain is `z`, for
  every point `z` of the orbits of the broken chain or critical point of its boxes with
  `f z ∈ [f q, f p]`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {n : ℕ}

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {ι : Type*} {lv : ι → ℝ}

/-- **The broken chain records a broken trajectory through its orbits.** Let `P` be the chart
through `n + 1` boxes of the induction along the points `x j` (`BoxChainData.IsGluingTower`), and
`P (0, s, v₀)` the chain broken along the trajectory, under the hypotheses of
`BoxChainData.IsGluingTower.chainLevelPoints_eq_of_mem_orbit`, with the points `D.c (j + 1)`
critical. Let `p` be `D.c 1` or a point that `(D.B 0).read (y₀, 0)` comes from, `q` be
`D.c (n + 1)` or a point that `(D.B n).read (0, v₀)` runs into, the levels `lv` be dense between
`f q` and `f p`, none of them a critical value of `f` there, and let the points of
`P (0, s, v₀)` on these levels lie in the space of broken trajectories from `p` to `q`. Then the
point of the broken trajectory that they record on the level of `z` is `z`, for every `z` with
`f z ∈ [f q, f p]` on the orbit of `(D.B 0).read (y₀, 0)`, on the orbit of one of the points
`x j`, `j < n`, or on the orbit of `(D.B n).read (0, v₀)`, and for every critical point
`z = D.c (j + 1)`, `j ≤ n`, with `f z ∈ [f q, f p]`. -/
theorem IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hs : s ∈ S) (hv₀r : v₀ ∈ closedBall 0 (r n)) {t : ℝ}
    (hfst : (P (0, s, v₀)).1 = negGradientFlow g hf t ((D.B 0).read (y₀, 0)))
    (hent₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0))
    (hexit : ∀ j : Fin n, ((P (0, s, v₀)).2.2 j.castSucc).2 = w j)
    (hlast : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = (D.B n).read (0, v₀))
    (hy₀ : (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hv₀ : (D.B n).read (0, v₀) ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {p q : M}
    (hp : p = D.c 1 ∨ (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet p)
    (hq : q = D.c (n + 1) ∨ (D.B n).read (0, v₀) ∈ (negGradientFlow g hf).stableSet q)
    (hdense : Ioo (f q) (f p) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f q) (f p), ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (hu : D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p) ∈
      (negGradientFlow g hf).brokenTrajectorySpace f lv p q) {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z ∈ (negGradientFlow g hf).orbit (x j)) ∨
      z ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨ ∃ j ≤ n, D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f q) (f p)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f z) = z := by
  refine Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hu).2
    (value_lt_of_mem_brokenTrajectorySpace_negGradientFlow g hf hu)
    (q := fun l : Fin (n + 1) ↦ D.c (l + 1)) (x := fun j : Fin n ↦ x j)
    (fun j ↦ by simpa using hcc j j.isLt) (by simpa using hy₀)
    (fun j ↦ by simpa using And.intro (hx j j.isLt) (Flow.mem_stableSet.2 (hx' j j.isLt)))
    (by simpa using hv₀) (by simpa using hp) (by simpa using hq) (fun i y hy hfy ↦ ?_) ?_ hfz
  · refine IsGluingTower.chainLevelPoints_eq_of_mem_orbit D ht hs hv₀r hfst hent₀ hexit hlast hy₀ hx
      hx' hcc hv₀ (fun j hj e ↦ hlv i _ (hcrit j hj) e.symm) ?_ hfy
    rcases hy with hy | ⟨j, hy⟩ | hy
    exacts [Or.inl hy, Or.inr (Or.inl ⟨j, j.isLt, hy⟩), Or.inr (Or.inr hy)]
  · rcases hz with hz | ⟨j, hj, hz⟩ | hz | ⟨j, hj, rfl⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl ⟨⟨j, hj⟩, hz⟩)
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨j, by omega⟩, rfl⟩))

end BoxChainData

end SymplecticGeometry

end
