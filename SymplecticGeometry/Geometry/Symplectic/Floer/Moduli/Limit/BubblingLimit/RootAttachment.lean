/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.ChainLimit

/-!
# The root sphere components of a bubbling limit of stable trajectories

Let `h : B.ChainLimit e E₀ y hL c` exhibit a bubbling limit `B` as the limit of Floer trajectories
`y ν` along a chain of levels. Each root `a` of the forest `h.spheres.p` of the limits of the
sphere components lies on a level `h.spheres.i a` of `B`, at the limit point
`(h.spheres.s₀ a, h.spheres.t₀ a)`. The structure `ChainLimit` allows this point not to be a point
of attachment of `B`, provided that the limits of `a` and of its descendants carry no energy.
This file shows that this cannot happen when the `y ν` are stable, `ω` is closed and `M` is
compact: every root sphere component is attached at a point of attachment of `B`.

The argument is the one of `SymplecticGeometry.Floer.Trajectory.IsStable.le_energyOn`, carried
to the limit. By `SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.le_sum_totalEnergy`
(`Limit/SphereComponentTrees.lean`), on stable trajectories the limit energies of the root
components at the point of `a`, with their descendants, add up to at least the quantum `ħ` of
nonconstant spheres. Were the point of `a` not a point of attachment of `B`, that sum would
vanish (`ChainLimit.sum_totalEnergy_eq_zero`), while `ħ > 0` when `ω` is closed and `M` is
compact, by `SymplecticGeometry.Floer.JHSimplex.exists_pos_isSphereEnergyQuantum`.

## Main results

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.mem_Z_of_p_eq_none`: on stable trajectories,
  every root sphere component is attached at a point of attachment of the limit.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, for stable maps and the minimal energy of a nonconstant sphere.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function Set Topology TauCeti NodalGluing

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {F : Type*}
  [NormedAddCommGroup F] {e : M → F}

namespace BubblingLimit.ChainLimit

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {E₀ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {L : ℕ} {hL : ∀ ν, (y ν).domain.length = L}
  {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ} {B : BubblingLimit σ γx γy β}

/-- **On stable trajectories, every root sphere component is attached at a point of attachment
of the limit.** Let `M` be compact and `ω` closed, and let `h` exhibit the bubbling limit `B`
as the limit of stable trajectories `y ν` along a chain of levels. Then for every root `a` of the
forest of the limits of the sphere components, its limit point `(s₀ a, t₀ a)` is a point of
attachment of the level `i a` of `B`. -/
theorem mem_Z_of_p_eq_none (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable)
    (h : B.ChainLimit e E₀ y hL c) {a : Fin h.spheres.k} (ha : h.spheres.p a = none) :
    (h.spheres.s₀ a, h.spheres.t₀ a) ∈ B.Z (h.spheres.i a) := by
  classical
  by_contra hZ
  obtain ⟨ħ, hħ, hq⟩ := σ.exists_pos_isSphereEnergyQuantum hω
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (h.spheres.t₀ a)
  refine (h.spheres.le_sum_totalEnergy hy hq ha ht).not_gt (lt_of_eq_of_lt ?_ hħ)
  -- Every root at the point of `a` is attached at no point of attachment of `B`.
  refine Finset.sum_eq_zero fun a' ha' ↦ ?_
  obtain ⟨ha'p, ha'i, ha's, ha't⟩ := (Finset.mem_filter.1 ha').2
  refine h.sum_totalEnergy_eq_zero a' ha'p ?_
  rwa [ha'i, ha's, ha't, ht]

end BubblingLimit.ChainLimit

end SymplecticGeometry.Floer

end
