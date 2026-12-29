/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.ChainLimit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereCount
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent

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
to the limit. Below a root `a` in the forest `p` lies a leaf `w`, a component that is no
component's parent (`SymplecticGeometry.exists_isAncestor_forall_parent_ne`). Since the
numberings `f ν` carry `p` to the parent maps of the `y ν`, the component `f ν w` of `y ν` is a
leaf too, so its degree in the dual tree is at most one
(`SymplecticGeometry.Floer.TrajectoryDomain.degree_le_one_of_forall_parent_ne`); on a stable
trajectory it is then not trivial (`SymplecticGeometry.Floer.Trajectory.IsStable.two_lt_degree`),
and its energy is at least the quantum `ħ` of nonconstant spheres
(`SymplecticGeometry.Floer.Trajectory.le_sphereEnergy_of_not_isTrivialComponent`). As sphere
energies are nonnegative, the energies of the root components at the point of `a`, with their
descendants, stay at least `ħ`, and so does their limit
(`SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.tendsto_sum`). Were the point of `a`
not a point of attachment of `B`, that limit would vanish (`ChainLimit.sum_totalEnergy_eq_zero`),
and `ħ > 0` by `SymplecticGeometry.Floer.JHSimplex.exists_pos_isSphereEnergyQuantum`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.wellFounded_p`: the forest of the
  limits of the sphere components has no cycles.
* `SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.le_sum_totalEnergy`: on stable
  trajectories, the total energies of the limits of the root components at the point of a root,
  with their descendants, add up to at least the energy quantum of spheres.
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

namespace Trajectory.SphereComponentLimits

variable {δ : ℝ} {y : ℕ → Trajectory σ γx γy β} {N : ℕ}
  {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)} {τ : ℕ → Fin N → ℝ}

/-- The forest of the limits of the sphere components has no cycles: the numbering `f 0` carries
it to the parent map of the sphere components of `y 0`, which has none. -/
theorem wellFounded_p (h : SphereComponentLimits e δ y c τ) :
    WellFounded fun a b ↦ h.p a = some b :=
  wellFounded_parent_of_parent_eq_some_imp (h.f 0)
    (fun a b hab ↦ by rw [h.parent_eq, hab, Option.map_some]) (y 0).domain.wellFounded_parent

/-- A component that is no component's parent in the forest `p` numbers, in each `y ν`, a sphere
component that is no sphere component's parent. -/
theorem parent_ne_of_forall_p_ne (h : SphereComponentLimits e δ y c τ) {w : Fin h.k}
    (hw : ∀ b, h.p b ≠ some w) (ν : ℕ) (u : {v // v ∉ range (y ν).domain.cylinders}) :
    (y ν).domain.parent u ≠ some (h.f ν w) := by
  obtain ⟨b, rfl⟩ := (h.f ν).surjective u
  rw [h.parent_eq, Ne, Option.map_eq_some_iff]
  rintro ⟨b', hb', hfb'⟩
  exact hw b (hb'.trans (congrArg some ((h.f ν).injective hfb')))

open Classical in
/-- **The limit energy at the point of a root is at least the quantum.** Let every `y ν` be
stable, and let every nonconstant pseudoholomorphic sphere for the almost complex structures of
`σ` have energy at least `ħ`. For a root `a` of the forest `p` and a representative `t` of its
limit coordinate `t₀ a`, the total energies of the limits of the root components on the level of
`a` at `(s₀ a, t)`, with their descendants, add up to at least `ħ`. -/
theorem le_sum_totalEnergy (h : SphereComponentLimits e δ y c τ) (hy : ∀ ν, (y ν).IsStable)
    {ħ : ℝ} (hħ : σ.IsSphereEnergyQuantum ħ) {a : Fin h.k} (ha : h.p a = none) {t : ℝ}
    (ht : (t : AddCircle (1 : ℝ)) = h.t₀ a) :
    ħ ≤ ∑ a' with h.p a' = none ∧ h.i a' = h.i a ∧ h.s₀ a' = h.s₀ a ∧ h.t₀ a' = t,
      ∑ d with IsAncestor h.p a' d, (h.L d).totalEnergy := by
  obtain ⟨w, haw, hw⟩ := exists_isAncestor_forall_parent_ne h.wellFounded_p a
  refine ge_of_tendsto' (h.tendsto_sum (h.i a) (h.s₀ a, t)) fun ν ↦ ?_
  have hnn (d : Fin h.k) : 0 ≤ (y ν).sphereEnergy (h.f ν d).property :=
    (y ν).sphereEnergy_nonneg _
  -- The leaf `w` below `a` numbers a leaf of `y ν`, which is not trivial.
  have htriv : ¬ (y ν).IsTrivialComponent (h.f ν w) := fun htw ↦ absurd
    (((hy ν).two_lt_degree _ (h.f ν w).property htw).trans_le
      ((y ν).domain.degree_le_one_of_forall_parent_ne (h.parent_ne_of_forall_p_ne hw ν)))
    (by decide)
  calc ħ ≤ (y ν).sphereEnergy (h.f ν w).property :=
        (y ν).le_sphereEnergy_of_not_isTrivialComponent hħ _ htriv
    _ ≤ ∑ d with IsAncestor h.p a d, (y ν).sphereEnergy (h.f ν d).property :=
        Finset.single_le_sum (fun d _ ↦ hnn d) (by simpa using haw)
    _ ≤ _ := Finset.single_le_sum (f := fun a' ↦ ∑ d with IsAncestor h.p a' d,
          (y ν).sphereEnergy (h.f ν d).property) (fun _ _ ↦ Finset.sum_nonneg fun d _ ↦ hnn d)
        (by simpa using ⟨ha, ht.symm⟩)

end Trajectory.SphereComponentLimits

namespace BubblingLimit.ChainLimit

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {E₀ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {L : ℕ} {hL : ∀ ν, (y ν).domain.length = L}
  {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ} {B : BubblingLimit σ γx γy β}

/-- **On stable trajectories, every root sphere component is attached at a point of attachment
of the limit.** Let `ω` be closed, and let `h` exhibit the bubbling limit `B` as the limit of
stable trajectories `y ν` along a chain of levels. Then for every root `a` of the forest of the
limits of the sphere components, its limit point `(s₀ a, t₀ a)` is a point of attachment of the
level `i a` of `B`. -/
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
