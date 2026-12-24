/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.TrivialComponent
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.Combinatorics.Graph.Serre.Tree
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds

/-!
# The number of sphere components of a stable Floer trajectory of bounded energy

For a family `σ` of Floer data over the `n`-simplex, on a closed manifold with a closed `ω`, and a
bound `E₀`, the stable Floer trajectories of type `(σ, γx, γy, β)` and energy at most `E₀`, for
any `γx`, `γy` and `β`, have a bounded number of components that are not cylinders.

The count has two halves.

* **Energy.** A sphere component that is not trivial (`PreTrajectory.IsTrivialComponent`), that
  is, on which `u` is not constant, has energy at least the quantum `ħ` of
  `SymplecticGeometry.Floer.JHSimplex.exists_pos_forall_le_energy`, and the energies of the sphere
  components add up to at most the energy of the trajectory. So at most `E₀ / ħ` sphere components
  are not trivial (`SymplecticGeometry.Floer.Trajectory.natCard_mul_le_energy`).
* **Stability.** The cylinders form a convex set of the dual tree of the domain, so the darts that
  issue from the sphere components number at most twice the sphere components
  (`TauCeti.SerreGraph.IsTree.card_src_notMem_le`). The special points of a sphere component are
  its node points (`SymplecticGeometry.Floer.TrajectoryDomain.encard_specialPoints_le`), so a
  trivial one, which has at least three special points on a stable trajectory
  (`SymplecticGeometry.Floer.Trajectory.IsStable.two_lt_encard_specialPoints`), has at least three
  darts, and every sphere component has at least one. Hence there are at most twice as many sphere
  components as non-trivial ones
  (`SymplecticGeometry.Floer.Trajectory.IsStable.natCard_notMem_range_cylinders_le`).

Without stability there is no such bound, since trivial sphere components with two special points
can be inserted at will.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_natCard_notMem_range_cylinders_le`: the number of
  components that are not cylinders of a stable trajectory of type `(σ, γx, γy, β)` and energy at
  most `E₀` is bounded in terms of `σ` and `E₀` alone.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, for stable maps and the count of the components of a stable map of bounded energy.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-- **The special points of a sphere component are node points.** On a component `v` of a
trajectory domain that is not a cylinder, there are at most as many special points as branches
whose flag point lies on `v`, that is, as darts of the dual tree issuing from `v`: the marks lie on
cylinders. -/
theorem encard_specialPoints_le {v : D.V} (hv : v ∉ range D.cylinders) :
    (D.marking.specialPoints v).encard ≤
      {e : D.Flag × Bool | (flagPoint D.data e).1 = v}.encard := by
  refine (encard_le_encard fun z hz ↦ ?_).trans
    (encard_image_le (fun e ↦ (flagPoint D.data e).2) _)
  obtain ⟨p, hp, rfl⟩ := (Marking.mem_specialPoints_iff_exists_specialPoint _).1 hz
  rcases p with e | l
  · exact ⟨e, by simpa using hp, by simp⟩
  · refine (hv ?_).elim
    rw [Marking.specialPoint_inr] at hp
    match l with
    | 0 => exact ⟨0, by rw [← hp, D.marking_point_zero]⟩
    | 1 => exact ⟨Fin.last _, by rw [← hp, D.marking_point_one]⟩

/-- The cylinders of a trajectory domain form a convex set of its dual tree. -/
theorem isConvex_range_cylinders : (serreGraph D.data).IsConvex (range D.cylinders) := by
  refine D.isTree.isAcyclic.isConvex_iff_forall_isBetween.2 ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ v hv
  rcases le_total i j with hij | hij
  · obtain ⟨k, -, -, -, hk⟩ := D.exists_cylinders_eq_of_isBetween hij hv
    exact ⟨k, hk⟩
  · obtain ⟨k, -, -, -, hk⟩ := D.exists_cylinders_eq_of_isBetween hij hv.symm
    exact ⟨k, hk⟩

end TrajectoryDomain

namespace Trajectory

open scoped Manifold TauCeti.ComplexManifold

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : Trajectory σ γx γy β)

/-- **The sphere components of a stable trajectory are at most twice the non-trivial ones.** On a
stable trajectory, the components that are not cylinders number at most twice the components that
are neither cylinders nor trivial (`PreTrajectory.IsTrivialComponent`). -/
theorem IsStable.natCard_notMem_range_cylinders_le (hx : x.IsStable) :
    Nat.card {v // v ∉ range x.domain.cylinders} ≤
      2 * Nat.card {v // v ∉ range x.domain.cylinders ∧ ¬ x.IsTrivialComponent v} := by
  classical
  set C := range x.domain.cylinders
  let deg (v : x.domain.V) : ℕ :=
    (Finset.univ.filter fun e : x.domain.Flag × Bool ↦ (flagPoint x.domain.data e).1 = v).card
  -- Every sphere component has a dart, and a trivial one has three.
  have hdeg (v : x.domain.V) (hv : v ∈ Finset.univ.filter (· ∉ C)) :
      3 ≤ deg v + 2 * if ¬ x.IsTrivialComponent v then 1 else 0 := by
    have hvC : v ∉ C := (Finset.mem_filter.1 hv).2
    split_ifs with htriv
    · have h2 := (IsStable.two_lt_encard_specialPoints x hx htriv).trans_le
        ((x.domain.toTreeCurve.specialPoints_markingSumEmpty v).symm ▸
          x.domain.encard_specialPoints_le hvC)
      rw [← Finset.coe_filter_univ, Set.encard_coe_eq_coe_finsetCard] at h2
      have : 2 < deg v := by exact_mod_cast h2
      omega
    · obtain ⟨g, hg, -⟩ := x.domain.isTree.exists_dist_tgt_add_one_eq
        (c := x.domain.cylinders 0) fun h ↦ hvC ⟨0, h.symm⟩
      have : 0 < deg v := Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩⟩
      omega
  have hsum := Finset.sum_le_sum hdeg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id, Finset.filter_filter] at hsum
  -- The darts issuing from the sphere components number at most twice the sphere components.
  have hcount : Nat.card {e : x.domain.Flag × Bool // (flagPoint x.domain.data e).1 ∉ C} ≤
      2 * Nat.card {v : x.domain.V // v ∉ C} :=
    x.domain.isTree.card_src_notMem_le x.domain.isConvex_range_cylinders ⟨_, mem_range_self 0⟩
  have hfib : (Finset.univ.filter fun e : x.domain.Flag × Bool ↦
      (flagPoint x.domain.data e).1 ∉ C).card = ∑ v ∈ Finset.univ.filter (· ∉ C), deg v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e ↦ (flagPoint x.domain.data e).1)
      (t := Finset.univ.filter (· ∉ C))
      fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩]
    refine Finset.sum_congr rfl fun v hv ↦ congrArg Finset.card (Finset.ext fun e ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.1 hv).2, h⟩⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcount ⊢
  omega

/-- **The non-trivial sphere components carry energy.** If every non-constant pseudoholomorphic
sphere for the almost complex structures of `σ` has energy at least `ħ`, then `ħ` times the number
of components of a trajectory that are neither cylinders nor trivial is at most its energy. -/
theorem natCard_mul_le_energy {ħ : ℝ}
    (hħ : ∀ (b : orderPolytope (Fin n)) (u : OnePoint ℂ → M),
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u →
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J b) u →
        (¬ ∀ z z', u z = u z') →
          ħ ≤ ω.energy (σ.J b) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (complexCurveOrientation ℂ (OnePoint ℂ)) u) :
    Nat.card {v // v ∉ range x.domain.cylinders ∧ ¬ x.IsTrivialComponent v} * ħ ≤ x.energy := by
  classical
  let g (v : x.domain.V) : ℝ := ∑ᶠ (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv
  have hg (v : x.domain.V) : 0 ≤ g v := finsum_nonneg fun hv ↦ x.sphereEnergy_nonneg hv
  let K : Finset x.domain.V :=
    Finset.univ.filter fun v ↦ v ∉ range x.domain.cylinders ∧ ¬ x.IsTrivialComponent v
  have hK (v : x.domain.V) (hv : v ∈ K) : ħ ≤ g v := by
    obtain ⟨hvC, htriv⟩ := (Finset.mem_filter.1 hv).2
    simp only [g, finsum_eq_dif, hvC, not_false_eq_true, ↓reduceDIte, sphereEnergy_def]
    rw [PreTrajectory.isTrivialComponent_iff_of_notMem_range _ hvC] at htriv
    exact hħ _ _ (x.contMDiff_sphereMap hvC) (x.isPseudoholomorphic_sphereMap hvC) htriv
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (K.card : ℝ) * ħ = ∑ _ ∈ K, ħ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ K, g v := Finset.sum_le_sum hK
    _ ≤ ∑ v, g v := Finset.sum_le_univ_sum_of_nonneg hg
    _ ≤ x.energy := by
      rw [energy_def, ← finsum_eq_sum_of_fintype]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ x.cylinderEnergy_nonneg i)

/-- **A bound on the number of sphere components of stable trajectories of bounded energy.** Let
`ω` be a closed two-form on a compact boundaryless Hausdorff manifold `M`, `σ` a family of Floer
data over the `n`-simplex, and `E₀` a real number. Some `N` bounds the number of components that
are not cylinders of every stable trajectory of type `(σ, γx, γy, β)` whose energy is `≤ E₀`, for
any `γx`, `γy` and `β`. -/
theorem exists_natCard_notMem_range_cylinders_le [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hω : ω.IsClosed) (σ : JHSimplex ω n) (E₀ : ℝ) :
    ∃ N : ℕ, ∀ {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
      {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
      {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
      (x : Trajectory σ γx γy β), x.IsStable → x.energy ≤ E₀ →
        Nat.card {v // v ∉ range x.domain.cylinders} ≤ N := by
  obtain ⟨ħ, hħ, hq⟩ := σ.exists_pos_forall_le_energy hω
  refine ⟨2 * ⌊E₀ / ħ⌋₊, fun x hx hE ↦ (hx.natCard_notMem_range_cylinders_le x).trans ?_⟩
  refine Nat.mul_le_mul_left 2 (Nat.le_floor ?_)
  rw [le_div_iff₀ hħ]
  exact (x.natCard_mul_le_energy hq).trans hE

end Trajectory

end SymplecticGeometry.Floer

end
