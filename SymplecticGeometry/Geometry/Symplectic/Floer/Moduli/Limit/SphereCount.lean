/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.TrivialComponent
import Mathlib.Algebra.BigOperators.Ring.Nat
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Degree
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
  `SymplecticGeometry.Floer.JHSimplex.exists_pos_forall_le_energy`
  (`SymplecticGeometry.Floer.Trajectory.le_sphereEnergy_of_not_isTrivialComponent`), and the
  energies of the sphere components add up to at most the energy of the trajectory
  (`SymplecticGeometry.Floer.Trajectory.sum_sphereEnergy_le_energy`). So at most `E₀ / ħ` sphere
  components are not trivial (`SymplecticGeometry.Floer.Trajectory.natCard_mul_le_energy`).
* **Stability.** The cylinders form a convex set of the dual tree of the domain
  (`SymplecticGeometry.Floer.TrajectoryDomain.isConvex_range_cylinders`), so the darts that issue
  from the sphere components number at most twice the sphere components
  (`TauCeti.SerreGraph.IsTree.card_src_notMem_le`). A sphere component has no more special points
  than its degree in the dual tree
  (`SymplecticGeometry.Floer.TrajectoryDomain.encard_specialPoints_le_degree`), so a trivial one,
  which has at least three special points on a stable trajectory
  (`SymplecticGeometry.Floer.Trajectory.IsStable.two_lt_encard_specialPoints`), has degree at least
  three (`SymplecticGeometry.Floer.Trajectory.IsStable.two_lt_degree`), and every sphere
  component has degree at least one, the tree being connected
  (`TauCeti.SerreGraph.Preconnected.degree_ne_zero`). Since the darts issuing from the sphere
  components number the sum of their degrees (`TauCeti.SerreGraph.degree_eq_natCard` with
  Mathlib's `Finset.card_preimage_eq_sum_card_image_eq`), there are at
  most twice as many sphere components as non-trivial ones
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

/-- **A trivial sphere component of a stable trajectory has degree at least three.** On a stable
trajectory, a trivial component (`PreTrajectory.IsTrivialComponent`) that is not a cylinder has
degree greater than `2` in the dual tree of the domain, since it has more than two special points
and no more special points than its degree. -/
theorem IsStable.two_lt_degree (hx : x.IsStable) {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) (h : x.IsTrivialComponent v) :
    2 < (serreGraph x.domain.data).degree v :=
  (IsStable.two_lt_encard_specialPoints x hx h).trans_le
    ((x.domain.toTreeCurve.specialPoints_markingSumEmpty v).symm ▸
      x.domain.encard_specialPoints_le_degree hv)

/-- **A non-trivial sphere component carries the energy quantum.** If every non-constant
pseudoholomorphic sphere for the almost complex structures of `σ` has energy at least `ħ`, then
every component of a trajectory that is neither a cylinder nor trivial has energy at least `ħ`. -/
theorem le_sphereEnergy_of_not_isTrivialComponent {ħ : ℝ}
    (hħ : ∀ (b : orderPolytope (Fin n)) (u : OnePoint ℂ → M),
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u →
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J b) u →
        (¬ ∀ z z', u z = u z') →
          ħ ≤ ω.energy (σ.J b) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (complexCurveOrientation ℂ (OnePoint ℂ)) u)
    {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) (h : ¬ x.IsTrivialComponent v) :
    ħ ≤ x.sphereEnergy hv := by
  rw [PreTrajectory.isTrivialComponent_iff_of_notMem_range _ hv] at h
  rw [sphereEnergy_def]
  exact hħ _ _ (x.contMDiff_sphereMap hv) (x.isPseudoholomorphic_sphereMap hv) h

/-- **The sphere components of a stable trajectory are at most twice the non-trivial ones.** On a
stable trajectory, the components that are not cylinders number at most twice the components that
are neither cylinders nor trivial (`PreTrajectory.IsTrivialComponent`). -/
theorem IsStable.natCard_notMem_range_cylinders_le (hx : x.IsStable) :
    Nat.card {v // v ∉ range x.domain.cylinders} ≤
      2 * Nat.card {v // v ∉ range x.domain.cylinders ∧ ¬ x.IsTrivialComponent v} := by
  classical
  set C := range x.domain.cylinders
  set Γ := serreGraph x.domain.data
  -- Every sphere component has a dart, and a trivial one has three.
  have hdeg (v : x.domain.V) (hv : v ∈ Finset.univ.filter (· ∉ C)) :
      3 ≤ Nat.card {e // Γ.src e = v} + 2 * if ¬ x.IsTrivialComponent v then 1 else 0 := by
    have hvC : v ∉ C := (Finset.mem_filter.1 hv).2
    split_ifs with htriv
    · have h2 := hx.two_lt_degree x hvC htriv
      rw [SerreGraph.degree_eq_natCard (Γ := Γ) v] at h2
      have : 2 < Nat.card {e // Γ.src e = v} := by exact_mod_cast h2
      omega
    · have h1 := ((SerreGraph.connected_iff _).1 x.domain.isTree.connected).2.degree_ne_zero
        (b := x.domain.cylinders 0) fun h ↦ hvC ⟨0, h⟩
      rw [SerreGraph.degree_eq_natCard (Γ := Γ) v] at h1
      have : Nat.card {e // Γ.src e = v} ≠ 0 := by exact_mod_cast h1
      omega
  have hsum := Finset.sum_le_sum hdeg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id, Finset.filter_filter] at hsum
  -- The darts issuing from the sphere components number at most twice the sphere components.
  have hcount : Nat.card {e // Γ.src e ∉ C} ≤ 2 * Nat.card {v : x.domain.V // v ∉ C} :=
    x.domain.isTree.card_src_notMem_le x.domain.isConvex_range_cylinders
  -- They are counted by the degrees of the sphere components. The vertices of `Γ` are the
  -- components `x.domain.V`, where the `Fintype` instance lives, so the type is given.
  have hfib : Nat.card {e // Γ.src e ∉ C} =
      ∑ v ∈ Finset.univ.filter (· ∉ C), Nat.card {e // Γ.src e = v} :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun e ↦
      (Finset.mem_filter_univ (α := x.domain.V) (Γ.src e)).symm)).trans
      (Finset.card_preimage_eq_sum_card_image_eq (f := Γ.src)
        (s := Finset.univ.filter (α := x.domain.V) (· ∉ C)) fun _ _ ↦ Set.toFinite _)
  rw [hfib] at hcount
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcount hsum ⊢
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
    simp only [g, finsum_eq_dif, hvC, not_false_eq_true, ↓reduceDIte]
    exact x.le_sphereEnergy_of_not_isTrivialComponent hħ hvC htriv
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (K.card : ℝ) * ħ = ∑ _ ∈ K, ħ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ K, g v := Finset.sum_le_sum hK
    _ ≤ ∑ v, g v := Finset.sum_le_univ_sum_of_nonneg hg
    _ ≤ x.energy := x.sum_sphereEnergy_le_energy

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
