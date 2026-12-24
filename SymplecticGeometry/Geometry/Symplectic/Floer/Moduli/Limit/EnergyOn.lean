/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderIntegrable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.TrivialComponent
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# The energy of a Floer trajectory over a region of its cylinders

For a Floer trajectory `x` and, for each cylinder `j`, a set `S j` of values of the coordinate
`s`, the energy `SymplecticGeometry.Floer.Trajectory.energyOn x S` of `x` over `S` is the sum of

* for each cylinder `j`, the integral over `S j × [0, 1]` of the Floer energy density of its map,
  the integrand of `SymplecticGeometry.Floer.Trajectory.cylinderEnergy`;
* the energies `SymplecticGeometry.Floer.Trajectory.sphereEnergy` of the components that are not
  cylinders and whose point of attachment, on the cylinder `j` to which they are attached, has its
  coordinate `s` in `S j`.

So a sphere component counts toward the region of the cylinders where it is attached. Over the
whole of every cylinder this is the energy of the trajectory. It is nonnegative; on a closed
manifold with a closed `ω`, where the energy densities are integrable
(`SymplecticGeometry.Floer.Trajectory.integrableOn_floerEnergyDensity_cylinderMap`), it is
monotone in `S`, at most the energy of the trajectory, and additive over disjoint regions.

**The quantum of a sphere component.** On a stable trajectory, if every nonconstant
pseudoholomorphic sphere for the structures of `σ` has energy at least `ħ`, then the energy over
`S` is at least `ħ` as soon as some sphere component is attached at a point of `S`. Below that
component in the forest of sphere components
(`SymplecticGeometry.Floer.TrajectoryDomain.parent`) lies a leaf, a component that is no
component's parent (`TauCeti.exists_isAncestor_forall_parent_ne`).
It is attached to the same cylinder at the same point, so it is counted. Its degree in the dual
tree is at most one
(`SymplecticGeometry.Floer.TrajectoryDomain.degree_le_one_of_forall_parent_ne`), hence so is its
number of special points
(`SymplecticGeometry.Floer.TrajectoryDomain.encard_specialPoints_le_degree`),
and it is not trivial on a stable trajectory
(`SymplecticGeometry.Floer.Trajectory.IsStable.two_lt_encard_specialPoints`). Its energy is
therefore at least `ħ`, as in `SymplecticGeometry.Floer.Trajectory.natCard_mul_le_energy`. With
the quantum of `SymplecticGeometry.Floer.JHSimplex.exists_pos_forall_le_energy`, this gives a
single `ħ > 0` for all stable trajectories of `σ`.

## Main definitions

* `SymplecticGeometry.Floer.Trajectory.energyOn`: the energy of a trajectory over a region of its
  cylinders, with the sphere components attached there.

## Main results

* `SymplecticGeometry.Floer.Trajectory.energyOn_univ`: over all of every cylinder, it is the
  energy of the trajectory.
* `SymplecticGeometry.Floer.Trajectory.energyOn_nonneg`,
  `SymplecticGeometry.Floer.Trajectory.energyOn_mono`,
  `SymplecticGeometry.Floer.Trajectory.energyOn_le_energy` and
  `SymplecticGeometry.Floer.Trajectory.energyOn_union`: it is nonnegative and, on a closed
  manifold with a closed `ω`, monotone, at most the energy, and additive over disjoint regions.
* `SymplecticGeometry.Floer.Trajectory.IsStable.le_energyOn`: on a stable trajectory, the energy
  over a region where a sphere component is attached is at least the energy quantum of spheres.
* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_le_energyOn`: a single quantum `ħ > 0`
  for all stable trajectories of a family of Floer data.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, for stable maps and the energy quantum of their sphere components.
-/

public noncomputable section

open MeasureTheory Set TauCeti NodalGluing SymplecticGeometry.StableCurve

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

/-- **The energy of a trajectory over a region of its cylinders.** For a set `S j` of values of
`s` on each cylinder `j`, the sum of the integrals over `S j × [0, 1]` of the Floer energy
densities of the cylinders (the integrands of `cylinderEnergy`) and of the energies
`sphereEnergy` of the components that are not cylinders whose point of attachment has its
coordinate `s` in `S` of the cylinder to which they are attached. The integrals are Bochner
integrals, so they are `0` where the density is not integrable. -/
def energyOn (S : Fin (x.domain.length + 1) → Set ℝ) : ℝ :=
  ∑ j, (∫ z in S j ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (x.flowLine j)) (x.cylinderMap j) z) +
    ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders)
      (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
        S (x.domain.attachedIndex v)), x.sphereEnergy hv

theorem energyOn_def (S : Fin (x.domain.length + 1) → Set ℝ) :
    x.energyOn S = ∑ j, (∫ z in S j ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine j)) (x.cylinderMap j) z) +
      ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders)
        (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
          S (x.domain.attachedIndex v)), x.sphereEnergy hv :=
  (rfl)

/-- **Over all of every cylinder, the energy is that of the trajectory.** -/
@[simp]
theorem energyOn_univ : x.energyOn (fun _ ↦ univ) = x.energy := by
  simp only [energyOn_def, energy_def, cylinderEnergy_def, mem_univ, finsum_true]

/-- The energy of a trajectory over a region of its cylinders is nonnegative. -/
theorem energyOn_nonneg (S : Fin (x.domain.length + 1) → Set ℝ) : 0 ≤ x.energyOn S := by
  rw [energyOn_def]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ setIntegral_nonneg_of_ae_restrict
      (.of_forall (x.floerEnergyDensity_cylinderMap_nonneg j)))
    (finsum_nonneg fun v ↦ finsum_nonneg fun hv ↦ finsum_nonneg fun _ ↦ x.sphereEnergy_nonneg hv)

/-- **A sphere component counts toward a region where it is attached.** The energy of a sphere
component attached at a point of `S` is at most the energy of the trajectory over `S`. -/
theorem sphereEnergy_le_energyOn {S : Fin (x.domain.length + 1) → Set ℝ} {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders)
    (hS : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
      S (x.domain.attachedIndex v)) :
    x.sphereEnergy hv ≤ x.energyOn S := by
  classical
  have hnn (v' : x.domain.V) : 0 ≤ ∑ᶠ (hv' : v' ∉ range x.domain.cylinders)
      (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v')).1 ∈
        S (x.domain.attachedIndex v')), x.sphereEnergy hv' :=
    finsum_nonneg fun hv' ↦ finsum_nonneg fun _ ↦ x.sphereEnergy_nonneg hv'
  rw [energyOn_def, finsum_eq_sum_of_fintype]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ ↦ setIntegral_nonneg_of_ae_restrict
    (.of_forall (x.floerEnergyDensity_cylinderMap_nonneg j))) ?_
  calc x.sphereEnergy hv = ∑ᶠ (hv' : v ∉ range x.domain.cylinders)
        (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
          S (x.domain.attachedIndex v)), x.sphereEnergy hv' := by
        simp only [finsum_eq_dif, hv, hS, not_false_eq_true, ↓reduceDIte]
    _ ≤ _ := Finset.single_le_sum (fun v' _ ↦ hnn v') (Finset.mem_univ v)

section Closed

variable [I.Boundaryless] [CompactSpace M] [T2Space M] (hω : ω.IsClosed)

include hω in
/-- **The energy over a region is monotone in the region.** On a closed manifold with a closed
two-form `ω`, if `S j ⊆ S' j` for every cylinder `j`, the energy of a trajectory over `S` is at
most its energy over `S'`. -/
theorem energyOn_mono {S S' : Fin (x.domain.length + 1) → Set ℝ} (h : ∀ j, S j ⊆ S' j) :
    x.energyOn S ≤ x.energyOn S' := by
  classical
  rw [energyOn_def, energyOn_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun v _ ↦ ?_)
  · exact setIntegral_mono_set ((x.integrableOn_floerEnergyDensity_cylinderMap hω j).mono_set
        (prod_mono (subset_univ _) subset_rfl))
      (.of_forall (x.floerEnergyDensity_cylinderMap_nonneg j))
      (prod_mono (h j) subset_rfl).eventuallySubset
  · by_cases hv : v ∈ range x.domain.cylinders
    · simp only [finsum_eq_dif, hv, not_true_eq_false, ↓reduceDIte, le_refl]
    simp only [finsum_eq_dif, hv, not_false_eq_true, ↓reduceDIte]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (h _ h₁) h₂
    · exact x.sphereEnergy_nonneg hv
    · exact le_rfl

include hω in
/-- **The energy over a region is at most the energy of the trajectory**, on a closed manifold
with a closed two-form `ω`. -/
theorem energyOn_le_energy (S : Fin (x.domain.length + 1) → Set ℝ) : x.energyOn S ≤ x.energy :=
  (x.energyOn_mono hω fun _ ↦ subset_univ _).trans_eq x.energyOn_univ

include hω in
/-- **The energy is additive over disjoint regions.** On a closed manifold with a closed two-form
`ω`, if `S j` and `S' j` are disjoint for every cylinder `j` and every `S' j` is measurable, the
energy of a trajectory over the union `S j ∪ S' j` is the sum of its energies over `S` and
`S'`. -/
theorem energyOn_union {S S' : Fin (x.domain.length + 1) → Set ℝ}
    (hd : ∀ j, Disjoint (S j) (S' j)) (hm : ∀ j, MeasurableSet (S' j)) :
    x.energyOn (fun j ↦ S j ∪ S' j) = x.energyOn S + x.energyOn S' := by
  have hint (j : Fin (x.domain.length + 1)) (T : Set ℝ) :
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine j))
        (x.cylinderMap j)) (T ×ˢ Icc 0 1) :=
    (x.integrableOn_floerEnergyDensity_cylinderMap hω j).mono_set
      (prod_mono (subset_univ _) subset_rfl)
  have hcyl (j : Fin (x.domain.length + 1)) :
      ∫ z in (S j ∪ S' j) ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine j)) (x.cylinderMap j) z =
        (∫ z in S j ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine j)) (x.cylinderMap j) z) +
        ∫ z in S' j ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine j)) (x.cylinderMap j) z := by
    rw [union_prod]
    exact setIntegral_union ((hd j).set_prod_left _ _) ((hm j).prod measurableSet_Icc)
      (hint j _) (hint j _)
  have hsph (v : x.domain.V) :
      ∑ᶠ (hv : v ∉ range x.domain.cylinders)
        (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
          S (x.domain.attachedIndex v) ∪ S' (x.domain.attachedIndex v)), x.sphereEnergy hv =
        (∑ᶠ (hv : v ∉ range x.domain.cylinders)
          (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
            S (x.domain.attachedIndex v)), x.sphereEnergy hv) +
        ∑ᶠ (hv : v ∉ range x.domain.cylinders)
          (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
            S' (x.domain.attachedIndex v)), x.sphereEnergy hv := by
    classical
    by_cases hv : v ∈ range x.domain.cylinders
    · simp only [finsum_eq_dif, hv, not_true_eq_false, ↓reduceDIte, add_zero]
    simp only [finsum_eq_dif, hv, not_false_eq_true, ↓reduceDIte]
    by_cases h₁ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
      S (x.domain.attachedIndex v)
    · have h₂ := (hd _).notMem_of_mem_left h₁
      simp [h₁, h₂]
    · simp [h₁]
  rw [energyOn_def, energyOn_def, energyOn_def, Finset.sum_congr rfl fun j _ ↦ hcyl j,
    Finset.sum_add_distrib, finsum_congr hsph, finsum_add_distrib (toFinite _) (toFinite _)]
  ring

end Closed

/-! ### The energy quantum of a sphere component -/

/-- **A region where a sphere component is attached carries the energy quantum.** Let `x` be a
stable trajectory, and suppose that every nonconstant pseudoholomorphic sphere for the almost
complex structures of `σ` has energy at least `ħ`. If a component `v` that is not a cylinder is
attached at a point whose coordinate `s` lies in `S` of its attached cylinder, then the energy of
`x` over `S` is at least `ħ`: a leaf of the forest of sphere components below `v` is attached at
the same point, and it is not trivial. -/
theorem IsStable.le_energyOn (hx : x.IsStable) {ħ : ℝ}
    (hħ : ∀ (b : orderPolytope (Fin n)) (u : OnePoint ℂ → M),
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u →
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J b) u →
        (¬ ∀ z z', u z = u z') →
          ħ ≤ ω.energy (σ.J b) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (complexCurveOrientation ℂ (OnePoint ℂ)) u)
    {S : Fin (x.domain.length + 1) → Set ℝ} {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (hS : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
      S (x.domain.attachedIndex v)) :
    ħ ≤ x.energyOn S := by
  obtain ⟨w, hvw, hw⟩ :=
    TauCeti.exists_isAncestor_forall_parent_ne x.domain.wellFounded_parent ⟨v, hv⟩
  have hwS : (OnePoint.cylinderCoord (x.domain.attachmentPoint w)).1 ∈
      S (x.domain.attachedIndex w) := by
    rw [← x.domain.attachedIndex_of_isAncestor hvw, ← x.domain.attachmentPoint_of_isAncestor hvw]
    exact hS
  -- The leaf `w` has at most one special point, so it is not trivial on a stable trajectory.
  have htriv : ¬ x.IsTrivialComponent w := fun h ↦ by
    have h2 := (IsStable.two_lt_encard_specialPoints x hx h).trans_le
      ((x.domain.toTreeCurve.specialPoints_markingSumEmpty w).symm ▸
        x.domain.encard_specialPoints_le_degree w.property)
    exact absurd ((h2.trans_le (x.domain.degree_le_one_of_forall_parent_ne hw))) (by decide)
  rw [PreTrajectory.isTrivialComponent_iff_of_notMem_range _ w.property] at htriv
  refine le_trans ?_ (x.sphereEnergy_le_energyOn w.property hwS)
  rw [sphereEnergy_def]
  exact hħ _ _ (x.contMDiff_sphereMap w.property) (x.isPseudoholomorphic_sphereMap w.property)
    htriv

/-- **A uniform energy quantum for the regions where sphere components are attached.** Let `ω`
be a closed two-form on a compact boundaryless Hausdorff manifold `M`, and `σ` a family of Floer
data over the `n`-simplex. There is `ħ > 0` such that for every stable trajectory `x` of type
`(σ, γx, γy, β)`, for any `γx`, `γy` and `β`, and every `S`, if a component that is not a cylinder
is attached at a point whose coordinate `s` lies in `S` of its attached cylinder, then the energy
of `x` over `S` is at least `ħ`. -/
theorem exists_pos_forall_le_energyOn [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hω : ω.IsClosed) (σ : JHSimplex ω n) :
    ∃ ħ > 0, ∀ {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
      {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
      {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
      (x : Trajectory σ γx γy β), x.IsStable → ∀ (S : Fin (x.domain.length + 1) → Set ℝ)
        {v : x.domain.V} (_ : v ∉ range x.domain.cylinders),
        (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈ S (x.domain.attachedIndex v) →
          ħ ≤ x.energyOn S := by
  obtain ⟨ħ, hħ, hq⟩ := σ.exists_pos_forall_le_energy hω
  exact ⟨ħ, hħ, fun x hx _ _ hv hS ↦ hx.le_energyOn x hq hv hS⟩

end Trajectory

end SymplecticGeometry.Floer

end
