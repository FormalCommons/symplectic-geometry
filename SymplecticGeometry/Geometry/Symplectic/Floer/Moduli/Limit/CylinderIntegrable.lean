/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndEnergy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnds

/-!
# The energy density of a cylinder of a trajectory is integrable

Let `x` be a Floer trajectory over a family `σ` of Floer data on the simplex, on a closed manifold
`M` with a closed two-form `ω`. For every cylinder `i` of `x`, the Floer energy density of its map
`x.cylinderMap i`, for the Hamiltonian along its flow line, is integrable on the strip
`ℝ × [0, 1]` (`SymplecticGeometry.Floer.Trajectory.integrableOn_floerEnergyDensity_cylinderMap`).
So the energy `SymplecticGeometry.Floer.Trajectory.cylinderEnergy` of the cylinder is the integral
of an integrable function, the hypothesis `hE` of the energy identity
`DiscCappedOrbit.integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist`.

**The proof.** Near each end of the cylinder, the map is a Floer half-cylinder for the data of a
vertex of the simplex, and its loops converge to the orbit of that vertex
(`Limit/TrajectoryEnds.lean`). The data of a vertex are smooth and `M` is compact, so the end
theorems `SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc` and
`SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Iic_prod_Icc` (`Limit/EndEnergy.lean`)
give integrability on the half-strips `[a, ∞) × [0, 1]` for large `a` and `(-∞, b] × [0, 1]`
for small `b`
(`SymplecticGeometry.Floer.Trajectory.eventually_integrableOn_floerEnergyDensity_Ici_prod_Icc`,
`SymplecticGeometry.Floer.Trajectory.eventually_integrableOn_floerEnergyDensity_Iic_prod_Icc`).
On the compact rectangle `[b, a] × [0, 1]`, the density is continuous, by Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.continuous_floerEnergyDensity_zero_left`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry.Floer

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : Trajectory σ p q)

/-- **Finite energy at the positive end of a cylinder.** On a closed manifold with a closed
two-form `ω`, the Floer energy density of the map of the cylinder `i` of a trajectory is
integrable on the half-strip `[s₀, ∞) × [0, 1]` for every large enough `s₀`. -/
theorem eventually_integrableOn_floerEnergyDensity_Ici_prod_Icc (hω : ω.IsClosed)
    (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s₀ in atTop, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (x.cylinderMap i)) (Ici s₀ ×ˢ Icc 0 1) := by
  set v := (x.orbit i.succ).1
  have hσ : ω.IsSymplectic := ⟨hω, (σ.tames (simplexVertexPt n 0)).isNondegenerate⟩
  have hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (-σ.vertexH v)) :=
    (σ.contMDiff_uncurry_vertexH v).neg
  have hX := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 2) (by simp)
    (hH.of_le (by simp))
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((x.eventually_isComplexLinearMap_perturbedMFDeriv_atTop
    i).and (x.eventually_floerEnergyDensity_eq_atTop i))
  filter_upwards [eventually_ge_atTop a] with s₀ hs₀
  refine (integrableOn_floerEnergyDensity_Ici_prod_Icc hσ (H := -σ.vertexH v)
    (fun t ↦ by rw [Pi.neg_apply, Pi.neg_apply, JHSimplex.vertexH_def, σ.periodic])
    (fun t ↦ hH.comp (contMDiff_const.prodMk contMDiff_id) |>.of_le (by simp))
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hX.of_le one_le_two))
    hX (J := fun _ ↦ (σ.vertexJ v).almostComplexStructureAt)
    (fun y ↦ (Floer.contDiffOn_almostComplexInChartAt_const (σ.vertexJ v) y (n := 0)
      ).continuousOn.mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ ↦ hσ.isNondegenerate.tames_iff.1 (by rw [JHSimplex.vertexJ_def]; exact σ.tames _))
    ((x.contMDiff_cylinderMap i).of_le (by simp)) (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
    (fun s hs t _ ↦ (ha s (hs₀.trans hs)).1 t) (x.orbit i.succ).2.1
    (x.tendsto_cylinderLoops_atTop i)).congr_fun
    (fun z hz ↦ ((ha z.1 (hs₀.trans hz.1)).2 z.2).symm)
    (measurableSet_Ici.prod measurableSet_Icc)

/-- **Finite energy at the negative end of a cylinder.** On a closed manifold with a closed
two-form `ω`, the Floer energy density of the map of the cylinder `i` of a trajectory is
integrable on the half-strip `(-∞, s₀] × [0, 1]` for every small enough `s₀`. -/
theorem eventually_integrableOn_floerEnergyDensity_Iic_prod_Icc (hω : ω.IsClosed)
    (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s₀ in atBot, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (x.cylinderMap i)) (Iic s₀ ×ˢ Icc 0 1) := by
  set v := (x.orbit i.castSucc).1
  have hσ : ω.IsSymplectic := ⟨hω, (σ.tames (simplexVertexPt n 0)).isNondegenerate⟩
  have hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (-σ.vertexH v)) :=
    (σ.contMDiff_uncurry_vertexH v).neg
  have hX := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 2) (by simp)
    (hH.of_le (by simp))
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((x.eventually_isComplexLinearMap_perturbedMFDeriv_atBot
    i).and (x.eventually_floerEnergyDensity_eq_atBot i))
  filter_upwards [eventually_le_atBot a] with s₀ hs₀
  refine (integrableOn_floerEnergyDensity_Iic_prod_Icc hσ (H := -σ.vertexH v)
    (fun t ↦ by rw [Pi.neg_apply, Pi.neg_apply, JHSimplex.vertexH_def, σ.periodic])
    (fun t ↦ hH.comp (contMDiff_const.prodMk contMDiff_id) |>.of_le (by simp))
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hX.of_le one_le_two))
    hX (J := fun _ ↦ (σ.vertexJ v).almostComplexStructureAt)
    (fun y ↦ (Floer.contDiffOn_almostComplexInChartAt_const (σ.vertexJ v) y (n := 0)
      ).continuousOn.mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ ↦ hσ.isNondegenerate.tames_iff.1 (by rw [JHSimplex.vertexJ_def]; exact σ.tames _))
    ((x.contMDiff_cylinderMap i).of_le (by simp)) (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
    (fun s hs t _ ↦ (ha s (hs.trans hs₀)).1 t) (x.orbit i.castSucc).2.1
    (x.tendsto_cylinderLoops_atBot i)).congr_fun
    (fun z hz ↦ ((ha z.1 (hz.1.trans hs₀)).2 z.2).symm)
    (measurableSet_Iic.prod measurableSet_Icc)

/-- **The energy density of a cylinder of a trajectory is integrable.** On a closed manifold with a
closed two-form `ω`, the Floer energy density of the map of every cylinder `i` of a trajectory,
for the Hamiltonian along its flow line, is integrable on the strip `ℝ × [0, 1]`. Hence the
energy `x.cylinderEnergy i` is the integral of an integrable function. -/
theorem integrableOn_floerEnergyDensity_cylinderMap (hω : ω.IsClosed)
    (i : Fin (x.domain.length + 1)) :
    IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (x.cylinderMap i)) (univ ×ˢ Icc 0 1) := by
  obtain ⟨b, hb⟩ := (x.eventually_integrableOn_floerEnergyDensity_Iic_prod_Icc hω i).exists
  obtain ⟨a, ha⟩ := (x.eventually_integrableOn_floerEnergyDensity_Ici_prod_Icc hω i).exists
  have hmid : IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (x.cylinderMap i)) (Icc b a ×ˢ Icc 0 1) :=
    ((σ.tames (simplexVertexPt n 0)).isNondegenerate.continuous_floerEnergyDensity_zero_left
      ((σ.contMDiff_flowLineHamiltonian _).of_le (by simp))
      ((x.contMDiff_cylinderMap i).of_le (by simp))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  refine ((hb.union hmid).union ha).mono_set fun z hz ↦ ?_
  rcases le_total z.1 b with h | h
  · exact Or.inl (Or.inl ⟨h, hz.2⟩)
  rcases le_total z.1 a with h' | h'
  · exact Or.inl (Or.inr ⟨⟨h, h'⟩, hz.2⟩)
  · exact Or.inr ⟨h', hz.2⟩

end Trajectory

end SymplecticGeometry.Floer

end
