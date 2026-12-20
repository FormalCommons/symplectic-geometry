/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Symplectic.Floer.Tameness
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndConvergence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndEnergy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnds

/-!
# `C¹` convergence at the ends of the cylinders of a Floer trajectory

Let `x` be a Floer trajectory over a family `σ` of Floer data on the simplex, on a closed manifold
`M` with a symplectic form `ω`, and `i` one of its cylinders, with map `u = x.cylinderMap i`. This
file shows that the loops `u (s, ·)` converge in `C¹`, in the extended charts at the points of the
limit orbit, to the loop of the orbit at the positive end of the cylinder as `s → ∞`
(`SymplecticGeometry.Floer.Trajectory.tendstoLoopC1_cylinderMap_atTop`) and to that of the orbit at
its negative end as `s → -∞`
(`SymplecticGeometry.Floer.Trajectory.tendstoLoopC1_cylinderMap_atBot`). These are the end
hypotheses `hconv₁` and `hconv₀` of the energy identity
`DiscCappedOrbit.integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist`
(in the namespace `SymplecticGeometry.Floer`).

The proof applies `SymplecticGeometry.Floer.tendstoLoopC1_of_floer_of_tendsto_atTop` (and its
counterpart at `atBot`) on a half-cylinder where `u` is a Floer half-cylinder for the data
`(σ.vertexJ v, -σ.vertexH v)` of the vertex `v` of the end (`Limit/TrajectoryEnds.lean`). Its
hypotheses are met as follows:

* the regularity of the Hamiltonian of the vertex is
  `SymplecticGeometry.Floer.JHSimplex.contMDiff_uncurry_vertexH`, and that of its Hamiltonian
  vector field in charts is Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_snd`;
* the structure `σ.vertexJ v` is smooth, so it is smooth in charts
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_const`);
* the map `e` is a Whitney embedding of `M` in a Euclidean space (Mathlib's
  `exists_embedding_euclidean_of_compact`), and the structure is uniformly tame with respect to it
  since it is tamed by `ω` and `M` is compact (Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic`);
* the energy of the end is finite by
  `SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc` (and its counterpart at
  `-∞`), which needs `ω` closed; the suspended Hamiltonian field is complete since `M` is compact.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry.Floer

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : Trajectory σ p q)

/-- **`C¹` convergence at the positive end of a cylinder of a trajectory.** On a closed manifold
with a symplectic form `ω`, the loops of the map of the cylinder `i` of a trajectory converge in
`C¹`, in the extended charts at the points of the limit, to the loop of the orbit at its positive
end, as `s → ∞`. -/
theorem tendstoLoopC1_cylinderMap_atTop [CompactSpace M] [T2Space M] [I.Boundaryless]
    (hω : ω.IsSymplectic) (i : Fin (x.domain.length + 1)) :
    TendstoLoopC1 I (x.cylinderMap i) (x.orbit i.succ).2.1.val atTop := by
  set v := (x.orbit i.succ).1
  have hn := hω.isNondegenerate
  -- The data of the vertex `v`: `-σ.vertexH v` is smooth and periodic, `σ.vertexJ v` is tame.
  have hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (-σ.vertexH v)) :=
    (σ.contMDiff_uncurry_vertexH v).neg
  have hXt : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun r : ℝ × M ↦
      (⟨r.2, ω.hamiltonianVectorField ((-σ.vertexH v) r.1) r.2⟩ : TangentBundle I M)) :=
    hn.contMDiff_hamiltonianVectorField_uncurry (by simp) (hH.of_le (by simp))
  have hper : Periodic (-σ.vertexH v) 1 := fun t ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, σ.periodic_vertexH v t]
  have hT (y : M) := hn.tames_iff.1 (σ.tames_vertexJ v) y
  -- A Whitney embedding `e`, and the constant of tameness of `σ.vertexJ v` with respect to it.
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨c, hc, hJc⟩ := hn.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt
    (σ.vertexJ v) isCompact_univ (fun y _ ↦ hT y) (he.of_le (by simp))
  -- Floer's equation for the data of `v` holds beyond `a`, and the energy there is finite.
  obtain ⟨a, ha⟩ := eventually_atTop.1 (x.eventually_isComplexLinearMap_perturbedMFDeriv_atTop i)
  have hE := integrableOn_floerEnergyDensity_Ici_prod_Icc (H := -σ.vertexH v) hω hper
    (fun t ↦ (hH.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp))
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hXt.of_le one_le_two))
    hXt (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const (σ.vertexJ v) α
      (n := 0)).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ y ↦ hT y) ((x.contMDiff_cylinderMap i).of_le (by simp))
    (fun z ↦ x.cylinderMap_add_one i z.1 z.2) (s₀ := a) (fun s hs t _ ↦ ha s hs t)
    (x.orbit i.succ).2.1 (x.tendsto_cylinderLoops_atTop i)
  exact tendstoLoopC1_of_floer_of_tendsto_atTop (a := a) hn (hH.of_le (by simp))
    hper (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_const _ α)
    (fun α ↦ hn.contDiffOn_hamiltonianVectorFieldInChartAt_snd (hH.of_le (by simp)) α)
    (he.of_le (by simp)) hemb.injective (fun y ↦ injective_mvfderiv_iff.2 (hde y)) hc
    (fun _ y w ↦ hJc y (mem_univ y) w) (x.contMDiff_cylinderMap i).contMDiffOn
    (fun s _ t ↦ x.cylinderMap_add_one i s t) (fun z hz ↦ ha z.1 (le_of_lt hz.1) z.2)
    ((hE.mono_set (prod_mono Ioi_subset_Ici_self subset_rfl)).lintegral_lt_top.ne)
    (x.tendsto_cylinderMap_atTop_nhds i)

/-- **`C¹` convergence at the negative end of a cylinder of a trajectory.** On a closed manifold
with a symplectic form `ω`, the loops of the map of the cylinder `i` of a trajectory converge in
`C¹`, in the extended charts at the points of the limit, to the loop of the orbit at its negative
end, as `s → -∞`. -/
theorem tendstoLoopC1_cylinderMap_atBot [CompactSpace M] [T2Space M] [I.Boundaryless]
    (hω : ω.IsSymplectic) (i : Fin (x.domain.length + 1)) :
    TendstoLoopC1 I (x.cylinderMap i) (x.orbit i.castSucc).2.1.val atBot := by
  set v := (x.orbit i.castSucc).1
  have hn := hω.isNondegenerate
  -- The data of the vertex `v`: `-σ.vertexH v` is smooth and periodic, `σ.vertexJ v` is tame.
  have hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (-σ.vertexH v)) :=
    (σ.contMDiff_uncurry_vertexH v).neg
  have hXt : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun r : ℝ × M ↦
      (⟨r.2, ω.hamiltonianVectorField ((-σ.vertexH v) r.1) r.2⟩ : TangentBundle I M)) :=
    hn.contMDiff_hamiltonianVectorField_uncurry (by simp) (hH.of_le (by simp))
  have hper : Periodic (-σ.vertexH v) 1 := fun t ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, σ.periodic_vertexH v t]
  have hT (y : M) := hn.tames_iff.1 (σ.tames_vertexJ v) y
  -- A Whitney embedding `e`, and the constant of tameness of `σ.vertexJ v` with respect to it.
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨c, hc, hJc⟩ := hn.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt
    (σ.vertexJ v) isCompact_univ (fun y _ ↦ hT y) (he.of_le (by simp))
  -- Floer's equation for the data of `v` holds beyond `a`, and the energy there is finite.
  obtain ⟨a, ha⟩ := eventually_atBot.1 (x.eventually_isComplexLinearMap_perturbedMFDeriv_atBot i)
  have hE := integrableOn_floerEnergyDensity_Iic_prod_Icc (H := -σ.vertexH v) hω hper
    (fun t ↦ (hH.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp))
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hXt.of_le one_le_two))
    hXt (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const (σ.vertexJ v) α
      (n := 0)).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ y ↦ hT y) ((x.contMDiff_cylinderMap i).of_le (by simp))
    (fun z ↦ x.cylinderMap_add_one i z.1 z.2) (s₀ := a) (fun s hs t _ ↦ ha s hs t)
    (x.orbit i.castSucc).2.1 (x.tendsto_cylinderLoops_atBot i)
  exact tendstoLoopC1_of_floer_of_tendsto_atBot (a := a) hn (hH.of_le (by simp))
    hper (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_const _ α)
    (fun α ↦ hn.contDiffOn_hamiltonianVectorFieldInChartAt_snd (hH.of_le (by simp)) α)
    (he.of_le (by simp)) hemb.injective (fun y ↦ injective_mvfderiv_iff.2 (hde y)) hc
    (fun _ y w ↦ hJc y (mem_univ y) w) (x.contMDiff_cylinderMap i).contMDiffOn
    (fun s _ t ↦ x.cylinderMap_add_one i s t) (fun z hz ↦ ha z.1 (le_of_lt hz.1) z.2)
    ((hE.mono_set (prod_mono Iio_subset_Iic_self subset_rfl)).lintegral_lt_top.ne)
    (x.tendsto_cylinderMap_atBot_nhds i)

end Trajectory

end SymplecticGeometry.Floer

end
