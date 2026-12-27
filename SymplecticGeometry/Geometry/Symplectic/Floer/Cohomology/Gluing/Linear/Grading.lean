/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Stratum
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.AttachedSphere

/-!
# The gradings along a capped pre-trajectory

Let `o : x.Capping` be the capping of a pre-trajectory `x` of type `(σ, p.solution, q.solution, β)`
(`PreTrajectory.Capping`): capped solutions `o.orbit j` at its punctures, carried from `q` at the
puncture `0` to `p` at the last one. Along the cylinder `i`, the capping changes by the class
`x.cylinderClass i` of the cylinder and by the class of the spheres attached to it. This file
separates the two changes, and adds the gradings up along the chain of cylinders: with
`ā i = o.orbit i.castSucc` the capped solution at the end `-∞` of the cylinder `i` and `b̄ i` the
one at its end `+∞` whose capping is that of `ā i` followed by the class of the cylinder alone,

`gr q - gr p = ∑ i, (gr (ā i) - gr (b̄ i)) + ∑ a, 2 c₁(A_a)`,

the last sum over the spheres `a` of the domain, `A_a` the class of the sphere with its complex
orientation. The pairs `ā i`, `b̄ i` are those to which
`ThickenedTrajectory.CylinderFrame.index_jetOperator_frameCoeff` (`Gluing/Linear/Cylinder.lean`)
applies, with `o` the capping `x.isBrokenAtLeast.capping` of a thickened trajectory.

## Main definitions

* `PreTrajectory.Capping.endOrbit`: the capped solution `b̄ i` at the end `+∞` of the cylinder `i`,
  capped by the capping of `o.orbit i.castSucc` followed by the class of the cylinder.
* `PreTrajectory.Capping.attachedTorusClass`: the class of the spheres attached to the cylinder
  `i`, as a torus class of `c`.

## Main results

* `PreTrajectory.Capping.sigmaSolution_endOrbit` and `PreTrajectory.Capping.endOrbit_snd`: the
  hypotheses of `index_jetOperator_frameCoeff` on the pair `o.orbit i.castSucc`, `o.endOrbit i`.
* `PreTrajectory.Capping.orbit_succ_snd_eq_vadd`: the capped solution of the capping at the end
  of the cylinder `i` is `b̄ i` translated by the class of the spheres attached to it.
* `PreTrajectory.Capping.grading_sub_grading`: the gradings add up along the chain of cylinders.

## Signs

The library's translation `h +ᵥ p` of a capped solution by a torus class takes `h` off the
capping (`LoopCappedOrbit.vadd_snd`) and raises the grading by `2 * chernHomologyHom G h`
(`LoopCappedOrbit.grading_vadd`). The capping of `o.orbit i.succ` is that of `b̄ i` minus the class
`∑ A_a` of the spheres attached to the cylinder (`PreTrajectory.Capping`, whose sign is that of
`PreTrajectory.val_vsub_chain_cylinderClass`), so `o.orbit i.succ` is `b̄ i` translated by that
class. The first Chern number of a sphere with its complex orientation is
`c₁(A_a) = -chernHomologyHom G (sphericalClass (x.sphereMap ha))`
(`TauCeti.SmoothTwoForm.IsNondegenerate.chernHomologyHom_sphericalClass`), the expression of
`ThickenedTrajectory.index_sphereSobolevSuccL` (`Gluing/Linear/Sphere.lean`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.2 (the grading of capped orbits and its change
  `2 ⟨c₁(TM), h⟩` under a class `h`)
-/

public section

open Set TauCeti

namespace SymplecticGeometry

namespace Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ} {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {x : PreTrajectory σ p.solution q.solution β}

namespace PreTrajectory.Capping

variable (o : x.Capping) (i : Fin (x.domain.length + 1))

/-- **The class of the spheres attached to the cylinder `i`, as a torus class of `c`**: the
spherical class `x.attachedSphereClass i` is a torus class of the loop at the start of the
cylinder (`PreTrajectory.coe_attachedSphereClass_mem_torusClasses`), which lies in `c`. -/
noncomputable def attachedTorusClass : torusClasses c :=
  ⟨x.attachedSphereClass i, by
    rw [← torusClasses_congr ((congrArg ZerothHomotopy.mk
      (x.loop_eq_periodicSolutionLoop (o.sigmaSolution_orbit i.castSucc))).trans
        (o.orbit i.castSucc).2.fst.property)]
    exact x.coe_attachedSphereClass_mem_torusClasses i⟩

/-- The homology class of `attachedTorusClass` is that of the spheres attached to the cylinder. -/
@[simp]
theorem coe_attachedTorusClass :
    (o.attachedTorusClass i : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) = x.attachedSphereClass i :=
  (rfl)

/-- **The capped solution at the end `+∞` of the cylinder `i` carried along the cylinder alone**:
the capped solution of the capping there, translated by minus the class of the spheres attached to
the cylinder. Its capping is the capping of `o.orbit i.castSucc` followed by the class
`x.cylinderClass i` of the cylinder (`endOrbit_snd`), without the spheres attached to it. -/
noncomputable def endOrbit : LoopCappedOrbit R (σ.vertexH (o.orbit i.succ).1) c :=
  -o.attachedTorusClass i +ᵥ (o.orbit i.succ).2

theorem endOrbit_def : o.endOrbit i = -o.attachedTorusClass i +ᵥ (o.orbit i.succ).2 :=
  (rfl)

/-- **The capped solution at the end of a cylinder**: the capped solution of the capping at the
end `+∞` of the cylinder `i` is `endOrbit` translated by the class of the spheres attached to the
cylinder, which takes that class off its capping. -/
theorem orbit_succ_snd_eq_vadd : (o.orbit i.succ).2 = o.attachedTorusClass i +ᵥ o.endOrbit i := by
  rw [endOrbit_def, vadd_neg_vadd]

/-- The solution of `endOrbit`, with its vertex, is the orbit at the end `+∞` of the
cylinder. -/
theorem sigmaSolution_endOrbit : sigmaSolution σ ⟨_, o.endOrbit i⟩ = x.orbit i.succ := by
  rw [sigmaSolution_mk, endOrbit_def, LoopCappedOrbit.solution_vadd, ← sigmaSolution_mk]
  exact o.sigmaSolution_orbit i.succ

/-- **The capping of `endOrbit`** is the capping of `o.orbit i.castSucc` followed by the class of
the cylinder `i`: the hypothesis on the two capped solutions of
`ThickenedTrajectory.CylinderFrame.index_jetOperator_frameCoeff`. -/
theorem endOrbit_snd : (o.endOrbit i).snd = (o.orbit i.castSucc).2.snd.trans
    ((x.cylinderClass i).cast (x.loop_eq_periodicSolutionLoop (o.sigmaSolution_orbit i.castSucc))
      (x.loop_eq_periodicSolutionLoop (o.sigmaSolution_endOrbit i))) := by
  have hs : (o.orbit i.succ).2.snd = -R.torusClassesEquiv c (o.attachedTorusClass i) +ᵥ
      (o.orbit i.castSucc).2.snd.trans ((x.cylinderClass i).cast
        (x.loop_eq_periodicSolutionLoop (o.sigmaSolution_orbit i.castSucc))
        (x.loop_eq_periodicSolutionLoop (o.sigmaSolution_orbit i.succ))) := by
    rw [CylinderClass.eq_vadd_iff_vsub_eq]
    refine Subtype.ext ((o.val_vsub_trans_cylinderClass i).trans ?_)
    rw [AddSubgroup.coe_neg, ReferenceLoops.coe_torusClassesEquiv_apply, coe_attachedTorusClass]
  -- `endOrbit_def`, which `rw` cannot use here, as the type of the right side depends on
  -- `endOrbit`; for the same reason the two sides agree at the end only up to unfolding it
  change (-o.attachedTorusClass i +ᵥ (o.orbit i.succ).2).snd = _
  rw [LoopCappedOrbit.vadd_snd, map_neg, neg_neg, hs, vadd_neg_vadd]
  rfl

variable [I.Boundaryless] [CompactSpace M] [T2Space M] (G : Type*) [NormedAddCommGroup G]
  [NormedSpace ℂ G] [FiniteDimensional ℂ G] [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]

/-- The grading of the capped solution of the capping at the end of the cylinder `i` is that of
`endOrbit` plus twice the Chern homomorphism of the class of the spheres attached to the
cylinder. -/
theorem grading_orbit_succ :
    LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH (o.orbit i.succ).1)
        hω (σ.contMDiff_vertexH (o.orbit i.succ).1) (o.orbit i.succ).2 =
      LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH (o.orbit i.succ).1)
          hω (σ.contMDiff_vertexH (o.orbit i.succ).1) (o.endOrbit i) +
        2 * hω.isNondegenerate.chernHomologyHom G (x.attachedSphereClass i) := by
  rw [o.orbit_succ_snd_eq_vadd i, LoopCappedOrbit.grading_vadd _ _ _ G, coe_attachedTorusClass]

/-- **The gradings add up along a capped pre-trajectory.** For the capping `o` of a pre-trajectory
`x` of type `(σ, p.solution, q.solution, β)`, let `ā i = o.orbit i.castSucc` be the capped
solution at the end `-∞` of the cylinder `i` and `b̄ i = o.endOrbit i` the one at its end `+∞`
whose capping is that of `ā i` followed by the class of the cylinder alone. Then
`gr q - gr p = ∑ i, (gr (ā i) - gr (b̄ i)) + ∑ a, 2 c₁(A_a)`, the last sum over the spheres `a` of
the domain, with `c₁(A_a) = -chernHomologyHom G (sphericalClass (x.sphereMap a.property))` the
first Chern number on the class of the sphere with its complex orientation. -/
theorem grading_sub_grading :
    LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) hω
        (σ.contMDiff_vertexH (Fin.last n)) q -
      LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
        (σ.contMDiff_vertexH 0) p =
      ∑ i, (LoopCappedOrbit.grading
          (σ.contMDiff_hamiltonianVectorField_neg_vertexH (o.orbit i.castSucc).1) hω
          (σ.contMDiff_vertexH (o.orbit i.castSucc).1) (o.orbit i.castSucc).2 -
        LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH (o.orbit i.succ).1)
          hω (σ.contMDiff_vertexH (o.orbit i.succ).1) (o.endOrbit i)) +
      ∑ a : {a : x.domain.V // a ∉ range x.domain.cylinders},
        2 * -hω.isNondegenerate.chernHomologyHom G
          (sphericalClass (x.sphereMap a.property) : _) := by
  -- the gradings of the capped solutions of the capping telescope along the cylinders
  let g (j : Fin (x.domain.length + 2)) : ℤ := LoopCappedOrbit.grading
    (σ.contMDiff_hamiltonianVectorField_neg_vertexH (o.orbit j).1) hω
    (σ.contMDiff_vertexH (o.orbit j).1) (o.orbit j).2
  have hq : g 0 = LoopCappedOrbit.grading
      (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) hω
      (σ.contMDiff_vertexH (Fin.last n)) q := by
    simp only [g]
    rw [o.orbit_zero]
  have hp : g (Fin.last _) = LoopCappedOrbit.grading
      (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) hω (σ.contMDiff_vertexH 0) p := by
    simp only [g]
    rw [o.orbit_last]
  have htel : g 0 - g (Fin.last _) =
      ∑ i : Fin (x.domain.length + 1), (g i.castSucc - g i.succ) := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ (f := fun i ↦ g i.castSucc),
      Fin.sum_univ_castSucc (f := fun i ↦ g i.succ)]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
    abel
  -- the classes of the spheres attached to the cylinders are the classes of all the spheres
  have hsph : ∑ i, hω.isNondegenerate.chernHomologyHom G (x.attachedSphereClass i) =
      ∑ a : {a : x.domain.V // a ∉ range x.domain.cylinders},
        hω.isNondegenerate.chernHomologyHom G (sphericalClass (x.sphereMap a.property) : _) := by
    rw [← map_sum, ← AddSubmonoidClass.coe_finsetSum, sum_attachedSphereClass, ← map_sum,
      ← AddSubmonoidClass.coe_finsetSum]
    classical
    congr 2
    rw [finsum_eq_sum_of_fintype]
    simp only [finsum_eq_dif]
    rw [Finset.sum_dite]
    simp only [Finset.sum_const_zero, add_zero]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun _ ↦ rfl
  rw [← hq, ← hp, htel]
  simp only [g, grading_orbit_succ _ _ G, sub_add_eq_sub_sub, Finset.sum_sub_distrib]
  simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum, hsph]
  ring

end PreTrajectory.Capping

end Floer

end SymplecticGeometry

end
