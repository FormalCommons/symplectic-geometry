/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Sphere
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# The spheres attached to a cylinder of a pre-trajectory

The spheres of a pre-trajectory that are attached to its cylinder `i` lie in the path component
of the loop at the start of that cylinder, so the sum of their spherical classes is a torus class
of that loop, and acts on the classes of cylinders from it.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.joined_spherePoint_cylinderPoint`: in the punctured
  domain, every point of a component that is not a cylinder is joined by a path to every point
  of the cylinder to which it is attached. The path runs through the components of the dual tree
  between the two, which are not cylinders, and so lie in the punctured domain.
* `SymplecticGeometry.Floer.PreTrajectory.joined_cylinderMap_loop` and
  `SymplecticGeometry.Floer.PreTrajectory.joined_sphereMap_loop`: every value of the map of the
  cylinder `i`, or of a sphere attached to it, is joined by a path to the base point of the loop at
  the puncture `i`.
* `SymplecticGeometry.Floer.PreTrajectory.coe_attachedSphereClass_mem_torusClasses`: the class of
  the spheres attached to the cylinder `i` is a torus class of the loop at the puncture `i`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-- **A tree of spheres is joined to its cylinder in the punctured domain.** For a component `v`
that is not a cylinder, every point of `v` is joined by a path in the punctured domain to every
point `cylinderPoint (attachedIndex v) p` of the cylinder to which `v` is attached. -/
theorem joined_spherePoint_cylinderPoint {v : D.V} (hv : v ∉ range D.cylinders)
    (z : OnePoint ℂ) (p : ℝ × ℝ) :
    Joined (D.spherePoint hv z) (D.cylinderPoint (D.attachedIndex v) p) := by
  obtain ⟨n, hn⟩ : ∃ n, (serreGraph D.data).dist v (D.attachedCylinder v) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v z with
  | _ n ih =>
  -- The first branch `e` on the path from `v` to its cylinder, and its node.
  obtain ⟨e, hs, he⟩ := TreeCurve.exists_crosses_of_ne
    (fun h ↦ hv (D.attachedCylinder_eq_self_iff.1 h.symm) : v ≠ D.attachedCylinder v)
  have hsv : (serreGraph D.data).src e ∉ range D.cylinders := hs ▸ hv
  have hci : D.attachedCylinder ((serreGraph D.data).tgt e) = D.attachedCylinder v :=
    (D.attachedCylinder_tgt hsv).trans (congrArg _ hs)
  set w : D.V := (serreGraph D.data).tgt e
  set q := (flagPoint D.data ((serreGraph D.data).rev e)).2
  -- The node glues the flag point of `e` on `v` to the point `q` of `w`.
  have hglue : Quotient.mk (gluedRelSetoid D.data) ⟨v, (flagPoint D.data e).2⟩ =
      Quotient.mk (gluedRelSetoid D.data) ⟨w, q⟩ := by
    have h₁ : (⟨v, (flagPoint D.data e).2⟩ : Σ _ : D.V, OnePoint ℂ) = flagPoint D.data e :=
      Sigma.ext (hs.symm.trans (serreGraph_src e)) HEq.rfl
    have h₂ : (⟨w, q⟩ : Σ _ : D.V, OnePoint ℂ) = flagPoint D.data ((serreGraph D.data).rev e) :=
      Sigma.ext ((SerreGraph.src_rev _ e).symm.trans (serreGraph_src _)) HEq.rfl
    rw [h₁, h₂]
    -- Both flag points lie over the node of `e.1`, as the reverse of `e` is `(e.1, !e.2)`
    -- (`serreGraph_rev`).
    exact (mk_flagPoint D.data e).trans (mk_flagPoint D.data (e.1, !e.2)).symm
  -- Inside `v`, the point `z` is joined to the flag point of `e`.
  have hz : Joined (D.spherePoint hv z) (D.spherePoint hv (flagPoint D.data e).2) :=
    (PathConnectedSpace.joined z _).map (D.continuous_spherePoint hv)
  refine hz.trans ?_
  by_cases hwr : w ∈ range D.cylinders
  · -- The branch `e` reaches the cylinder: the node is a point of the cylinder.
    have hwc : w = D.cylinders (D.attachedIndex v) := by
      rw [cylinders_attachedIndex, ← hci, D.attachedCylinder_eq_self_iff.2 hwr]
    have hmem : Quotient.mk (gluedRelSetoid D.data) ⟨D.cylinders (D.attachedIndex v), q⟩ ∈
        D.punctured := by
      rw [← hwc, ← hglue]
      exact D.mk_mem_punctured_of_notMem_range hv _
    obtain ⟨p', hp'⟩ := D.exists_cylinderPoint_eq hmem
    have heq : D.spherePoint hv (flagPoint D.data e).2 = D.cylinderPoint (D.attachedIndex v) p' :=
      Subtype.ext (by rw [coe_spherePoint, hp', hglue, hwc])
    rw [heq]
    exact (PathConnectedSpace.joined p' p).map (D.continuous_cylinderPoint _)
  · -- The branch `e` reaches another tree component, nearer to the cylinder.
    have hidx : D.attachedIndex w = D.attachedIndex v := by
      rw [attachedIndex_eq_iff, hci, cylinders_attachedIndex]
    have hlt : (serreGraph D.data).dist w (D.attachedCylinder w) < n := by
      have := he.dist_src_eq
      rw [hs] at this
      rw [hci]
      lia
    have heq : D.spherePoint hv (flagPoint D.data e).2 = D.spherePoint hwr q :=
      Subtype.ext (by rw [coe_spherePoint, coe_spherePoint, hglue])
    rw [heq, ← hidx]
    exact ih _ hlt hwr q rfl

end TrajectoryDomain

section PreTrajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

namespace PreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β)

/-- Every value of the map of the cylinder `i` is joined by a path to the base point of the loop
at the puncture `i`, the limit of the cylinder at `s → -∞`. -/
theorem joined_cylinderMap_loop (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ) :
    Joined (x.cylinderMap i p) (x.loop i.castSucc 0) :=
  joined_apply_of_tendsto_atBot (x.continuous_cylinderMap i) (fun s ↦ (x.cylinderMap_one i s).symm)
    (x.tendsto_cylinderMap_atBot i) p

/-- Every value of the map of a sphere `v` is joined by a path to the base point of the loop at the
puncture `attachedIndex v`, at the start of the cylinder to which `v` is attached. -/
theorem joined_sphereMap_loop {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    Joined (x.sphereMap hv z) (x.loop (x.domain.attachedIndex v).castSucc 0) := by
  rw [sphereMap_apply]
  refine ((x.domain.joined_spherePoint_cylinderPoint hv z 0).map x.continuous_u).trans ?_
  rw [← cylinderMap_apply]
  exact x.joined_cylinderMap_loop _ 0

/-- **The spheres attached to a cylinder give a torus class.** The class `attachedSphereClass i`
of the spheres attached to the cylinder `i` is a torus class of the loop at the puncture `i`, the
start of that cylinder, so it acts on the classes of cylinders from that loop. -/
theorem coe_attachedSphereClass_mem_torusClasses (i : Fin (x.domain.length + 1)) :
    ↑(x.attachedSphereClass i) ∈ torusClasses (ZerothHomotopy.mk (x.loop i.castSucc)) := by
  rw [attachedSphereClass_def]
  refine coe_finsum_mem_torusClasses fun v ↦ coe_finsum_mem_torusClasses fun hv ↦
    coe_finsum_mem_torusClasses fun hi ↦ sphericalClass_mem_torusClasses (z := ∞) ?_
  subst hi
  exact x.joined_sphereMap_loop hv ∞

end PreTrajectory

end PreTrajectory

end SymplecticGeometry.Floer

end
