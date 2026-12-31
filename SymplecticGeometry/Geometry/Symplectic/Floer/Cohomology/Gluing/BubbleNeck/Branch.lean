/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory

/-!
# The branch maps of a pre-trajectory at a bubble node

Let `x` be a pre-trajectory and `f` a node of its domain that is not the node of a break, a
*bubble node*. Its class `x.domain.nodePoint f` lies in the punctured domain
(`Floer.TrajectoryDomain.nodeOfFlag_mem_punctured`), so `x.u` has a value there. Each side
`b : Bool` of the node has its flag point `flagPoint x.domain.data (f, b)` on a component of the
domain, and the Möbius coordinate `TreeCurve.centeredCoord` centred at it: the point of that
component at the coordinate `w ∈ ℂ` is `x.domain.centeredPoint (f, b) w`, which is the flag point
for `w = 0` (`Floer.TrajectoryDomain.centeredPoint_zero`) and moves continuously with `w`
(`Floer.TrajectoryDomain.continuous_mk_centeredPoint`). For a finite flag point `a` it is the
point `w + a`; for a flag point at `∞` it is `1 / w`, the inverse of the chart
`OnePoint.invChart`.

The *branch map* `x.branchMap f b : ℂ → E` reads `x.u` in this coordinate, and its values in the
extended chart `extChartAt I` of `M` at the value of `x.u` at the node. Following Pardon
[Pardon2016], §C.1 and §C.6, these two maps are what the pregluing flattens on the neck of the
node. One side of a bubble node is a sphere, on which every point lies in the punctured domain
(`Floer.PreTrajectory.branchMap_of_notMem_range`, read through `Floer.PreTrajectory.sphereMap`);
the other may be a cylinder, whose points `0` and `∞` do not. At the points where the coordinate
leaves the punctured domain the branch map takes the value of the chart at its own centre, so
that it is defined on all of `ℂ`; the results below are stated on a disc about `0`, where the
coordinate stays in the punctured domain.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.nodePoint`: the class of a bubble node, as a point
  of the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.centeredPoint`: the point of the component of a
  branch at a given value of the coordinate centred at its flag point.
* `SymplecticGeometry.Floer.PreTrajectory.branchMap`: the branch map of `x.u` at a side of a
  bubble node.

## Main results

* `SymplecticGeometry.Floer.PreTrajectory.branchMap_of_mem`: where the coordinate stays in the
  punctured domain, the branch map is the chart image of `x.u` at the point of that coordinate.
* `SymplecticGeometry.Floer.PreTrajectory.branchMap_zero` and
  `SymplecticGeometry.Floer.PreTrajectory.branchMap_zero_eq`: at `0` both branch maps are the
  chart image of the value of `x.u` at the node, so they agree there.
* `SymplecticGeometry.Floer.PreTrajectory.exists_pos_branchMap_eq_extChartAt`: some `r > 0` such
  that, on the disc of radius `r` about `0`, both branch maps read `x.u` at points of the
  punctured domain whose values lie in the source of the chart.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.6.
-/

public noncomputable section

open Set Filter Topology Metric TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry

namespace Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-- **The class of a bubble node**: for a flag `f` that is not the node of a break, its node
`NodalGluing.nodeOfFlag`, as a point of the punctured domain
(`TrajectoryDomain.nodeOfFlag_mem_punctured`). -/
def nodePoint (f : {f : D.Flag // f ∉ range D.breakNode}) : D.punctured :=
  ⟨nodeOfFlag D.data f.val, D.nodeOfFlag_mem_punctured f.property⟩

@[simp]
theorem coe_nodePoint (f : {f : D.Flag // f ∉ range D.breakNode}) :
    (D.nodePoint f : GluedCurve D.data) = nodeOfFlag D.data f.val :=
  (rfl)

/-- **The point at a centred coordinate.** The point of the component of the branch `e` whose
coordinate centred at the flag point of `e`, `TreeCurve.centeredCoord`, is `w`: the point with
homogeneous coordinates `D.centeredCoord e *ᵥ ![w, 1]`. -/
def centeredPoint (e : D.Flag × Bool) (w : ℂ) : Σ _ : D.V, OnePoint ℂ :=
  ⟨(flagPoint D.data e).1, OnePoint.ofHomogeneous (D.centeredCoord e *ᵥ ![w, 1])⟩

theorem centeredPoint_def (e : D.Flag × Bool) (w : ℂ) :
    D.centeredPoint e w =
      ⟨(flagPoint D.data e).1, OnePoint.ofHomogeneous (D.centeredCoord e *ᵥ ![w, 1])⟩ :=
  (rfl)

/-- The point at a centred coordinate lies on the component of the flag point. -/
@[simp]
theorem fst_centeredPoint (e : D.Flag × Bool) (w : ℂ) :
    (D.centeredPoint e w).1 = (flagPoint D.data e).1 :=
  (rfl)

/-- The point at the centred coordinate `0` is the flag point. -/
@[simp]
theorem centeredPoint_zero (e : D.Flag × Bool) : D.centeredPoint e 0 = flagPoint D.data e := by
  rw [centeredPoint_def, StableCurve.TreeCurve.centeredCoord_def,
    OnePoint.centeredMatrix_mulVec_zero_one, OnePoint.ofHomogeneous_toHomogeneous]

/-- The class in the glued curve of the point at a centred coordinate moves continuously with
the coordinate. -/
theorem continuous_mk_centeredPoint (e : D.Flag × Bool) :
    Continuous fun w : ℂ ↦ (Quotient.mk _ (D.centeredPoint e w) : GluedCurve D.data) := by
  refine continuous_quot_mk.comp (continuous_sigmaMk.comp ?_)
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  have hw : D.centeredCoord e *ᵥ ![w, 1] ≠ 0 := fun h ↦ by
    simpa using congrFun (Matrix.eq_zero_of_mulVec_eq_zero (D.det_centeredCoord_ne_zero e) h) 1
  exact ContinuousAt.comp (g := OnePoint.ofHomogeneous)
    (f := fun w : ℂ ↦ D.centeredCoord e *ᵥ ![w, 1]) (OnePoint.continuousAt_ofHomogeneous hw)
    (by fun_prop)

end TrajectoryDomain

namespace PreTrajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β) (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode})
  (b : Bool)

open Classical in
/-- **The branch map at a bubble node.** On the side `b` of the bubble node `f`, the map `x.u`
read in the coordinate centred at the flag point of `(f, b)`
(`TrajectoryDomain.centeredPoint`), then in the extended chart of `M` at the value of `x.u` at
the node. Where the point of the coordinate `w` is not in the punctured domain, which happens
only on a cylinder, its value is the chart image of the value at the node. -/
def branchMap (w : ℂ) : E :=
  if h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured then
    extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩)
  else extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f))

open Classical in
theorem branchMap_def (w : ℂ) :
    x.branchMap f b w =
      if h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured then
        extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩)
      else extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)) :=
  (rfl)

/-- **The branch map reads `x.u`.** Where the point of the centred coordinate `w` lies in the
punctured domain, the branch map at `w` is the chart image of the value of `x.u` there. -/
theorem branchMap_of_mem {w : ℂ}
    (h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured) :
    x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩) := by
  rw [branchMap_def, dite_eq_left h]

/-- Where the point of the centred coordinate `w` is not in the punctured domain, the branch map
at `w` is the chart image of the value of `x.u` at the node. -/
theorem branchMap_of_notMem {w : ℂ}
    (h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∉ x.domain.punctured) :
    x.branchMap f b w =
      extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)) := by
  rw [branchMap_def, dite_eq_right h]

/-- **The branch map on a sphere.** If the flag point of `(f, b)` lies on a component that is not
a cylinder, the branch map at every `w` is the chart image of the map of that sphere,
`PreTrajectory.sphereMap`, at the point of the centred coordinate `w`. -/
theorem branchMap_of_notMem_range (hv : (flagPoint x.domain.data (f.val, b)).1 ∉
      range x.domain.cylinders) (w : ℂ) :
    x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f))
      (x.sphereMap hv (x.domain.centeredPoint (f.val, b) w).2) := by
  have hp : (x.domain.spherePoint hv (x.domain.centeredPoint (f.val, b) w).2 :
      GluedCurve x.domain.data) = Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) := by
    rw [TrajectoryDomain.coe_spherePoint, ← TrajectoryDomain.fst_centeredPoint]
  rw [x.branchMap_of_mem f b (hp ▸ (x.domain.spherePoint hv _).property), sphereMap_apply]
  exact congrArg _ (congrArg x.u (Subtype.ext hp.symm))

/-- **The branch map at `0`** is the chart image of the value of `x.u` at the node. -/
theorem branchMap_zero :
    x.branchMap f b 0 = extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)) := by
  have h : (Quotient.mk _ (x.domain.centeredPoint (f.val, b) 0) : GluedCurve x.domain.data) =
      x.domain.nodePoint f := by
    rw [TrajectoryDomain.centeredPoint_zero, mk_flagPoint, TrajectoryDomain.coe_nodePoint]
  rw [x.branchMap_of_mem f b (h ▸ (x.domain.nodePoint f).property)]
  exact congrArg _ (congrArg x.u (Subtype.ext h))

/-- **The two branch maps agree at `0`**, where both are the chart image of the value of `x.u` at
the node. -/
theorem branchMap_zero_eq (b' : Bool) : x.branchMap f b 0 = x.branchMap f b' 0 := by
  rw [branchMap_zero, branchMap_zero]

/-- **Near `0`, the branch maps read `x.u` in the chart.** For all `w` near `0` and both sides
`b`, the point of the centred coordinate `w` lies in the punctured domain, the value of `x.u`
there lies in the source of the extended chart at the value at the node, and the branch map at
`w` is the chart image of that value. This follows from the continuity of `x.u`. -/
theorem eventually_branchMap_eq_extChartAt :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ b,
      ∃ h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured,
        x.u ⟨_, h⟩ ∈ (extChartAt I (x.u (x.domain.nodePoint f))).source ∧
          x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩) := by
  -- The points of the punctured domain at which `x.u` lies in the source of the chart form an
  -- open set of the glued curve, which contains the node.
  set U : Set (GluedCurve x.domain.data) := Subtype.val ''
    (x.u ⁻¹' (extChartAt I (x.u (x.domain.nodePoint f))).source)
  have hUo : IsOpen U := x.domain.punctured.isOpen.isOpenMap_subtypeVal _
    ((isOpen_extChartAt_source _).preimage x.continuous_u)
  have hnode : (x.domain.nodePoint f : GluedCurve x.domain.data) ∈ U :=
    ⟨_, mem_extChartAt_source (I := I) _, rfl⟩
  refine eventually_all.2 fun b ↦ ?_
  have hc := (x.domain.continuous_mk_centeredPoint (f.val, b)).continuousAt (x := 0)
  have h0 : (Quotient.mk _ (x.domain.centeredPoint (f.val, b) 0) : GluedCurve x.domain.data) =
      x.domain.nodePoint f := by
    rw [TrajectoryDomain.centeredPoint_zero, mk_flagPoint, TrajectoryDomain.coe_nodePoint]
  filter_upwards [hc.preimage_mem_nhds (hUo.mem_nhds (h0 ▸ hnode))] with w hw
  obtain ⟨z, hz, hzw⟩ := hw
  have hmem : (Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) : GluedCurve x.domain.data) ∈
      x.domain.punctured := by
    have hzw' : (z : GluedCurve x.domain.data) =
        Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) := hzw
    exact hzw' ▸ z.property
  have hz' : z = ⟨_, hmem⟩ := Subtype.ext hzw
  exact ⟨hmem, hz' ▸ hz, x.branchMap_of_mem f b hmem⟩

/-- **A disc on which the branch maps read `x.u` in the chart.** Some `r > 0` (a property of
`x` and `f`, not data) is such that for every `w` with `‖w‖ < r` and both sides `b`, the point
of the centred coordinate `w` lies in the punctured domain, the value of `x.u` there lies in the
source of the extended chart at the value at the node, and the branch map at `w` is the chart
image of that value. -/
theorem exists_pos_branchMap_eq_extChartAt :
    ∃ r > 0, ∀ w ∈ ball (0 : ℂ) r, ∀ b,
      ∃ h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured,
        x.u ⟨_, h⟩ ∈ (extChartAt I (x.u (x.domain.nodePoint f))).source ∧
          x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩) :=
  Metric.eventually_nhds_iff_ball.1 (x.eventually_branchMap_eq_extChartAt f)

end PreTrajectory

end Floer

end SymplecticGeometry

end
