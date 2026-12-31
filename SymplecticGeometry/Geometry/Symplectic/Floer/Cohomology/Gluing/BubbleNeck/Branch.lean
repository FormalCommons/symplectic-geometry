/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderLog

/-!
# The branch maps of a pre-trajectory at a bubble node

Let `x` be a pre-trajectory and `f` a node of its domain that is not the node of a break, a
*bubble node*. Its class `x.domain.nodePoint f` lies in the punctured domain
(`Floer.TrajectoryDomain.nodeOfFlag_mem_punctured`), so `x.u` has a value there. Each side
`b : Bool` of the node has its flag point `flagPoint x.domain.data (f, b)` on a component of the
domain, and the Möbius coordinate `TreeCurve.centeredCoord` centred at it: the point of that
component at the coordinate `w ∈ ℂ` is `StableCurve.TreeCurve.centeredPoint`, which is the
flag point for `w = 0` (`StableCurve.TreeCurve.centeredPoint_zero`) and moves continuously with `w`
(`StableCurve.TreeCurve.continuous_mk_centeredPoint`). For a finite flag point `a` it is the
point `w + a`; for a flag point at `∞` it is `1 / w`, the inverse of the chart
`OnePoint.invChart`.

The *branch map* `x.branchMap f b : ℂ → E` reads `x.u` in this coordinate, and its values in the
extended chart `extChartAt I` of `M` at the value of `x.u` at the node; it is
`Floer.TrajectoryDomain.normalizationMap` of that chart image of `x.u`. Following Pardon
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
* `SymplecticGeometry.Floer.PreTrajectory.contDiffAt_branchMap`,
  `SymplecticGeometry.Floer.PreTrajectory.contDiffOn_branchMap` and
  `SymplecticGeometry.Floer.PreTrajectory.exists_pos_contDiffOn_branchMap`: the branch maps are
  smooth as real maps where they read `x.u` in the chart, so on such a disc about `0`. On a
  cylinder this reads `x.u` in the coordinates `(s, t)` of `TrajectoryDomain.cylinderPoint`
  through a smooth local inverse of the cylinder exponential
  (`Complex.exists_contDiffAt_cylinderExp_mk_eq`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.6.
-/

public noncomputable section

open Set Filter Topology Metric TauCeti NodalGluing
open scoped Matrix Manifold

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

/-- **The branch map at a bubble node.** On the side `b` of the bubble node `f`, the map `x.u`
read in the coordinate centred at the flag point of `(f, b)`
(`StableCurve.TreeCurve.centeredPoint`), then in the extended chart of `M` at the value of `x.u`
at the node: `TrajectoryDomain.normalizationMap` of that chart image of `x.u`. Where the point of
the coordinate `w` is not in the punctured domain, which happens only on a cylinder, its value is
the chart image of the value at the node. -/
def branchMap (w : ℂ) : E :=
  x.domain.normalizationMap (extChartAt I (x.u (x.domain.nodePoint f)) ∘ x.u)
    (extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)))
    (x.domain.centeredPoint (f.val, b) w)

theorem branchMap_def (w : ℂ) :
    x.branchMap f b w =
      x.domain.normalizationMap (extChartAt I (x.u (x.domain.nodePoint f)) ∘ x.u)
        (extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)))
        (x.domain.centeredPoint (f.val, b) w) :=
  (rfl)

/-- **The branch map reads `x.u`.** Where the point of the centred coordinate `w` lies in the
punctured domain, the branch map at `w` is the chart image of the value of `x.u` there. -/
theorem branchMap_of_mem {w : ℂ}
    (h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured) :
    x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩) := by
  rw [branchMap_def, TrajectoryDomain.normalizationMap_of_mem _ _ _ h, Function.comp_apply]

/-- **The branch map on a sphere.** If the flag point of `(f, b)` lies on a component that is not
a cylinder, the branch map at every `w` is the chart image of the map of that sphere,
`PreTrajectory.sphereMap`, at the point of the centred coordinate `w`. -/
theorem branchMap_of_notMem_range (hv : (flagPoint x.domain.data (f.val, b)).1 ∉
      range x.domain.cylinders) (w : ℂ) :
    x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f))
      (x.sphereMap hv (x.domain.centeredPoint (f.val, b) w).2) := by
  rw [branchMap_def, x.domain.normalizationMap_eq_of_mk_eq _ _
    (p := x.domain.spherePoint hv (x.domain.centeredPoint (f.val, b) w).2), Function.comp_apply,
    sphereMap_apply]
  rw [TrajectoryDomain.coe_spherePoint, ← StableCurve.TreeCurve.fst_centeredPoint]

/-- **The branch map at `0`** is the chart image of the value of `x.u` at the node. -/
theorem branchMap_zero :
    x.branchMap f b 0 = extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)) := by
  rw [branchMap_def, x.domain.normalizationMap_eq_of_mk_eq _ _ (p := x.domain.nodePoint f),
    Function.comp_apply]
  rw [StableCurve.TreeCurve.mk_centeredPoint_zero, TrajectoryDomain.coe_nodePoint]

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
    rw [StableCurve.TreeCurve.mk_centeredPoint_zero, TrajectoryDomain.coe_nodePoint]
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

/-- **The branch maps are smooth where they read `x.u` in the chart.** At every `w` where the
point of the centred coordinate lies in the punctured domain and the value of `x.u` there lies in
the source of the extended chart at the value at the node, the branch map is smooth at `w` as a
real map. This holds for a flag point at `∞` as well as for a finite one. On a sphere, `x.u` is
smooth through `PreTrajectory.sphereMap`; on a cylinder, the finite nonzero point of the
coordinate is carried to the coordinates `(s, t)` of `TrajectoryDomain.cylinderPoint` by a
smooth local inverse of the cylinder exponential (`Complex.exists_contDiffAt_cylinderExp_mk_eq`),
in which `x.u` is smooth. -/
theorem contDiffAt_branchMap {w : ℂ}
    (h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured)
    (hs : x.u ⟨_, h⟩ ∈ (extChartAt I (x.u (x.domain.nodePoint f))).source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (x.branchMap f b) w := by
  set c := x.u (x.domain.nodePoint f)
  set Z := x.domain.centeredCoord (f.val, b)
  have hext : ContMDiffAt I 𝓘(ℝ, E) (⊤ : ℕ∞) (extChartAt I c) (x.u ⟨_, h⟩) :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
  rw [← contMDiffAt_iff_contDiffAt]
  by_cases hv : (flagPoint x.domain.data (f.val, b)).1 ∈ range x.domain.cylinders
  · -- On a cylinder: the point of `w'` is finite and nonzero, so it has coordinates `(s, t)`
    -- given by a smooth local inverse of the cylinder exponential.
    obtain ⟨i, hi⟩ := hv
    have hq (j : Fin 2) : ContDiff ℂ (⊤ : ℕ∞) fun w' : ℂ ↦ (Z *ᵥ ![w', 1]) j :=
      x.domain.contDiff_centeredCoord_mulVec_apply (f.val, b) j
    have hpt (w' : ℂ) : x.domain.centeredPoint (f.val, b) w' =
        ⟨x.domain.cylinders i, OnePoint.ofHomogeneous (Z *ᵥ ![w', 1])⟩ := by
      rw [StableCurve.TreeCurve.centeredPoint_def, hi]
    have hpunct := x.domain.mk_mem_punctured_iff.1 h i
    rw [hpt] at hpunct
    have hq₁ : (Z *ᵥ ![w, 1]) 1 ≠ 0 := fun h1 ↦ hpunct.2 (congrArg (Sigma.mk _) (by
      rw [OnePoint.ofHomogeneous_def, h1]
      exact OnePoint.coe_projDiv_coe_zero _))
    set g : ℂ → ℂ := fun w' ↦ (Z *ᵥ ![w', 1]) 0 / (Z *ᵥ ![w', 1]) 1
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) g w :=
      (((hq 0).contDiffAt).div (hq 1).contDiffAt hq₁).restrict_scalars ℝ
    have hgw : x.domain.centeredPoint (f.val, b) w =
        ⟨x.domain.cylinders i, (g w : OnePoint ℂ)⟩ := by
      rw [hpt, OnePoint.ofHomogeneous_eq_coe_div hq₁]
    have hg₀ : g w ≠ 0 := fun h0 ↦ hpunct.1 (by rw [← hpt, hgw, h0])
    obtain ⟨ψ, hψ, hψeq⟩ := Complex.exists_contDiffAt_cylinderExp_mk_eq hg₀ (n := (⊤ : ℕ∞))
    -- Near `w`, the point of `w'` is the point of the cylinder with coordinates `ψ (g w')`.
    have hmk : ∀ᶠ w' in 𝓝 w, (Quotient.mk _ (x.domain.centeredPoint (f.val, b) w') :
        GluedCurve x.domain.data) = x.domain.cylinderPoint i (ψ (g w')) := by
      filter_upwards [((hq 1).continuous.continuousAt (x := w)).eventually_ne hq₁,
        hg.continuousAt.eventually hψeq] with w' h1 h2
      rw [TrajectoryDomain.coe_cylinderPoint, h2, hpt, OnePoint.ofHomogeneous_eq_coe_div h1]
    have heq : ∀ᶠ w' in 𝓝 w, x.branchMap f b w' =
        extChartAt I c (x.u (x.domain.cylinderPoint i (ψ (g w')))) := by
      filter_upwards [hmk] with w' hw'
      rw [branchMap_def, x.domain.normalizationMap_eq_of_mk_eq _ _ hw', Function.comp_apply]
    have hw : x.domain.cylinderPoint i (ψ (g w)) = ⟨_, h⟩ :=
      Subtype.ext (hmk.self_of_nhds).symm
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    refine ContMDiffAt.comp (I' := I) w (by rwa [hw]) ?_
    exact (x.contMDiff_cylinder i).contMDiffAt.comp w (hψ.comp w hg).contMDiffAt
  · -- On a sphere: the branch map is the chart image of the map of the sphere, read at the
    -- point of the centred coordinate, which is smooth in the coordinate.
    have hw : x.sphereMap hv (x.domain.centeredPoint (f.val, b) w).2 = x.u ⟨_, h⟩ := by
      rw [sphereMap_apply]
      refine congrArg x.u (Subtype.ext ?_)
      rw [TrajectoryDomain.coe_spherePoint, ← StableCurve.TreeCurve.fst_centeredPoint]
    rw [show x.branchMap f b = _ from funext (x.branchMap_of_notMem_range f b hv)]
    refine ContMDiffAt.comp (I' := I) w (by rwa [hw]) ?_
    exact (x.contMDiff_sphereMap hv).contMDiffAt.comp w
      (x.domain.contMDiff_centeredPoint_snd (f.val, b)).contMDiffAt

/-- **The branch maps are smooth on a disc where they read `x.u` in the chart.** If, for every
`w` with `‖w‖ < r`, the point of the centred coordinate `w` lies in the punctured domain and the
value of `x.u` there lies in the source of the extended chart at the value at the node, as
`PreTrajectory.exists_pos_branchMap_eq_extChartAt` provides, then the branch map is smooth on
that disc as a real map. -/
theorem contDiffOn_branchMap {r : ℝ} (hr : ∀ w ∈ ball (0 : ℂ) r,
      ∃ h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured,
        x.u ⟨_, h⟩ ∈ (extChartAt I (x.u (x.domain.nodePoint f))).source) :
    ContDiffOn ℝ (⊤ : ℕ∞) (x.branchMap f b) (ball (0 : ℂ) r) := fun w hw ↦
  have ⟨h, hs⟩ := hr w hw
  (x.contDiffAt_branchMap f b h hs).contDiffWithinAt

/-- **A disc on which both branch maps are smooth.** Some `r > 0` is such that both branch maps of
the bubble node `f` read `x.u` in the chart on the disc of radius `r` about `0`
(`PreTrajectory.exists_pos_branchMap_eq_extChartAt`) and are smooth there as real maps. -/
theorem exists_pos_contDiffOn_branchMap :
    ∃ r > 0, (∀ w ∈ ball (0 : ℂ) r, ∀ b,
      ∃ h : Quotient.mk _ (x.domain.centeredPoint (f.val, b) w) ∈ x.domain.punctured,
        x.u ⟨_, h⟩ ∈ (extChartAt I (x.u (x.domain.nodePoint f))).source ∧
          x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩)) ∧
      ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (x.branchMap f b) (ball (0 : ℂ) r) := by
  obtain ⟨r, hr, hball⟩ := x.exists_pos_branchMap_eq_extChartAt f
  refine ⟨r, hr, hball, fun b ↦ x.contDiffOn_branchMap f b fun w hw ↦ ?_⟩
  obtain ⟨h, hs, -⟩ := hball w hw b
  exact ⟨h, hs⟩

end PreTrajectory

end Floer

end SymplecticGeometry

end
