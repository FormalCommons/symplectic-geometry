/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BreakNeck
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BubbleNeck.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Core
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Lift
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.CenteredIncl
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Arg

/-!
# The preglued map

Let `x` be a thickened trajectory and `g` a gluing parameter with a small motion `hy`. The
preglued map lives on the glued domain `g.glueDomain`, which glues the moved domain
`g.deformDomain`. This file defines it (`ThickenedTrajectory.pregluedMap`) as the punctured lift
`TrajectoryDomain.gluePuncturedLift` of a map on the normalization of the moved domain, which it
first defines piece by piece, for radii `r` of the neck discs:

* in the closed neck disc of radius `r e.1` at a branch `e` of a node with nonzero gluing
  parameter, at the centred coordinate `w` of `g.deformDomain`, the map is a neck map read in `w`
  (`GluingParam.movedNeckMap`):
  - at a branch of the break `j`, the neck map `BreakChart.neckMap` of the chart data
    `x.breakChart hF j`, with the length `R = -log (a j) / 2` of the neck for the break parameter
    `a j = g.breakParam j` (`GluingParam.breakNeckLength`), at the point `(σ, t)` of the neck
    (`GluingParam.breakNeckCoord`). On the cylinder `j`, whose flag point of the break is at `∞`,
    `w = 1 / z` and `z = e^{2π (s + i t)}`, so `σ = s - R`, with `s` minus the first cylindrical
    coordinate `(Complex.cylinderCoord w).1 = log ‖w‖ / (2π)` of `w`; on the cylinder
    `j + 1`, where the flag point is at `0`, `w = z` and `σ = s + R`. The shift `R` on either side
    is that of `TrajectoryDomain.glueIncl_cylinders_cylinderExp`: the two sides are glued when
    their heights differ by `-log (a j) = 2 R`, so both read one function of the glued cylinder;
  - at a branch of a bubble node `f`, the neck map `GluingParam.bubbleNeckMap` of
    `Gluing/BubbleNeck/Basic.lean` at the scale `ρ = √‖τ‖` for the node parameter
    `τ = g.nodeParam f` (`GluingParam.bubbleNeckScale`). For `‖τ‖ ≤ r f ^ 2 / 4` and
    `r f < 4 x.bubbleNeckRadius f`, the conditions `2 ρ ≤ ‖w‖` of the outer end and
    `2 ρ ≤ ‖τ / w‖` of the inner end of the flattening hold near the circles `‖w‖ = r f` and
    `‖w‖ = ‖τ‖ / r f`, where the neck map agrees with `x.u` read through the motion
    (`GluingParam.bubbleNeckMap_eq_of_two_mul_le_norm` and its `_div` version);
* everywhere else, `x.u (v, (g.domainMotion hy v)⁻¹ w)`, read as a point of the punctured domain
  of `x.domain` (`GluingParam.mk_domainMotion_symm_mem_punctured`), and a constant where that point
  is not in the punctured domain.

When the radii fit the necks, the closed neck discs are pairwise disjoint, with unique centred
coordinates (`StableCurve.TreeCurve.NeckDiscs.eq_of_centeredPoint_eq`), so each point lies in at
most one piece, and the lemmas below give the value on each piece. Nodes and breaks with
vanishing parameter get no neck piece: when all parameters vanish, the map is `x.u` read through
the motion, and at `g = 0` it is `x.u`.

At a glued break, the neck maps of the two branches agree across the plumbing, and hence so does
the map: two points off the necks on the two sides of the break with the same image under
`TrajectoryDomain.glueIncl` are at centred coordinates `w`, `w'` with `w w' = a j ^ (2π)`, both
inside the neck discs (`StableCurve.TreeCurve.NeckDiscs.exists_centeredPoint_of_smoothingIncl_eq`),
so no smallness beyond radii that fit the necks is needed. At a bubble node
`f` with `τ = g.nodeParam f ≠ 0`, the map itself agrees across the plumbing: two points off the
necks (`TreeCurve.offNecks`, for the same radii `r`) on the two sides of `f` with the same image
under `TrajectoryDomain.glueIncl` have the same value. They are the points at centred coordinates
`w`, `w'` with `w * w' = τ` and `‖w‖, ‖w'‖ < r f`
(`TreeCurve.NeckDiscs.exists_centeredPoint_of_smoothingIncl_eq`), so both lie in closed neck
discs, where the two neck maps agree (`GluingParam.bubbleNeckMap_not_div`). At a node with vanishing
gluing parameter the two flag points are identified, and the map takes the same value at both:
neither lies in a neck disc (`StableCurve.TreeCurve.NeckDiscs.centeredPoint_ne_flagPoint`), and
both read `x.u` at the node of `x.domain` (`GluingParam.mk_domainMotion_symm_flagPoint`). By the
plumbing relation (`StableCurve.TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`) these
three cases are all, so the map satisfies the hypothesis of
`TrajectoryDomain.gluePuncturedLift_glueIncl`, and the preglued map takes at the image of each
point off the necks the value of the map there.

Near a point of an open neck disc, the map read in the centred coordinate of its branch is the
neck map, so, the centred coordinate being a chart
(`StableCurve.TreeCurve.contMDiffAt_comp_centeredPoint_iff`), the map is as smooth there as the
neck map. In the neck of a bubble node `f` with `τ = g.nodeParam f ≠ 0` and
`r f < 4 x.bubbleNeckRadius f`, a point off the necks has a centred coordinate `w` with
`‖τ‖ / r f < ‖w‖ < r f`, where the neck map is smooth
(`GluingParam.contMDiffOn_bubbleNeckMap`), and so is the map. In the neck of a glued break, a
point off the necks is read at a point of the neck where the neck map is smooth, for small
parameter and radius, up to an integer shift of `t` from the jump of `Complex.arg`, which the
neck map does not see. Its regularity elsewhere is a later step.

## Main definitions

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam`:

* `breakNeckLength`, `breakNeckCoord`: the length of the neck of a break and the point of the
  neck at a centred coordinate.
* `bubbleNeckScale`: the scale of the flattening at a bubble node.
* `movedNeckMap`: the neck map of a branch, in the centred coordinate.
* `movedDomainMap`: the map on the normalization of the moved domain.

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory`:

* `pregluedMap`: the preglued map on the punctured glued domain.

## Main results

* `movedDomainMap_eq_normalizationMap_of_forall_ne`: off the closed neck discs, the map is `x.u`
  on the normalization of `x.domain` (`TrajectoryDomain.normalizationMap`), read through the
  inverse of the domain motion.
* `movedDomainMap_of_forall_ne`: off the closed neck discs, the map is `x.u` read through the
  domain motion.
* `movedDomainMap_centeredPoint`, `movedDomainMap_centeredPoint_breakNode`,
  `movedDomainMap_centeredPoint_bubble`: in a closed neck disc, it is the neck map of its branch;
  at a break, `BreakChart.neckMap`, and at a bubble node, `GluingParam.bubbleNeckMap`.
* `movedDomainMap_comp_centeredPoint_eventuallyEq`, `contMDiffAt_movedDomainMap_centeredPoint_iff`:
  near a point of an open neck disc, the map read in the centred coordinate is the neck map of
  its branch, and the map is as smooth there as the neck map.
* `contMDiffAt_movedDomainMap_centeredPoint_bubble`,
  `contMDiffAt_movedDomainMap_centeredPoint_breakNode`: the map is smooth at the points off the
  necks in the open neck disc of a bubble node with nonzero parameter, and of a glued break.
* `exists_breakNeckCoord_eq_of_mul_eq`: at a glued break, the points of the neck of the two
  branches at two centred coordinates `w`, `w'` that the plumbing identifies, `w w' = a j ^ (2π)`,
  have the same first coordinate and second coordinates that differ by an integer.
* `movedNeckMap_breakNode_eq_of_mul_eq`: at a glued break, the neck maps of the two branches
  agree at two centred coordinates `w`, `w'` that the plumbing identifies.
* `movedNeckMap_bubble_eq_of_mul_eq`: at a bubble node with nonzero parameter `τ`, the neck maps
  of the two branches agree at two centred coordinates with `w w' = τ`.
* `movedDomainMap_eq_of_glueIncl_eq`: at a node with nonzero gluing parameter where the neck maps
  of the two branches agree at centred coordinates that the plumbing identifies, the map takes
  the same value at two points off the necks on the two sides with the same image in the glued
  domain; the results at a break and at a bubble node below are its cases.
* `movedDomainMap_eq_of_glueIncl_eq_breakNode`: at a glued break, the map takes the same value
  at two points off the necks on the two sides of the break with the same image in the glued
  domain.
* `movedDomainMap_of_breakParam_eq_zero_of_nodeParam_eq_zero`, `movedDomainMap_zero`: the map
  when every parameter vanishes, and at `g = 0`.
* `movedDomainMap_centeredPoint_not_of_mul_eq`, `movedDomainMap_eq_of_glueIncl_eq_bubble`: at a
  bubble node with nonzero parameter, the map takes the same value at points identified by the
  plumbing, in centred coordinates and for points off the necks.
* `movedDomainMap_flagPoint_not`, `movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks`: the map takes
  the same value at the two flag points of a node with vanishing parameter, and at any two points
  off the necks with the same image in the glued domain, at any node.
* `pregluedMap_glueIncl`: the preglued map at the image of a point off the necks is the map on
  the moved domain there, and `eq_pregluedMap`: a map with these values is the preglued map;
  `pregluedMap_glueIncl_of_forall_ne`,
  `pregluedMap_centeredIncl_breakNode`, `pregluedMap_centeredIncl_bubble`:
  so it is `x.u` read through the domain motion off the neck discs, `BreakChart.neckMap` on the
  neck of a glued break and `GluingParam.bubbleNeckMap` on the neck of a bubble node.
* `pregluedMap_zero`: at `g = 0`, the preglued map is `x.u`, through
  `GluingParam.glueDomainZeroIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.3, for the pregluing at a break, and
  §C.6, for the pregluing at a bubble node.
-/

public noncomputable section

open Set Real TauCeti NodalGluing
open scoped Manifold OnePoint

namespace SymplecticGeometry.Floer.ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam)

/-! ### The neck pieces -/

/-- **The length of the neck of a break**: `R = -log (a j) / 2` for the break parameter
`a j = g.breakParam j`, so that `a j = e^{-2R}` for `a j > 0`
(`GluingParam.exp_neg_two_mul_breakNeckLength`). -/
def breakNeckLength (j : Fin x.domain.length) : ℝ :=
  -Real.log (g.breakParam j) / 2

theorem breakNeckLength_def (j : Fin x.domain.length) :
    g.breakNeckLength j = -Real.log (g.breakParam j) / 2 :=
  (rfl)

/-- For a positive break parameter `a j`, `e^{-2R} = a j` with `R = g.breakNeckLength j`. -/
theorem exp_neg_two_mul_breakNeckLength {j : Fin x.domain.length} (hj : 0 < g.breakParam j) :
    Real.exp (-2 * g.breakNeckLength j) = g.breakParam j := by
  rw [breakNeckLength_def, show -2 * (-Real.log (g.breakParam j) / 2) = Real.log (g.breakParam j)
    by ring, Real.exp_log hj]

open scoped Classical in
/-- **The point of the neck of a break at a centred coordinate.** For the side `b` of the break
`j` and the centred coordinate `w`: on the side of the cylinder `j` (the side of
`x.domain.breakBranch j`), where `w = 1 / z` for `z = e^{2π (s + i t)}`, the point
`(s - R, t) = (-(Complex.cylinderCoord w).1 - R, -arg w / (2π))`; on the side of the cylinder
`j + 1`, where `w = z`, the point `(s + R, t) = ((Complex.cylinderCoord w).1 + R, arg w / (2π))`.
Here `R = g.breakNeckLength j`, and `arg w / (2π)` is the representative of the second
cylindrical coordinate of `w` that `Complex.exp_two_pi_mul_cylinderCoord` uses. -/
def breakNeckCoord (j : Fin x.domain.length) (b : Bool) (w : ℂ) : ℝ × ℝ :=
  if b = (x.domain.breakBranch j).2 then
    (-(Complex.cylinderCoord w).1 - g.breakNeckLength j, -Complex.arg w / (2 * π))
  else ((Complex.cylinderCoord w).1 + g.breakNeckLength j, Complex.arg w / (2 * π))

open scoped Classical in
theorem breakNeckCoord_def (j : Fin x.domain.length) (b : Bool) (w : ℂ) :
    g.breakNeckCoord j b w =
      if b = (x.domain.breakBranch j).2 then
        (-(Complex.cylinderCoord w).1 - g.breakNeckLength j, -Complex.arg w / (2 * π))
      else ((Complex.cylinderCoord w).1 + g.breakNeckLength j, Complex.arg w / (2 * π)) :=
  (rfl)

theorem breakNeckCoord_of_eq {j : Fin x.domain.length} {b : Bool}
    (hb : b = (x.domain.breakBranch j).2) (w : ℂ) :
    g.breakNeckCoord j b w =
      (-(Complex.cylinderCoord w).1 - g.breakNeckLength j, -Complex.arg w / (2 * π)) := by
  classical
  rw [breakNeckCoord_def, ite_eq_left_of_eq_true _ _ (eq_true hb)]

theorem breakNeckCoord_of_ne {j : Fin x.domain.length} {b : Bool}
    (hb : b ≠ (x.domain.breakBranch j).2) (w : ℂ) :
    g.breakNeckCoord j b w =
      ((Complex.cylinderCoord w).1 + g.breakNeckLength j, Complex.arg w / (2 * π)) := by
  classical
  rw [breakNeckCoord_def, ite_eq_right_of_eq_false _ _ (eq_false hb)]

/-- **The scale of the flattening at a bubble node**: `√‖τ‖` for the node parameter
`τ = g.nodeParam f`, positive when `τ ≠ 0` (`GluingParam.bubbleNeckScale_pos`). -/
def bubbleNeckScale (f : x.domain.Flag) : ℝ :=
  Real.sqrt ‖g.nodeParam f‖

theorem bubbleNeckScale_def (f : x.domain.Flag) :
    g.bubbleNeckScale f = Real.sqrt ‖g.nodeParam f‖ :=
  (rfl)

theorem bubbleNeckScale_nonneg (f : x.domain.Flag) : 0 ≤ g.bubbleNeckScale f := by
  rw [bubbleNeckScale_def]
  exact Real.sqrt_nonneg _

/-- The scale of the flattening at a bubble node with nonzero node parameter is positive. -/
theorem bubbleNeckScale_pos {f : x.domain.Flag} (hf : g.nodeParam f ≠ 0) :
    0 < g.bubbleNeckScale f := by
  rw [bubbleNeckScale_def]
  exact Real.sqrt_pos.2 (norm_pos_iff.2 hf)

/-- The square of the scale of the flattening at a bubble node is `‖τ‖`. -/
@[simp]
theorem bubbleNeckScale_sq (f : x.domain.Flag) : g.bubbleNeckScale f ^ 2 = ‖g.nodeParam f‖ := by
  rw [bubbleNeckScale_def]
  exact Real.sq_sqrt (norm_nonneg _)

open scoped Classical in
/-- **The neck map of a branch, in its centred coordinate.** For the branch `e` and the centred
coordinate `w`: if `e` is over the node of the break `j`, the neck map `BreakChart.neckMap` of
the chart data `x.breakChart hF j` with the length `g.breakNeckLength j`, at the point
`g.breakNeckCoord j e.2 w`; if `e` is over a bubble node, the neck map
`GluingParam.bubbleNeckMap` of its side at the scale `g.bubbleNeckScale e.1`. -/
def movedNeckMap (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (e : x.domain.Flag × Bool) (w : ℂ) : M :=
  if hj : e.1 ∈ range x.domain.breakNode then
    (x.breakChart hF hj.choose).neckMap (g.breakNeckLength hj.choose)
      (g.breakNeckCoord hj.choose e.2 w)
  else g.bubbleNeckMap ⟨e.1, hj⟩ e.2 (g.bubbleNeckScale e.1) w

open scoped Classical in
theorem movedNeckMap_def (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (e : x.domain.Flag × Bool) (w : ℂ) :
    g.movedNeckMap hF e w =
      if hj : e.1 ∈ range x.domain.breakNode then
        (x.breakChart hF hj.choose).neckMap (g.breakNeckLength hj.choose)
          (g.breakNeckCoord hj.choose e.2 w)
      else g.bubbleNeckMap ⟨e.1, hj⟩ e.2 (g.bubbleNeckScale e.1) w :=
  (rfl)

/-- At a branch of the break `j`, the neck map of the branch is `BreakChart.neckMap`. -/
theorem movedNeckMap_breakNode (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (j : Fin x.domain.length) (b : Bool) (w : ℂ) :
    g.movedNeckMap hF (x.domain.breakNode j, b) w =
      (x.breakChart hF j).neckMap (g.breakNeckLength j) (g.breakNeckCoord j b w) := by
  classical
  have hj : x.domain.breakNode j ∈ range x.domain.breakNode := ⟨j, rfl⟩
  rw [movedNeckMap_def, dite_eq_left_of_eq_true (eq_true hj)]
  have hk := x.domain.breakNode_injective hj.choose_spec
  generalize hj.choose = k at hk ⊢
  subst hk
  rfl

/-- At a branch of a bubble node `f`, the neck map of the branch is `GluingParam.bubbleNeckMap`
at the scale `g.bubbleNeckScale f`. -/
theorem movedNeckMap_bubble (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}) (b : Bool)
    (w : ℂ) : g.movedNeckMap hF (f.val, b) w = g.bubbleNeckMap f b (g.bubbleNeckScale f.val) w := by
  classical
  rw [movedNeckMap_def, dite_eq_right_of_eq_false (eq_false f.property)]

/-- **The points of the neck at two centred coordinates that the plumbing identifies.** For a
positive break parameter `a j = g.breakParam j` and two centred coordinates `w`, `w'` with
`w * w' = a j ^ (2π)`, the point `g.breakNeckCoord j b w` of the side `b` and the point
`g.breakNeckCoord j (!b) w'` of the other side have the same first coordinate, and second
coordinates that differ by an integer `n`. -/
theorem exists_breakNeckCoord_eq_of_mul_eq {j : Fin x.domain.length} (hj : 0 < g.breakParam j)
    {w w' : ℂ} (hww : w * w' = ((g.breakParam j ^ (2 * π) : ℝ) : ℂ)) (b : Bool) :
    ∃ n : ℤ, g.breakNeckCoord j b w =
      ((g.breakNeckCoord j (!b) w').1, (g.breakNeckCoord j (!b) w').2 + n) := by
  -- The case where `b` is the side of the cylinder `j`; the other follows by exchanging `w`, `w'`.
  have key : ∀ {w w' : ℂ}, w * w' = ((g.breakParam j ^ (2 * π) : ℝ) : ℂ) →
      ∀ {b : Bool}, b = (x.domain.breakBranch j).2 → ∃ n : ℤ, g.breakNeckCoord j b w =
        ((g.breakNeckCoord j (!b) w').1, (g.breakNeckCoord j (!b) w').2 + n) := by
    intro w w' hww b hb
    have hpos : 0 < g.breakParam j ^ (2 * π) := Real.rpow_pos_of_pos hj _
    have hw : w ≠ 0 := by
      rintro rfl
      rw [zero_mul, eq_comm, Complex.ofReal_eq_zero] at hww
      exact hpos.ne' hww
    have hw' : w' ≠ 0 := by
      rintro rfl
      rw [mul_zero, eq_comm, Complex.ofReal_eq_zero] at hww
      exact hpos.ne' hww
    -- `w w'` is the positive real `a j ^ (2π)`, with cylindrical coordinates `(log (a j), 0)`.
    have hc := Complex.cylinderCoord_mul hw hw'
    rw [hww, Complex.cylinderCoord_ofReal_of_nonneg hpos.le, Real.log_rpow hj] at hc
    have h₁ := congrArg Prod.fst hc
    have h₂ := congrArg Prod.snd hc
    rw [Prod.fst_add, Complex.cylinderCoord_fst, Complex.cylinderCoord_fst] at h₁
    rw [Prod.snd_add, Complex.cylinderCoord_snd, Complex.cylinderCoord_snd, ← AddCircle.coe_add,
      eq_comm, AddCircle.coe_eq_zero_iff] at h₂
    obtain ⟨n, hn⟩ := h₂
    rw [zsmul_eq_mul, mul_one] at hn
    have hb' : (!b) ≠ (x.domain.breakBranch j).2 := by simp [hb]
    refine ⟨-n, ?_⟩
    rw [breakNeckCoord_of_eq g hb, breakNeckCoord_of_ne g hb', Complex.cylinderCoord_fst,
      Complex.cylinderCoord_fst, breakNeckLength_def]
    refine Prod.ext ?_ ?_
    · field_simp at h₁ ⊢
      linarith
    · push_cast
      field_simp at hn ⊢
      linarith
  by_cases hb : b = (x.domain.breakBranch j).2
  · exact key hww hb
  · have hb' : (!b) = (x.domain.breakBranch j).2 := by
      revert hb
      cases b <;> cases (x.domain.breakBranch j).2 <;> simp
    obtain ⟨n, hn⟩ := key (w := w') (w' := w) (by rwa [mul_comm]) hb'
    rw [Bool.not_not] at hn
    refine ⟨-n, ?_⟩
    rw [hn]
    refine Prod.ext rfl ?_
    push_cast
    ring

/-- **The neck maps of the two branches of a glued break agree across the plumbing.** For a
positive break parameter `a j = g.breakParam j` and two centred coordinates `w`, `w'` that the
plumbing of the break identifies, `w * w' = a j ^ (2π)`, the neck map of the branch
`(x.domain.breakNode j, b)` at `w` equals that of the other branch `(x.domain.breakNode j, !b)`
at `w'`: the two points of the neck have the same first coordinate, and second coordinates that
differ by an integer (`GluingParam.exists_breakNeckCoord_eq_of_mul_eq`). -/
theorem movedNeckMap_breakNode_eq_of_mul_eq (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    {j : Fin x.domain.length} (hj : 0 < g.breakParam j) {w w' : ℂ}
    (hww : w * w' = ((g.breakParam j ^ (2 * π) : ℝ) : ℂ)) (b : Bool) :
    g.movedNeckMap hF (x.domain.breakNode j, b) w =
      g.movedNeckMap hF (x.domain.breakNode j, !b) w' := by
  obtain ⟨n, hn⟩ := g.exists_breakNeckCoord_eq_of_mul_eq hj hww b
  rw [movedNeckMap_breakNode, movedNeckMap_breakNode, hn, BreakChart.neckMap_add_int]

/-- **The neck maps of the two branches of a bubble node agree across the plumbing.** For a
bubble node `f` with nonzero node parameter `τ = g.nodeParam f` and two centred coordinates `w`,
`w'` that the plumbing of the node identifies, `w * w' = τ`, the neck map of the branch `(f, b)`
at `w` equals that of the other branch `(f, !b)` at `w'` (`GluingParam.bubbleNeckMap_not_div`). -/
theorem movedNeckMap_bubble_eq_of_mul_eq (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    {w w' : ℂ} (hww : w * w' = g.nodeParam f.val) (b : Bool) :
    g.movedNeckMap hF (f.val, b) w = g.movedNeckMap hF (f.val, !b) w' := by
  have hw'τ : w' = g.nodeParam f.val / w := by
    rw [← hww, mul_div_cancel_left₀ _ (left_ne_zero_of_mul (hww ▸ hf))]
  rw [movedNeckMap_bubble, movedNeckMap_bubble, hw'τ, g.bubbleNeckMap_not_div hf]

/-! ### The map on the moved domain -/

variable {g}

open scoped Classical in
/-- **The map on the normalization of the moved domain, before pregluing.** For chart data of
dimension `hF`, a small motion `hy` and radii `r` of the neck discs: at a point
`p = g.deformDomain.centeredPoint e w` of the closed neck disc of radius `r e.1`
at a branch `e` of a node with nonzero gluing parameter, the neck map of `e` at `w`
(`GluingParam.movedNeckMap`); at any other point `p = (v, w)`, the value of `x.u` at
`(v, (g.domainMotion hy v)⁻¹ w)` when that point lies in the punctured domain of `x.domain`, and
the value `x.cylinderMap 0 0` of `x.u` at the point `(0, 0)` of the cylinder `0` otherwise. -/
def movedDomainMap (hF : Module.finrank ℝ F = Module.finrank ℝ E) (hy : g.IsSmallMotion)
    (r : x.domain.Flag → ℝ) (p : Σ _ : g.deformDomain.V, OnePoint ℂ) : M :=
  if hn : ∃ e : x.domain.Flag × Bool, ∃ w : ℂ,
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 ∧ ‖w‖ ≤ r e.1 ∧
        g.deformDomain.centeredPoint e w = p then
    g.movedNeckMap hF hn.choose hn.choose_spec.choose
  else if hp : Quotient.mk (gluedRelSetoid x.domain.data)
      ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ ∈ x.domain.punctured then
    x.u ⟨_, hp⟩
  else x.cylinderMap 0 0

open scoped Classical in
theorem movedDomainMap_def (hF : Module.finrank ℝ F = Module.finrank ℝ E) (hy : g.IsSmallMotion)
    (r : x.domain.Flag → ℝ) (p : Σ _ : g.deformDomain.V, OnePoint ℂ) :
    movedDomainMap hF hy r p =
      if hn : ∃ e : x.domain.Flag × Bool, ∃ w : ℂ,
          g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 ∧ ‖w‖ ≤ r e.1 ∧
            g.deformDomain.centeredPoint e w = p then
        g.movedNeckMap hF hn.choose hn.choose_spec.choose
      else if hp : Quotient.mk (gluedRelSetoid x.domain.data)
          ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ ∈ x.domain.punctured then
        x.u ⟨_, hp⟩
      else x.cylinderMap 0 0 :=
  (rfl)

variable (hF : Module.finrank ℝ F = Module.finrank ℝ E) (hy : g.IsSmallMotion)
  {r : x.domain.Flag → ℝ}

/-- **The map off the neck discs, on the normalization.** At a point `p = (v, w)` that lies in no
closed neck disc of radius `r e.1` at a branch `e` of a node with nonzero gluing parameter, the
map on the moved domain is `x.u` on the normalization of `x.domain`, with the value
`x.cylinderMap 0 0` off the punctured domain, at `(v, (g.domainMotion hy v)⁻¹ w)`. -/
theorem movedDomainMap_eq_normalizationMap_of_forall_ne {p : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hn : ∀ (e : x.domain.Flag × Bool) (w : ℂ),
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 → ‖w‖ ≤ r e.1 →
        g.deformDomain.centeredPoint e w ≠ p) :
    movedDomainMap hF hy r p = x.domain.normalizationMap x.u (x.cylinderMap 0 0)
      ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ := by
  classical
  rw [movedDomainMap_def,
    dite_eq_right_of_eq_false (eq_false fun ⟨e, w, he, hw, hp'⟩ ↦ hn e w he hw hp'),
    TrajectoryDomain.normalizationMap_def]

/-- **The map off the neck discs.** At a point `p = (v, w)` that lies in no closed neck disc of
radius `r e.1` at a branch `e` of a node with nonzero gluing parameter, and whose point
`(v, (g.domainMotion hy v)⁻¹ w)` lies in the punctured domain of `x.domain`, the map is the value
of `x.u` there. -/
theorem movedDomainMap_of_forall_ne {p : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hn : ∀ (e : x.domain.Flag × Bool) (w : ℂ),
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 → ‖w‖ ≤ r e.1 →
        g.deformDomain.centeredPoint e w ≠ p)
    (hp : Quotient.mk (gluedRelSetoid x.domain.data)
      ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ ∈ x.domain.punctured) :
    movedDomainMap hF hy r p = x.u ⟨_, hp⟩ := by
  rw [movedDomainMap_eq_normalizationMap_of_forall_ne hF hy hn,
    TrajectoryDomain.normalizationMap_of_mem]

/-- **The map in a neck disc.** If the radii `r` fit the necks of the moved domain, then at the
point of the centred coordinate `w` at a branch `e` of a node with nonzero gluing parameter, with
`‖w‖ ≤ r e.1`, the map is the neck map of `e` at `w`. -/
theorem movedDomainMap_centeredPoint
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {e : x.domain.Flag × Bool} (he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0)
    {w : ℂ} (hw : ‖w‖ ≤ r e.1) :
    movedDomainMap hF hy r (g.deformDomain.centeredPoint e w) = g.movedNeckMap hF e w := by
  classical
  have hn : ∃ e' : x.domain.Flag × Bool, ∃ w' : ℂ,
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e'.1 ≠ 0 ∧ ‖w'‖ ≤ r e'.1 ∧
        g.deformDomain.centeredPoint e' w' = g.deformDomain.centeredPoint e w :=
    ⟨e, w, he, hw, rfl⟩
  rw [movedDomainMap_def, dite_eq_left_of_eq_true (eq_true hn)]
  obtain ⟨-, hw', he'⟩ := hn.choose_spec.choose_spec
  obtain ⟨h₁, h₂⟩ := hr.eq_of_centeredPoint_eq hw' hw he'
  exact congrArg₂ (g.movedNeckMap hF) h₁ h₂

/-- **The map on the neck disc of a glued break.** If the radii `r` fit the necks of the moved
domain and the break parameter of the break `j` is nonzero, then at the point of the centred
coordinate `w` at a branch `(x.domain.breakNode j, b)` of the break, with `‖w‖ ≤ r`, the map is
the neck map `BreakChart.neckMap` of the chart data `x.breakChart hF j`, with the length
`g.breakNeckLength j`, at the point `g.breakNeckCoord j b w` of the neck. -/
theorem movedDomainMap_centeredPoint_breakNode
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {j : Fin x.domain.length} (hj : g.breakParam j ≠ 0) (b : Bool) {w : ℂ}
    (hw : ‖w‖ ≤ r (x.domain.breakNode j)) :
    movedDomainMap hF hy r (g.deformDomain.centeredPoint (x.domain.breakNode j, b) w) =
      (x.breakChart hF j).neckMap (g.breakNeckLength j) (g.breakNeckCoord j b w) := by
  exact (movedDomainMap_centeredPoint hF hy hr
    (g.glueParam_deformDomain_breakNode_ne_zero_iff.2 hj) hw).trans
    (g.movedNeckMap_breakNode hF j b w)

/-- **The map on the neck disc of a bubble node.** If the radii `r` fit the necks of the moved
domain and the node parameter of the bubble node `f` is nonzero, then at the point of the centred
coordinate `w` at a branch `(f, b)`, with `‖w‖ ≤ r f`, the map is the neck map
`GluingParam.bubbleNeckMap` of the side `b` at the scale `g.bubbleNeckScale f`. -/
theorem movedDomainMap_centeredPoint_bubble
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ r f.val) :
    movedDomainMap hF hy r (g.deformDomain.centeredPoint (f.val, b) w) =
      g.bubbleNeckMap f b (g.bubbleNeckScale f.val) w := by
  have he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam f.val ≠ 0 := by
    rwa [g.glueParam_deformDomain_of_notMem_range f.property]
  exact (movedDomainMap_centeredPoint hF hy hr he hw).trans (g.movedNeckMap_bubble hF f b w)

/-- **The map near a point of an open neck disc is the neck map.** If the radii `r` fit the necks
of the moved domain, and `e` is a branch of a node with nonzero gluing parameter, then near each
`w` with `‖w‖ < r e.1` the map read in the centred coordinate of `e` is the neck map of `e`: the
open disc is a neighbourhood of `w`, and on the closed disc the map is the neck map
(`GluingParam.movedDomainMap_centeredPoint`). -/
theorem movedDomainMap_comp_centeredPoint_eventuallyEq
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {e : x.domain.Flag × Bool} (he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0)
    {w : ℂ} (hw : ‖w‖ < r e.1) :
    movedDomainMap hF hy r ∘ g.deformDomain.centeredPoint e =ᶠ[nhds w] g.movedNeckMap hF e :=
  Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)) fun _ hw' ↦
    movedDomainMap_centeredPoint hF hy hr he (mem_ball_zero_iff.1 hw').le

/-- **In an open neck disc, the map is as smooth as the neck map.** If the radii `r` fit the necks
of the moved domain, and `e` is a branch of a node with nonzero gluing parameter, then for
`‖w‖ < r e.1` the map is `C^n` at the point at the centred coordinate `w` of `e` exactly when the
neck map of `e` is `C^n` at `w`: near `w` the map read in the centred coordinate is the neck map
(`GluingParam.movedDomainMap_comp_centeredPoint_eventuallyEq`), and the centred coordinate is a
chart (`StableCurve.TreeCurve.contMDiffAt_comp_centeredPoint_iff`). -/
theorem contMDiffAt_movedDomainMap_centeredPoint_iff
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {e : x.domain.Flag × Bool} (he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0)
    {w : ℂ} (hw : ‖w‖ < r e.1) {n : WithTop ℕ∞} :
    ContMDiffAt 𝓘(ℝ, ℂ) I n (movedDomainMap hF hy r) (g.deformDomain.centeredPoint e w) ↔
      ContMDiffAt 𝓘(ℝ, ℂ) I n (g.movedNeckMap hF e) w :=
  g.deformDomain.contMDiffAt_comp_centeredPoint_iff.symm.trans
    (movedDomainMap_comp_centeredPoint_eventuallyEq hF hy hr he hw).contMDiffAt_iff

/-- **The map is smooth in the neck of a bubble node.** Let the radii `r` fit the necks of the
moved domain, and let `f` be a bubble node with nonzero node parameter `τ = g.nodeParam f` and
`r f < 4 x.bubbleNeckRadius f`. Then the map is smooth at each point off the necks inside the open
neck disc of a branch `(f, b)`, at a centred coordinate `w` with `‖w‖ < r f`. Off the necks
`‖τ‖ < r f ‖w‖` (`StableCurve.TreeCurve.norm_lt_mul_norm_of_centeredPoint_mem_offNecks`), so near
`w` the coordinate is nonzero with `‖w‖ < 4 x.bubbleNeckRadius f` and
`‖τ / w‖ < 4 x.bubbleNeckRadius f`, where the neck map `GluingParam.bubbleNeckMap` is smooth
(`GluingParam.contMDiffOn_bubbleNeckMap`). -/
theorem contMDiffAt_movedDomainMap_centeredPoint_bubble
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    (hrf : r f.val < 4 * x.bubbleNeckRadius f) (b : Bool) {w : ℂ}
    (hp : g.deformDomain.centeredPoint (f.val, b) w ∈ g.deformDomain.offNecks
      g.deformDomain.centeredCoord (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hw : ‖w‖ < r f.val) :
    ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (movedDomainMap hF hy r)
      (g.deformDomain.centeredPoint (f.val, b) w) := by
  have hτ := g.glueParam_deformDomain_of_notMem_range f.property
  have he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam f.val ≠ 0 := hτ ▸ hf
  have hwτ := StableCurve.TreeCurve.norm_lt_mul_norm_of_centeredPoint_mem_offNecks hp he
  rw [hτ] at hwτ
  refine (contMDiffAt_movedDomainMap_centeredPoint_iff hF hy hr (e := (f.val, b)) he hw).2 ?_
  rw [show g.movedNeckMap hF (f.val, b) = g.bubbleNeckMap f b (g.bubbleNeckScale f.val) from
    funext (g.movedNeckMap_bubble hF f b)]
  -- The coordinates with `‖τ‖ < r f ‖w'‖` and `‖w'‖ < r f` form an open set around `w`, inside
  -- the set where the neck map is smooth.
  have hU : IsOpen {w' : ℂ | ‖g.nodeParam f.val‖ < r f.val * ‖w'‖ ∧ ‖w'‖ < r f.val} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_norm)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsub : {w' : ℂ | ‖g.nodeParam f.val‖ < r f.val * ‖w'‖ ∧ ‖w'‖ < r f.val} ⊆
      {w' | w' ≠ 0 ∧ ‖w'‖ < 4 * x.bubbleNeckRadius f ∧
        ‖g.nodeParam f.val / w'‖ < 4 * x.bubbleNeckRadius f} := by
    rintro w' ⟨h₁, h₂⟩
    have hw' : 0 < ‖w'‖ := by
      refine (norm_nonneg w').lt_of_ne fun h ↦ ?_
      rw [← h, mul_zero] at h₁
      exact (norm_nonneg _).not_gt h₁
    refine ⟨norm_pos_iff.1 hw', h₂.trans hrf, ?_⟩
    rw [norm_div, div_lt_iff₀ hw']
    exact h₁.trans_le (mul_le_mul_of_nonneg_right hrf.le hw'.le)
  exact ((g.contMDiffOn_bubbleNeckMap b).mono hsub).contMDiffAt (hU.mem_nhds ⟨hwτ, hw⟩)

/-- **The map is smooth in the neck of a glued break.** Let the radii `r` fit the necks of the
moved domain and let `j` be a break with parameter `a = g.breakParam j ≠ 0`, neck length `R` and
radius `ρ = r (x.domain.breakNode j)`. If the neck map of `x.breakChart hF j`, of heights `a₁`,
`a₂`, with length `R` is `C^n` on the neck `a₁ - R < s < a₂ + R` (as for small `a`,
`BreakChart.eventually_contMDiffOn_neckMap`), and `a₁ ≤ -log ρ / (2π)`, `log ρ / (2π) ≤ a₂`, then
the map is `C^n` at each point off the necks at a centred coordinate `w` of a branch of `j` with
`‖w‖ < ρ`, where `g.breakNeckCoord j b w` is in the neck, up to a jump of `t` the map ignores. -/
theorem contMDiffAt_movedDomainMap_centeredPoint_breakNode
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {j : Fin x.domain.length} (hj : g.breakParam j ≠ 0) {n : WithTop ℕ∞}
    (hR : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n ((x.breakChart hF j).neckMap (g.breakNeckLength j))
      (Ioo ((x.breakChart hF j).a₁ - g.breakNeckLength j)
        ((x.breakChart hF j).a₂ + g.breakNeckLength j) ×ˢ univ))
    (ha₁ : (x.breakChart hF j).a₁ ≤ -(Real.log (r (x.domain.breakNode j)) / (2 * π)))
    (ha₂ : Real.log (r (x.domain.breakNode j)) / (2 * π) ≤ (x.breakChart hF j).a₂)
    (b : Bool) {w : ℂ}
    (hp : g.deformDomain.centeredPoint (x.domain.breakNode j, b) w ∈ g.deformDomain.offNecks
      g.deformDomain.centeredCoord (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hw : ‖w‖ < r (x.domain.breakNode j)) :
    ContMDiffAt 𝓘(ℝ, ℂ) I n (movedDomainMap hF hy r)
      (g.deformDomain.centeredPoint (x.domain.breakNode j, b) w) := by
  have ha : 0 < g.breakParam j := (g.breakParam_nonneg j).lt_of_ne' hj
  have he := g.glueParam_deformDomain_breakNode_ne_zero_iff.2 hj
  have hwa := StableCurve.TreeCurve.norm_lt_mul_norm_of_centeredPoint_mem_offNecks hp he
  have hpow : 0 < g.breakParam j ^ (2 * π) := Real.rpow_pos_of_pos ha _
  rw [glueParam_deformDomain, TrajectoryDomain.glueParam_breakNode, Complex.norm_real,
    Real.norm_of_nonneg hpow.le] at hwa
  have hw₀ : 0 < ‖w‖ := pos_of_mul_pos_right (hpow.trans hwa) ((norm_nonneg w).trans hw.le)
  have hc₁ : Real.log ‖w‖ / (2 * π) < Real.log (r (x.domain.breakNode j)) / (2 * π) :=
    div_lt_div_of_pos_right (Real.log_lt_log hw₀ hw) two_pi_pos
  have hc₂ : Real.log (g.breakParam j) <
      Real.log (r (x.domain.breakNode j)) / (2 * π) + Real.log ‖w‖ / (2 * π) := by
    rw [← add_div, lt_div_iff₀ two_pi_pos, mul_comm, ← Real.log_rpow ha,
      ← Real.log_mul (hw₀.trans hw).ne' hw₀.ne']
    exact Real.log_lt_log hpow hwa
  -- On either side the point of the neck is `(ε (c + R), ε arg w / (2π))` with `ε = ±1`.
  obtain ⟨ε, hε, hcoord⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ w', g.breakNeckCoord j b w' =
      (ε * (Real.log ‖w'‖ / (2 * π) + g.breakNeckLength j), ε * Complex.arg w' / (2 * π)) := by
    by_cases hb : b = (x.domain.breakBranch j).2
    · exact ⟨-1, Or.inr rfl, fun w' ↦ by
        rw [breakNeckCoord_of_eq g hb, Complex.cylinderCoord_fst]; ext <;> simp only <;> ring⟩
    · exact ⟨1, Or.inl rfl, fun w' ↦ by
        rw [breakNeckCoord_of_ne g hb, Complex.cylinderCoord_fst]; ext <;> simp only <;> ring⟩
  refine (contMDiffAt_movedDomainMap_centeredPoint_iff hF hy hr he hw).2 <|
    ContMDiffAt.congr_of_eventuallyEq ?_ <| Filter.Eventually.of_forall fun w' ↦
      (g.movedNeckMap_breakNode hF j b w').trans (congrArg _ (hcoord w'))
  refine contMDiffAt_comp_prodMk_arg (G := fun q : ℝ × ℝ ↦
      (x.breakChart hF j).neckMap (g.breakNeckLength j) (q.1, ε * q.2 / (2 * π)))
    (fun p a ↦ ?_) (fun a ↦ ?_) ?_ (norm_pos_iff.1 hw₀)
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, ε * (a + 2 * π) / (2 * π) = ε * a / (2 * π) + m :=
      hε.elim (fun h ↦ ⟨1, by subst h; field_simp; push_cast; ring⟩)
        (fun h ↦ ⟨-1, by subst h; field_simp; push_cast; ring⟩)
    simp only [hm, BreakChart.neckMap_add_int]
  · refine (hR.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨?_, trivial⟩)).comp (_, a)
      (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).div_const _)).contMDiff.contMDiffAt
    rw [breakNeckLength_def]
    rcases hε with rfl | rfl <;> constructor <;> linarith
  · exact contDiffAt_const.mul ((((contDiffAt_norm ℝ (norm_pos_iff.1 hw₀)).log
      hw₀.ne').div_const _).add contDiffAt_const)

/-- **The map agrees across the plumbing at a bubble node, in centred coordinates.** Let the
radii `r` fit the necks of the moved domain, and let `f` be a bubble node with nonzero node
parameter `τ = g.nodeParam f`. The points at the centred coordinates `w` at the branch `(f, b)`
and `w'` at the branch `(f, !b)`, with `w * w' = τ`, `‖w‖ ≤ r f` and `‖w'‖ ≤ r f`, have the same
value: both lie in closed neck discs, where the two neck maps agree under the plumbing
(`GluingParam.movedNeckMap_bubble_eq_of_mul_eq`). -/
theorem movedDomainMap_centeredPoint_not_of_mul_eq
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    (b : Bool) {w w' : ℂ} (hww : w * w' = g.nodeParam f.val) (hw : ‖w‖ ≤ r f.val)
    (hw' : ‖w'‖ ≤ r f.val) :
    movedDomainMap hF hy r (g.deformDomain.centeredPoint (f.val, !b) w') =
      movedDomainMap hF hy r (g.deformDomain.centeredPoint (f.val, b) w) := by
  have he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam f.val ≠ 0 := by
    rwa [g.glueParam_deformDomain_of_notMem_range f.property]
  exact (movedDomainMap_centeredPoint hF hy hr (e := (f.val, !b)) he hw').trans
    ((g.movedNeckMap_bubble_eq_of_mul_eq hF hf hww b).symm.trans
      (movedDomainMap_centeredPoint hF hy hr (e := (f.val, b)) he hw).symm)

/-- **The map agrees across the plumbing where the neck maps do.** Let the radii `r` fit the necks
of the moved domain, and let `(f, b)` be a branch of a node `f` whose gluing parameter
`τ = g.deformDomain.glueParam g.glueBreakParam g.nodeParam f` is nonzero. Suppose that the neck
maps of `(f, b)` at `w` and of `(f, !b)` at `w'` agree whenever `w * w' = τ` and
`‖w‖, ‖w'‖ ≤ r f`. Then two points `p` and `q` off the necks, on the components of the flag
points of `(f, b)` and of `(f, !b)`, with the same image in the glued domain under
`TrajectoryDomain.glueIncl`, have the same value.

Such points are at centred coordinates `w` at `(f, b)` and `w'` at `(f, !b)` with `w * w' = τ` and
`‖w‖, ‖w'‖ < r f` (`StableCurve.TreeCurve.NeckDiscs.exists_centeredPoint_of_smoothingIncl_eq`),
where the map is the neck map of the branch (`GluingParam.movedDomainMap_centeredPoint`). -/
theorem movedDomainMap_eq_of_glueIncl_eq
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {h : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r} {ha : 0 ≤ g.glueBreakParam}
    {f : x.domain.Flag} {b : Bool}
    (hf : g.deformDomain.glueParam g.glueBreakParam g.nodeParam f ≠ 0)
    (hneck : ∀ w w' : ℂ, w * w' = g.deformDomain.glueParam g.glueBreakParam g.nodeParam f →
      ‖w‖ ≤ r f → ‖w'‖ ≤ r f → g.movedNeckMap hF (f, b) w = g.movedNeckMap hF (f, !b) w')
    {p q : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : p ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hq : q ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hps : (flagPoint g.deformDomain.data (f, b)).1 = p.1)
    (hqs : (flagPoint g.deformDomain.data (f, !b)).1 = q.1)
    (hpq : TrajectoryDomain.glueIncl h ha p = TrajectoryDomain.glueIncl h ha q) :
    movedDomainMap hF hy r p = movedDomainMap hF hy r q := by
  obtain ⟨w, w', rfl, rfl, hww, -, hw, -, hw'⟩ :=
    hr.exists_centeredPoint_of_smoothingIncl_eq (e := (f, b)) hp hq hf
      ((serreGraph_src _).trans hps) ((serreGraph_tgt _).trans hqs)
      ((TrajectoryDomain.glueIncl_eq_glueIncl_iff h ha).1 hpq)
  rw [serreGraph_rev, movedDomainMap_centeredPoint hF hy hr hf hw.le]
  exact (hneck w w' hww hw.le hw'.le).trans
    (movedDomainMap_centeredPoint hF hy hr (e := (f, !b)) hf hw'.le).symm

/-- **The map agrees across the plumbing at a bubble node.** Let the radii `r` fit the necks of
the moved domain, and let `f` be a bubble node with nonzero node parameter. Two points `p` and
`q` off the necks, on the components of the flag points of `(f, b)` and of `(f, !b)`, with the
same image in the glued domain under `TrajectoryDomain.glueIncl`, have the same value.

They are the points at centred coordinates `w` at `(f, b)` and `w'` at `(f, !b)` with
`w * w' = τ` and `‖w‖, ‖w'‖ < r f` (`TreeCurve.NeckDiscs.exists_centeredPoint_of_smoothingIncl_eq`),
where the two neck maps agree under the plumbing
(`GluingParam.movedNeckMap_bubble_eq_of_mul_eq`); this is the case of the branch `(f, b)` of
`GluingParam.movedDomainMap_eq_of_glueIncl_eq`. -/
theorem movedDomainMap_eq_of_glueIncl_eq_bubble
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {h : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r} {ha : 0 ≤ g.glueBreakParam}
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    {b : Bool} {p q : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : p ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hq : q ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hps : (flagPoint g.deformDomain.data (f.val, b)).1 = p.1)
    (hqs : (flagPoint g.deformDomain.data (f.val, !b)).1 = q.1)
    (hpq : TrajectoryDomain.glueIncl h ha p = TrajectoryDomain.glueIncl h ha q) :
    movedDomainMap hF hy r p = movedDomainMap hF hy r q := by
  have hτ := g.glueParam_deformDomain_of_notMem_range f.property
  exact movedDomainMap_eq_of_glueIncl_eq hF hy hr (hτ ▸ hf)
    (fun w w' hww _ _ ↦ g.movedNeckMap_bubble_eq_of_mul_eq hF hf (hτ ▸ hww) b) hp hq hps hqs hpq

/-- **The map agrees across the plumbing at a glued break.** Let the radii `r` fit the necks of
the moved domain, and let `j` be a break with nonzero break parameter `g.breakParam j`. Two points
`p` and `q` off the necks, on the components of the flag points of the branches
`(x.domain.breakNode j, b)` and `(x.domain.breakNode j, !b)`, with the same image in the glued
domain under `TrajectoryDomain.glueIncl`, have the same value.

Such points are at centred coordinates `w` and `w'` with `w * w' = g.breakParam j ^ (2π)`, both
of norm less than `r (x.domain.breakNode j)`
(`StableCurve.TreeCurve.NeckDiscs.exists_centeredPoint_of_smoothingIncl_eq`), so both lie in
closed neck discs, where the neck maps of the two branches agree
(`GluingParam.movedNeckMap_breakNode_eq_of_mul_eq`); this is the case of the
branch `(x.domain.breakNode j, b)` of `GluingParam.movedDomainMap_eq_of_glueIncl_eq`. -/
theorem movedDomainMap_eq_of_glueIncl_eq_breakNode
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {h : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r} {ha : 0 ≤ g.glueBreakParam}
    {j : Fin x.domain.length} (hj : g.breakParam j ≠ 0) {b : Bool}
    {p q : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : p ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hq : q ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hps : (flagPoint g.deformDomain.data (x.domain.breakNode j, b)).1 = p.1)
    (hqs : (flagPoint g.deformDomain.data (x.domain.breakNode j, !b)).1 = q.1)
    (hpq : TrajectoryDomain.glueIncl h ha p = TrajectoryDomain.glueIncl h ha q) :
    movedDomainMap hF hy r p = movedDomainMap hF hy r q := by
  refine movedDomainMap_eq_of_glueIncl_eq hF hy hr
    (g.glueParam_deformDomain_breakNode_ne_zero_iff.2 hj) (fun w w' hww _ _ ↦ ?_)
    hp hq hps hqs hpq
  rw [glueParam_deformDomain, TrajectoryDomain.glueParam_breakNode] at hww
  exact g.movedNeckMap_breakNode_eq_of_mul_eq hF ((g.breakParam_nonneg j).lt_of_ne' hj) hww b

/-- The map takes the same value at two points that lie in no closed neck disc of a node with
nonzero gluing parameter and whose points read through the inverse of the domain motion have the
same class in the glued curve of `x.domain`. -/
private theorem movedDomainMap_eq_of_mk_eq {p q : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hpn : ∀ (e : x.domain.Flag × Bool) (w : ℂ),
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 → ‖w‖ ≤ r e.1 →
        g.deformDomain.centeredPoint e w ≠ p)
    (hqn : ∀ (e : x.domain.Flag × Bool) (w : ℂ),
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 → ‖w‖ ≤ r e.1 →
        g.deformDomain.centeredPoint e w ≠ q)
    (hpq : Quotient.mk (gluedRelSetoid x.domain.data) ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ =
      Quotient.mk (gluedRelSetoid x.domain.data) ⟨q.1, (g.domainMotion hy q.1).symm q.2⟩) :
    movedDomainMap hF hy r p = movedDomainMap hF hy r q := by
  rw [movedDomainMap_eq_normalizationMap_of_forall_ne hF hy hpn,
    movedDomainMap_eq_normalizationMap_of_forall_ne hF hy hqn]
  exact x.domain.normalizationMap_eq_of_mk_eq_mk x.u _ hpq

/-- **The map agrees at the two flag points of a node with vanishing gluing parameter.** If the
radii `r` fit the necks of the moved domain and the gluing parameter of the node `f` vanishes, the
map takes the same value at the flag points of the branches `(f, b)` and `(f, !b)`: neither lies
in a neck disc, and both read `x.u` at the node `f` of `x.domain`. -/
theorem movedDomainMap_flagPoint_not
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {f : x.domain.Flag} (hf : g.deformDomain.glueParam g.glueBreakParam g.nodeParam f = 0)
    (b : Bool) :
    movedDomainMap hF hy r (flagPoint g.deformDomain.data (f, !b)) =
      movedDomainMap hF hy r (flagPoint g.deformDomain.data (f, b)) :=
  movedDomainMap_eq_of_mk_eq hF hy (fun _ _ he hw ↦ hr.centeredPoint_ne_flagPoint
      (fun h ↦ he (by rw [h]; exact hf)) hw)
    (fun _ _ he hw ↦ hr.centeredPoint_ne_flagPoint (fun h ↦ he (by rw [h]; exact hf)) hw)
    ((mk_domainMotion_symm_flagPoint hy (f, !b)).trans
      (mk_domainMotion_symm_flagPoint hy (f, b)).symm)

/-- **The map agrees across the plumbing.** If the radii `r` fit the necks of the moved domain,
the map takes the same value at two points off the necks with the same image in the glued domain
under `TrajectoryDomain.glueIncl`. This is the hypothesis of
`TrajectoryDomain.gluePuncturedLift_glueIncl`.

By the plumbing relation (`StableCurve.TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`),
such points are equal, or the two flag points of a node with vanishing gluing parameter
(`GluingParam.movedDomainMap_flagPoint_not`), or on the two sides of a glued break
(`GluingParam.movedDomainMap_eq_of_glueIncl_eq_breakNode`) or of a bubble node with nonzero node
parameter (`GluingParam.movedDomainMap_eq_of_glueIncl_eq_bubble`). -/
theorem movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {h : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r} {ha : 0 ≤ g.glueBreakParam}
    {p q : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : p ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hq : q ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hpq : TrajectoryDomain.glueIncl h ha p = TrajectoryDomain.glueIncl h ha q) :
    movedDomainMap hF hy r p = movedDomainMap hF hy r q := by
  rcases (hr.smoothingIncl_eq_smoothingIncl_iff g.deformDomain.specialVector_ne_zero hp hq).1
      ((TrajectoryDomain.glueIncl_eq_glueIncl_iff h ha).1 hpq) with
    rfl | ⟨f, s, hf, rfl, rfl⟩ | ⟨⟨f, b⟩, ht, hs, htg, -⟩
  · rfl
  · simp only [StableCurve.TreeCurve.ofHomogeneous_specialVector, Sigma.eta,
      NodalGluing.Marking.specialPoint_inl]
    simpa only [Bool.not_not] using movedDomainMap_flagPoint_not hF hy hr hf (!s)
  · have hps : (flagPoint g.deformDomain.data (f, b)).1 = p.1 := by
      rw [← serreGraph_src]
      exact hs
    have hqs : (flagPoint g.deformDomain.data (f, !b)).1 = q.1 := by
      rw [← htg, SerreGraph.tgt_def, serreGraph_rev, serreGraph_src]
    by_cases hb : f ∈ range x.domain.breakNode
    · obtain ⟨j, rfl⟩ := hb
      have hj : g.breakParam j ≠ 0 := g.glueParam_deformDomain_breakNode_ne_zero_iff.1 ht
      exact movedDomainMap_eq_of_glueIncl_eq_breakNode hF hy hr hj hp hq hps hqs hpq
    · have hf : g.nodeParam (⟨f, hb⟩ : {f : x.domain.Flag // f ∉ range x.domain.breakNode}).val
          ≠ 0 := by
        rwa [← g.glueParam_deformDomain_of_notMem_range hb]
      exact movedDomainMap_eq_of_glueIncl_eq_bubble hF hy hr hf hp hq hps hqs hpq

/-- **The map when every parameter vanishes.** If every break parameter and every node parameter
of `g` vanishes, then at a point `p = (v, w)` whose point `(v, (g.domainMotion hy v)⁻¹ w)` lies in
the punctured domain of `x.domain`, the map is the value of `x.u` there: no node has a neck. -/
theorem movedDomainMap_of_breakParam_eq_zero_of_nodeParam_eq_zero (hb : g.breakParam = 0)
    (hτ : g.nodeParam = 0) {p : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : Quotient.mk (gluedRelSetoid x.domain.data)
      ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ ∈ x.domain.punctured) :
    movedDomainMap hF hy r p = x.u ⟨_, hp⟩ := by
  refine movedDomainMap_of_forall_ne hF hy (fun e w he _ _ ↦ he ?_) hp
  rw [glueParam_deformDomain, hb, hτ, TrajectoryDomain.glueParam_zero, Pi.zero_apply]

/-- **The map at the parameter `0`** is `x.u`: at a point `p` of the normalization of the moved
domain `(0 : x.GluingParam).deformDomain`, whose class lies in the punctured domain of
`x.domain`, the map is the value of `x.u` at that class. -/
theorem movedDomainMap_zero (hy : (0 : x.GluingParam).IsSmallMotion)
    {p : Σ _ : (0 : x.GluingParam).deformDomain.V, OnePoint ℂ}
    (hp : Quotient.mk (gluedRelSetoid x.domain.data) p ∈ x.domain.punctured) :
    movedDomainMap hF hy r p = x.u ⟨_, hp⟩ := by
  have hm : ((0 : x.GluingParam).domainMotion hy p.1).symm p.2 = p.2 := by
    rw [domainMotion_zero hy (v := p.1) y_zero, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq]
  have hp' : Quotient.mk (gluedRelSetoid x.domain.data)
      ⟨p.1, ((0 : x.GluingParam).domainMotion hy p.1).symm p.2⟩ ∈ x.domain.punctured := by
    rwa [hm]
  rw [movedDomainMap_of_breakParam_eq_zero_of_nodeParam_eq_zero hF hy breakParam_zero
    nodeParam_zero hp']
  simp only [hm]
  -- `⟨p.1, p.2⟩` and `p` differ only by the eta rule of `Sigma`, read in the two types of
  -- components `x.domain.V` and `(0 : x.GluingParam).deformDomain.V`, which are the same.
  rfl

end GluingParam

/-! ### The preglued map -/

open GluingParam

variable (hF : Module.finrank ℝ F = Module.finrank ℝ E) {g : x.GluingParam}
  {r : x.domain.Flag → ℝ}
  (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
    (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  (hy : g.IsSmallMotion)

variable (x g) in
/-- **The preglued map** on the punctured glued domain `g.glueDomain ⟨r, hr⟩`, for chart data of
dimension `hF`, radii `r` that fit the necks of the moved domain and a small motion `hy`: the
punctured lift `TrajectoryDomain.gluePuncturedLift` of the map `GluingParam.movedDomainMap` on
the normalization of the moved domain. That map agrees across the plumbing
(`GluingParam.movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks`), so the preglued map sends the
image of each point `p` off the necks to the value of that map at `p`
(`ThickenedTrajectory.pregluedMap_glueIncl`). -/
def pregluedMap : (g.glueDomain ⟨r, hr⟩).punctured → M :=
  TrajectoryDomain.gluePuncturedLift hr ⟨r, hr⟩ g.glueBreakParam_nonneg (movedDomainMap hF hy r)

theorem pregluedMap_def :
    x.pregluedMap hF g hr hy =
      TrajectoryDomain.gluePuncturedLift hr ⟨r, hr⟩ g.glueBreakParam_nonneg
        (movedDomainMap hF hy r) :=
  (rfl)

/-- **The preglued map at the image of a point off the necks.** At the image under
`TrajectoryDomain.glueIncl` of a point `p` off the necks whose class lies in the punctured moved
domain, the preglued map is `GluingParam.movedDomainMap` at `p`. -/
theorem pregluedMap_glueIncl {p : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : p ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hpD : Quotient.mk _ p ∈ g.deformDomain.punctured) :
    x.pregluedMap hF g hr hy ⟨TrajectoryDomain.glueIncl (D := g.deformDomain) ⟨r, hr⟩
      g.glueBreakParam_nonneg p,
      TrajectoryDomain.glueIncl_mem_punctured g.glueBreakParam_nonneg hr hp hpD⟩ =
      movedDomainMap hF hy r p := by
  rw [pregluedMap_def]
  exact TrajectoryDomain.gluePuncturedLift_glueIncl
    (fun p hp _ q hq _ hpq ↦ movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks hF hy hr hp hq hpq)
    hp hpD

/-- **Uniqueness of the preglued map.** A map on the punctured glued domain `g.glueDomain ⟨r, hr⟩`
that sends the image under `TrajectoryDomain.glueIncl` of each point `p` off the necks, whose
class lies in the punctured moved domain, to `GluingParam.movedDomainMap` at `p` is the preglued
map. -/
theorem eq_pregluedMap {u : (g.glueDomain ⟨r, hr⟩).punctured → M}
    (hu : ∀ p (hp : p ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
        (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
      (hpD : Quotient.mk _ p ∈ g.deformDomain.punctured),
        u ⟨TrajectoryDomain.glueIncl (D := g.deformDomain) ⟨r, hr⟩ g.glueBreakParam_nonneg p,
          TrajectoryDomain.glueIncl_mem_punctured g.glueBreakParam_nonneg hr hp hpD⟩ =
          movedDomainMap hF hy r p) :
    u = x.pregluedMap hF g hr hy := by
  rw [pregluedMap_def]
  exact TrajectoryDomain.eq_gluePuncturedLift
    (fun _ hp _ _ hq _ hpq ↦ movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks hF hy hr hp hq hpq)
    hu

/-- **The preglued map off the neck discs.** At the image under `TrajectoryDomain.glueIncl` of a
point `p = (v, w)` off the necks, whose class lies in the punctured moved domain and which lies in
no closed neck disc of radius `r e.1` at a branch `e` of a node with nonzero gluing parameter, the
preglued map is `x.u` at `(v, (g.domainMotion hy v)⁻¹ w)`. -/
theorem pregluedMap_glueIncl_of_forall_ne {p : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : p ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hpD : Quotient.mk _ p ∈ g.deformDomain.punctured)
    (hn : ∀ (e : x.domain.Flag × Bool) (w : ℂ),
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 → ‖w‖ ≤ r e.1 →
        g.deformDomain.centeredPoint e w ≠ p) :
    x.pregluedMap hF g hr hy ⟨TrajectoryDomain.glueIncl (D := g.deformDomain) ⟨r, hr⟩
      g.glueBreakParam_nonneg p,
      TrajectoryDomain.glueIncl_mem_punctured g.glueBreakParam_nonneg hr hp hpD⟩ =
      x.u ⟨_, mk_domainMotion_symm_mem_punctured hy hpD⟩ := by
  rw [pregluedMap_glueIncl hF hr hy hp hpD]
  exact movedDomainMap_of_forall_ne hF hy hn _

/-- **The preglued map on the neck of a glued break.** If the break parameter of the break `j` is
nonzero, then at the point `g.centeredIncl` of the glued domain over the centred coordinate `w`
at a branch `(x.domain.breakNode j, b)`, with `‖w‖ ≤ r (x.domain.breakNode j)`, whose point of
the moved domain is off the necks and has its class in the punctured moved domain, the preglued
map is the neck map `BreakChart.neckMap` of the chart data `x.breakChart hF j`, with the length
`g.breakNeckLength j`, at the point `g.breakNeckCoord j b w` of the neck. -/
theorem pregluedMap_centeredIncl_breakNode {j : Fin x.domain.length}
    (hj : g.breakParam j ≠ 0) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ r (x.domain.breakNode j))
    (hp : g.deformDomain.centeredPoint (x.domain.breakNode j, b) w ∈
      g.deformDomain.offNecks g.deformDomain.centeredCoord
        (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hpD : Quotient.mk _ (g.deformDomain.centeredPoint (x.domain.breakNode j, b) w) ∈
      g.deformDomain.punctured) :
    x.pregluedMap hF g hr hy ⟨g.centeredIncl ⟨r, hr⟩ (x.domain.breakNode j, b) w,
      g.glueIncl_centeredPoint ⟨r, hr⟩ _ w ▸
        TrajectoryDomain.glueIncl_mem_punctured g.glueBreakParam_nonneg hr hp hpD⟩ =
      (x.breakChart hF j).neckMap (g.breakNeckLength j) (g.breakNeckCoord j b w) := by
  refine (congrArg (x.pregluedMap hF g hr hy)
    (Subtype.mk_eq_mk (h' := TrajectoryDomain.glueIncl_mem_punctured g.glueBreakParam_nonneg hr hp
      hpD).2 (g.glueIncl_centeredPoint ⟨r, hr⟩ _ w).symm)).trans ?_
  exact (pregluedMap_glueIncl hF hr hy hp hpD).trans
    (movedDomainMap_centeredPoint_breakNode hF hy hr hj b hw)

/-- **The preglued map on the neck of a bubble node.** If the node parameter of the bubble node
`f` is nonzero, then at the point `g.centeredIncl` of the glued domain over the centred coordinate
`w` at a branch `(f, b)`, with `‖w‖ ≤ r f`, whose point of the moved domain is off the necks and
has its class in the punctured moved domain, the preglued map is the neck map
`GluingParam.bubbleNeckMap` of the side `b` at the scale `g.bubbleNeckScale f`. -/
theorem pregluedMap_centeredIncl_bubble
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ r f.val)
    (hp : g.deformDomain.centeredPoint (f.val, b) w ∈
      g.deformDomain.offNecks g.deformDomain.centeredCoord
        (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hpD : Quotient.mk _ (g.deformDomain.centeredPoint (f.val, b) w) ∈
      g.deformDomain.punctured) :
    x.pregluedMap hF g hr hy ⟨g.centeredIncl ⟨r, hr⟩ (f.val, b) w,
      g.glueIncl_centeredPoint ⟨r, hr⟩ _ w ▸
        TrajectoryDomain.glueIncl_mem_punctured g.glueBreakParam_nonneg hr hp hpD⟩ =
      g.bubbleNeckMap f b (g.bubbleNeckScale f.val) w := by
  refine (congrArg (x.pregluedMap hF g hr hy)
    (Subtype.mk_eq_mk (h' := TrajectoryDomain.glueIncl_mem_punctured g.glueBreakParam_nonneg hr hp
      hpD).2 (g.glueIncl_centeredPoint ⟨r, hr⟩ _ w).symm)).trans ?_
  exact (pregluedMap_glueIncl hF hr hy hp hpD).trans
    (movedDomainMap_centeredPoint_bubble hF hy hr hf b hw)

/-- **The preglued map at the parameter `0` is `x.u`**, read on the punctured domain of `x.domain`
through the isomorphism `GluingParam.glueDomainZeroIso` from the glued domain at `0`. -/
theorem pregluedMap_zero
    (hr : (0 : x.GluingParam).deformDomain.NeckDiscs (0 : x.GluingParam).deformDomain.centeredCoord
      (0 : x.GluingParam).deformDomain.specialVector
      ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
        (0 : x.GluingParam).nodeParam) r)
    (hy : (0 : x.GluingParam).IsSmallMotion) :
    x.pregluedMap hF 0 hr hy =
      x.u ∘ TrajectoryDomain.puncturedHomeomorph (glueDomainZeroIso ⟨r, hr⟩) := by
  refine (eq_pregluedMap hF hr hy fun p hp hpD ↦ ?_).symm
  have hm : ((0 : x.GluingParam).domainMotion hy p.1).symm p.2 = p.2 := by
    rw [domainMotion_zero hy (v := p.1) y_zero, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq]
  have hpx : Quotient.mk (gluedRelSetoid x.domain.data) p ∈ x.domain.punctured := by
    have h := mk_domainMotion_symm_mem_punctured hy hpD
    rw [hm] at h
    exact h
  rw [Function.comp_apply, movedDomainMap_zero hF hy hpx]
  refine congrArg x.u (Subtype.ext ?_)
  rw [TrajectoryDomain.coe_puncturedHomeomorph_apply]
  exact gluedCurveHomeomorph_glueDomainZeroIso_glueIncl _ p

end SymplecticGeometry.Floer.ThickenedTrajectory

end
