/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BreakNeck
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BubbleNeck.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# The map on the moved domain before pregluing

Let `x` be a thickened trajectory and `g` a gluing parameter with a small motion `hy`. The
preglued map lives on the glued domain `g.glueDomain`, which glues the moved domain
`g.deformDomain`. This file defines the map on the normalization of the moved domain from which
the preglued map is obtained by `TrajectoryDomain.gluePuncturedLift`, piece by piece, for radii
`r` of the neck discs:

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

At a bubble node `f` with `τ = g.nodeParam f ≠ 0`, the map agrees across the plumbing: two points
off the necks (`TreeCurve.offNecks`, for the same radii `r`) on the two sides of `f` with the same
image under `TrajectoryDomain.glueIncl` have the same value. By the plumbing relation they are
the points at centred coordinates `w`, `w'` with `w * w' = τ`, and being off the necks means
`‖τ‖ < r f * ‖w'‖` and `‖τ‖ < r f * ‖w‖`, so `‖w‖ < r f` and `‖w'‖ < r f`: both lie in closed
neck discs, where the two neck maps agree (`GluingParam.bubbleNeckMap_not_div`). This is one case
of the hypothesis of `TrajectoryDomain.gluePuncturedLift_glueIncl`. The compatibility at a glued
break, the preglued map itself and its regularity are later steps.

## Main definitions

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam`:

* `breakNeckLength`, `breakNeckCoord`: the length of the neck of a break and the point of the
  neck at a centred coordinate.
* `bubbleNeckScale`: the scale of the flattening at a bubble node.
* `movedNeckMap`: the neck map of a branch, in the centred coordinate.
* `movedDomainMap`: the map on the normalization of the moved domain.

## Main results

* `movedDomainMap_of_forall_ne`: off the closed neck discs, the map is `x.u` read through the
  domain motion.
* `movedDomainMap_centeredPoint`, `movedDomainMap_centeredPoint_breakNode`,
  `movedDomainMap_centeredPoint_bubble`: in a closed neck disc, it is the neck map of its branch;
  at a break, `BreakChart.neckMap`, and at a bubble node, `GluingParam.bubbleNeckMap`.
* `movedDomainMap_of_breakParam_eq_zero_of_nodeParam_eq_zero`, `movedDomainMap_zero`: the map
  when every parameter vanishes, and at `g = 0`.
* `movedDomainMap_centeredPoint_not_of_mul_eq`, `movedDomainMap_eq_of_glueIncl_eq_bubble`: at a
  bubble node with nonzero parameter, the map takes the same value at points identified by the
  plumbing, in centred coordinates and for points off the necks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.3, for the pregluing at a break, and
  §C.6, for the pregluing at a bubble node.
-/

public noncomputable section

open Set Real TauCeti NodalGluing
open scoped Manifold Matrix OnePoint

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
  classical
  rw [movedDomainMap_def,
    dite_eq_right_of_eq_false (eq_false fun ⟨e, w, he, hw, hp'⟩ ↦ hn e w he hw hp'),
    dite_eq_left_of_eq_true (eq_true hp)]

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
  have he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam (x.domain.breakNode j) ≠ 0 := by
    rw [glueParam_deformDomain]
    exact (TrajectoryDomain.glueParam_breakNode_eq_zero_iff (t := g.nodeParam)
      (ha := g.breakParam_nonneg j)).not.2 hj
  exact (movedDomainMap_centeredPoint hF hy hr he hw).trans (g.movedNeckMap_breakNode hF j b w)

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
    rwa [glueParam_deformDomain, TrajectoryDomain.glueParam_of_notMem_range _ _ _ f.property]
  exact (movedDomainMap_centeredPoint hF hy hr he hw).trans (g.movedNeckMap_bubble hF f b w)

/-- **The map agrees across the plumbing at a bubble node, in centred coordinates.** Let the
radii `r` fit the necks of the moved domain, and let `f` be a bubble node with nonzero node
parameter `τ = g.nodeParam f`. The points at the centred coordinates `w` at the branch `(f, b)`
and `w'` at the branch `(f, !b)`, with `w * w' = τ`, `‖w‖ ≤ r f` and `‖w'‖ ≤ r f`, have the same
value: both lie in closed neck discs, where the two neck maps agree under the plumbing
(`GluingParam.bubbleNeckMap_not_div`). -/
theorem movedDomainMap_centeredPoint_not_of_mul_eq
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    (b : Bool) {w w' : ℂ} (hww : w * w' = g.nodeParam f.val) (hw : ‖w‖ ≤ r f.val)
    (hw' : ‖w'‖ ≤ r f.val) :
    movedDomainMap hF hy r (g.deformDomain.centeredPoint (f.val, !b) w') =
      movedDomainMap hF hy r (g.deformDomain.centeredPoint (f.val, b) w) := by
  have hw0 : w ≠ 0 := left_ne_zero_of_mul (hww ▸ hf)
  have hw'τ : w' = g.nodeParam f.val / w := by rw [← hww, mul_div_cancel_left₀ _ hw0]
  rw [movedDomainMap_centeredPoint_bubble hF hy hr hf _ hw',
    movedDomainMap_centeredPoint_bubble hF hy hr hf _ hw, hw'τ, g.bubbleNeckMap_not_div hf]

/-- The case of `GluingParam.movedDomainMap_eq_of_glueIncl_eq_bubble` where the two points satisfy
the plumbing relation `a * a' = τ * b * b'` in their coordinates `![a, b]` at `(f, b)` and
`![a', b']` at `(f, !b)`. -/
private theorem movedDomainMap_eq_of_mul_eq_bubble
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    {b : Bool} {p q : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : p ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hq : q ∈ g.deformDomain.offNecks g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hps : (flagPoint g.deformDomain.data (f.val, b)).1 = p.1)
    (hqs : (flagPoint g.deformDomain.data (f.val, !b)).1 = q.1)
    (hrel : ((g.deformDomain.centeredCoord (f.val, b)).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 *
        ((g.deformDomain.centeredCoord (f.val, !b)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 0 =
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam f.val *
        ((g.deformDomain.centeredCoord (f.val, b)).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 *
        ((g.deformDomain.centeredCoord (f.val, !b)).adjugate *ᵥ OnePoint.toHomogeneous q.2) 1) :
    movedDomainMap hF hy r p = movedDomainMap hF hy r q := by
  have hτ : g.deformDomain.glueParam g.glueBreakParam g.nodeParam f.val = g.nodeParam f.val := by
    rw [glueParam_deformDomain, TrajectoryDomain.glueParam_of_notMem_range _ _ _ f.property]
  have hpn := StableCurve.TreeCurve.mem_offNecks_iff.1 hp (f.val, b) (hτ ▸ hf)
    (by rw [Marking.specialPoint_inl]; exact hps)
  have hqn := StableCurve.TreeCurve.mem_offNecks_iff.1 hq (f.val, !b) (hτ ▸ hf)
    (by rw [Marking.specialPoint_inl]; exact hqs)
  set u := (g.deformDomain.centeredCoord (f.val, b)).adjugate *ᵥ OnePoint.toHomogeneous p.2
  set u' := (g.deformDomain.centeredCoord (f.val, !b)).adjugate *ᵥ OnePoint.toHomogeneous q.2
  rw [hτ] at hrel hpn hqn
  set τ := g.nodeParam f.val
  -- Both coordinates are nonzero vectors.
  have hne : ∀ e (z : OnePoint ℂ),
      (g.deformDomain.centeredCoord e).adjugate *ᵥ OnePoint.toHomogeneous z ≠ 0 := fun e z ↦
    mt (Matrix.eq_zero_of_mulVec_eq_zero
      (Matrix.det_adjugate_ne_zero (g.deformDomain.det_centeredCoord_ne_zero e)))
      (OnePoint.toHomogeneous_ne_zero z)
  -- If `b = 0` then `a ≠ 0`, so `a' = 0`, and the other point is not off the neck.
  have hone : ∀ {v v' : Fin 2 → ℂ}, v ≠ 0 → v 0 * v' 0 = τ * v 1 * v' 1 →
      ‖τ‖ * ‖v' 1‖ < r f.val * ‖v' 0‖ → v 1 ≠ 0 := fun {v v'} hv hvv hv' h1 ↦ by
    have h0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, h1])
    rw [h1, mul_zero, zero_mul] at hvv
    rw [(mul_eq_zero.1 hvv).resolve_left h0, norm_zero, mul_zero] at hv'
    exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).not_gt hv'
  have hu1 : u 1 ≠ 0 := hone (hne _ _) hrel hqn
  have hu'1 : u' 1 ≠ 0 := hone (hne _ _) (by linear_combination hrel) hpn
  -- With `w' = a' / b'`, `w * w' = τ` and `‖τ‖ * ‖b'‖ < r * ‖a'‖` give `‖w‖ < r`.
  have hlt : ∀ {w : ℂ} {v : Fin 2 → ℂ}, v 1 ≠ 0 → w * (v 0 / v 1) = τ →
      ‖τ‖ * ‖v 1‖ < r f.val * ‖v 0‖ → ‖w‖ ≤ r f.val := fun {w v} h1 hw hv ↦ by
    have hv1 := norm_pos_iff.2 h1
    have hw' : 0 < ‖v 0 / v 1‖ := norm_pos_iff.2 (right_ne_zero_of_mul (hw ▸ hf))
    rw [← hw, norm_mul, show ‖v 0‖ = ‖v 0 / v 1‖ * ‖v 1‖ by
      rw [norm_div, div_mul_cancel₀ _ hv1.ne'], ← mul_assoc] at hv
    exact (lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right hv hv1.le) hw'.le).le
  have hww : u 0 / u 1 * (u' 0 / u' 1) = τ := by
    field_simp
    linear_combination hrel
  rw [← g.deformDomain.centeredPoint_adjugate_centeredCoord_mulVec_div hps hu1,
    ← g.deformDomain.centeredPoint_adjugate_centeredCoord_mulVec_div hqs hu'1]
  exact (movedDomainMap_centeredPoint_not_of_mul_eq hF hy hr hf b hww (hlt hu'1 hww hqn)
    (hlt hu1 (by rw [mul_comm]; exact hww) hpn)).symm

/-- **The map agrees across the plumbing at a bubble node.** Let the radii `r` fit the necks of
the moved domain, and let `f` be a bubble node with nonzero node parameter. Two points `p` and
`q` off the necks, on the components of the flag points of `(f, b)` and of `(f, !b)`, with the
same image in the glued domain under `TrajectoryDomain.glueIncl`, have the same value.

By the plumbing relation (`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`), either
`p = q`, or they are the points at centred coordinates `w` and `w'` with `w * w' = τ`; since both
are off the necks, `‖w‖ < r f` and `‖w'‖ < r f`, so both lie in the closed neck discs
(`GluingParam.movedDomainMap_centeredPoint_not_of_mul_eq`). -/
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
  have hτ : g.deformDomain.glueParam g.glueBreakParam g.nodeParam f.val ≠ 0 := by
    rwa [glueParam_deformDomain, TrajectoryDomain.glueParam_of_notMem_range _ _ _ f.property]
  -- The branch `(f, b)` is the only branch from the component of `p` to that of `q`.
  have huniq : ∀ e : (serreGraph g.deformDomain.data).E,
      (serreGraph g.deformDomain.data).src e = p.1 →
        (serreGraph g.deformDomain.data).tgt e = q.1 → e = (f.val, b) := fun e hs ht ↦
    g.deformDomain.isTree.isAcyclic.eq_of_src_eq_of_tgt_eq (hs.trans hps.symm) (ht.trans hqs.symm)
  rcases (hr.smoothingIncl_eq_smoothingIncl_iff g.deformDomain.specialVector_ne_zero hp hq).1
      ((TrajectoryDomain.glueIncl_eq_glueIncl_iff h ha).1 hpq) with
    rfl | ⟨f', s, hf', rfl, rfl⟩ | ⟨e, -, hs, ht, hrel⟩
  · rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (f', s)
      (by rw [serreGraph_src, Marking.specialPoint_inl])
      (by rw [SerreGraph.tgt_def, serreGraph_rev, serreGraph_src, Marking.specialPoint_inl]))
    exact absurd hf' hτ
  · obtain rfl := huniq e hs ht
    exact movedDomainMap_eq_of_mul_eq_bubble hF hy hr hf hp hq hps hqs hrel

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

end SymplecticGeometry.Floer.ThickenedTrajectory

end
