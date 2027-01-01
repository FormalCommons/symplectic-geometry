/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation.OnePoint
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation.Family
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation.Limit
import SymplecticGeometry.Topology.Compactification.OnePoint.Nhds
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# The motion of the domain by a gluing parameter

Let `x` be a thickened trajectory, `ρ = x.motionRadius` its motion radius and `g` a gluing
parameter of `x`. The special points of `x.domain` move to their positions in `g.deformDomain`,
and on each component the moved domain is read through the cut-off translation
`z ↦ z + Σ i, χ (z - a i) • d i` of `SymplecticGeometry.cutoffTranslation`, for a bump `χ` of
radii `ρ` and `2 ρ`, the finite special points `a i` of the component and their displacements
`d i`. This file gives these data, the smallness of `g` that the cut-off translation needs, and
the resulting motion of each component.

* `x.motionBump` is the bump `χ`, a `ContDiffBump (0 : ℂ)` of radii `ρ` and `2 ρ`, and
  `x.motionLipschitz` a Lipschitz constant of it.
* `x.motionIndices v` names the finite special points of the component `v`: the branches and marks
  whose special point lies on `v` and is not `∞`. Their positions `x.motionCenter v i` are the
  centres `a i`; the open discs of radius `2 ρ` about them are pairwise disjoint
  (`Floer.ThickenedTrajectory.pairwise_disjoint_ball_motionCenter`).
* `x.motionDisplacement y v i` is the displacement `a'_i - a_i` of the centre `a_i` to the finite
  position `a'_i` of the moved special point `TreeCurve.stratumPoint x.domain y i`. It depends
  only on the parameter `y` of the slice, so that it can be studied as a function of `g.y`.
* `g.IsSmallMotion` asks that every finite special point of `x.domain` stays finite in
  `g.deformDomain` and that, on each component, `L * Σ i, ‖d i‖ < 1 / 2` for the displacements
  `d` of `g.y` and `L = x.motionLipschitz`: the hypothesis of `cutoffTranslation`.

At `g.y = 0` the displacements vanish and `g` is a small motion. Along small gluing parameters
the displacements tend to `0` and the special points stay finite
(`Floer.ThickenedTrajectory.GluingParam.eventually_forall_norm_motionDisplacement_lt_nearZero`),
so that small gluing parameters are small motions
(`Floer.ThickenedTrajectory.GluingParam.eventually_isSmallMotion_nearZero`).

The norms of the glued domain take a radius `ρ₀` below which the discs about the special points
of each component are pairwise disjoint, and the later files take `ρ₀ = ρ / 2`, centred at the
moved positions. Once every displacement is less than `ρ / 2`, the `4 ρ` separation of the
centres and the clearance of the disc about `∞` show that this works: the closed discs of radius
`ρ / 2` about the moved finite special points and the one about `∞` are pairwise disjoint, and
miss the annuli `ρ ≤ ‖z - a i‖ ≤ 2 ρ` where the cut-off translation acts. This holds at
every parameter `y` whose displacements are less than `ρ / 2`
(`Floer.ThickenedTrajectory.pairwise_disjoint_closedBall_motionCenter_add_motionDisplacement`
and its neighbours), so for all small gluing parameters
(`Floer.ThickenedTrajectory.eventually_disjoint_closedBall_motionRadius_div_two_nearZero`).

For a small motion `g`, the domain motion `g.domainMotion hy v` of the component `v` is the
cut-off translation of `ℂ` with these data, extended to the homeomorphism
`SymplecticGeometry.cutoffTranslationOnePoint` of `OnePoint ℂ` that fixes `∞`. It carries each
special point of `x.domain` on `v` to its position in `g.deformDomain`, those at `∞` included
(`Floer.ThickenedTrajectory.GluingParam.domainMotion_specialPoint`,
`Floer.ThickenedTrajectory.GluingParam.domainMotion_flagPoint`); it is the translation by `d i`
on the closed disc of radius `ρ` about `a i`, and its inverse the opposite translation on the
disc about `a i + d i`; it is the identity off the open discs of radius `2 ρ`, near `∞`, near
each point off the closed discs of radius `2 ρ` and so near each extra mark of each datum, as its
inverse is; and it is the identity when `g.y = 0`. Its inverse maps
the punctured moved domain into the punctured domain of `x`
(`Floer.ThickenedTrajectory.GluingParam.mk_domainMotion_symm_mem_punctured`).

The last sections study the motion as a function of the parameter `y` of the slice. Each moved
special point is a fixed Möbius transformation of a point affine in `y`
(`TreeCurve.stratumPoint_def`), so the displacements are holomorphic in `y` where the finite special
points stay finite (`Floer.ThickenedTrajectory.contDiffOn_motionDisplacement`). On the open set
`x.motionParams v` of the parameters of small motion of `v`, the inverse
`x.motionSymm y v` of the cut-off translation is then jointly smooth in `(y, z)`, as an instance of
`SymplecticGeometry.contDiffOn_invFun_add_cutoffDisplacement`; for a small motion `g` it is the
inverse of `g.domainMotion hy v` on `ℂ`. On `OnePoint ℂ` the inverse of the domain motion is
jointly continuous in `(g.y, p)`; at `∞` because, for every small motion `g`, it fixes each
point off the closed discs of radius `2 ρ` about the finite special points. Along small gluing
parameters it tends to the identity in `C¹`, uniformly on `ℂ`
(`SymplecticGeometry.eventually_forall_norm_cutoffTranslation_symm_sub_lt` and its companion for
the derivative, with the displacements tending to `0`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.motionBump`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.motionLipschitz`: the bump and its Lipschitz
  constant.
* `SymplecticGeometry.Floer.ThickenedTrajectory.motionIndices`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.motionCenter`: the finite special points of a
  component.
* `SymplecticGeometry.Floer.ThickenedTrajectory.motionDisplacement`: their displacements.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.IsSmallMotion`: the smallness of a
  gluing parameter for the cut-off translation.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.domainMotion`: the domain motion of
  a small motion on a component.
* `SymplecticGeometry.Floer.ThickenedTrajectory.motionParams`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.motionSymm`: the open set of parameters of small
  motion of a component, and the inverse of the motion on `ℂ` as a function of the parameter.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.domainMotion_specialPoint`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.domainMotion_flagPoint`: the domain
  motion carries the special points to their moved positions.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.domainMotion_eq_add`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.domainMotion_symm_eq_sub`: it is a
  translation near the special points.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.domainMotion_eq_self`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.domainMotion_eventuallyEq_id`: it is
  the identity away from them, in particular near the extra marks.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.domainMotion_zero`: it is the
  identity when no special point moves.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.eventually_isSmallMotion_nearZero`:
  small gluing parameters are small motions.
* `Floer.ThickenedTrajectory.pairwise_disjoint_closedBall_motionCenter_add_motionDisplacement`,
  `Floer.ThickenedTrajectory.disjoint_closedBall_motionCenter_add_motionDisplacement_sdiff`:
  at a parameter that moves each finite special point by less than `ρ / 2`, the discs of radius
  `ρ / 2` about the moved points are pairwise disjoint and miss the annuli where the motion acts.
* `Floer.ThickenedTrajectory.eventually_disjoint_closedBall_motionRadius_div_two_nearZero`:
  for small gluing parameters, the discs of radius `ρ / 2` about the moved special points are
  pairwise disjoint and miss the annuli where the motion acts.
* `Floer.ThickenedTrajectory.contDiffOn_motionDisplacement`: the displacements are holomorphic in
  the parameter where the special points stay finite.
* `Floer.ThickenedTrajectory.contDiffOn_motionSymm`: the inverse of the motion is jointly smooth
  in the parameter and the point on the parameters of small motion; and
  `Floer.ThickenedTrajectory.GluingParam.domainMotion_symm_coe_eq`: it is the inverse of the domain
  motion on `ℂ`.
* `Floer.ThickenedTrajectory.GluingParam.tendsto_domainMotion_symm`: the inverse of the domain
  motion is jointly continuous in `(g.y, p)` on `OnePoint ℂ`.
* `Floer.ThickenedTrajectory.GluingParam.eventually_forall_norm_motionSymm_sub_lt_nearZero`,
  `ThickenedTrajectory.GluingParam.eventually_forall_norm_fderiv_motionSymm_sub_id_lt_nearZero`:
  along small gluing parameters the inverse and its derivative tend to the identity, uniformly on
  `ℂ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.3.
-/

public noncomputable section

open Set Filter Topology Metric TauCeti
open scoped OnePoint NNReal MatrixGroups Manifold

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-! ### The bump -/

/-- **The bump of the motion**: the smooth bump about `0 ∈ ℂ` that is `1` on the closed disc of
radius `ρ = x.motionRadius` and `0` off the open disc of radius `2 ρ`. -/
def motionBump : ContDiffBump (0 : ℂ) where
  rIn := x.motionRadius
  rOut := 2 * x.motionRadius
  rIn_pos := x.motionRadius_pos
  rIn_lt_rOut := by linarith [x.motionRadius_pos]

@[simp]
theorem motionBump_rIn : x.motionBump.rIn = x.motionRadius :=
  (rfl)

@[simp]
theorem motionBump_rOut : x.motionBump.rOut = 2 * x.motionRadius :=
  (rfl)

/-- **A Lipschitz constant of the bump of the motion**, which exists since the bump is smooth with
compact support. -/
def motionLipschitz : ℝ≥0 :=
  (x.motionBump.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    x.motionBump.hasCompactSupport one_ne_zero |>.choose

/-- The bump of the motion is `x.motionLipschitz`-Lipschitz. -/
theorem lipschitzWith_motionBump : LipschitzWith x.motionLipschitz x.motionBump :=
  (x.motionBump.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    x.motionBump.hasCompactSupport one_ne_zero |>.choose_spec

/-! ### The finite special points of a component -/

open scoped Classical in
/-- **The finite special points of a component** `v` of `x.domain`, by their names: the branches
and marks whose special point lies on `v` and is not `∞`. -/
def motionIndices (v : x.domain.V) : Finset (x.domain.Flag × Bool ⊕ Fin 2) :=
  x.domain.marking.componentIndices v \ x.domain.infinityIndices

variable {x} in
@[simp]
theorem mem_motionIndices_iff {v : x.domain.V} {p : x.domain.Flag × Bool ⊕ Fin 2} :
    p ∈ x.motionIndices v ↔
      (x.domain.marking.specialPoint p).1 = v ∧ (x.domain.marking.specialPoint p).2 ≠ ∞ := by
  classical
  simp [motionIndices]

/-- **The position of a finite special point** of the component `v`: the point `a ∈ ℂ` at which
the special point named by `i` lies on `v`. -/
def motionCenter (v : x.domain.V) (i : x.motionIndices v) : ℂ :=
  (OnePoint.ne_infty_iff_exists.1 (mem_motionIndices_iff.1 i.property).2).choose

variable {x}

/-- The special point named by `i ∈ x.motionIndices v` is the point `x.motionCenter v i` of
`v`. -/
theorem specialPoint_eq_motionCenter {v : x.domain.V} (i : x.motionIndices v) :
    x.domain.marking.specialPoint i = ⟨v, (x.motionCenter v i : OnePoint ℂ)⟩ := by
  obtain ⟨hv, hi⟩ := mem_motionIndices_iff.1 i.property
  refine Sigma.ext hv (heq_of_eq ?_)
  exact ((OnePoint.ne_infty_iff_exists.1 hi).choose_spec).symm

/-- The position of a finite special point of the component `v` is a special point of `v`. -/
theorem coe_motionCenter_mem_specialPoints {v : x.domain.V} (i : x.motionIndices v) :
    (x.motionCenter v i : OnePoint ℂ) ∈ x.domain.marking.specialPoints v := by
  have h := x.domain.marking.specialPoint_snd_mem_specialPoints i
  rwa [specialPoint_eq_motionCenter] at h

/-- Distinct finite special points of a component have distinct positions. -/
theorem motionCenter_injective (v : x.domain.V) : Function.Injective (x.motionCenter v) := by
  intro i j hij
  have hi := specialPoint_eq_motionCenter i
  have hj := specialPoint_eq_motionCenter j
  refine Subtype.ext (x.domain.marking.specialPoint_injective ?_)
  rw [hi, hj, hij]

open Function in
/-- **The open discs of radius `2 ρ` about the finite special points of a component are pairwise
disjoint**, for `ρ = x.motionRadius`, in the form that `cutoffTranslation_apply_add` takes. -/
theorem pairwise_disjoint_ball_motionCenter (v : x.domain.V) :
    Pairwise (Disjoint on fun i ↦ ball (x.motionCenter v i) x.motionBump.rOut) := fun i j hij ↦ by
  rw [Function.onFun, motionBump_rOut]
  exact disjoint_ball_motionRadius (coe_motionCenter_mem_specialPoints i)
    (coe_motionCenter_mem_specialPoints j) ((motionCenter_injective v).ne hij)

/-- **An extra mark lies outside the closed discs of radius `2 ρ` about the finite special points
of its component**, for `ρ = x.motionRadius`. -/
theorem notMem_iUnion_closedBall_motionCenter {α : A} {k : Fin α.val.2.r} {v : x.domain.V}
    {m : ℂ}
    (hm : x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k)) = ⟨v, m⟩) :
    m ∉ ⋃ i, closedBall (x.motionCenter v i) (2 * x.motionRadius) := by
  simp only [mem_iUnion, mem_closedBall, not_exists, not_le]
  exact fun i ↦ two_mul_motionRadius_lt_dist_marking_point_inr hm
    (coe_motionCenter_mem_specialPoints i)

/-! ### The displacements -/

variable (x) in
/-- **The displacement of a finite special point** `i` of the component `v` at the parameter `y`
of the slice: `a' - a`, where `a = x.motionCenter v i` and `a'` is the position in `ℂ` of the
moved special point `TreeCurve.stratumPoint x.domain y i`. Where the moved point is `∞`, which
`GluingParam.IsSmallMotion` rules out, it is `0`. -/
def motionDisplacement (y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ) (v : x.domain.V)
    (i : x.motionIndices v) : ℂ :=
  (x.domain.stratumPoint y i).elim (x.motionCenter v i) id - x.motionCenter v i

/-- Where the moved special point `i` is the point `w ∈ ℂ`, its displacement is
`w - x.motionCenter v i`. -/
theorem motionDisplacement_of_stratumPoint_eq_coe {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ}
    {v : x.domain.V} {i : x.motionIndices v} {w : ℂ}
    (h : x.domain.stratumPoint y i = (w : OnePoint ℂ)) :
    x.motionDisplacement y v i = w - x.motionCenter v i := by
  rw [motionDisplacement, h, OnePoint.elim_some, id_eq]

/-- Where the moved special point `i` is `∞`, its displacement is `0`. -/
theorem motionDisplacement_of_stratumPoint_eq_infty {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ}
    {v : x.domain.V} {i : x.motionIndices v} (h : x.domain.stratumPoint y i = ∞) :
    x.motionDisplacement y v i = 0 := by
  rw [motionDisplacement, h, OnePoint.elim_infty, sub_self]

/-- Where the moved special point `i` is finite, it is the point
`x.motionCenter v i + x.motionDisplacement y v i`. -/
theorem coe_motionCenter_add_motionDisplacement {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ}
    {v : x.domain.V} {i : x.motionIndices v} (h : x.domain.stratumPoint y i ≠ ∞) :
    ((x.motionCenter v i + x.motionDisplacement y v i : ℂ) : OnePoint ℂ) =
      x.domain.stratumPoint y i := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
  rw [motionDisplacement_of_stratumPoint_eq_coe hw.symm, add_sub_cancel, hw]

/-- At the parameter `0` no special point moves. -/
@[simp]
theorem motionDisplacement_zero (v : x.domain.V) (i : x.motionIndices v) :
    x.motionDisplacement 0 v i = 0 := by
  rw [motionDisplacement_of_stratumPoint_eq_coe (w := x.motionCenter v i), sub_self]
  rw [StableCurve.TreeCurve.stratumPoint_zero, specialPoint_eq_motionCenter]

variable (x) in
/-- **The parameters of small motion of a component** `v`: those `y` at which every finite special
point of `v` stays finite and the displacements `d` satisfy `L * Σ i, ‖d i‖ < 1 / 2`, for
`L = x.motionLipschitz`. A gluing parameter `g` is a small motion, `g.IsSmallMotion`, when `g.y`
lies in it for every `v`. -/
def motionParams (v : x.domain.V) : Set (x.domain.Flag × Bool ⊕ Fin 2 → ℂ) :=
  {y | (∀ i : x.motionIndices v, x.domain.stratumPoint y i ≠ ∞) ∧
    x.motionLipschitz * ∑ i, ‖x.motionDisplacement y v i‖ < 1 / 2}

theorem mem_motionParams_iff {v : x.domain.V} {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ} :
    y ∈ x.motionParams v ↔ (∀ i : x.motionIndices v, x.domain.stratumPoint y i ≠ ∞) ∧
      x.motionLipschitz * ∑ i, ‖x.motionDisplacement y v i‖ < 1 / 2 :=
  Iff.rfl

namespace GluingParam

variable (g : x.GluingParam)

/-- Where the moved special point `i` is finite, `x.motionCenter v i + x.motionDisplacement g.y v i`
is a special point of the component `v` of the moved domain `g.deformDomain`. -/
theorem coe_motionCenter_add_motionDisplacement_mem_specialPoints_deformDomain
    {v : x.domain.V} {i : x.motionIndices v} (h : x.domain.stratumPoint g.y i ≠ ∞) :
    ((x.motionCenter v i + x.motionDisplacement g.y v i : ℂ) : OnePoint ℂ) ∈
      g.deformDomain.marking.specialPoints v := by
  rw [coe_motionCenter_add_motionDisplacement h, specialPoints_deformDomain]
  exact mem_image_of_mem _ (mem_motionIndices_iff.1 i.property).1

/-! ### Small motions -/

/-- **A small motion**: on each component `v`, `g.y` is a parameter of small motion
(`motionParams`), that is, every finite special point of `v` stays finite in `g.deformDomain` and
the displacements `d = x.motionDisplacement g.y v` satisfy `L * Σ i, ‖d i‖ < 1 / 2` for
`L = x.motionLipschitz`, the smallness under which the cut-off translation
`cutoffTranslation x.motionBump (x.motionCenter v) d` is defined. -/
def IsSmallMotion : Prop :=
  ∀ v : x.domain.V, g.y ∈ x.motionParams v

variable {g}

theorem isSmallMotion_iff : g.IsSmallMotion ↔ ∀ v : x.domain.V, g.y ∈ x.motionParams v :=
  Iff.rfl

/-- The parameter of a small motion is a parameter of small motion of each component. -/
theorem IsSmallMotion.y_mem_motionParams (hy : g.IsSmallMotion) (v : x.domain.V) :
    g.y ∈ x.motionParams v :=
  isSmallMotion_iff.1 hy v

/-- Under a small motion, each finite special point of `x.domain` stays finite. -/
theorem IsSmallMotion.stratumPoint_ne_infty (hy : g.IsSmallMotion) {v : x.domain.V}
    (i : x.motionIndices v) : x.domain.stratumPoint g.y i ≠ ∞ :=
  (mem_motionParams_iff.1 (hy.y_mem_motionParams v)).1 i

/-- Under a small motion, the displacements on each component meet the smallness condition of
`cutoffTranslation`. -/
theorem IsSmallMotion.mul_sum_norm_lt (hy : g.IsSmallMotion) (v : x.domain.V) :
    x.motionLipschitz * ∑ i, ‖x.motionDisplacement g.y v i‖ < 1 / 2 :=
  (mem_motionParams_iff.1 (hy.y_mem_motionParams v)).2

/-- A gluing parameter that moves no special point, `g.y = 0`, is a small motion. -/
theorem isSmallMotion_of_y_eq_zero (hg : g.y = 0) : g.IsSmallMotion := by
  refine isSmallMotion_iff.2 fun v ↦ mem_motionParams_iff.2 ⟨fun i ↦ ?_, ?_⟩
  · rw [hg, StableCurve.TreeCurve.stratumPoint_zero, specialPoint_eq_motionCenter]
    exact OnePoint.coe_ne_infty _
  · simp [hg]

/-- The gluing parameter `0` is a small motion. -/
theorem isSmallMotion_zero : (0 : x.GluingParam).IsSmallMotion :=
  isSmallMotion_of_y_eq_zero y_zero

/-! ### Small gluing parameters -/

variable (x)

/-- **Along small gluing parameters the displacements tend to `0`**: for every `ε > 0`, every
small enough gluing parameter keeps each finite special point of `x.domain` finite and moves it by
less than `ε`. -/
theorem eventually_forall_norm_motionDisplacement_lt_nearZero {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in nearZero x, ∀ (v : x.domain.V) (i : x.motionIndices v),
      x.domain.stratumPoint g.y i ≠ ∞ ∧ ‖x.motionDisplacement g.y v i‖ < ε := by
  refine eventually_all.2 fun v ↦ eventually_all.2 fun i ↦ ?_
  have ht : Tendsto (fun g : x.GluingParam ↦ x.domain.stratumPoint g.y i) (nearZero x)
      (𝓝 (x.motionCenter v i : OnePoint ℂ)) := by
    simpa [specialPoint_eq_motionCenter] using tendsto_stratumPoint_nearZero x i
  obtain ⟨w, hev, hw⟩ := OnePoint.exists_tendsto_of_tendsto_coe ht
  filter_upwards [hev, hw (ball_mem_nhds _ hε)] with g h1 h2
  rw [motionDisplacement_of_stratumPoint_eq_coe h1, ← dist_eq_norm]
  exact ⟨h1 ▸ OnePoint.coe_ne_infty _, h2⟩

/-- **Along small gluing parameters the displacements on each component tend to `0`.** -/
theorem tendsto_motionDisplacement_nearZero (v : x.domain.V) :
    Tendsto (fun g : x.GluingParam ↦ x.motionDisplacement g.y v) (nearZero x) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [eventually_forall_norm_motionDisplacement_lt_nearZero x hε] with g hg
  rw [Pi.zero_apply, dist_zero_right]
  exact (hg v i).2

/-- **Small gluing parameters are small motions.** -/
theorem eventually_isSmallMotion_nearZero : ∀ᶠ g in nearZero x, g.IsSmallMotion := by
  have hopen (v : x.domain.V) : ∀ᶠ g in nearZero x,
      x.motionLipschitz * ∑ i, ‖x.motionDisplacement g.y v i‖ < 1 / 2 :=
    tendsto_motionDisplacement_nearZero x v
      ((isOpen_setOf_mul_sum_norm_lt (x.motionLipschitz : ℝ)).mem_nhds (by simp))
  filter_upwards [eventually_forall_norm_motionDisplacement_lt_nearZero x one_pos,
    eventually_all.2 hopen] with g hg hs
  exact isSmallMotion_iff.2 fun v ↦ mem_motionParams_iff.2 ⟨fun i ↦ (hg v i).1, hs v⟩

/-! ### The domain motion -/

variable {x}

variable (g) in
/-- **The domain motion** of a small motion `g` on the component `v` of `x.domain`: the
homeomorphism of `OnePoint ℂ` that is the cut-off translation
`z ↦ z + Σ i, χ (z - a i) • d i` on `ℂ` and fixes `∞`, for the bump `χ = x.motionBump`, the
finite special points `a = x.motionCenter v` of `v` and their displacements
`d = x.motionDisplacement g.y v`. It carries each special point of `x.domain` on `v` to its
position in `g.deformDomain` (`domainMotion_specialPoint`). -/
def domainMotion (hy : g.IsSmallMotion) (v : x.domain.V) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  cutoffTranslationOnePoint x.motionBump (x.motionCenter v) (x.motionDisplacement g.y v)
    x.lipschitzWith_motionBump (hy.mul_sum_norm_lt v)

variable (hy : g.IsSmallMotion) (v : x.domain.V)

theorem domainMotion_def :
    g.domainMotion hy v =
      cutoffTranslationOnePoint x.motionBump (x.motionCenter v) (x.motionDisplacement g.y v)
        x.lipschitzWith_motionBump (hy.mul_sum_norm_lt v) :=
  (rfl)

/-- On `ℂ`, the domain motion is the cut-off translation by the displacements. -/
theorem domainMotion_coe (z : ℂ) :
    g.domainMotion hy v z = ↑(z +
      cutoffDisplacement x.motionBump (x.motionCenter v) (x.motionDisplacement g.y v) z) := by
  rw [domainMotion_def, cutoffTranslationOnePoint_coe]

/-- On `ℂ`, the inverse of the domain motion is the inverse of the cut-off translation by the
displacements. -/
theorem domainMotion_symm_coe (z : ℂ) :
    (g.domainMotion hy v).symm z =
      ↑((cutoffTranslation x.motionBump (x.motionCenter v) (x.motionDisplacement g.y v)
        x.lipschitzWith_motionBump (hy.mul_sum_norm_lt v) (n := 1) le_rfl).symm z) := by
  rw [domainMotion_def, cutoffTranslationOnePoint_symm_coe _ _ le_rfl]

/-- The domain motion fixes `∞`. -/
@[simp]
theorem domainMotion_infty : g.domainMotion hy v ∞ = ∞ := by
  rw [domainMotion_def, cutoffTranslationOnePoint_infty]

/-- The inverse of the domain motion fixes `∞`. -/
@[simp]
theorem domainMotion_symm_infty : (g.domainMotion hy v).symm ∞ = ∞ := by
  rw [domainMotion_def, cutoffTranslationOnePoint_symm_infty]

variable {v}

/-- **The domain motion is the translation by the displacement near a finite special point**:
on the closed disc of radius `ρ = x.motionRadius` about the position `a = x.motionCenter v i` of
the finite special point `i`, it is `z ↦ z + d`, for the displacement
`d = x.motionDisplacement g.y v i = a' - a` to its moved position `a'`. -/
theorem domainMotion_eq_add {i : x.motionIndices v} {z : ℂ}
    (hz : z ∈ closedBall (x.motionCenter v i) x.motionRadius) :
    g.domainMotion hy v z = ↑(z + x.motionDisplacement g.y v i) := by
  rw [domainMotion_coe, cutoffDisplacement_eq_of_mem_closedBall
    (pairwise_disjoint_ball_motionCenter v) (by rwa [motionBump_rIn])]

/-- **The inverse of the domain motion is the opposite translation near a moved special point**:
on the closed disc of radius `ρ = x.motionRadius` about the moved position `a' = a + d` of the
finite special point `i`, it is `w ↦ w - d`, for `a = x.motionCenter v i` and the displacement
`d = x.motionDisplacement g.y v i`. -/
theorem domainMotion_symm_eq_sub {i : x.motionIndices v} {w : ℂ}
    (hw : w ∈ closedBall (x.motionCenter v i + x.motionDisplacement g.y v i) x.motionRadius) :
    (g.domainMotion hy v).symm w = ↑(w - x.motionDisplacement g.y v i) := by
  rw [Homeomorph.symm_apply_eq, domainMotion_eq_add (i := i), sub_add_cancel]
  rw [mem_closedBall, dist_eq_norm] at hw ⊢
  rwa [sub_sub, add_comm]

/-- The domain motion carries the position of a finite special point `i` to its moved
position `x.motionCenter v i + x.motionDisplacement g.y v i`. -/
theorem domainMotion_motionCenter (i : x.motionIndices v) :
    g.domainMotion hy v (x.motionCenter v i) =
      ↑(x.motionCenter v i + x.motionDisplacement g.y v i) :=
  g.domainMotion_eq_add hy (mem_closedBall_self x.motionRadius_pos.le)

/-- **The domain motion is the identity off the discs about the finite special points**: it
fixes each point of `ℂ` outside the open discs of radius `2 ρ`, `ρ = x.motionRadius`, about the
finite special points of `v`. It also fixes `∞` (`domainMotion_infty`). -/
theorem domainMotion_eq_self {z : ℂ}
    (hz : z ∉ ⋃ i, ball (x.motionCenter v i) (2 * x.motionRadius)) :
    g.domainMotion hy v z = z := by
  rw [domainMotion_coe, cutoffDisplacement_eq_zero (by rwa [motionBump_rOut]), add_zero]

/-- The inverse of the domain motion fixes each point of `ℂ` outside the open discs of radius
`2 ρ`, `ρ = x.motionRadius`, about the finite special points of `v`. -/
theorem domainMotion_symm_eq_self {z : ℂ}
    (hz : z ∉ ⋃ i, ball (x.motionCenter v i) (2 * x.motionRadius)) :
    (g.domainMotion hy v).symm z = z := by
  rw [Homeomorph.symm_apply_eq, domainMotion_eq_self hy hz]

/-- On a component with a special point at `∞`, the inverse of the domain motion fixes each
point `z` of `ℂ` with `1 / (2 ρ) ≤ ‖z‖`, `ρ = x.motionRadius`: such a point lies outside the
discs of radius `2 ρ` about the finite special points (`norm_add_two_mul_motionRadius_lt`). -/
theorem domainMotion_symm_eq_self_of_le_norm (hinf : ∞ ∈ x.domain.marking.specialPoints v)
    {z : ℂ} (hz : 1 / (2 * x.motionRadius) ≤ ‖z‖) :
    (g.domainMotion hy v).symm z = z := by
  refine domainMotion_symm_eq_self hy ?_
  simp only [mem_iUnion, mem_ball, not_exists, not_lt]
  intro i
  have hlt := norm_add_two_mul_motionRadius_lt hinf (coe_motionCenter_mem_specialPoints i)
  rw [dist_eq_norm]
  linarith [norm_sub_norm_le z (x.motionCenter _ i)]

/-- **The domain motion carries each special point to its moved position**: the special point
`p` of `x.domain`, on the component `v`, goes to its position
`TreeCurve.stratumPoint x.domain g.y p` in `g.deformDomain`. The special points at `∞` stay
at `∞`. -/
theorem domainMotion_specialPoint (p : x.domain.Flag × Bool ⊕ Fin 2) :
    g.domainMotion hy (x.domain.marking.specialPoint p).1 (x.domain.marking.specialPoint p).2 =
      x.domain.stratumPoint g.y p := by
  by_cases hp : (x.domain.marking.specialPoint p).2 = ∞
  · rw [hp, domainMotion_infty,
      TrajectoryDomain.stratumPoint_of_mem_stratumSlice_of_eq_infty g.y_mem_stratumSlice hp]
  · have hi : p ∈ x.motionIndices (x.domain.marking.specialPoint p).1 :=
      mem_motionIndices_iff.2 ⟨rfl, hp⟩
    have hc := specialPoint_eq_motionCenter ⟨p, hi⟩
    rw [← coe_motionCenter_add_motionDisplacement (hy.stratumPoint_ne_infty ⟨p, hi⟩),
      ← domainMotion_motionCenter]
    exact congrArg _ (eq_of_heq (Sigma.mk.inj hc).2)

/-- **The domain motion carries each flag point to its moved position**: the point of the flag
`e` in `g.deformDomain` lies on the same component as the point of `e` in `x.domain`, and is its
image under the domain motion of that component. -/
theorem domainMotion_flagPoint (e : x.domain.Flag × Bool) :
    NodalGluing.flagPoint g.deformDomain.data e =
      ⟨(NodalGluing.flagPoint x.domain.data e).1,
        g.domainMotion hy (NodalGluing.flagPoint x.domain.data e).1
          (NodalGluing.flagPoint x.domain.data e).2⟩ := by
  have h := StableCurve.TreeCurve.flagPoint_data_stratumDeform (C := x.domain.toTreeCurve) g.y
    (TrajectoryDomain.mem_stratumParams_of_mem_stratumSlice g.y_mem_stratumSlice) e
  refine h.trans (congrArg (Sigma.mk _) ?_)
  rw [← NodalGluing.Marking.specialPoint_inl x.domain.marking e, domainMotion_specialPoint]

/-- **Read back through the domain motion, a moved flag point is its node.** The flag point of
the branch `e` in `g.deformDomain`, read through the inverse of the domain motion of its
component, has the node of `e` in `x.domain` as its class. -/
theorem mk_domainMotion_symm_flagPoint (e : x.domain.Flag × Bool) :
    Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data)
        ⟨(NodalGluing.flagPoint g.deformDomain.data e).1,
          (g.domainMotion hy (NodalGluing.flagPoint g.deformDomain.data e).1).symm
            (NodalGluing.flagPoint g.deformDomain.data e).2⟩ =
      NodalGluing.nodeOfFlag x.domain.data e.1 := by
  simp only [domainMotion_flagPoint hy e, Homeomorph.symm_apply_apply, Sigma.eta,
    NodalGluing.mk_flagPoint]

/-- The domain motion fixes the point `0` of each cylinder, which the slice keeps in place. -/
theorem domainMotion_cylinders_zero (i : Fin (x.domain.length + 1)) :
    g.domainMotion hy (x.domain.cylinders i) ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨p, hp, hp0⟩ := (NodalGluing.Marking.mem_specialPoints_iff_exists_specialPoint _).1
    (x.domain.zero_mem_specialPoints_cylinders i)
  have h := g.domainMotion_specialPoint hy p
  rwa [x.domain.stratumPoint_of_eq_zero (TrajectoryDomain.eq_zero_of_mem_stratumSlice
    g.y_mem_stratumSlice p ⟨i, hp.symm⟩ (.inl hp0)), hp, hp0] at h

/-- **The inverse of the domain motion fixes the disc about the point `0` of a cylinder.** The
point `0` of each cylinder does not move (`domainMotion_cylinders_zero`), so on the closed disc of
radius `x.motionRadius` about it the inverse of the domain motion is the translation by zero
(`domainMotion_symm_eq_sub`). -/
theorem domainMotion_symm_cylinders_eq_self (i : Fin (x.domain.length + 1)) {z : ℂ}
    (hz : ‖z‖ ≤ x.motionRadius) :
    (g.domainMotion hy (x.domain.cylinders i)).symm z = z := by
  obtain ⟨p, hp, hp0⟩ := (NodalGluing.Marking.mem_specialPoints_iff_exists_specialPoint _).1
    (x.domain.zero_mem_specialPoints_cylinders i)
  let k : x.motionIndices (x.domain.cylinders i) :=
    ⟨p, mem_motionIndices_iff.2 ⟨hp, hp0 ▸ OnePoint.coe_ne_infty 0⟩⟩
  have hc : x.motionCenter _ k = 0 := by
    have h := congrArg Sigma.snd (specialPoint_eq_motionCenter k)
    exact OnePoint.coe_injective (h.symm.trans hp0)
  have hd : x.motionDisplacement g.y _ k = 0 := by
    have h := g.domainMotion_motionCenter hy k
    rw [hc, domainMotion_cylinders_zero, zero_add] at h
    exact (OnePoint.coe_injective h).symm
  rw [g.domainMotion_symm_eq_sub hy (i := k) (by rwa [hc, hd, add_zero, mem_closedBall_zero_iff]),
    hd, sub_zero]

/-- The domain motion is the identity near `∞`. -/
theorem domainMotion_eventuallyEq_id_infty : g.domainMotion hy v =ᶠ[𝓝 ∞] id :=
  cutoffTranslationOnePoint_eventuallyEq_id _ (hy.mul_sum_norm_lt v)

/-- The inverse of the domain motion is the identity near `∞`. -/
theorem domainMotion_symm_eventuallyEq_id_infty : (g.domainMotion hy v).symm =ᶠ[𝓝 ∞] id :=
  cutoffTranslationOnePoint_symm_eventuallyEq_id _ (hy.mul_sum_norm_lt v)

/-- The domain motion is the identity near each point of `ℂ` outside the closed discs of
radius `2 ρ`, `ρ = x.motionRadius`, about the finite special points of `v`. -/
theorem domainMotion_eventuallyEq_id_coe {z : ℂ}
    (hz : z ∉ ⋃ i, closedBall (x.motionCenter v i) (2 * x.motionRadius)) :
    g.domainMotion hy v =ᶠ[𝓝 (z : OnePoint ℂ)] id :=
  cutoffTranslationOnePoint_eventuallyEq_id_coe _ (hy.mul_sum_norm_lt v)
    (by rwa [motionBump_rOut])

/-- The inverse of the domain motion is the identity near each point of `ℂ` outside the closed
discs of radius `2 ρ`, `ρ = x.motionRadius`, about the finite special points of `v`. -/
theorem domainMotion_symm_eventuallyEq_id_coe {z : ℂ}
    (hz : z ∉ ⋃ i, closedBall (x.motionCenter v i) (2 * x.motionRadius)) :
    (g.domainMotion hy v).symm =ᶠ[𝓝 (z : OnePoint ℂ)] id :=
  cutoffTranslationOnePoint_symm_eventuallyEq_id_coe _ (hy.mul_sum_norm_lt v)
    (by rwa [motionBump_rOut])

/-- **The domain motion is the identity near each extra mark**: at the point `m` of an extra mark
`k` of a datum `α`, on the component `v`, the domain motion agrees with the identity on a
neighbourhood of `m`, since a finite `m` lies outside the closed discs of radius `2 ρ` about the
finite special points of `v`. -/
theorem domainMotion_eventuallyEq_id {α : A} {k : Fin α.val.2.r} {m : OnePoint ℂ}
    (hm : x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k)) = ⟨v, m⟩) :
    g.domainMotion hy v =ᶠ[𝓝 m] id := by
  induction m using OnePoint.rec with
  | infty => exact g.domainMotion_eventuallyEq_id_infty hy
  | coe m => exact g.domainMotion_eventuallyEq_id_coe hy (notMem_iUnion_closedBall_motionCenter hm)

/-- The inverse of the domain motion is the identity near each extra mark. -/
theorem domainMotion_symm_eventuallyEq_id {α : A} {k : Fin α.val.2.r} {m : OnePoint ℂ}
    (hm : x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k)) = ⟨v, m⟩) :
    (g.domainMotion hy v).symm =ᶠ[𝓝 m] id := by
  induction m using OnePoint.rec with
  | infty => exact g.domainMotion_symm_eventuallyEq_id_infty hy
  | coe m =>
    exact g.domainMotion_symm_eventuallyEq_id_coe hy (notMem_iUnion_closedBall_motionCenter hm)

/-- **The domain motion of a parameter that moves no special point is the identity**, for every
gluing parameter with `g.y = 0`, not only for `g = 0`. -/
theorem domainMotion_zero (hg : g.y = 0) :
    g.domainMotion hy v = Homeomorph.refl _ := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    rw [domainMotion_coe, Homeomorph.refl_apply, cutoffDisplacement_apply]
    simp [hg]

/-- **The inverse of the domain motion keeps the punctured domain**: if `(v, w)` lies in the
punctured moved domain `g.deformDomain.punctured`, then `(v, (domainMotion g hy v)⁻¹ w)` lies in
the punctured domain `x.domain.punctured`. -/
theorem mk_domainMotion_symm_mem_punctured {w : OnePoint ℂ}
    (hw : Quotient.mk (NodalGluing.gluedRelSetoid g.deformDomain.data) ⟨v, w⟩ ∈
      g.deformDomain.punctured) :
    Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) ⟨v, (g.domainMotion hy v).symm w⟩ ∈
      x.domain.punctured := by
  rw [TrajectoryDomain.mk_mem_punctured_iff] at hw ⊢
  intro i
  have hi := hw (g.deformCylinderIndex i)
  rw [cylinders_deformCylinderIndex] at hi
  refine ⟨fun h ↦ hi.1 ?_, fun h ↦ hi.2 ?_⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    rw [← domainMotion_cylinders_zero hy i, ← eq_of_heq h, Homeomorph.apply_symm_apply]
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    rw [← domainMotion_infty hy, ← eq_of_heq h, Homeomorph.apply_symm_apply]

end GluingParam

/-! ### The discs of radius `ρ / 2` about the moved special points -/

/-- Where the special point `i` moves by less than `ρ / 2`, for `ρ = x.motionRadius`, the closed
disc of radius `ρ / 2` about its moved position lies in the open disc of radius `ρ` about its
old position. -/
theorem closedBall_motionCenter_add_motionDisplacement_subset_ball
    {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ} {v : x.domain.V} {i : x.motionIndices v}
    (hi : ‖x.motionDisplacement y v i‖ < x.motionRadius / 2) :
    closedBall (x.motionCenter v i + x.motionDisplacement y v i) (x.motionRadius / 2) ⊆
      ball (x.motionCenter v i) x.motionRadius :=
  closedBall_subset_ball' <| by
    rw [dist_self_add_left]
    linarith

/-- Where the special point `i` moves by less than `ρ / 2`, for `ρ = x.motionRadius`, the closed
disc of radius `ρ / 2` about its moved position lies in the closed disc of radius `2 ρ` about its
old position. -/
theorem closedBall_motionCenter_add_motionDisplacement_subset_closedBall
    {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ} {v : x.domain.V} {i : x.motionIndices v}
    (hi : ‖x.motionDisplacement y v i‖ < x.motionRadius / 2) :
    closedBall (x.motionCenter v i + x.motionDisplacement y v i) (x.motionRadius / 2) ⊆
      closedBall (x.motionCenter v i) (2 * x.motionRadius) :=
  (closedBall_motionCenter_add_motionDisplacement_subset_ball hi).trans
    ((ball_subset_ball (by linarith [x.motionRadius_pos])).trans ball_subset_closedBall)

/-- **The discs of radius `ρ / 2` about the moved special points are pairwise disjoint**, for
`ρ = x.motionRadius`, at every parameter `y` that moves each finite special point of the component
`v` by less than `ρ / 2`. -/
theorem pairwise_disjoint_closedBall_motionCenter_add_motionDisplacement
    {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ} {v : x.domain.V}
    (hy : ∀ i, ‖x.motionDisplacement y v i‖ < x.motionRadius / 2) :
    Pairwise fun i j : x.motionIndices v ↦
      Disjoint (closedBall (x.motionCenter v i + x.motionDisplacement y v i) (x.motionRadius / 2))
        (closedBall (x.motionCenter v j + x.motionDisplacement y v j) (x.motionRadius / 2)) :=
  fun i j hij ↦ (disjoint_closedBall_motionRadius (coe_motionCenter_mem_specialPoints i)
    (coe_motionCenter_mem_specialPoints j) ((motionCenter_injective v).ne hij)).mono
      (closedBall_motionCenter_add_motionDisplacement_subset_closedBall (hy i))
      (closedBall_motionCenter_add_motionDisplacement_subset_closedBall (hy j))

/-- **The disc of radius `ρ / 2` about a moved special point misses the annuli of the motion**,
for `ρ = x.motionRadius`: where the special point `i` moves by less than `ρ / 2`, the closed disc
of radius `ρ / 2` about its moved position misses the annulus `ρ ≤ ‖z - a j‖ ≤ 2 ρ` about the
position `a j` of every finite special point `j` of the component, `i` itself included. -/
theorem disjoint_closedBall_motionCenter_add_motionDisplacement_sdiff
    {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ} {v : x.domain.V} {i : x.motionIndices v}
    (hi : ‖x.motionDisplacement y v i‖ < x.motionRadius / 2) (j : x.motionIndices v) :
    Disjoint (closedBall (x.motionCenter v i + x.motionDisplacement y v i) (x.motionRadius / 2))
      (closedBall (x.motionCenter v j) (2 * x.motionRadius) \
        ball (x.motionCenter v j) x.motionRadius) := by
  rcases eq_or_ne i j with rfl | hij
  · exact disjoint_sdiff_right.mono_left
      (closedBall_motionCenter_add_motionDisplacement_subset_ball hi)
  · exact (disjoint_closedBall_motionRadius (coe_motionCenter_mem_specialPoints i)
      (coe_motionCenter_mem_specialPoints j) ((motionCenter_injective v).ne hij)).mono
        (closedBall_motionCenter_add_motionDisplacement_subset_closedBall hi) sdiff_subset

/-- **The disc about `∞` misses the disc about a moved special point**, for `ρ = x.motionRadius`:
where `∞` is a special point of the component `v` and the finite special point `i` moves by less
than `ρ / 2`, the closed disc of radius `ρ / 2` about its moved position misses the closed disc of
radius `ρ / 2` about `∞` in the inverted chart `OnePoint.invChart`. -/
theorem disjoint_image_closedBall_motionCenter_add_motionDisplacement_invChart
    {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ} {v : x.domain.V}
    (hinf : ∞ ∈ x.domain.marking.specialPoints v) {i : x.motionIndices v}
    (hi : ‖x.motionDisplacement y v i‖ < x.motionRadius / 2) :
    Disjoint ((↑) '' closedBall (x.motionCenter v i + x.motionDisplacement y v i)
        (x.motionRadius / 2) : Set (OnePoint ℂ))
      (OnePoint.invChart.source ∩ OnePoint.invChart ⁻¹' closedBall 0 (x.motionRadius / 2)) :=
  (disjoint_closedBall_invChart_motionRadius hinf (coe_motionCenter_mem_specialPoints i)).mono
    (image_mono (closedBall_motionCenter_add_motionDisplacement_subset_closedBall hi))
    (inter_subset_inter_right _ <| preimage_mono <| closedBall_subset_closedBall <| by
      linarith [x.motionRadius_pos])

/-- **The disc about `∞` misses the annuli of the motion**, for `ρ = x.motionRadius`: where `∞` is
a special point of the component `v`, the closed disc of radius `ρ / 2` about `∞` in the inverted
chart `OnePoint.invChart` misses the annulus `ρ ≤ ‖z - a j‖ ≤ 2 ρ` about the position `a j` of
every finite special point `j` of `v`. -/
theorem disjoint_invChart_closedBall_motionRadius_div_two_sdiff {v : x.domain.V}
    (hinf : ∞ ∈ x.domain.marking.specialPoints v) (j : x.motionIndices v) :
    Disjoint (OnePoint.invChart.source ∩
        OnePoint.invChart ⁻¹' closedBall 0 (x.motionRadius / 2))
      ((↑) '' (closedBall (x.motionCenter v j) (2 * x.motionRadius) \
        ball (x.motionCenter v j) x.motionRadius) : Set (OnePoint ℂ)) :=
  (disjoint_closedBall_invChart_motionRadius hinf (coe_motionCenter_mem_specialPoints j)).symm.mono
    (inter_subset_inter_right _ <| preimage_mono <| closedBall_subset_closedBall <| by
      linarith [x.motionRadius_pos])
    (image_mono sdiff_subset)

variable (x)

/-- **The discs of radius `ρ / 2` about the moved special points**, for `ρ = x.motionRadius`.
For every small enough gluing parameter `g`, on each component `v` of `x.domain`, with `a i` the
finite special points of `v` and `a i + d i` their moved positions in `g.deformDomain`:
* each finite special point stays finite, so that `a i + d i` is its moved position
  (`coe_motionCenter_add_motionDisplacement`);
* the closed discs of radius `ρ / 2` about the points `a i + d i` are pairwise disjoint;
* each of them misses the annulus `ρ ≤ ‖z - a j‖ ≤ 2 ρ` about every `a j`, the region where the
  cut-off translation of the motion is not a translation;
* if `∞` is a special point of `v`, which stays at `∞` in `g.deformDomain`, the closed disc of
  radius `ρ / 2` about `∞` in the inverted chart `OnePoint.invChart` misses the discs about the
  points `a i + d i` and the annuli about the points `a j`. -/
theorem eventually_disjoint_closedBall_motionRadius_div_two_nearZero :
    ∀ᶠ g in GluingParam.nearZero x, ∀ v : x.domain.V,
      (∀ i : x.motionIndices v, x.domain.stratumPoint g.y i ≠ ∞) ∧
      (Pairwise fun i j : x.motionIndices v ↦
        Disjoint (closedBall (x.motionCenter v i + x.motionDisplacement g.y v i)
            (x.motionRadius / 2))
          (closedBall (x.motionCenter v j + x.motionDisplacement g.y v j)
            (x.motionRadius / 2))) ∧
      (∀ i j : x.motionIndices v,
        Disjoint (closedBall (x.motionCenter v i + x.motionDisplacement g.y v i)
            (x.motionRadius / 2))
          (closedBall (x.motionCenter v j) (2 * x.motionRadius) \
            ball (x.motionCenter v j) x.motionRadius)) ∧
      (∞ ∈ x.domain.marking.specialPoints v →
        (∀ i : x.motionIndices v,
          Disjoint ((↑) '' closedBall (x.motionCenter v i + x.motionDisplacement g.y v i)
              (x.motionRadius / 2) : Set (OnePoint ℂ))
            (OnePoint.invChart.source ∩
              OnePoint.invChart ⁻¹' closedBall 0 (x.motionRadius / 2))) ∧
        ∀ j : x.motionIndices v,
          Disjoint (OnePoint.invChart.source ∩
              OnePoint.invChart ⁻¹' closedBall 0 (x.motionRadius / 2))
            ((↑) '' (closedBall (x.motionCenter v j) (2 * x.motionRadius) \
              ball (x.motionCenter v j) x.motionRadius) : Set (OnePoint ℂ))) := by
  filter_upwards [GluingParam.eventually_forall_norm_motionDisplacement_lt_nearZero x
    (half_pos x.motionRadius_pos)] with g hg v
  exact ⟨fun i ↦ (hg v i).1,
    pairwise_disjoint_closedBall_motionCenter_add_motionDisplacement fun i ↦ (hg v i).2,
    fun i ↦ disjoint_closedBall_motionCenter_add_motionDisplacement_sdiff (hg v i).2,
    fun hinf ↦ ⟨fun i ↦
      disjoint_image_closedBall_motionCenter_add_motionDisplacement_invChart hinf (hg v i).2,
      disjoint_invChart_closedBall_motionRadius_div_two_sdiff hinf⟩⟩

/-! ### The displacements as functions of the parameter -/

variable {x}

variable (x) in
/-- The parameters at which every finite special point of the component `v` stays finite form an
open set. -/
theorem isOpen_setOf_forall_stratumPoint_ne_infty (v : x.domain.V) :
    IsOpen {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ |
      ∀ i : x.motionIndices v, x.domain.stratumPoint y i ≠ ∞} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun (x.domain.continuous_stratumPoint _) continuous_const

variable (x) in
/-- **The displacements are smooth in the parameter** on the set of parameters at which every
finite special point of the component `v` stays finite: there each moved point is a fixed Möbius
transformation of a point affine in the parameter (`TreeCurve.stratumPoint_def`). They are even
holomorphic, so `C^m` over `ℂ`. -/
theorem contDiffOn_motionDisplacement {m : WithTop ℕ∞} (v : x.domain.V) :
    ContDiffOn ℂ m (fun y ↦ x.motionDisplacement y v)
      {y | ∀ i : x.motionIndices v, x.domain.stratumPoint y i ≠ ∞} := by
  refine contDiffOn_pi.2 fun i y hy ↦ ContDiffAt.contDiffWithinAt ?_
  have hp : ContDiffAt ℂ m (fun y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ ↦
      x.domain.stratumCoord (i : x.domain.Flag × Bool ⊕ Fin 2) + y i) y :=
    contDiffAt_const.add (contDiffAt_apply ℂ (fun _ ↦ ℂ) (i : x.domain.Flag × Bool ⊕ Fin 2) y)
  set k : PSL(2, ℂ) :=
    (x.domain.stratumChart (x.domain.marking.specialPoint (i : x.domain.Flag × Bool ⊕ Fin 2)).1)⁻¹
  set w : ℂ := x.domain.stratumCoord (i : x.domain.Flag × Bool ⊕ Fin 2) + y i
  have hw : k • (w : OnePoint ℂ) ≠ ∞ := by
    rw [← StableCurve.TreeCurve.stratumPoint_def]; exact hy i
  -- The Möbius transformation `k`, read in the affine chart, is analytic where it is finite
  -- (Tau Ceti's `OnePoint.instContMDiffConstSMulPSL`).
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ⊤
      (fun w' : ℂ ↦ OnePoint.affineChart (k • (w' : OnePoint ℂ))) w :=
    (contMDiffAt_of_mem_maximalAtlas OnePoint.affineChart_mem_maximalAtlas
      (by rwa [OnePoint.affineChart_source])).comp w
      ((contMDiff_const_smul k).contMDiffAt.comp w OnePoint.contMDiff_coe.contMDiffAt)
  have hk : ContDiffAt ℂ m
      (fun w' : ℂ ↦ (k • (w' : OnePoint ℂ)).elim (x.motionCenter v i) id) w := by
    refine ((contMDiffAt_iff_contDiffAt.1 hc).of_le le_top).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_const_smul k).comp OnePoint.continuous_coe).continuousAt
      |>.eventually_ne hw] with w' hw'
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hw'
    simp only [Function.comp_apply] at hu
    rw [← hu, OnePoint.elim_some, id_eq, OnePoint.affineChart_coe]
  simp only [motionDisplacement, StableCurve.TreeCurve.stratumPoint_def]
  exact (hk.comp y hp).sub contDiffAt_const

variable (x) in
/-- The displacements are continuous in the parameter on the set of parameters at which every
finite special point of the component `v` stays finite. -/
theorem continuousOn_motionDisplacement (v : x.domain.V) :
    ContinuousOn (fun y ↦ x.motionDisplacement y v)
      {y | ∀ i : x.motionIndices v, x.domain.stratumPoint y i ≠ ∞} :=
  (x.contDiffOn_motionDisplacement (m := 0) v).continuousOn

/-! ### The inverse of the motion as a function of the parameter -/

variable (x) in
/-- The parameters of small motion of a component form an open set. -/
theorem isOpen_motionParams (v : x.domain.V) : IsOpen (x.motionParams v) :=
  (x.continuousOn_motionDisplacement v).isOpen_inter_preimage
    (x.isOpen_setOf_forall_stratumPoint_ne_infty v)
    (isOpen_setOf_mul_sum_norm_lt (x.motionLipschitz : ℝ))

variable (x) in
/-- **The inverse of the motion of the component `v` at the parameter `y`**, on `ℂ`: the inverse
`Function.invFun` of the cut-off translation `z ↦ z + Σ i, χ (z - a i) • d i` with the bump
`χ = x.motionBump`, the centres `a = x.motionCenter v` and the displacements
`d = x.motionDisplacement y v`. It is defined at every `y`; at a parameter of small motion it is
the inverse of the cut-off translation (`motionSymm_eq_cutoffTranslation_symm`), and for a small
motion `g` it is the domain motion's inverse on `ℂ` (`GluingParam.domainMotion_symm_coe_eq`). -/
def motionSymm (y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ) (v : x.domain.V) (z : ℂ) : ℂ :=
  Function.invFun
    (fun w ↦ w + cutoffDisplacement x.motionBump (x.motionCenter v) (x.motionDisplacement y v) w) z

theorem motionSymm_def (y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ) (v : x.domain.V) (z : ℂ) :
    x.motionSymm y v z = Function.invFun
      (fun w ↦ w + cutoffDisplacement x.motionBump (x.motionCenter v) (x.motionDisplacement y v) w)
      z :=
  (rfl)

/-- At a parameter of small motion, `x.motionSymm y v` is the inverse of the cut-off translation
by the displacements. -/
theorem motionSymm_eq_cutoffTranslation_symm {v : x.domain.V}
    {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ} (hy : y ∈ x.motionParams v) {m : ℕ∞} (hm : 1 ≤ m) :
    x.motionSymm y v = ⇑(cutoffTranslation x.motionBump (x.motionCenter v)
      (x.motionDisplacement y v) x.lipschitzWith_motionBump
        (mem_motionParams_iff.1 hy).2 hm).symm := by
  ext z
  rw [motionSymm_def, cutoffTranslation_symm_apply_eq_invFun]

/-- At a parameter of small motion, `x.motionSymm y v` fixes each point of `ℂ` outside the open
discs of radius `2 ρ`, `ρ = x.motionRadius`, about the finite special points of `v`. -/
theorem motionSymm_eq_self {v : x.domain.V} {y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ}
    (hy : y ∈ x.motionParams v) {z : ℂ}
    (hz : z ∉ ⋃ i, ball (x.motionCenter v i) (2 * x.motionRadius)) :
    x.motionSymm y v z = z := by
  rw [motionSymm_eq_cutoffTranslation_symm hy (m := 1) le_rfl,
    cutoffTranslation_symm_apply_of_notMem _ _ _ (by rwa [motionBump_rOut])]

variable (x) in
/-- **The inverse of the motion is jointly smooth** in the parameter and the point, on the open
set of parameters of small motion of the component `v` times `ℂ`. It is `C^m` for `ℂ` as a real
vector space: the cut-off translation is not holomorphic. -/
theorem contDiffOn_motionSymm {m : ℕ∞} (hm : 1 ≤ m) (v : x.domain.V) :
    ContDiffOn ℝ m (fun q : (x.domain.Flag × Bool ⊕ Fin 2 → ℂ) × ℂ ↦ x.motionSymm q.1 v q.2)
      (x.motionParams v ×ˢ univ) := by
  have hinv := contDiffOn_invFun_add_cutoffDisplacement (a := x.motionCenter v)
    x.lipschitzWith_motionBump hm
  have hd : ContDiffOn ℝ m (fun q : (x.domain.Flag × Bool ⊕ Fin 2 → ℂ) × ℂ ↦
      (x.motionDisplacement q.1 v, q.2)) (x.motionParams v ×ˢ univ) :=
    (((x.contDiffOn_motionDisplacement (m := m) v).restrict_scalars ℝ).comp contDiffOn_fst
      fun q hq ↦ (mem_motionParams_iff.1 (mem_prod.1 hq).1).1).prodMk contDiffOn_snd
  exact hinv.comp hd fun q hq ↦ ⟨(mem_motionParams_iff.1 (mem_prod.1 hq).1).2, mem_univ _⟩

variable (x) in
/-- The inverse of the motion is jointly continuous in the parameter and the point, on the set of
parameters of small motion of the component `v` times `ℂ`. -/
theorem continuousOn_motionSymm (v : x.domain.V) :
    ContinuousOn (fun q : (x.domain.Flag × Bool ⊕ Fin 2 → ℂ) × ℂ ↦ x.motionSymm q.1 v q.2)
      (x.motionParams v ×ˢ univ) :=
  (x.contDiffOn_motionSymm le_rfl v).continuousOn

namespace GluingParam

/-- **On `ℂ`, the inverse of the domain motion is the inverse of the motion at `g.y`.** -/
theorem domainMotion_symm_coe_eq {g : x.GluingParam} (hy : g.IsSmallMotion) (v : x.domain.V)
    (z : ℂ) : (g.domainMotion hy v).symm z = ↑(x.motionSymm g.y v z) := by
  rw [domainMotion_symm_coe, motionSymm_eq_cutoffTranslation_symm (hy.y_mem_motionParams v) le_rfl]

variable (x) in
/-- **The inverse of the domain motion is jointly continuous in `(g.y, p)`**, on `OnePoint ℂ`:
at every small motion `g₀` and point `p₀`, the inverse of the domain motion of the component `v`
of a small motion `g` at a point `p` tends to its value at `(g₀, p₀)` as `(g.y, p)` tends to
`(g₀.y, p₀)`. At `∞` it is the identity near `∞` for all small motions together. -/
theorem tendsto_domainMotion_symm (v : x.domain.V) (g₀ : {g : x.GluingParam // g.IsSmallMotion})
    (p₀ : OnePoint ℂ) :
    Tendsto (fun q : {g : x.GluingParam // g.IsSmallMotion} × OnePoint ℂ ↦
        (q.1.val.domainMotion q.1.property v).symm q.2)
      (comap (fun q ↦ (q.1.val.y, q.2)) (𝓝 (g₀.val.y, p₀)))
      (𝓝 ((g₀.val.domainMotion g₀.property v).symm p₀)) := by
  -- The inverse read on `(y, p)`, with `∞` fixed.
  set H : (x.domain.Flag × Bool ⊕ Fin 2 → ℂ) × OnePoint ℂ → OnePoint ℂ :=
    fun q ↦ q.2.elim ∞ fun z ↦ (x.motionSymm q.1 v z : OnePoint ℂ) with hH
  have hHq (q : {g : x.GluingParam // g.IsSmallMotion} × OnePoint ℂ) :
      (q.1.val.domainMotion q.1.property v).symm q.2 = H (q.1.val.y, q.2) := by
    induction q.2 using OnePoint.rec with
    | infty => simp only [domainMotion_symm_infty, hH, OnePoint.elim_infty]
    | coe z => simp only [domainMotion_symm_coe_eq, hH, OnePoint.elim_some]
  simp only [hHq]
  rw [hHq (g₀, p₀)]
  refine (ContinuousAt.tendsto ?_).comp tendsto_comap
  have hy₀ := g₀.property.y_mem_motionParams v
  have hS := (x.isOpen_motionParams v).mem_nhds hy₀
  induction p₀ using OnePoint.rec with
  | infty =>
    -- Near `∞`, outside the compact union of the closed discs of radius `2 ρ`, `H` is the
    -- second projection.
    set K : Set ℂ := ⋃ i, closedBall (x.motionCenter v i) (2 * x.motionRadius)
    have hK : IsCompact K := isCompact_iUnion fun i ↦ isCompact_closedBall _ _
    have hN : ((↑) '' K : Set (OnePoint ℂ))ᶜ ∈ 𝓝 (∞ : OnePoint ℂ) :=
      (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
        (by simp)
    have heq : H =ᶠ[𝓝 (g₀.val.y, ∞)] Prod.snd := by
      filter_upwards [prod_mem_nhds hS hN] with ⟨y, p⟩ hq
      obtain ⟨hy, hp⟩ := mem_prod.1 hq
      induction p using OnePoint.rec with
      | infty => simp only [hH, OnePoint.elim_infty]
      | coe z =>
        have hz : z ∉ ⋃ i, ball (x.motionCenter v i) (2 * x.motionRadius) := fun h ↦
          hp (mem_image_of_mem _ (iUnion_mono (fun i ↦ ball_subset_closedBall) h))
        simp only [hH, OnePoint.elim_some, motionSymm_eq_self hy hz]
    exact (continuousAt_snd.congr heq.symm)
  | coe z₀ =>
    have hemb : Topology.IsOpenEmbedding (Prod.map id ((↑) : ℂ → OnePoint ℂ) :
        (x.domain.Flag × Bool ⊕ Fin 2 → ℂ) × ℂ → _) :=
      Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have hc : ContinuousAt (fun q : (x.domain.Flag × Bool ⊕ Fin 2 → ℂ) × ℂ ↦
        (x.motionSymm q.1 v q.2 : OnePoint ℂ)) (g₀.val.y, z₀) :=
      OnePoint.continuous_coe.continuousAt.comp
        ((x.continuousOn_motionSymm v).continuousAt (prod_mem_nhds hS univ_mem))
    exact (hemb.continuousAt_iff (g := H) (x := (g₀.val.y, z₀))).1 hc

variable (x) in
/-- **The inverse of the domain motion tends to the identity uniformly** along small gluing
parameters: for every `ε > 0` and every small enough gluing parameter `g`, the inverse
`x.motionSymm g.y v` of the motion of the component `v` on `ℂ`, which is that of the domain
motion when `g` is a small motion (`domainMotion_symm_coe_eq`), moves every point by less than
`ε`. -/
theorem eventually_forall_norm_motionSymm_sub_lt_nearZero (v : x.domain.V) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ g in nearZero x, ∀ z : ℂ, ‖x.motionSymm g.y v z - z‖ < ε := by
  filter_upwards [eventually_isSmallMotion_nearZero x,
    (tendsto_motionDisplacement_nearZero x v).eventually
      (eventually_forall_norm_cutoffTranslation_symm_sub_lt (x.motionCenter v)
        x.lipschitzWith_motionBump (n := 1) le_rfl hε)] with g hy h z
  rw [motionSymm_eq_cutoffTranslation_symm (hy.y_mem_motionParams v) le_rfl]
  exact h _ z

variable (x) in
/-- **The derivative of the inverse of the domain motion tends to the identity uniformly** along
small gluing parameters: for every `ε > 0` and every small enough gluing parameter `g`, the
derivative of the inverse `x.motionSymm g.y v` of the motion of the component `v` on `ℂ` is
within `ε` of the identity at every point. With
`eventually_forall_norm_motionSymm_sub_lt_nearZero`, the inverse tends to the identity in `C¹`. -/
theorem eventually_forall_norm_fderiv_motionSymm_sub_id_lt_nearZero (v : x.domain.V) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ g in nearZero x, ∀ z : ℂ,
      ‖fderiv ℝ (x.motionSymm g.y v) z - ContinuousLinearMap.id ℝ ℂ‖ < ε := by
  filter_upwards [eventually_isSmallMotion_nearZero x,
    (tendsto_motionDisplacement_nearZero x v).eventually
      (eventually_forall_norm_fderiv_cutoffTranslation_symm_sub_id_lt (x.motionCenter v)
        x.lipschitzWith_motionBump (n := 1) le_rfl hε)] with g hy h z
  rw [motionSymm_eq_cutoffTranslation_symm (hy.y_mem_motionParams v) le_rfl]
  exact h _ z

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
