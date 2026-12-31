/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation.OnePoint
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Centered
import SymplecticGeometry.Topology.Compactification.OnePoint.Nhds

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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.3.
-/

public noncomputable section

open Set Filter Topology Metric TauCeti
open scoped OnePoint NNReal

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

/-- **A small motion**: every finite special point of `x.domain` stays finite in
`g.deformDomain`, and on each component `v` the displacements `d = x.motionDisplacement g.y v`
satisfy `L * Σ i, ‖d i‖ < 1 / 2` for `L = x.motionLipschitz`, the smallness under which the
cut-off translation `cutoffTranslation x.motionBump (x.motionCenter v) d` is defined. -/
def IsSmallMotion : Prop :=
  (∀ (v : x.domain.V) (i : x.motionIndices v), x.domain.stratumPoint g.y i ≠ ∞) ∧
    ∀ v : x.domain.V, x.motionLipschitz * ∑ i, ‖x.motionDisplacement g.y v i‖ < 1 / 2

variable {g}

theorem isSmallMotion_iff : g.IsSmallMotion ↔
    (∀ (v : x.domain.V) (i : x.motionIndices v), x.domain.stratumPoint g.y i ≠ ∞) ∧
      ∀ v : x.domain.V, x.motionLipschitz * ∑ i, ‖x.motionDisplacement g.y v i‖ < 1 / 2 :=
  Iff.rfl

/-- Under a small motion, each finite special point of `x.domain` stays finite. -/
theorem IsSmallMotion.stratumPoint_ne_infty (hy : g.IsSmallMotion) {v : x.domain.V}
    (i : x.motionIndices v) : x.domain.stratumPoint g.y i ≠ ∞ :=
  hy.1 v i

/-- Under a small motion, the displacements on each component meet the smallness condition of
`cutoffTranslation`. -/
theorem IsSmallMotion.mul_sum_norm_lt (hy : g.IsSmallMotion) (v : x.domain.V) :
    x.motionLipschitz * ∑ i, ‖x.motionDisplacement g.y v i‖ < 1 / 2 :=
  hy.2 v

/-- A gluing parameter that moves no special point, `g.y = 0`, is a small motion. -/
theorem isSmallMotion_of_y_eq_zero (hg : g.y = 0) : g.IsSmallMotion := by
  refine ⟨fun v i ↦ ?_, fun v ↦ ?_⟩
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
    have hc := ((x.domain.continuous_stratumPoint (i : x.domain.Flag × Bool ⊕ Fin 2)).tendsto
      0).comp (tendsto_y_nearZero x)
    rwa [StableCurve.TreeCurve.stratumPoint_zero, specialPoint_eq_motionCenter] at hc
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
  exact ⟨fun v i ↦ (hg v i).1, hs⟩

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

/-- The domain motion fixes the point `0` of each cylinder, which the slice keeps in place. -/
theorem domainMotion_cylinders_zero (i : Fin (x.domain.length + 1)) :
    g.domainMotion hy (x.domain.cylinders i) ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨p, hp, hp0⟩ := (NodalGluing.Marking.mem_specialPoints_iff_exists_specialPoint _).1
    (x.domain.zero_mem_specialPoints_cylinders i)
  have h := g.domainMotion_specialPoint hy p
  rwa [x.domain.stratumPoint_of_eq_zero (TrajectoryDomain.eq_zero_of_mem_stratumSlice
    g.y_mem_stratumSlice p ⟨i, hp.symm⟩ (.inl hp0)), hp, hp0] at h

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
  have hi := hw (Fin.cast (congrArg (· + 1) g.length_deformDomain.symm) i)
  rw [cylinders_deformDomain, Fin.cast_cast, Fin.cast_eq_self] at hi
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

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
