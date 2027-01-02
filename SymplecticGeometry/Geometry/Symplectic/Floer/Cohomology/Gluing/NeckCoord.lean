/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The coordinates `(s, t)` on the neck of a bubble node

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `e` a branch of `x.domain`, over the node `e.1`. On the component of
the source of `e` in the moved domain `g.deformDomain`, take the coordinate `w` centred at the
moved flag point of `e`, whose point is `g.deformDomain.centeredPoint e w`
(`StableCurve.TreeCurve.centeredPoint`). Its image in the glued domain `g.glueDomain hr` under
`TrajectoryDomain.glueIncl` is `g.centeredIncl hr e w` (`GluingParam.glueIncl_centeredPoint`), the
one spelling of that point that the later steps use, on the sphere side of a node as on the
cylinder side. In the coordinate of the class `g.coreClass hr v` of the source `v` of `e`, it is
the point `g.coreMoebius v • (g.deformDomain.centeredMoebius e • w)`
(`GluingParam.centeredIncl_apply` and `StableCurve.TreeCurve.snd_centeredPoint`), as for the
cores in `Gluing/Core.lean`.

This file reads that side of the node in the coordinates `(s, t) ∈ ℝ × ℝ` given by
`w = Complex.neckExp ρ₀ (s, t) = ρ₀ e^{-s - 2π i t}`, so that `s = -log (|w| / ρ₀)` as in the
design: the side map `GluingParam.neckSide` sends `(s, t)` to the point over that `w`. In these
coordinates `∂_t` goes to `2π i` times the image of `∂_s`: the coordinates `(s, t)` are not
conformal, but `(s, 2π t)` are.

The map `GluingParam.neckSide` is defined for all `(s, t)`, so that the ends at the nodes with
vanishing gluing parameter can use it for `s ≥ 0`. For a node `f` that is not a break, with
`g.nodeParam f ≠ 0`, the neck between the two circles `|w| = ρ₀` of the two sides is
`s ∈ [0, L]` with `L = log (ρ₀² / ‖g.nodeParam f‖)` (`GluingParam.neckLength`), positive when
`‖g.nodeParam f‖ < ρ₀²` (`GluingParam.neckLength_pos`); the neck map `GluingParam.neckMap` is the
restriction of `GluingParam.neckSide` to it. The plumbing identifies `w` on the side of `e` with
`w'` on the side of the reverse branch when `w * w' = g.nodeParam e.1`
(`StableCurve.TreeCurve.smoothingIncl_eq_smoothingIncl_of_mul_eq_centered`), so the point at
`(s, t)` from the side of `e` is the point at `(L - s, -t - θ / (2π))` from the other side, for
`θ` an argument of `g.nodeParam e.1` (`GluingParam.neckSide_eq_neckSide_rev`).

Following [Pardon2016], §C.4 and §C.6, the later steps read sections and one-forms of the glued
domain on these necks in the coordinates `(s, t)`.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.centeredIncl`: the point of the glued
  domain over a given coordinate centred at the moved flag point of `e`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckSide`: the point of the glued
  domain at the coordinates `(s, t)` on the side of `e`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckLength`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckMap`: the length of the neck of a
  node, and the restriction of `neckSide` to the neck.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueIncl_centeredPoint`: the image of
  the point of centred coordinate `w` under `TrajectoryDomain.glueIncl` is `centeredIncl`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.centeredIncl_apply`: the point over a
  centred coordinate in the coordinate of the class of the source of `e` in the glued domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckSide_eq_neckSide_rev`: the
  point at `(s, t)` from the side of `e` is the point at `(L - s, -t - θ / (2π))` from the side of
  the reverse branch.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set TauCeti NodalGluing Real
open scoped Matrix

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam)

/-! ### The point of the glued domain over a centred coordinate -/

variable (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-- **The point of the glued domain over a centred coordinate**: the image in the glued domain
of the point of the source of `e` whose coordinate centred at the moved flag point of `e` is
`w`. -/
def centeredIncl (e : x.domain.Flag × Bool) (w : ℂ) : GluedCurve (g.glueDomain hr).data :=
  TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
    ⟨(serreGraph g.deformDomain.data).src e, (g.deformDomain.centeredPoint e w).2⟩

theorem centeredIncl_def (e : x.domain.Flag × Bool) (w : ℂ) :
    g.centeredIncl hr e w = TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
      ⟨(serreGraph g.deformDomain.data).src e, (g.deformDomain.centeredPoint e w).2⟩ :=
  (rfl)

/-- The image under `TrajectoryDomain.glueIncl` of the point of centred coordinate `w` of `e`
is the point of the glued domain over `w`. -/
theorem glueIncl_centeredPoint (e : x.domain.Flag × Bool) (w : ℂ) :
    TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg (g.deformDomain.centeredPoint e w) =
      g.centeredIncl hr e w := by
  rw [centeredIncl_def]
  -- The component of the centred point is the flag point of `e`, that is its source.
  exact congrArg _ (Sigma.ext ((g.deformDomain.fst_centeredPoint e w).trans
    (serreGraph_src e).symm) HEq.rfl)

/-- **The point over a centred coordinate in the coordinate of the glued domain**: the point over
the centred coordinate `w` of `e` is the class `g.coreClass hr v` of the source `v` of `e`, at
the point `g.coreMoebius v • p` of its coordinate, for `p` the point of centred coordinate `w`
(`GluingParam.glueIncl_eq_mk`), as the points of the core of `v` are
(`GluingParam.coreIncl_apply`). -/
theorem centeredIncl_apply (e : x.domain.Flag × Bool) (w : ℂ) :
    g.centeredIncl hr e w = Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.coreMoebius ((serreGraph g.deformDomain.data).src e) •
          (g.deformDomain.centeredPoint e w).2⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [centeredIncl_def]
  exact g.glueIncl_eq_mk hr _ _

/-- The point of the glued domain over a centred coordinate depends continuously on it. -/
theorem continuous_centeredIncl (e : x.domain.Flag × Bool) :
    Continuous (g.centeredIncl hr e) := by
  simp only [← funext (g.glueIncl_centeredPoint hr e)]
  exact (TrajectoryDomain.continuous_glueIncl hr g.glueBreakParam_nonneg).comp
    (g.deformDomain.contMDiff_centeredPoint e (n := 0)).continuous

/-! ### The side map -/

/-- **The side map of a node.** For radii `hr` that fit the necks, the map from the coordinates
`(s, t)` on the side of the branch `e` to the glued domain `g.glueDomain hr`: the point over the
centred coordinate `Complex.neckExp ρ₀ (s, t) = ρ₀ e^{-s - 2π i t}` of `e`
(`GluingParam.centeredIncl`). -/
def neckSide (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (s t : ℝ) :
    GluedCurve (g.glueDomain hr).data :=
  g.centeredIncl hr e (Complex.neckExp ρ₀ (s, t))

theorem neckSide_def (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (s t : ℝ) :
    g.neckSide hr ρ₀ e s t = g.centeredIncl hr e (Complex.neckExp ρ₀ (s, t)) :=
  (rfl)

/-- **The side map is continuous** in `(s, t)`. -/
theorem continuous_neckSide (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Continuous fun st : ℝ × ℝ ↦ g.neckSide hr ρ₀ e st.1 st.2 := by
  simp only [neckSide_def]
  exact (g.continuous_centeredIncl hr e).comp (Complex.continuous_neckExp ρ₀)

/-! ### The neck of a node with nonzero gluing parameter -/

/-- **The length of the neck of a node**: `L = log (ρ₀² / ‖g.nodeParam f‖)`. For a node `f` that
is not a break, with `g.nodeParam f ≠ 0`, the neck between the circles `|w| = ρ₀` of its two sides
is `s ∈ [0, L]` in the coordinates `(s, t)` of either side. -/
def neckLength (ρ₀ : ℝ) (f : x.domain.Flag) : ℝ :=
  Real.log (ρ₀ ^ 2 / ‖g.nodeParam f‖)

theorem neckLength_def (ρ₀ : ℝ) (f : x.domain.Flag) :
    g.neckLength ρ₀ f = Real.log (ρ₀ ^ 2 / ‖g.nodeParam f‖) :=
  (rfl)

/-- The neck has positive length when `0 < ‖g.nodeParam f‖ < ρ₀²`. -/
theorem neckLength_pos {ρ₀ : ℝ} {f : x.domain.Flag} (hf : g.nodeParam f ≠ 0)
    (hlt : ‖g.nodeParam f‖ < ρ₀ ^ 2) : 0 < g.neckLength ρ₀ f :=
  Real.log_pos ((one_lt_div (norm_pos_iff.2 hf)).2 hlt)

/-- `e^{-L} = ‖g.nodeParam f‖ / ρ₀²` for `ρ₀ ≠ 0` and `g.nodeParam f ≠ 0`. -/
theorem exp_neg_neckLength {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {f : x.domain.Flag} (hf : g.nodeParam f ≠ 0) :
    Real.exp (-g.neckLength ρ₀ f) = ‖g.nodeParam f‖ / ρ₀ ^ 2 := by
  rw [neckLength_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- **The neck map of a node**: the side map of the branch `e` on the neck `s ∈ [0, L]`, with
`L = g.neckLength ρ₀ e.1`. It is meant for a node `e.1` that is not a break, with
`g.nodeParam e.1 ≠ 0`. -/
def neckMap (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ) :
    GluedCurve (g.glueDomain hr).data :=
  g.neckSide hr ρ₀ e st.1 st.2

@[simp]
theorem neckMap_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ) :
    g.neckMap hr ρ₀ e st = g.neckSide hr ρ₀ e st.1 st.2 :=
  (rfl)

/-- **The two sides of a neck.** Let `e` be a branch over a node that is not a break, with
`g.nodeParam e.1 ≠ 0`, `θ` an argument of `g.nodeParam e.1` (such as `Complex.arg`, by
`Complex.norm_mul_exp_arg_mul_I`), `ρ₀ ≠ 0` and `L = g.neckLength ρ₀ e.1`. The point at `(s, t)`
on the side of `e` is the point at `(L - s, -t - θ / (2π))` on the side of the reverse branch:
the centred coordinates `w = ρ₀ e^{-s - 2π i t}` and `w' = ρ₀ e^{-(L - s) - 2π i (-t - θ / (2π))}`
satisfy `w * w' = g.nodeParam e.1`, which the plumbing identifies. -/
theorem neckSide_eq_neckSide_rev {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {e : x.domain.Flag × Bool}
    (he : e.1 ∉ range x.domain.breakNode) (hτ : g.nodeParam e.1 ≠ 0) {θ : ℝ}
    (hθ : ‖g.nodeParam e.1‖ * Complex.exp (θ * Complex.I) = g.nodeParam e.1) (s t : ℝ) :
    g.neckSide hr ρ₀ e s t =
      g.neckSide hr ρ₀ ((serreGraph g.deformDomain.data).rev e) (g.neckLength ρ₀ e.1 - s)
        (-t - θ / (2 * π)) := by
  have hτ' := g.glueParam_deformDomain_of_notMem_range he
  -- The point at `(s, t)` has homogeneous coordinates `Z f *ᵥ ![w, 1]` for its centred
  -- coordinate `w = Complex.neckExp ρ₀ (s, t)`.
  have hpt (f : x.domain.Flag × Bool) (s t : ℝ) :
      (g.deformDomain.centeredPoint f (Complex.neckExp ρ₀ (s, t))).2 =
        OnePoint.ofHomogeneous
          (g.deformDomain.centeredCoord f *ᵥ ![Complex.neckExp ρ₀ (s, t), 1]) :=
    congrArg Sigma.snd (g.deformDomain.centeredPoint_def _ _)
  simp only [neckSide_def, centeredIncl_def]
  refine ((congrArg (fun z ↦ TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg ⟨_, z⟩)
    (hpt e s t)).trans ?_).trans
    (congrArg (fun z ↦ TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg ⟨_, z⟩)
      (hpt _ _ _)).symm
  -- Both sides are values of `glueIncl`, which the plumbing relation identifies.
  refine (TrajectoryDomain.glueIncl_eq_glueIncl_iff hr g.glueBreakParam_nonneg).2 ?_
  refine StableCurve.TreeCurve.smoothingIncl_eq_smoothingIncl_of_mul_eq_centered
    g.deformDomain.det_centeredCoord_ne_zero (hτ'.symm ▸ hτ) ?_
  rw [hτ', ← hθ]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  calc Complex.neckExp ρ₀ (s, t) *
        Complex.neckExp ρ₀ (g.neckLength ρ₀ e.1 - s, -t - θ / (2 * π))
      = (ρ₀ : ℂ) ^ 2 * Complex.exp (-(g.neckLength ρ₀ e.1 : ℂ) + θ * Complex.I) := by
        rw [Complex.neckExp_mk, Complex.neckExp_mk, mul_mul_mul_comm, ← Complex.exp_add, sq]
        congr 2
        push_cast
        field_simp
        ring
    _ = ((ρ₀ ^ 2 * Real.exp (-g.neckLength ρ₀ e.1) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
        rw [Complex.exp_add]
        push_cast
        ring
    _ = _ := by rw [exp_neg_neckLength g hρ₀ hτ, mul_div_cancel₀ _ (pow_ne_zero 2 hρ₀)]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
