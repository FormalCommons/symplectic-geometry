/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Cylinder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# The followed marks move by the mark corrections along a variation

Let `v` be a variation of a thickened Floer trajectory `x`, let `w` be unfoldings of the charts at
the points `x.b α`, and let `α` be a datum. For `τ` near `0`, the pair of `v.u τ` and the simplex
coordinate of the flow lines `v.flowLine τ` follows the extra marks of `α`
(`Floer.ThickenedTrajectory.Variation.eventually_followsMarks`). This file shows that the
followed marks move smoothly in `τ`, and that their velocity at `0` is the one that the regular
terms use in place of the moving marks: the mark correction
(`Floer.ThickenedTrajectory.markCorrection`) of the velocity of the displacement, the cut-off
displacement of `v.u τ` from `x.u` at the mark (`SymplecticGeometry.chartDisplacement`) together
with the motion of the simplex coordinate there. This is the first-order part of the moving term
of [Pardon2016], §10 and Appendix C.
* `Floer.ThickenedTrajectory.Variation.mfderiv_faceMap_apply_one`: at a fixed point of the
  punctured domain, the velocity at `0` of the map read through a face is the displacement read
  through the face (`Floer.ThickenedTrajectory.markDisplacement`) of the velocity of the
  displacement there.
* `Floer.ThickenedTrajectory.Variation.mdifferentiableAt_u_extraMarkPoint` and
  `Floer.ThickenedTrajectory.Variation.differentiableAt_simplexCoord_extraMarkPoint`: at an extra
  mark, the map and the simplex coordinate are differentiable in `τ` at `0`.
* `Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_mfderiv_eq_markCorrection`:
  the continued mark, the only point of the neighbourhood of the mark sent into the divisor, has
  at `0` the mark correction of the velocity of the displacement as its velocity. On a cylinder
  it is read in the coordinates `(s, t)`
  (`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_cylinder_mem_markNbhd`), and
  its velocity is identified by
  `Floer.ThickenedTrajectory.eq_cylinderMarkCorrection_of_preservesNormalAt` and
  `Floer.ThickenedTrajectory.markCorrection_eq_of_cylinderPoint_eq`, through the derivative
  `OnePoint.cylinderExpDeriv` of `(s, t) ↦ e^{2π(s + i t)}`; on a sphere
  (`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_sphere_mem_markNbhd`) it is
  identified by `Floer.ThickenedTrajectory.eq_sphereMarkCorrection_of_preservesNormalAt`.
* `Floer.ThickenedTrajectory.Variation.exists_contMDiffAt_followedMarks_eq_markCorrection`: the
  `k`-th followed mark is a path, smooth near `0`, starting at the extra mark, whose velocity at
  `0` is the mark correction of that of the displacement.
* `Floer.ThickenedTrajectory.Variation.exists_hasMFDerivAt_mapPosition_followedMarks`: carried to
  the fibre over `x.b α` by `x.φ α`, the followed marks have at `0` the velocity of
  `τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))`. As `x.φ α` keeps every
  label (`perm_φ_eq_one`), no reindexing is needed.

The last two adapt the proofs of
`SymplecticGeometry.StableMap.ThickenedMap.exists_contMDiffAt_followedMarks_eq_markCorrection` and
`SymplecticGeometry.StableMap.ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks` from a
smooth family of maps on the normalization of a stable map to a variation of a thickened
trajectory, read on the normalization of the segment of a datum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing Filter
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q h 𝔰 A}

namespace Variation

variable (v : x.Variation)

/-- **The velocity of the map read through a face, at a point.** Let `z` be a point of the
punctured domain at which `v.u τ z` and the simplex coordinate of `v.flowLine τ` are
differentiable in `τ` at `0`. The velocity at `0` of the map `TrajectoryDomain.faceMap` of `v.u τ`
and that simplex coordinate, read through the face of the place of a datum `α`, at `z`, is the
displacement read through the face (`ThickenedTrajectory.markDisplacement`) of the velocity at `0`
of the pair of the cut-off displacement of `v.u τ z` from `x.u z`
(`SymplecticGeometry.chartDisplacement`) and of the motion of the simplex coordinate at `z`. -/
theorem mfderiv_faceMap_apply_one (α : A) {z : x.domain.punctured}
    (hu : MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0)
    (hs : DifferentiableAt ℝ (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z) 0) :
    mfderiv 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun τ ↦ x.domain.faceMap (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
          α.val.fst.val.e z) 0 1 =
      x.markDisplacement α z (mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ))
        (fun τ ↦ (chartDisplacement I (x.u z) (v.u τ z),
          x.domain.simplexCoord (v.flowLine τ) z - x.domain.simplexCoord x.flowLine z)) 0 1) := by
  set L := simplexFaceRetract α.val.fst.val.e
  set s := fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z
  -- the affine map `L` is its linear part plus a constant
  have hL (y : Fin n → ℝ) : HasFDerivAt L L.linear.toContinuousLinearMap y :=
    (L.linear.toContinuousLinearMap.hasFDerivAt.add_const (L 0)).congr_of_eventuallyEq
      (.of_forall fun y ↦ congrFun L.decomp y)
  have hD : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) (fun τ ↦ chartDisplacement I (x.u z) (v.u τ z)) 0
      (mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0) :=
    hasMFDerivAt_chartDisplacement_comp I hu (by rw [u_zero])
  have hP : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ))
      (fun τ ↦ (chartDisplacement I (x.u z) (v.u τ z), s τ - s 0)) 0
      ((mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E).prod (fderiv ℝ s 0)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 hD).prodMk
      (hs.hasFDerivAt.sub_const _))
  have hF : HasMFDerivAt 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
      (fun τ ↦ (v.u τ z, (x.domain.cylinderCoord z).2, L (s τ))) 0
      ((mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (L.linear.toContinuousLinearMap ∘L fderiv ℝ s 0))) :=
    hu.hasMFDerivAt.prodMk ((hasMFDerivAt_const _ _).prodMk
      ((hL _).comp 0 hs.hasFDerivAt).hasMFDerivAt)
  have hs0 : s 0 = x.domain.simplexCoord x.flowLine z := by simp [s]
  rw [← hs0, hP.mfderiv, show (fun τ ↦ x.domain.faceMap (v.u τ)
      (x.domain.simplexCoord (v.flowLine τ)) α.val.fst.val.e z) =
    fun τ ↦ (v.u τ z, (x.domain.cylinderCoord z).2, L (s τ)) from
      funext fun τ ↦ TrajectoryDomain.faceMap_def _ _ _ _ _, hF.mfderiv]
  refine Eq.trans ?_ (x.markDisplacement_apply α z (mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 1)
    (fderiv ℝ s 0 1)).symm
  -- both sides are `(a, 0, L b)` up to `ContinuousLinearMap.prod_apply` and the coercion of
  -- `L.linear` to a continuous linear map, which hold by definition
  rfl

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- At an extra mark of a datum `α`, the value of `v.u τ` is differentiable in `τ` at `0`: the
mark lies on a cylinder, where the family is jointly smooth in `τ` and the coordinates `(s, t)`,
or on a sphere, where it is a smooth family of maps. -/
theorem mdifferentiableAt_u_extraMarkPoint (k : Fin α.val.2.r) :
    MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ v.u τ (x.extraMarkPoint α k)) 0 := by
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders
  · obtain ⟨i, hi⟩ := hv
    obtain ⟨y₀, hy⟩ := x.exists_cylinderPoint_eq_extraMarkPoint α k hi.symm
    rw [← hy]
    exact ((v.contMDiff_cylinder i).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
      (by simp)
  · rw [← x.spherePoint_eq_extraMarkPoint α k hv]
    exact (v.isSmoothFamily_sphere.contMDiff_apply_left ⟨⟨_, hv⟩, _⟩).mdifferentiableAt (by simp)

/-- At an extra mark of a datum `α`, the simplex coordinate of the flow lines `v.flowLine τ` is
differentiable in `τ` at `0`: it is the point of a flow line of the variation at a fixed time,
which is jointly smooth in `τ` and the time. -/
theorem differentiableAt_simplexCoord_extraMarkPoint (k : Fin α.val.2.r) :
    DifferentiableAt ℝ (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) (x.extraMarkPoint α k)) 0 := by
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders
  · obtain ⟨i, hi⟩ := hv
    obtain ⟨y₀, hy⟩ := x.exists_cylinderPoint_eq_extraMarkPoint α k hi.symm
    simp only [← hy, TrajectoryDomain.simplexCoord_cylinderPoint, SimplexFlowLine.coe_curve_apply]
    exact ((v.contDiff_flowLine_apply i).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  · simp only [← x.spherePoint_eq_extraMarkPoint α k hv,
      TrajectoryDomain.simplexCoord_spherePoint, SimplexFlowLine.coe_curve_apply]
    exact ((v.contDiff_flowLine_apply _).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0

/-- **The continued mark and its velocity.** For the `k`-th extra mark of a datum `α`, there is a
path `Q` in the normalization of the segment of `α`, starting at the mark, such that for `τ` near
`0`, `Q` is smooth at `τ`, `Q τ` lies in `x.markNbhd w α k` and is the only point of it that `v.u τ`
and the simplex coordinate of `v.flowLine τ` send into the divisor of `α`, and whose velocity at
`0` is the mark correction of that of the displacement at the mark. -/
theorem exists_continuation_extraMark_mfderiv_eq_markCorrection (k : Fin α.val.2.r) :
    ∃ Q : ℝ → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
        OnePoint ℂ,
      Q 0 = (x.marking α).point (.inr k) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) Q τ ∧ Q τ ∈ x.markNbhd w α k ∧
        ∀ z ∈ x.markNbhd w α k,
          z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔ z = Q τ) ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) Q 0 1 = x.markCorrection α k
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ))
          (fun τ ↦ (chartDisplacement I (x.u (x.extraMarkPoint α k))
              (v.u τ (x.extraMarkPoint α k)),
            x.domain.simplexCoord (v.flowLine τ) (x.extraMarkPoint α k) -
              x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k))) 0 1) := by
  set m := (x.marking α).point (.inr k)
  set e := α.val.fst.val.e
  -- the displacement at a point `z` of the punctured domain
  let D : x.domain.punctured → ℝ → E × (Fin n → ℝ) := fun z τ ↦
    (chartDisplacement I (x.u z) (v.u τ z),
      x.domain.simplexCoord (v.flowLine τ) z - x.domain.simplexCoord x.flowLine z)
  -- restate the goal through `D`, a `let` that unfolds by beta reduction
  change ∃ Q, _ ∧ _ ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) Q 0 1 =
    x.markCorrection α k (mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (D (x.extraMarkPoint α k)) 0 1)
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) m).1 ∈
      range x.domain.cylinders
  · obtain ⟨i, hi⟩ := hv
    obtain ⟨y₀, hy⟩ := x.exists_cylinderPoint_eq_extraMarkPoint α k hi.symm
    obtain ⟨η, hη₀, hev, hpres⟩ :=
      v.exists_continuation_extraMark_cylinder_mem_markNbhd w hi.symm hy
    have hη : ContDiffAt ℝ (⊤ : ℕ∞) η 0 := hev.self_of_nhds.1
    have hu : MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ v.u τ (x.domain.cylinderPoint i y₀)) 0 := by
      rw [hy]
      exact v.mdifferentiableAt_u_extraMarkPoint α k
    have hs : DifferentiableAt ℝ
        (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) (x.domain.cylinderPoint i y₀)) 0 := by
      rw [hy]
      exact v.differentiableAt_simplexCoord_extraMarkPoint α k
    have hd := x.eq_cylinderMarkCorrection_of_preservesNormalAt hi.symm hy (a := deriv η 0)
      (d := mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (D (x.domain.cylinderPoint i y₀)) 0 1) (by
        refine (iff_of_eq (congrArg (PreservesNormalAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor
          (fun z ↦ x.faceMap e (x.domain.cylinderPoint i z)) y₀ (deriv η 0)) ?_)).2 hpres
        rw [funext fun τ ↦ v.cylinderFaceMap_eq_faceMap e i τ y₀]
        exact (v.mfderiv_faceMap_apply_one α hu hs).symm)
    have hDD : mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (D (x.domain.cylinderPoint i y₀)) 0 1 =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (D (x.extraMarkPoint α k)) 0 1 := by
      rw [hy]
    -- the velocity of the moved mark, through the derivative of `(s, t) ↦ e^{2π(s + i t)}`
    have hP : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (x.cylinderMarkPoint α k) y₀
        ((ContinuousLinearMap.id ℝ ℂ).comp (OnePoint.cylinderExpDeriv y₀)) := by
      rw [funext (x.cylinderMarkPoint_def α k)]
      exact (hasMFDerivAt_sigmaMk _ _).comp y₀ (OnePoint.hasMFDerivAt_coe_cylinderExp_mk y₀)
    have hQ := (hη₀ ▸ hP).comp 0 (hη.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    refine ⟨x.cylinderMarkPoint α k ∘ η, ?_, hev.mono fun τ h ↦
      ⟨(x.contMDiff_cylinderMarkPoint α k).contMDiffAt.comp τ h.1.contMDiffAt, h.2⟩, ?_⟩
    · rw [Function.comp_apply, hη₀]
      exact x.cylinderMarkPoint_eq_point_inr hi.symm hy
    · rw [hQ.mfderiv]
      refine Eq.trans ?_ (x.markCorrection_eq_of_cylinderPoint_eq α k hi.symm hy _).symm
      rw [← hDD, ← hd]
      subst hη₀
      -- `fderiv ℝ η 0 1` is `deriv η 0` by definition, and the identity of `ℂ` does nothing
      rfl
  · obtain ⟨ζ, hζ₀, hev, hpres⟩ := v.exists_continuation_extraMark_sphere_mem_markNbhd w hv
    set z₀ := (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) m).2
    have hz₀ := x.spherePoint_eq_extraMarkPoint α k hv
    have hu : MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ v.u τ (x.domain.spherePoint hv z₀)) 0 := by
      rw [hz₀]
      exact v.mdifferentiableAt_u_extraMarkPoint α k
    have hs : DifferentiableAt ℝ
        (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) (x.domain.spherePoint hv z₀)) 0 := by
      rw [hz₀]
      exact v.differentiableAt_simplexCoord_extraMarkPoint α k
    have hd := x.eq_sphereMarkCorrection_of_preservesNormalAt hv
      (a := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 1)
      (d := mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (D (x.domain.spherePoint hv z₀)) 0 1) (by
        refine (iff_of_eq (congrArg (PreservesNormalAt 𝓘(ℝ, ℂ) I α.val.2.divisor
          (fun z ↦ x.faceMap e (x.domain.spherePoint hv z)) z₀ (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 1)) ?_)).2
          hpres
        rw [funext fun τ ↦ v.sphereFaceMap_eq_faceMap e hv τ z₀]
        exact (v.mfderiv_faceMap_apply_one α hu hs).symm)
    have hDD : mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (D (x.domain.spherePoint hv z₀)) 0 1 =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (D (x.extraMarkPoint α k)) 0 1 := by
      rw [hz₀]
    have hζ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 := hev.self_of_nhds.1.mdifferentiableAt (by simp)
    have hQ := (hasMFDerivAt_sigmaMk (I := 𝓘(ℝ, ℂ))
      (M := fun _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V ↦
        OnePoint ℂ) m.1 (ζ 0)).comp 0 hζ.hasMFDerivAt
    refine ⟨Sigma.mk m.1 ∘ ζ, ?_, hev.mono fun τ h ↦
      ⟨(contMDiff_sigmaMk _).contMDiffAt.comp τ h.1, h.2⟩, ?_⟩
    · exact Sigma.ext rfl (heq_of_eq (hζ₀.trans (TrajectoryDomain.snd_segmentIncl _ _)))
    · refine Eq.trans ?_ (x.markCorrection_of_notMem_range α k hv _).symm
      rw [hQ.mfderiv, ← hDD]
      exact hd

/-- **The followed marks move by the mark corrections.** For the `k`-th extra mark of a datum
`α`, there is a path `ζ` in the normalization of the segment of `α`, smooth near `0`, with
`ζ 0` the mark, such that for `τ` near `0` the `k`-th followed mark of the pair of `v.u τ` and
the simplex coordinate of `v.flowLine τ` (`ThickenedTrajectory.followedMarks`) is `ζ τ`, whenever
that pair follows the marks, which it does for `τ` near `0` (`Variation.eventually_followsMarks`).
The velocity of `ζ` at `0` is the mark correction (`ThickenedTrajectory.markCorrection`) of the
velocity at `0` of the displacement at the mark: the cut-off displacement of `v.u τ` from `x.u`
there (`SymplecticGeometry.chartDisplacement`), together with the difference of the simplex
coordinates of `v.flowLine τ` and of `x.flowLine` there. -/
theorem exists_contMDiffAt_followedMarks_eq_markCorrection (k : Fin α.val.2.r) :
    ∃ ζ : ℝ → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
        OnePoint ℂ,
      ζ 0 = (x.marking α).point (.inr k) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ζ τ) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ),
        ∀ hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)),
          followedMarks hf k = ζ τ) ∧
      ∀ a : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 a = x.markCorrection α k
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ))
          (fun τ ↦ (chartDisplacement I (x.u (x.extraMarkPoint α k))
              (v.u τ (x.extraMarkPoint α k)),
            x.domain.simplexCoord (v.flowLine τ) (x.extraMarkPoint α k) -
              x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k))) 0 a) := by
  obtain ⟨Q, hQ₀, hev, h1⟩ := v.exists_continuation_extraMark_mfderiv_eq_markCorrection w α k
  refine ⟨Q, hQ₀, hev.mono fun _ h ↦ h.1, ?_, fun a ↦ ?_⟩
  · filter_upwards [hev] with τ hτ hf
    exact (eq_followedMarks hf hτ.2.1 ((hτ.2.2 _ hτ.2.1).2 rfl)).symm
  · have ha (L : ℝ →L[ℝ] E × (Fin n → ℝ)) : L a = a • L 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have hb (L : ℝ →L[ℝ] ℂ) : L a = a • L 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    exact (hb _).trans ((congrArg (a • ·) h1).trans ((map_smul _ a _).symm.trans
      (congrArg (x.markCorrection α k) (ha _).symm)))

/-- **The followed marks, carried to the fibre, move as `markDirection` says.** There is a tuple
`ζ τ` of points of the normalization of the segment of a datum `α`, starting at the extra marks,
such that for `τ` near `0` the followed marks of the pair of `v.u τ` and the simplex coordinate
of `v.flowLine τ` (`ThickenedTrajectory.followedMarks`) are `ζ τ`, whenever that pair follows the
marks, which it does for `τ` near `0` (`Variation.eventually_followsMarks`). The tuple
`(x.φ α).mapPosition (ζ τ)` of positions of the auxiliary marks of the fibre over `x.b α` is
smooth near `0`, and its derivative at `0` is that of the motion of the marks
`τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))`
(`ThickenedTrajectory.markDirection`). Since `x.φ α` keeps every label (`perm_φ_eq_one`), the
`j`-th entries of both are those of the `j`-th extra mark.

Entry by entry, this is the chain rule for `x.φ α` after the followed mark, whose velocity is the
mark correction of that of the displacement
(`Variation.exists_contMDiffAt_followedMarks_eq_markCorrection`), while `markDirection` is the
differential of `x.φ α` applied to the mark correction of the displacement. -/
theorem exists_hasMFDerivAt_mapPosition_followedMarks :
    ∃ ζ : ℝ → Fin α.val.2.r →
        Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ,
      ζ 0 = (x.marking α).point ∘ Sum.inr ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ),
        ∀ hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)),
          followedMarks hf = ζ τ) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ),
        ContMDiffAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ)) (⊤ : ℕ∞)
          (fun τ ↦ (x.φ α).mapPosition (ζ τ)) τ) ∧
      HasMFDerivAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
        (fun τ ↦ (x.φ α).mapPosition (ζ τ)) 0
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
          (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0) := by
  choose ζ hζ0 hζs hζf hζd using v.exists_contMDiffAt_followedMarks_eq_markCorrection w α
  have hZ : (fun τ ↦ (x.φ α).mapPosition fun k ↦ ζ k τ) = fun τ j ↦ x.φ α (ζ j τ) :=
    funext fun τ ↦ funext fun j ↦ by
      rw [AuxiliaryIso.mapPosition_apply, x.perm_φ_eq_one, Equiv.Perm.one_def,
        Equiv.refl_symm, Equiv.refl_apply]
  refine ⟨fun τ k ↦ ζ k τ, funext hζ0, ?_, ?_, ?_⟩ <;> beta_reduce <;> try rw [hZ]
  · filter_upwards [eventually_all.2 hζf] with τ hτ hf
    exact funext fun k ↦ hτ k hf
  · filter_upwards [eventually_all.2 hζs] with τ hτ
    exact contMDiffAt_pi_iff.2 fun j ↦ ((x.φ α).contMDiff_real _).comp τ (hτ j)
  -- the `j`-th entry of the motion of the marks is a linear map after the displacement at the
  -- `j`-th mark
  set T : Fin α.val.2.r → E × (Fin n → ℝ) →L[ℝ] ℂ := fun j ↦
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr j)) : ℂ →L[ℝ] ℂ) ∘L
      LinearMap.toContinuousLinearMap (x.markCorrection α j : E × (Fin n → ℝ) →ₗ[ℝ] ℂ)
  have hD (j : Fin α.val.2.r) : DifferentiableAt ℝ
      (fun τ ↦ (chartDisplacement I (x.u (x.extraMarkPoint α j)) (v.u τ (x.extraMarkPoint α j)),
        x.domain.simplexCoord (v.flowLine τ) (x.extraMarkPoint α j) -
          x.domain.simplexCoord x.flowLine (x.extraMarkPoint α j))) 0 :=
    (mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_chartDisplacement I _).mdifferentiableAt (by simp)).comp 0
        (v.mdifferentiableAt_u_extraMarkPoint α j))).prodMk
      ((v.differentiableAt_simplexCoord_extraMarkPoint α j).sub_const _)
  have hM : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
      (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0
      (ContinuousLinearMap.pi fun j ↦ T j ∘L fderiv ℝ
        (fun τ ↦ (chartDisplacement I (x.u (x.extraMarkPoint α j)) (v.u τ (x.extraMarkPoint α j)),
          x.domain.simplexCoord (v.flowLine τ) (x.extraMarkPoint α j) -
            x.domain.simplexCoord x.flowLine (x.extraMarkPoint α j))) 0) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_pi.2 fun j ↦
      ((T j).hasFDerivAt.comp (0 : ℝ) (hD j).hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun τ ↦ x.markDirection_apply α j _ _))
  have hφd (j : Fin α.val.2.r) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) (ζ j 0)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr j)) : ℂ →L[ℝ] ℂ) := by
    rw [hζ0]
    exact ((x.φ α).mdifferentiableAt_real _).hasMFDerivAt
  rw [hM.mfderiv]
  refine hasMFDerivAt_pi fun j ↦ ((hφd j).comp 0
    ((hζs j).self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun a ↦ ?_)
  have h := hζd j a
  rw [mfderiv_eq_fderiv] at h
  exact congrArg
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr j)) : ℂ →L[ℝ] ℂ) h

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
