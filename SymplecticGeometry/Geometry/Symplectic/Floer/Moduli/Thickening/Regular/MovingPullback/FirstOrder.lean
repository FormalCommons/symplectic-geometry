/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Cylinder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Sphere

/-!
# The followed marks move by the mark corrections along a variation

Let `v` be a variation of a thickened Floer trajectory `x`, let `w` be unfoldings of the charts at
the points `x.b α`, and let `α` be a datum. For `τ` near `0`, the pair of `v.u τ` and the simplex
coordinate of the flow lines `v.flowLine τ` follows the extra marks of `α`
(`Floer.ThickenedTrajectory.Variation.eventually_followsMarks`). This file shows that the
followed marks move smoothly in `τ`, and that their velocity at `0` is the one that the regular
terms use in place of the moving marks: the mark correction
(`Floer.ThickenedTrajectory.markCorrection`) of the velocity of the displacement at the mark. This
is the first-order part of the moving term of [Pardon2016], §10 and Appendix C.

* `Floer.ThickenedTrajectory.Variation.displacement`: the displacement of the variation at a
  point `z` of the punctured domain, the cut-off displacement of `v.u τ z` from `x.u z`
  (`SymplecticGeometry.chartDisplacement`) together with the motion of the simplex coordinate
  there; it vanishes at `0` and is smooth in `τ`. Its velocity at `0`
  (`Floer.ThickenedTrajectory.Variation.hasDerivAt_displacement`) is the pair of the velocity of
  `τ ↦ v.u τ z`, read as a vector of `E`, and that of the simplex coordinate at `z`.
* `Floer.ThickenedTrajectory.Variation.mfderiv_faceMap_apply_one`: at a fixed point of the
  punctured domain, the velocity at `0` of the map read through a face is the displacement read
  through the face (`Floer.ThickenedTrajectory.markDisplacement`) of the velocity of the
  displacement there.
* `Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_mfderiv_eq_markCorrection`:
  each extra mark is continued by a path, smooth near `0`, that is for `τ` near `0` the only point
  of its neighbourhood sent into the divisor, and whose velocity at `0` is the mark correction of
  the velocity of the displacement. On a cylinder it is read in the coordinates `(s, t)`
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
* `Floer.ThickenedTrajectory.Variation.markVelocity`: the velocity of the extra marks of a datum
  along a variation, entry by entry `Floer.ThickenedTrajectory.markDirectionL` (the differential
  of `x.φ α` after the mark correction) of the velocity of the displacement at the mark.
* `Floer.ThickenedTrajectory.Variation.hasMFDerivAt_markDirection`: the derivative at `0` of
  `τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))` sends `1` to
  `Variation.markVelocity` (`Floer.ThickenedTrajectory.Variation.mfderiv_markDirection_apply_one`).
* `Floer.ThickenedTrajectory.Variation.exists_hasMFDerivAt_mapPosition_followedMarks`: carried to
  the fibre over `x.b α` by `x.φ α`, the followed marks have at `0` the velocity of
  `τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))`. As `x.φ α` keeps every
  label (`perm_φ_eq_one`), no reindexing is needed.

`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_mfderiv_eq_markCorrection`
adapts the proof of
`SymplecticGeometry.StableMap.ThickenedMap.exists_contMDiffAt_continuation_mem_markNbhd`,
`Floer.ThickenedTrajectory.Variation.hasMFDerivAt_markDirection` that of
`SymplecticGeometry.StableMap.ThickenedMap.hasMFDerivAt_markDirection_comp`, and
`Floer.ThickenedTrajectory.Variation.exists_contMDiffAt_followedMarks_eq_markCorrection` that of
`SymplecticGeometry.StableMap.ThickenedMap.exists_contMDiffAt_followedMarks_eq_markCorrection`,
from a smooth family of maps on the normalization of a stable map to a variation of a thickened
trajectory, read on the normalization of the segment of a datum.
`Floer.ThickenedTrajectory.Variation.exists_hasMFDerivAt_mapPosition_followedMarks` is, as for
stable maps, an instance of
`SymplecticGeometry.CurveChart.Unfolding.exists_hasMFDerivAt_mapPosition_followedMarks`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing Filter
open scoped Manifold Topology

namespace SymplecticGeometry

open CurveChart.Unfolding (eq_followedMarks followedMarks)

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
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace Variation

variable (v : x.Variation)

/-! ### The displacement at a point -/

/-- **The displacement of a variation at a point** `z` of the punctured domain, as a function of
`τ`: the pair of the cut-off displacement of `v.u τ z` from `x.u z`
(`SymplecticGeometry.chartDisplacement`) and of the difference of the simplex coordinates of
`v.flowLine τ` and of `x.flowLine` at `z`. -/
noncomputable def displacement (z : x.domain.punctured) (τ : ℝ) : E × (Fin n → ℝ) :=
  (chartDisplacement I (x.u z) (v.u τ z),
    x.domain.simplexCoord (v.flowLine τ) z - x.domain.simplexCoord x.flowLine z)

theorem displacement_def (z : x.domain.punctured) (τ : ℝ) :
    v.displacement z τ = (chartDisplacement I (x.u z) (v.u τ z),
      x.domain.simplexCoord (v.flowLine τ) z - x.domain.simplexCoord x.flowLine z) :=
  (rfl)

/-- At `τ = 0` the displacement of a variation vanishes. -/
@[simp]
theorem displacement_zero (z : x.domain.punctured) : v.displacement z 0 = 0 := by
  rw [displacement_def, u_zero, chartDisplacement_self, flowLine_zero, sub_self,
    Prod.mk_zero_zero]

/-- The displacement of a variation at a point is smooth in `τ`. -/
theorem contDiff_displacement (z : x.domain.punctured) : ContDiff ℝ (⊤ : ℕ∞) (v.displacement z) :=
  (contMDiff_iff_contDiff.1 ((contMDiff_chartDisplacement I (x.u z)).comp
    (v.contMDiff_u_apply z))).prodMk
    ((v.contDiff_simplexCoord_flowLine_apply z).sub contDiff_const)

/-- **The velocity of the displacement of a variation.** At a point `z` of the punctured domain,
the displacement `v.displacement z` has velocity at `0` the pair of the velocity of
`τ ↦ v.u τ z` (`Variation.mapVariation`), read as a vector of `E`, and the velocity of the
simplex coordinate of `v.flowLine τ` at `z`. -/
theorem hasDerivAt_displacement (z : x.domain.punctured) :
    HasDerivAt (v.displacement z)
      (v.mapVariation z, deriv (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z) 0) 0 := by
  have hu : MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 :=
    (v.contMDiff_u_apply z).mdifferentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z) 0 :=
    (v.contDiff_simplexCoord_flowLine_apply z).differentiable (by simp) 0
  have hD : HasDerivAt (fun τ ↦ chartDisplacement I (x.u z) (v.u τ z)) (v.mapVariation z) 0 := by
    rw [mapVariation_eq_mfderiv]
    exact hasFDerivAt_iff_hasDerivAt.1 (hasMFDerivAt_iff_hasFDerivAt.1
      (hasMFDerivAt_chartDisplacement_comp I hu (by rw [u_zero])))
  refine (hD.prodMk (hs.hasDerivAt.sub_const (x.domain.simplexCoord x.flowLine z)))
    |>.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)
  exact v.displacement_def z τ

/-! ### The velocity of the map read through a face -/

/-- **The velocity of the map read through a face, at a point.** The velocity at `0` of the map
`TrajectoryDomain.faceMap` of `v.u τ` and of the simplex coordinate of `v.flowLine τ`, read
through the face of the place of a datum `α`, at a point `z` of the punctured domain, is the
displacement read through the face (`ThickenedTrajectory.markDisplacement`) of the velocity at
`0` of the displacement of the variation at `z` (`Variation.displacement`). -/
theorem mfderiv_faceMap_apply_one (α : A) (z : x.domain.punctured) :
    mfderiv 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun τ ↦ x.domain.faceMap (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
          α.val.fst.val.e z) 0 1 =
      x.markDisplacement α z (mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (v.displacement z) 0 1) := by
  set L := simplexFaceRetract α.val.fst.val.e
  set s := fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z
  have hs : DifferentiableAt ℝ s 0 :=
    (v.contDiff_simplexCoord_flowLine_apply z).differentiable (by simp) 0
  -- the affine map `L` is its linear part plus a constant
  have hL (y : Fin n → ℝ) : HasFDerivAt L L.linear.toContinuousLinearMap y :=
    (L.linear.toContinuousLinearMap.hasFDerivAt.add_const (L 0)).congr_of_eventuallyEq
      (.of_forall fun y ↦ congrFun L.decomp y)
  have hP : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (v.displacement z) 0
      (((1 : ℝ →L[ℝ] ℝ).smulRight (v.mapVariation z)).prod (fderiv ℝ s 0)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((v.hasDerivAt_displacement z).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext_ring (by
        simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        -- `ContinuousLinearMap.prod_apply` cannot be rewritten at, since the first factor is a
        -- map to `TangentSpace I (x.u z)`, a synonym of `E`; it is applied factor by factor
        exact Prod.ext (one_smul ℝ _).symm fderiv_apply_one_eq_deriv.symm)))
  have hF : HasMFDerivAt 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
      (fun τ ↦ (v.u τ z, (x.domain.cylinderCoord z).2, L (s τ))) 0
      (((1 : ℝ →L[ℝ] ℝ).smulRight (v.mapVariation z)).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (L.linear.toContinuousLinearMap ∘L fderiv ℝ s 0))) :=
    (v.hasMFDerivAt_u_apply z).prodMk ((hasMFDerivAt_const _ _).prodMk
      ((hL _).comp 0 hs.hasFDerivAt).hasMFDerivAt)
  rw [hP.mfderiv, show (fun τ ↦ x.domain.faceMap (v.u τ)
      (x.domain.simplexCoord (v.flowLine τ)) α.val.fst.val.e z) =
    fun τ ↦ (v.u τ z, (x.domain.cylinderCoord z).2, L (s τ)) from
      funext fun τ ↦ TrajectoryDomain.faceMap_def _ _ _ _ _, hF.mfderiv]
  have h1 : ((1 : ℝ →L[ℝ] ℝ).smulRight (v.mapVariation z)).prod (fderiv ℝ s 0) (1 : ℝ) =
      (v.mapVariation z, fderiv ℝ s 0 1) := by
    simp
  refine Eq.trans ?_ ((congrArg (x.markDisplacement α z) h1).trans
    (x.markDisplacement_apply α z (v.mapVariation z) (fderiv ℝ s 0 1))).symm
  -- both sides are `(a, 0, L b)`, the first factor by `one_smul`, and the others up to
  -- `ContinuousLinearMap.prod_apply` and the coercion of `L.linear` to a continuous linear map,
  -- which hold by definition
  exact Prod.ext (one_smul ℝ (v.mapVariation z)) rfl

/-! ### The continued marks and the followed marks -/

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- **The continued mark and its velocity.** For the `k`-th extra mark of a datum `α`, there is a
path `Q` in the normalization of the segment of `α`, starting at the mark, such that for `τ` near
`0`, `Q` is smooth at `τ`, `Q τ` lies in the `k`-th neighbourhood `x.markNbhd w α k` and is the
only point of it that `v.u τ` and the simplex coordinate of `v.flowLine τ` send into the divisor
of `α`, and whose velocity at `0` is the mark correction of that of the displacement of the
variation at the mark (`Variation.displacement`). The mark lies on a cylinder or on a sphere, and
the path is the continuation of the mark there
(`Variation.exists_continuation_extraMark_cylinder_mem_markNbhd`,
`Variation.exists_continuation_extraMark_sphere_mem_markNbhd`). -/
theorem exists_continuation_extraMark_mfderiv_eq_markCorrection (k : Fin α.val.2.r) :
    ∃ Q : ℝ → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
        OnePoint ℂ,
      Q 0 = (x.marking α).point (.inr k) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) Q τ ∧
        x.markNbhd w α k ∩ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) =
          {Q τ}) ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) Q 0 1 = x.markCorrection α k
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (v.displacement (x.extraMarkPoint α k)) 0 1) := by
  set m := (x.marking α).point (.inr k)
  set e := α.val.fst.val.e
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) m).1 ∈
      range x.domain.cylinders
  · obtain ⟨i, hi⟩ := hv
    obtain ⟨y₀, hy⟩ := x.exists_cylinderPoint_eq_extraMarkPoint α k hi.symm
    obtain ⟨η, hη₀, hev, hpres⟩ :=
      v.exists_continuation_extraMark_cylinder_mem_markNbhd w hi.symm hy
    have hη : ContDiffAt ℝ (⊤ : ℕ∞) η 0 := hev.self_of_nhds.1
    have hd := x.eq_cylinderMarkCorrection_of_preservesNormalAt hi.symm hy (a := deriv η 0)
      (d := mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (v.displacement (x.domain.cylinderPoint i y₀)) 0 1)
      (by
        refine (iff_of_eq (congrArg (PreservesNormalAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor
          (fun z ↦ x.faceMap e (x.domain.cylinderPoint i z)) y₀ (deriv η 0)) ?_)).2 hpres
        rw [funext fun τ ↦ v.cylinderFaceMap_eq_faceMap e i τ y₀]
        exact (v.mfderiv_faceMap_apply_one α _).symm)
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
      rw [← hy, ← hd]
      subst hη₀
      -- `fderiv ℝ η 0 1` is `deriv η 0` by definition, and the identity of `ℂ` does nothing
      rfl
  · obtain ⟨ζ, hζ₀, hev, hpres⟩ := v.exists_continuation_extraMark_sphere_mem_markNbhd w hv
    set z₀ := (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) m).2
    have hd := x.eq_sphereMarkCorrection_of_preservesNormalAt hv
      (a := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 1)
      (d := mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (v.displacement (x.domain.spherePoint hv z₀)) 0 1)
      (by
        refine (iff_of_eq (congrArg (PreservesNormalAt 𝓘(ℝ, ℂ) I α.val.2.divisor
          (fun z ↦ x.faceMap e (x.domain.spherePoint hv z)) z₀ (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 1)) ?_)).2
          hpres
        rw [funext fun τ ↦ v.sphereFaceMap_eq_faceMap e hv τ z₀]
        exact (v.mfderiv_faceMap_apply_one α _).symm)
    have hζ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 := hev.self_of_nhds.1.mdifferentiableAt (by simp)
    have hQ := (hasMFDerivAt_sigmaMk (I := 𝓘(ℝ, ℂ))
      (M := fun _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V ↦
        OnePoint ℂ) m.1 (ζ 0)).comp 0 hζ.hasMFDerivAt
    refine ⟨Sigma.mk m.1 ∘ ζ, ?_, hev.mono fun τ h ↦
      ⟨(contMDiff_sigmaMk _).contMDiffAt.comp τ h.1, h.2⟩, ?_⟩
    · exact Sigma.ext rfl (heq_of_eq (hζ₀.trans (TrajectoryDomain.snd_segmentIncl _ _)))
    · refine Eq.trans ?_ (x.markCorrection_of_notMem_range α k hv _).symm
      rw [hQ.mfderiv, ← x.spherePoint_eq_extraMarkPoint α k hv]
      exact hd

/-- **The followed marks move by the mark corrections.** For the `k`-th extra mark of a datum
`α`, there is a path `ζ` in the normalization of the segment of `α`, smooth near `0`, with
`ζ 0` the mark, such that for `τ` near `0` the `k`-th followed mark of the pair of `v.u τ` and
the simplex coordinate of `v.flowLine τ` (`CurveChart.Unfolding.followedMarks`) is `ζ τ`, whenever
that pair follows the marks, which it does for `τ` near `0` (`Variation.eventually_followsMarks`).
The velocity of `ζ` at `0` is the mark correction (`ThickenedTrajectory.markCorrection`) of the
velocity at `0` of the displacement of the variation at the mark (`Variation.displacement`). -/
theorem exists_contMDiffAt_followedMarks_eq_markCorrection (k : Fin α.val.2.r) :
    ∃ ζ : ℝ → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
        OnePoint ℂ,
      ζ 0 = (x.marking α).point (.inr k) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ζ τ) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ),
        ∀ hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)),
          followedMarks hf k = ζ τ) ∧
      ∀ a : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 a = x.markCorrection α k
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ)) (v.displacement (x.extraMarkPoint α k)) 0 a) := by
  obtain ⟨Q, hQ₀, hev, h1⟩ := v.exists_continuation_extraMark_mfderiv_eq_markCorrection w α k
  refine ⟨Q, hQ₀, hev.mono fun _ h ↦ h.1, ?_, fun a ↦ ?_⟩
  · filter_upwards [hev] with τ hτ hf
    exact (eq_followedMarks hf (hτ.2.ge rfl).1 (hτ.2.ge rfl).2).symm
  · have ha (L : ℝ →L[ℝ] E × (Fin n → ℝ)) : L a = a • L 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have hb (L : ℝ →L[ℝ] ℂ) : L a = a • L 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    exact (hb _).trans ((congrArg (a • ·) h1).trans ((map_smul _ a _).symm.trans
      (congrArg (x.markCorrection α k) (ha _).symm)))

/-! ### The motion of the marks -/

/-- **The velocity of the extra marks of a datum along a variation**: the tuple whose `j`-th
entry is `ThickenedTrajectory.markDirectionL α j` (the mark correction followed by the
differential of `x.φ α` at the `j`-th extra mark) applied to the velocity at `0` of the
displacement of the variation at that mark (`Variation.displacement`). It is the velocity at `0`
of the motion of the marks (`Variation.hasMFDerivAt_markDirection`). -/
noncomputable def markVelocity : Fin α.val.2.r → ℂ :=
  fun j ↦ x.markDirectionL α j (deriv (v.displacement (x.extraMarkPoint α j)) 0)

theorem markVelocity_def :
    v.markVelocity α =
      fun j ↦ x.markDirectionL α j (deriv (v.displacement (x.extraMarkPoint α j)) 0) :=
  (rfl)

theorem markVelocity_apply (j : Fin α.val.2.r) :
    v.markVelocity α j = x.markDirectionL α j (deriv (v.displacement (x.extraMarkPoint α j)) 0) :=
  (rfl)

/-- **The motion of the marks along a variation.** The motion of the marks of a datum `α`
(`ThickenedTrajectory.markDirection`) of `v.u τ` and of the simplex coordinate of
`v.flowLine τ` has at `τ = 0` the derivative that sends `1` to the velocity of the extra marks
`Variation.markVelocity v α`, whose `j`-th entry is `ThickenedTrajectory.markDirectionL α j`
(the mark correction followed by the differential of `x.φ α` at the `j`-th extra mark) after the
velocity at `0` of the displacement of the variation at that mark (`Variation.displacement`). -/
theorem hasMFDerivAt_markDirection :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
      (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (v.markVelocity α)) := by
  have h : HasDerivAt (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)))
      (v.markVelocity α) 0 := hasDerivAt_pi.2 fun j ↦ by
    rw [markVelocity_apply]
    exact ((x.markDirectionL α j).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((v.contDiff_displacement _).differentiable (by simp) 0).hasDerivAt).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by
          beta_reduce
          rw [x.markDirection_apply_eq_markDirectionL, Function.comp_apply, displacement_def])
  exact hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt

/-- **The velocity of the motion of the marks along a variation.** The motion of the marks of a
datum `α` (`ThickenedTrajectory.markDirection`) of `v.u τ` and of the simplex coordinate of
`v.flowLine τ` has at `τ = 0`, on the unit vector, the derivative `Variation.markVelocity v α`. -/
theorem mfderiv_markDirection_apply_one :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
      (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0 1 =
      v.markVelocity α := by
  rw [(v.hasMFDerivAt_markDirection α).mfderiv]
  exact ContinuousLinearMap.toSpanSingleton_apply_one (R₁ := ℝ) (x := v.markVelocity α)

/-- **The followed marks, carried to the fibre, move as `markDirection` says.** There is a tuple
`ζ τ` of points of the normalization of the segment of a datum `α`, starting at the extra marks,
such that for `τ` near `0` the followed marks of the pair of `v.u τ` and the simplex coordinate
of `v.flowLine τ` (`CurveChart.Unfolding.followedMarks`) are `ζ τ`, whenever that pair follows the
marks, which it does for `τ` near `0` (`Variation.eventually_followsMarks`). The tuple
`(x.φ α).mapPosition (ζ τ)` of positions of the auxiliary marks of the fibre over `x.b α` has
at `0` the derivative of the motion of the marks
`τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))`
(`ThickenedTrajectory.markDirection`). Since `x.φ α` keeps every label (`perm_φ_eq_one`), the
`j`-th entries of both are those of the `j`-th extra mark.

Entry by entry, this is the chain rule for `x.φ α` after the followed mark, whose velocity is the
mark correction of that of the displacement
(`Variation.exists_contMDiffAt_followedMarks_eq_markCorrection`), while the derivative of
`markDirection` is the differential of `x.φ α` after the mark correction of that of the
displacement (`Variation.hasMFDerivAt_markDirection`); both families share this step
(`CurveChart.Unfolding.exists_hasMFDerivAt_mapPosition_followedMarks`). -/
theorem exists_hasMFDerivAt_mapPosition_followedMarks :
    ∃ ζ : ℝ → Fin α.val.2.r →
        Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ,
      ζ 0 = (x.marking α).point ∘ Sum.inr ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ),
        ∀ hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)),
          followedMarks hf = ζ τ) ∧
      HasMFDerivAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
        (fun τ ↦ (x.φ α).mapPosition (ζ τ)) 0
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
          (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0) := by
  refine CurveChart.Unfolding.exists_hasMFDerivAt_mapPosition_followedMarks
    (a := fun k b ↦ x.markCorrection α k (mfderiv 𝓘(ℝ) 𝓘(ℝ, E × (Fin n → ℝ))
      (v.displacement (x.extraMarkPoint α k)) 0 b)) (fun k ↦ ?_) fun b j ↦ ?_
  · obtain ⟨ζ, hζ0, hζs, hζf, hζd⟩ := v.exists_contMDiffAt_followedMarks_eq_markCorrection w α k
    exact ⟨ζ, hζ0, hζs.self_of_nhds.mdifferentiableAt (by simp), hζf, hζd⟩
  · have hp : (x.φ α).perm.symm j = j := by
      rw [x.perm_φ_eq_one, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]
    have hb (a : ℝ) : mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
        (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0 a j =
          x.markDirectionL α j (fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0 a) := by
      rw [(v.hasMFDerivAt_markDirection α).mfderiv]
      refine (congrFun (ContinuousLinearMap.toSpanSingleton_apply (x := v.markVelocity α)
        (r := a)) j).trans ?_
      rw [Pi.smul_apply, markVelocity_apply, ← map_smul, ← fderiv_apply_one_eq_deriv, ← map_smul,
        smul_eq_mul, mul_one]
    refine (hb b).trans ?_
    rw [hp, markDirectionL_apply, mfderiv_eq_fderiv']
    -- The two sides agree once the tangent spaces of `ℝ` and of `E × (Fin n → ℝ)` are unfolded
    -- to these spaces.
    rfl

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
