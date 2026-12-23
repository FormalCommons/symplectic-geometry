/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Continuation

/-!
# The points sent into a divisor by a variation, read on a cylinder

For a variation `v` of a thickened Floer trajectory `x` and a datum `α`, the points of the
normalization of the segment of `α` that the map `v.u τ` and the simplex coordinate of the flow
lines `v.flowLine τ` send into the divisor of `α`
(`Floer.ThickenedTrajectory.divisorPoints x α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))`)
are read, over the cylinder `i`, on the family of the variation read through the face of the place
of `α` on that cylinder (`Floer.ThickenedTrajectory.Variation.cylinderFaceMap`): a point over the
point of coordinates `y` of the cylinder is such a point exactly when the family takes a value in
the divisor at `(τ, y)`
(`Floer.ThickenedTrajectory.Variation.mem_divisorPoints_iff_cylinderFaceMap_mem`).

This is the form in which the moving term of [Pardon2016], §10 and Appendix C, sees the extra
marks move along a variation on a cylinder: the family is jointly smooth
(`Floer.ThickenedTrajectory.Variation.contMDiff_cylinderFaceMap`), so a transverse point of the
divisor can be continued in `τ`.

The continuation is first carried out near the mark, in the coordinates `(s, t)` of the cylinder:
the continuation of transverse intersection points with a divisor off its essential boundary
(`Floer.IsTransverseAt.exists_contMDiffAt_continuation_of_isOpenMap`) applies to the family
read through the face and the open map `Floer.ThickenedTrajectory.cylinderMarkPoint x α k` to
the normalization of the segment. It gives a smooth path `η` of coordinates of the moved mark,
the point `cylinderMarkPoint x α k (η τ)`, which is the only point sent into the divisor near the
mark, and keeps the moved mark on the divisor to first order: `deriv η 0` keeps the normal
coordinates of the divisor (`Floer.PreservesNormalAt`) against the derivative of the family in
`τ`.

The continued mark is then the only such point in the whole neighbourhood
`Floer.ThickenedTrajectory.markNbhd x w α k` of the mark, for `τ` near `0`
(`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_cylinder_mem_markNbhd`).
The uniqueness near the mark extends to all of `markNbhd` by the argument away from the mark
shared with the sphere case
(`ThickenedTrajectory.Variation.eventually_mem_markNbhd_and_mem_divisorPoints_iff`). This adapts
the proof of
`SymplecticGeometry.StableMap.ThickenedMap.exists_contMDiffAt_continuation_mem_markNbhd` to the
segment of a datum and to the map read through a face.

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

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ γx γy β h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ γx γy β h 𝔰 A}

namespace Variation

/-- **The points sent into the divisor along a variation, on a cylinder.** Let `z` be a point of
the normalization of the segment of a datum `α` that lies over the point of coordinates `y` of the
cylinder `i`. Then `z` is sent into the divisor of `α` by the map `v.u τ` and the simplex
coordinate of the flow lines `v.flowLine τ` exactly when the family of `v` read through the face
of the place of `α` on that cylinder takes a value in the divisor at `(τ, y)`. -/
theorem mem_divisorPoints_iff_cylinderFaceMap_mem (v : x.Variation) (α : A) (τ : ℝ)
    {i : Fin (x.domain.length + 1)} {y : ℝ × ℝ}
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz : (x.domain.cylinderPoint i y : GluedCurve x.domain.data) =
      Quotient.mk _ (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z)) :
    z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔
      v.cylinderFaceMap α.val.fst.val.e i (τ, y) ∈ simplexIncl M _ '' α.val.2.divisor :=
  -- the dimension of the face and that of the triple of the place type the two sides, which
  -- agree only up to unfolding, so `rw [cylinderFaceMap_eq_faceMap]` fails
  (x.mem_divisorPoints_iff_of_coe_eq α hz).trans
    (Iff.of_eq (congrArg (· ∈ simplexIncl M _ '' α.val.2.divisor)
      (v.cylinderFaceMap_eq_faceMap α.val.fst.val.e i τ y).symm))

/-- **Continuing an extra mark on a cylinder along a variation.** Let `v` be a variation of `x`,
let `w` be unfoldings of the charts at the points `x.b α`, and let the `k`-th extra mark of a
datum `α` lie on the cylinder `i`, at the point of coordinates `y₀`. Then there is a map
`η : ℝ → ℝ × ℝ` with `η 0 = y₀` such that, for `τ` near `0`, `η` is smooth at `τ`, the point
`x.cylinderMarkPoint α k (η τ)` lies in the `k`-th neighbourhood `x.markNbhd w α k`, and the
points of that neighbourhood that `v.u τ` and the simplex coordinate of `v.flowLine τ` send into
the divisor of `α` are exactly that point. Moreover, `deriv η 0` keeps the normal coordinates of
the divisor (`PreservesNormalAt`) against the derivative at `0` of the family of `v` read
through the face at `y₀`. -/
theorem exists_continuation_extraMark_cylinder_mem_markNbhd (v : x.Variation)
    (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) {α : A} {k : Fin α.val.2.r}
    {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i)
    {y₀ : ℝ × ℝ} (hy : x.domain.cylinderPoint i y₀ = x.extraMarkPoint α k) :
    ∃ η : ℝ → ℝ × ℝ, η 0 = y₀ ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ (⊤ : ℕ∞) η τ ∧
        x.cylinderMarkPoint α k (η τ) ∈ x.markNbhd w α k ∧
        ∀ z ∈ x.markNbhd w α k,
          z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔
            z = x.cylinderMarkPoint α k (η τ)) ∧
      PreservesNormalAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor
        (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y₀ (deriv η 0)
        (mfderiv 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
          (fun τ ↦ v.cylinderFaceMap α.val.fst.val.e i (τ, y₀)) 0 1) := by
  set e := α.val.fst.val.e
  set f := v.cylinderFaceMap e i
  have hf0 : (fun z ↦ f (0, z)) = fun z ↦ x.faceMap e (x.domain.cylinderPoint i z) :=
    funext fun z ↦ v.cylinderFaceMap_zero e i z
  have hf₀ : f (0, y₀) = x.faceMap e (x.domain.cylinderPoint i y₀) :=
    v.cylinderFaceMap_zero e i y₀
  have htr : IsTransverseAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor (fun z ↦ f (0, z)) y₀ :=
    hf0 ▸ x.isTransverseAt_cylinder_extraMark hk
  obtain ⟨η, hη₀, N, hN, hev, hder⟩ :=
    htr.exists_contMDiffAt_continuation_of_isOpenMap (k := (⊤ : ℕ∞)) (by simp) le_rfl
      α.val.2.isDivisorModel_divisor
      (Eventually.of_forall fun q ↦ (v.contMDiff_cylinderFaceMap e i).contMDiffAt)
      (Eventually.of_forall fun q ↦ v.cylinderFaceMap_mem_range_simplexIncl e.injective i q)
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (by simp)
      (hf₀ ▸ x.faceMap_cylinderPoint_mem_divisor hy)
      (by rw [hf₀, hy]; exact x.faceMap_notMem_essBoundary α k)
      (x.isOpenMap_cylinderMarkPoint α k)
      (T := fun τ ↦ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)))
      fun τ y ↦ mem_divisorPoints_iff_cylinderFaceMap_mem v α τ
        (x.coe_cylinderPoint_eq_mk_segmentIncl_cylinderMarkPoint hk y)
  have hP₀ : x.cylinderMarkPoint α k y₀ = (x.marking α).point (.inr k) :=
    x.cylinderMarkPoint_eq_point_inr hk hy
  refine ⟨η, hη₀, ?_, ?_⟩
  · filter_upwards [hev, v.eventually_mem_markNbhd_and_mem_divisorPoints_iff w α k
      ((x.continuous_cylinderMarkPoint α k).continuousAt.comp (x := (0 : ℝ))
        hev.self_of_nhds.1.continuousAt)
      (by rw [Function.comp_apply, hη₀, hP₀]) (hP₀ ▸ hN) (hev.mono fun _ h ↦ h.2)]
      with τ hτ hτM
    exact ⟨hτ.1.contDiffAt, hτM⟩
  · have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) η 0 1 = deriv η 0 := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (𝕜 := ℝ)
    exact hf0 ▸ hd ▸ hder 1

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
