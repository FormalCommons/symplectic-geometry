/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation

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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing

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
      v.cylinderFaceMap α.val.fst.val.e i (τ, y) ∈ simplexIncl M _ '' α.val.2.divisor := by
  have hq (hp) : (⟨Quotient.mk _
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z), hp⟩ :
        x.domain.punctured) = x.domain.cylinderPoint i y :=
    Subtype.ext hz.symm
  -- the dimension of the face and that of the triple of the place type the two sides
  have hF := congrArg (· ∈ simplexIncl M _ '' α.val.2.divisor)
    (v.cylinderFaceMap_def α.val.fst.val.e i (τ, y))
  have hG (p : x.domain.punctured) := congrArg (· ∈ simplexIncl M _ '' α.val.2.divisor)
    (x.domain.faceMap_def (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) α.val.fst.val.e p)
  dsimp only at hF hG
  refine (mem_divisorPoints_iff _ _).trans (Iff.trans ?_ (Iff.of_eq hF).symm)
  refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hd ↦ ⟨hz ▸ (x.domain.cylinderPoint i y).property, ?_⟩⟩
  · rw [hq hp] at hd
    replace hd := (Iff.of_eq (hG _)).mp hd
    rwa [TrajectoryDomain.cylinderCoord_cylinderPoint,
      TrajectoryDomain.simplexCoord_cylinderPoint, SimplexFlowLine.coe_curve_apply] at hd
  · rw [hq]
    refine (Iff.of_eq (hG _)).mpr ?_
    rwa [TrajectoryDomain.cylinderCoord_cylinderPoint,
      TrajectoryDomain.simplexCoord_cylinderPoint, SimplexFlowLine.coe_curve_apply]

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
