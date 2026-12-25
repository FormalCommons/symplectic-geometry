/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.ChartDisplacement
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIsoDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Periodic
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackTangentBundle

/-!
# The regular locus of thickened Floer trajectories: the mark corrections and the regular terms

The regular locus of the thickened spaces of Floer trajectories ([Pardon2016], §10 and
Appendix C) varies the map `u` and the flow lines `ℓ` of a thickened trajectory `x` with its curve
fixed. The extra marks of a datum `α` are the points where the map `(u, t, ℓ)`, read through the
face of the place of `α` (`Floer.PreTrajectory.faceMap`), meets the divisor of `α`, so they move
with `u` and `ℓ`, while the coordinate `t` of a point of the fixed curve does not. This file gives
their first-order motion, the mark corrections, which the perturbation terms of the regular locus
use in place of the moving marks, and the regular terms built from them.

A displacement of the `k`-th extra mark is a pair `(v, w)`: a tangent vector `v` of `M` at the
value of `u` there, and a vector `w` of `ℝⁿ`, the displacement of the point of the flow line at
the coordinate `s` of the mark. Read through the face, with no move of `t`, it is the tangent
vector `(v, 0, L w)` of `M × S¹ × ℝᵏ`, `L` the linear part of `simplexFaceRetract`
(`Floer.ThickenedTrajectory.markDisplacement`). The flow `simplexFlowCoord` is not linear in the
point of the flow line at time `0`, so a variation of that point gives its displacement at `s`
through the derivative of the flow; the correction is linear in the displacement itself.

The correction is minus the inverse of `Floer.IsTransverseAt.normalEquiv` after the normal
coordinates of a chart of the divisor (`Floer.IsTransverseAt.normalCorrection`), which does not
depend on the chart, applied to the displacement, so that the moved mark stays on the divisor to
first order, and is the only motion of the mark that does. As transversality is asked on each
component in its own coordinates, there are two cases:

* `Floer.ThickenedTrajectory.cylinderMarkCorrection`: for a mark on the cylinder `i` at the point
  `cylinderPoint i y`, a vector of `ℝ × ℝ`, in the coordinates `(s, t)` of the cylinder;
* `Floer.ThickenedTrajectory.sphereMarkCorrection`: for a mark on a sphere, a tangent vector of
  the Riemann sphere at the mark.

Each has its formula through any chart (`cylinderMarkCorrection_apply`,
`sphereMarkCorrection_apply`). Through all charts of the divisor at once, the correction is the
one vector that keeps the normal coordinates against the displacement read through the face
(`Floer.PreservesNormalAt`; `preservesNormalAt_cylinderMarkCorrection`,
`eq_cylinderMarkCorrection_of_preservesNormalAt`, and the same for spheres). On cylinders, the
uniqueness also gives `cylinderMarkCorrection_eq_of_mfderiv_eq`: two marks, possibly of two
trajectories, have equal corrections where the maps read through the face have equal values and
derivatives.

`Floer.ThickenedTrajectory.markCorrection x α k` puts the two together as a tangent vector of the
component `OnePoint ℂ` of the curve at the mark, as `StableMap.ThickenedMap.markCorrection` does
for stable maps: on a cylinder, the correction in `(s, t)` is carried by the derivative of
`(s, t) ↦ e^{2π(s + i t)}` at a point of coordinates of the mark, the derivative through which
`Floer.ThickeningDatum.cylinderPerturbation` reads the pullback on the cylinders
(`markCorrection_of_mem_range`, `markCorrection_of_notMem_range`). On a cylinder the result does
not depend on the cylinder or the coordinates of the mark that are used
(`markCorrection_eq_of_cylinderPoint_eq`): two coordinates of the mark differ by an integer in
`t` (`Floer.TrajectoryDomain.cylinderPoint_eq_cylinderPoint_iff`). The map read through the
face is invariant under that translation, so its derivatives at the two coordinates agree
(`Function.Periodic.mfderiv`), and so do those of `(s, t) ↦ e^{2π(s + i t)}`
(`OnePoint.cylinderExpDeriv_congr`).

The construction adapts `SymplecticGeometry.StableMap.ThickenedMap.markCorrection`, with its
first-order statement `StableMap.ThickenedMap.mfderiv_markCorrection_add_mem_range` and its
uniqueness `StableMap.ThickenedMap.eq_markCorrection_of_mfderiv_add_mem`, to the divisors of
`M × S¹ × Δⁿ` with corners and their normal coordinates.

The regular terms replace the perturbation terms `ThickeningDatum.cylinderPerturbation` and
`ThickeningDatum.spherePerturbation` in the regular locus. They take, besides a vector `e`, a map
`u` and a simplex coordinate `s` on the punctured domain, and depend on them only through finitely
many values: `u` at the point and at the extra marks, `s` at the extra marks. For unfoldings
`w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)`:

* `Floer.ThickenedTrajectory.markDirection x α u s`: the corrections of the extra marks
  (`markCorrection`) of the displacements of `u` from `x.u` (`SymplecticGeometry.chartDisplacement`)
  and of `s` from the simplex coordinate of `x`, carried to the fibre over `x.b α` by the
  differential of `x.φ α`. As `(x.φ α).perm = 1`, the `k`-th entry moves the `k`-th auxiliary
  mark of the fibre, and no reindexing is needed. Its `k`-th entry is the linear map
  `Floer.ThickenedTrajectory.markDirectionL x α k` applied to the two displacements
  (`markDirection_apply_eq_markDirectionL`).
* `Floer.ThickenedTrajectory.markTerm x w α e u s z y`: the derivative in the marks of the pullback
  along `w α` (`CurveChart.pullbackIsoDeriv`) in that direction, composed with the differential
  of `x.φ α` at `z`. It is the value at that direction of the mark term in a direction,
  `Floer.ThickenedTrajectory.markTermIn x w α e z y`, continuous and linear in the direction
  (`markTerm_eq_markTermIn`). Like the perturbation itself, it vanishes near each node and mark of
  the segment, at every target point
  (`Floer.ThickenedTrajectory.eventually_markTermIn_eq_zero_of_notMem_punctured`), by
  `SymplecticGeometry.CurveChart.eventually_pullbackIsoDeriv_eq_zero`.
* `Floer.ThickenedTrajectory.regCylinderTerm` and `Floer.ThickenedTrajectory.regSphereTerm`: the
  frozen terms at the fixed `x.φ α` plus the mark term, read on the components of the domain
  as the frozen terms are (`Floer.TrajectoryDomain.segmentCylinderTerm`,
  `Floer.TrajectoryDomain.segmentSphereTerm`), on the cylinders through the coordinates
  `(s, t) ↦ e^{2π(s + i t)}`. They vanish off the
  segment of `α`, and on it are the frozen term plus the mark term (`regCylinderTerm_of_mem`,
  `regSphereTerm_of_mem`).

The reading on a sphere of the mark term in a direction is smooth in the tangent vector and the
target point together (`contMDiff_segmentSphereTerm_markTermIn_tangentBundle`). On the segment
this is `SymplecticGeometry.CurveChart.contMDiff_pullbackIsoDeriv_comp_mfderiv_tangentBundle`,
which states it once for the charts of stable curves, and
`Floer.TrajectoryDomain.contMDiff_segmentSphereTerm_tangentBundle` passes it to every component.
Composed with the tangent vectors `OnePoint.cylinderExpDeriv z v`, smooth in `z`
(`OnePoint.contMDiff_cylinderExpDeriv_tangentBundle`), it gives the same for the reading on a
cylinder in its coordinates `z` (`contMDiff_uncurry_segmentCylinderTerm_markTermIn_tangentBundle`),
as `Floer.ThickeningDatum.contMDiff_uncurry_cylinderPerturbation_tangentBundle` does for the
perturbation terms.

Where `u` and `s` agree with `x.u` and the simplex coordinate of `x` at the extra marks,
both displacements vanish (`chartDisplacement_self`), so the mark terms vanish
(`markDirection_eq_zero`, `markTerm_eq_zero`). At `x` itself, the regular terms are therefore the
frozen ones (`regCylinderTerm_self`, `regSphereTerm_self`), and the thickened equations hold with
them in place of the perturbation terms (`cylinderOperatorOfTerms_regCylinderTerm_eq_zero`,
`sphereOperatorOfTerms_regSphereTerm_eq_zero`). The construction adapts
`SymplecticGeometry.StableMap.ThickenedMap.markDirection`,
`SymplecticGeometry.StableMap.ThickenedMap.markDirectionL`,
`SymplecticGeometry.StableMap.ThickenedMap.markTermIn` and
`SymplecticGeometry.StableMap.ThickenedMap.regPerturbation`; unlike there, no antilinear part is
taken in the terms, since the Floer equations of a thickened trajectory take it themselves.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C, the regular locus of the setup for gluing.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Module Set TauCeti TauCeti.NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (α : A)

/-! ### Displacements -/

/-- **The displacement read through a face.** At a point `z` of the punctured domain, a tangent
vector `v` of `M` at `x.u z` and a vector `w` of `ℝⁿ`, the displacement of the point of the flow
line, give the tangent vector `(v, 0, L w)` of `M × S¹ × ℝᵏ` at the value of the map read through
the face of the place of `α` (`PreTrajectory.faceMap`), where `L` is the linear part of
`simplexFaceRetract`: the coordinate `t` of a point of the fixed curve does not move. -/
def markDisplacement (z : x.domain.punctured) :
    TangentSpace I (x.u z) × (Fin n → ℝ) →ₗ[ℝ]
      TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (x.faceMap α.val.fst.val.e z) :=
  (LinearMap.fst ℝ E (Fin n → ℝ)).prod ((0 : E × (Fin n → ℝ) →ₗ[ℝ] ℝ).prod
    ((simplexFaceRetract α.val.fst.val.e).linear ∘ₗ LinearMap.snd ℝ E (Fin n → ℝ)))

@[simp]
theorem markDisplacement_apply (z : x.domain.punctured) (v : TangentSpace I (x.u z))
    (w : Fin n → ℝ) :
    x.markDisplacement α z (v, w) = (v, 0, (simplexFaceRetract α.val.fst.val.e).linear w) :=
  (rfl)

variable (k : Fin α.val.2.r)

/-! ### The correction of a mark on a cylinder -/

section Cylinder

variable {α k} {i : Fin (x.domain.length + 1)}
  (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))).1 = x.domain.cylinders i)
  {y : ℝ × ℝ} (hy : x.domain.cylinderPoint i y = x.extraMarkPoint α k)

/-- **The correction of an extra mark on a cylinder**, at a point `y` of coordinates of the mark:
the normal correction (`IsTransverseAt.normalCorrection`) of the map read through the face of the
place of `α` on the cylinder `i`, after the displacement read through the face
(`ThickenedTrajectory.markDisplacement`), a vector of `ℝ × ℝ` in the coordinates `(s, t)`. -/
def cylinderMarkCorrection :
    TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) y :=
  (x.isTransverseAt_cylinder_extraMark hk).normalCorrection α.val.2.isDivisorModel_divisor
      (x.faceMap_cylinderPoint_mem_divisor hy) (by simp) ∘ₗ
    x.markDisplacement α (x.domain.cylinderPoint i y)

theorem cylinderMarkCorrection_eq_normalCorrection_apply
    (d : TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ)) :
    x.cylinderMarkCorrection hk hy d =
      (x.isTransverseAt_cylinder_extraMark hk).normalCorrection α.val.2.isDivisorModel_divisor
        (x.faceMap_cylinderPoint_mem_divisor hy) (by simp)
        (x.markDisplacement α (x.domain.cylinderPoint i y) d) :=
  (rfl)

variable {p' : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin α.val.fst.val.k)}
  (χ : DivisorChart I α.val.2.divisor p')
  (hsrc : x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y) ∈ χ.chart.source)

/-- The correction of an extra mark on a cylinder, through any chart `χ` of the divisor whose
source contains the value of the map at the mark: minus the inverse of the `normalEquiv` of `χ`
applied to the normal coordinates of the displacement read through the face. -/
theorem cylinderMarkCorrection_apply
    (d : TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ)) :
    x.cylinderMarkCorrection hk hy d =
      -((x.isTransverseAt_cylinder_extraMark hk).normalEquiv
        (x.faceMap_cylinderPoint_mem_divisor hy) χ hsrc (by simp)).symm
        (χ.normalDeriv _ (x.markDisplacement α (x.domain.cylinderPoint i y) d)) := by
  rw [x.cylinderMarkCorrection_eq_normalCorrection_apply hk hy]
  exact (x.isTransverseAt_cylinder_extraMark hk).normalCorrection_apply _ _ _ χ hsrc _

/-- The correction of an extra mark on a cylinder keeps the normal coordinates of the divisor to
first order against the displacement read through the face. -/
theorem preservesNormalAt_cylinderMarkCorrection
    (d : TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ)) :
    PreservesNormalAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y
      (x.cylinderMarkCorrection hk hy d) (x.markDisplacement α (x.domain.cylinderPoint i y) d) := by
  rw [x.cylinderMarkCorrection_eq_normalCorrection_apply hk hy]
  exact (x.isTransverseAt_cylinder_extraMark hk).preservesNormalAt_normalCorrection _ _ _ _

/-- A vector of `ℝ × ℝ` that keeps the normal coordinates of the divisor to first order against a
displacement `d` read through the face, on the cylinder `i` at a point `y` of coordinates of the
mark, is the correction of `d`. -/
theorem eq_cylinderMarkCorrection_of_preservesNormalAt {a : TangentSpace 𝓘(ℝ, ℝ × ℝ) y}
    {d : TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ)}
    (hN : PreservesNormalAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y a
      (x.markDisplacement α (x.domain.cylinderPoint i y) d)) :
    a = x.cylinderMarkCorrection hk hy d := by
  rw [x.cylinderMarkCorrection_eq_normalCorrection_apply hk hy]
  exact hN.eq_normalCorrection _ _ _ _

include hk hy in
/-- **The corrections of two marks on cylinders agree** when the maps read through the face of the
place of `α`, on the cylinder `i` of `x` and on the cylinder `i'` of a second trajectory `x'`, take
the same value and have the same derivative at points `y` and `y'` of coordinates of the two
marks: both corrections of a displacement `d` are then characterized by the same condition. -/
theorem cylinderMarkCorrection_eq_of_mfderiv_eq {x' : ThickenedTrajectory σ p q β h 𝔰 A}
    {k' : Fin α.val.2.r} {i' : Fin (x'.domain.length + 1)}
    (hk' : (x'.domain.segmentIncl (x'.start α) (x'.stop α) (x'.start_lt_stop α)
      ((x'.marking α).point (.inr k'))).1 = x'.domain.cylinders i')
    {y' : ℝ × ℝ} (hy' : x'.domain.cylinderPoint i' y' = x'.extraMarkPoint α k')
    (hval : x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y) =
      x'.faceMap α.val.fst.val.e (x'.domain.cylinderPoint i' y'))
    (hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun z ↦ x'.faceMap α.val.fst.val.e (x'.domain.cylinderPoint i' z)) y')
    (d : TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ)) :
    (x.cylinderMarkCorrection hk hy d : ℝ × ℝ) = x'.cylinderMarkCorrection hk' hy' d := by
  refine x'.eq_cylinderMarkCorrection_of_preservesNormalAt hk' hy'
    (preservesNormalAt_def.2 fun _ χ hsrc ↦ ?_)
  -- the type is given so that the derivative is stated at the model of `M × S¹ × ℝᵏ`, as in `hmf`;
  -- `PreservesNormalAt` gives it through the dimension of the divisor
  have h0 : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y
        (x.cylinderMarkCorrection hk hy d) +
      x.markDisplacement α (x.domain.cylinderPoint i y) d ∈ (χ.normalDeriv _).ker :=
    preservesNormalAt_def.1 (x.preservesNormalAt_cylinderMarkCorrection hk hy d) _ χ
      (hval ▸ hsrc)
  rw [hmf] at h0
  obtain ⟨v, w⟩ := d
  -- `rw` cannot rewrite the two displacements, whose tangent spaces are typed through the
  -- dimension of the divisor; `simp` turns both into `(v, 0, L w)`, and these agree at points
  -- of equal value
  simp only [markDisplacement_apply] at h0 ⊢
  exact hval ▸ h0

end Cylinder

/-! ### The correction of a mark on a sphere -/

section Sphere

variable {α k}
  (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))).1 ∉ range x.domain.cylinders)
include hv

/-- **The correction of an extra mark on a sphere**: the normal correction
(`IsTransverseAt.normalCorrection`) of the map read through the face of the place of `α` on the
component of the mark, after the displacement read through the face
(`ThickenedTrajectory.markDisplacement`), a tangent vector of the Riemann sphere at the mark. -/
def sphereMarkCorrection :
    TangentSpace I (x.u (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2)) × (Fin n → ℝ) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k))).2 :=
  (x.isTransverseAt_sphere_extraMark hv).normalCorrection α.val.2.isDivisorModel_divisor
      (x.faceMap_spherePoint_mem_divisor hv) Complex.finrank_real_complex ∘ₗ
    x.markDisplacement α _

theorem sphereMarkCorrection_eq_normalCorrection_apply
    (d : TangentSpace I (x.u (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2)) × (Fin n → ℝ)) :
    x.sphereMarkCorrection hv d =
      (x.isTransverseAt_sphere_extraMark hv).normalCorrection α.val.2.isDivisorModel_divisor
        (x.faceMap_spherePoint_mem_divisor hv) Complex.finrank_real_complex
        (x.markDisplacement α _ d) :=
  (rfl)

variable {p' : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin α.val.fst.val.k)}
  (χ : DivisorChart I α.val.2.divisor p')
  (hsrc : x.faceMap α.val.fst.val.e (x.domain.spherePoint hv
    (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).2) ∈ χ.chart.source)

/-- The correction of an extra mark on a sphere, through any chart `χ` of the divisor whose
source contains the value of the map at the mark: minus the inverse of the `normalEquiv` of `χ`
applied to the normal coordinates of the displacement read through the face. -/
theorem sphereMarkCorrection_apply
    (d : TangentSpace I (x.u (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2)) × (Fin n → ℝ)) :
    x.sphereMarkCorrection hv d =
      -((x.isTransverseAt_sphere_extraMark hv).normalEquiv
        (x.faceMap_spherePoint_mem_divisor hv) χ hsrc Complex.finrank_real_complex).symm
        (χ.normalDeriv _ (x.markDisplacement α _ d)) := by
  rw [x.sphereMarkCorrection_eq_normalCorrection_apply hv]
  exact (x.isTransverseAt_sphere_extraMark hv).normalCorrection_apply _ _ _ χ hsrc _

/-- The correction of an extra mark on a sphere keeps the normal coordinates of the divisor to
first order against the displacement read through the face. -/
theorem preservesNormalAt_sphereMarkCorrection
    (d : TangentSpace I (x.u (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2)) × (Fin n → ℝ)) :
    PreservesNormalAt 𝓘(ℝ, ℂ) I α.val.2.divisor
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z))
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k))).2
      (x.sphereMarkCorrection hv d) (x.markDisplacement α _ d) := by
  rw [x.sphereMarkCorrection_eq_normalCorrection_apply hv]
  exact (x.isTransverseAt_sphere_extraMark hv).preservesNormalAt_normalCorrection _ _ _ _

/-- A tangent vector of the Riemann sphere at the mark that keeps the normal coordinates of the
divisor to first order against a displacement `d` read through the face, on the component of the
mark, is the correction of `d`. -/
theorem eq_sphereMarkCorrection_of_preservesNormalAt
    {a : TangentSpace 𝓘(ℝ, ℂ) (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).2}
    {d : TangentSpace I (x.u (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2)) × (Fin n → ℝ)}
    (hN : PreservesNormalAt 𝓘(ℝ, ℂ) I α.val.2.divisor
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z))
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k))).2 a (x.markDisplacement α _ d)) :
    a = x.sphereMarkCorrection hv d := by
  rw [x.sphereMarkCorrection_eq_normalCorrection_apply hv]
  exact hN.eq_normalCorrection _ _ _ _

end Sphere

/-! ### The correction as a tangent vector of the curve -/

/-- A point of coordinates `(s, t)` of the `k`-th extra mark of `α`, when the mark lies on a
cylinder: the point of that cylinder with these coordinates is the mark
(`cylinderPoint_extraMarkCoord`). -/
def extraMarkCoord
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders) : ℝ × ℝ :=
  (x.exists_cylinderPoint_eq_extraMarkPoint α k (mem_range.1 hv).choose_spec.symm).choose

theorem cylinderPoint_extraMarkCoord
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders) :
    x.domain.cylinderPoint (mem_range.1 hv).choose (x.extraMarkCoord α k hv) =
      x.extraMarkPoint α k :=
  (x.exists_cylinderPoint_eq_extraMarkPoint α k (mem_range.1 hv).choose_spec.symm).choose_spec

/-- **The correction of the `k`-th extra mark** of a datum `α`, a tangent vector of the component
`OnePoint ℂ` of the curve at the mark, linear in the displacement `(v, w)` of the value of `u` at
the mark and of the point of the flow line at its coordinate `s`. On a sphere it is
`ThickenedTrajectory.sphereMarkCorrection`; on a cylinder it is
`ThickenedTrajectory.cylinderMarkCorrection` at the point `extraMarkCoord` of coordinates of the
mark, carried by the derivative of `(s, t) ↦ e^{2π(s + i t)}` there. -/
def markCorrection :
    TangentSpace I (x.u (x.extraMarkPoint α k)) × (Fin n → ℝ) →ₗ[ℝ] ℂ :=
  if hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders then
    (OnePoint.cylinderExpDeriv (x.extraMarkCoord α k hv)).toLinearMap ∘ₗ
      (x.cylinderMarkCorrection (mem_range.1 hv).choose_spec.symm
        (x.cylinderPoint_extraMarkCoord α k hv) : E × (Fin n → ℝ) →ₗ[ℝ] ℝ × ℝ)
  else (x.sphereMarkCorrection hv : E × (Fin n → ℝ) →ₗ[ℝ] ℂ)

/-- On a cylinder, the correction of an extra mark is `ThickenedTrajectory.cylinderMarkCorrection`
at the point `extraMarkCoord` of coordinates of the mark, carried by the derivative of
`(s, t) ↦ e^{2π(s + i t)}` there. -/
theorem markCorrection_of_mem_range
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders)
    (d : TangentSpace I (x.u (x.extraMarkPoint α k)) × (Fin n → ℝ)) :
    x.markCorrection α k d =
      OnePoint.cylinderExpDeriv (x.extraMarkCoord α k hv)
        (x.cylinderMarkCorrection (mem_range.1 hv).choose_spec.symm
          (x.cylinderPoint_extraMarkCoord α k hv) d) := by
  simp only [markCorrection, hv, ↓reduceDIte]
  -- the branch is typed by the model spaces `E × ℝⁿ`, `ℝ × ℝ` and `ℂ`, the goal by tangent spaces
  rfl

/-- **The correction does not depend on the coordinates of the mark.** If the `k`-th extra mark of
`α` lies on the cylinder `i` and is its point of coordinates `y`, the correction of the mark is
`ThickenedTrajectory.cylinderMarkCorrection` at `y`, carried by the derivative of
`(s, t) ↦ e^{2π(s + i t)}` at `y`. -/
theorem markCorrection_eq_of_cylinderPoint_eq {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i)
    {y : ℝ × ℝ} (hy : x.domain.cylinderPoint i y = x.extraMarkPoint α k)
    (d : TangentSpace I (x.u (x.extraMarkPoint α k)) × (Fin n → ℝ)) :
    x.markCorrection α k d =
      OnePoint.cylinderExpDeriv y (x.cylinderMarkCorrection hk hy d) := by
  have hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders := ⟨i, hk.symm⟩
  rw [x.markCorrection_of_mem_range α k hv d]
  obtain rfl : (mem_range.1 hv).choose = i :=
    x.domain.cylinders_injective ((mem_range.1 hv).choose_spec.trans hk)
  have hy' := x.cylinderPoint_extraMarkCoord α k hv
  set y' := x.extraMarkCoord α k hv
  -- the two points of coordinates differ by `δ`, which moves no point of the cylinder
  obtain ⟨h1, h2⟩ := x.domain.cylinderPoint_eq_cylinderPoint_iff.1 (hy'.trans hy.symm)
  set δ := y' - y
  have hδ (w : ℝ × ℝ) : (w + δ).1 = w.1 ∧ (((w + δ).2 : ℝ) : AddCircle (1 : ℝ)) = w.2 := by
    refine ⟨by simp [δ, h1], ?_⟩
    rw [Prod.snd_add, Prod.snd_sub, AddCircle.coe_add, AddCircle.coe_sub, h2, sub_self, add_zero]
  have hyδ : y' = y + δ := (add_sub_cancel y y').symm
  have hF : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint (mem_range.1 hv).choose z))
        y' =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint (mem_range.1 hv).choose z))
          y := by
    rw [hyδ]
    exact Function.Periodic.mfderiv (fun w ↦ by
      rw [x.domain.cylinderPoint_eq_cylinderPoint_iff.2 (hδ w)]) y
  have hexp : OnePoint.cylinderExpDeriv y' = OnePoint.cylinderExpDeriv y :=
    OnePoint.cylinderExpDeriv_congr h1 h2
  -- by uniqueness, the corrections at the two points of coordinates agree
  have hFy : x.faceMap α.val.fst.val.e (x.domain.cylinderPoint (mem_range.1 hv).choose y) =
      x.faceMap α.val.fst.val.e (x.domain.cylinderPoint (mem_range.1 hv).choose y') := by
    rw [hy', hy]
  have hC := x.cylinderMarkCorrection_eq_of_mfderiv_eq hk hy (mem_range.1 hv).choose_spec.symm hy'
    hFy hF.symm d
  rw [← hC, hexp]
  -- `d` is read in the tangent space of `M` at `extraMarkPoint α k` on the left and at the equal
  -- point `cylinderPoint i y` on the right; both are `E`, which `rw` does not see
  rfl

/-- On a sphere, the correction of an extra mark is `ThickenedTrajectory.sphereMarkCorrection`. -/
theorem markCorrection_of_notMem_range
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∉ range x.domain.cylinders)
    (d : TangentSpace I (x.u (x.extraMarkPoint α k)) × (Fin n → ℝ)) :
    x.markCorrection α k d = x.sphereMarkCorrection hv d := by
  simp only [markCorrection, hv, ↓reduceDIte]
  -- the branch is typed by the model spaces `E × ℝⁿ` and `ℂ`, the goal by tangent spaces
  rfl


/-! ### The regular terms -/

end ThickenedTrajectory

namespace ThickenedTrajectory

open scoped TauCeti.ComplexManifold

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- **The motion of the extra marks** of a datum `α`, for a map `u` and a simplex coordinate `s`
on the punctured domain: the tuple whose `k`-th entry is the correction of the `k`-th extra mark
(`ThickenedTrajectory.markCorrection`) of the displacement made of the cut-off displacement of
`u` from `x.u` at the mark (`SymplecticGeometry.chartDisplacement`) and the difference of `s` and
the simplex coordinate of `x` at the mark, carried to the fibre over `x.b α` by the
differential of `x.φ α`. Since `x.φ α` keeps every label (`perm_φ_eq_one`), the `k`-th entry is
a tangent vector at the `k`-th auxiliary mark of the fibre. -/
def markDirection (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ) :
    Fin α.val.2.r → ℂ := fun k ↦
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k))
    (x.markCorrection α k
      ((chartDisplacement I (x.u (x.extraMarkPoint α k)) (u (x.extraMarkPoint α k)) : E),
        s (x.extraMarkPoint α k) - x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k)))

theorem markDirection_apply (k : Fin α.val.2.r) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) :
    x.markDirection α u s k =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k))
        (x.markCorrection α k
          ((chartDisplacement I (x.u (x.extraMarkPoint α k)) (u (x.extraMarkPoint α k)) : E),
            s (x.extraMarkPoint α k) -
              x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k))) :=
  (rfl)

/-- The linear map behind the `k`-th entry of the motion of the extra marks: the mark correction
(`ThickenedTrajectory.markCorrection`) followed by the differential of `x.φ α` at the `k`-th
extra mark, read as a map from the pairs of displacements to `ℂ`. -/
def markDirectionL (k : Fin α.val.2.r) : E × (Fin n → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k)) :
      ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ (x.markCorrection α k : E × (Fin n → ℝ) →ₗ[ℝ] ℂ))

theorem markDirectionL_apply (k : Fin α.val.2.r) (d : E × (Fin n → ℝ)) :
    x.markDirectionL α k d =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k)) (x.markCorrection α k d) :=
  (rfl)

/-- The `k`-th entry of the motion of the extra marks is `ThickenedTrajectory.markDirectionL`
applied to the pair of the displacement of `u` from `x.u` and of the difference of `s` and the
simplex coordinate of `x`, at the `k`-th extra mark. -/
theorem markDirection_apply_eq_markDirectionL (k : Fin α.val.2.r) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) :
    x.markDirection α u s k =
      x.markDirectionL α k
        ((chartDisplacement I (x.u (x.extraMarkPoint α k)) (u (x.extraMarkPoint α k)) : E),
          s (x.extraMarkPoint α k) - x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k)) :=
  (x.markDirectionL_apply α k _).symm

/-- **Where `u` and `s` agree with `x` at the extra marks, the marks do not move**: if `u`
agrees with `x.u` and `s` with the simplex coordinate of `x` at each extra mark, both
displacements vanish (`chartDisplacement_self`), so every correction does. -/
theorem markDirection_eq_zero {u : x.domain.punctured → M} {s : x.domain.punctured → Fin n → ℝ}
    (hu : ∀ k, u (x.extraMarkPoint α k) = x.u (x.extraMarkPoint α k))
    (hs : ∀ k,
      s (x.extraMarkPoint α k) = x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k)) :
    x.markDirection α u s = 0 := by
  funext k
  rw [markDirection_apply, hu, hs, chartDisplacement_self, sub_self]
  -- the pair `(0, 0)` is typed by `E`, the domain of the correction by a tangent space of `M`
  exact (congrArg _ (map_zero (x.markCorrection α k))).trans (map_zero _)

/-- **At `x`, the extra marks do not move**: for the map `x.u` and the simplex coordinate of
`x`, every correction vanishes. -/
theorem markDirection_self :
    x.markDirection α x.u (x.domain.simplexCoord x.flowLine) = 0 :=
  x.markDirection_eq_zero α (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- **The mark term of a datum** at a point `z` of its segment, for a target point `y`: the
derivative in the marks of the pullback of the perturbation of `e` along the unfolding `w α`
(`CurveChart.pullbackIsoDeriv`) at `x.φ α z`, for the constant map with value `y`, in the
direction of the motion of the extra marks (`ThickenedTrajectory.markDirection`), composed with
the differential of `x.φ α` at `z`. -/
def markTerm (e : α.val.2.E) (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  (α.val.2.chart.pullbackIsoDeriv (α.val.2.perturbation e).val (w α) (x.φ α z) y
      (x.markDirection α u s)).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)

theorem markTerm_def (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    x.markTerm w α e u s z y =
      (α.val.2.chart.pullbackIsoDeriv (α.val.2.perturbation e).val (w α) (x.φ α z) y
          (x.markDirection α u s)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z) :=
  (rfl)

/-- **The mark term of a datum in a direction** `d` of motion of the auxiliary marks of the fibre
over `x.b α`, at a point `z` of the segment, for a target point `y`: the derivative in the marks of
the pullback of the perturbation of `e` along the unfolding `w α` (`CurveChart.pullbackIsoDeriv`)
at `x.φ α z`, for the constant map with value `y`, in the direction `d`, composed with the
differential of `x.φ α` at `z`. It is continuous and linear in `d`, and the mark term
`ThickenedTrajectory.markTerm` is its value at the motion of the extra marks
(`markTerm_eq_markTermIn`). -/
def markTermIn (e : α.val.2.E)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : (Fin α.val.2.r → ℂ) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ E).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z : ℂ →L[ℝ] ℂ) ∘L
    α.val.2.chart.pullbackIsoDeriv (α.val.2.perturbation e).val (w α) (x.φ α z) y

theorem markTermIn_apply (e : α.val.2.E)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) (d : Fin α.val.2.r → ℂ) :
    x.markTermIn w α e z y d =
      (α.val.2.chart.pullbackIsoDeriv (α.val.2.perturbation e).val (w α) (x.φ α z) y d).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z) :=
  (rfl)

open scoped Topology in
/-- **The mark term in a direction vanishes near the punctures.** Near a point `z₀` of the
normalization of the segment of `α` whose class is not in the punctured domain of the segment,
the mark term of `e` in a direction is zero at every target point: `z₀` is a node or a mark of
the segment (`TrajectoryDomain.mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured`), so its
image under `x.φ α` is a node or a mark of the fibre, near which the perturbation vanishes
(`CurveChart.perturbationForms_le_relativeFormsVanishingNear`), and with it its derivative in the
marks (`CurveChart.eventually_pullbackIsoDeriv_eq_zero`). -/
theorem eventually_markTermIn_eq_zero_of_notMem_punctured (e : α.val.2.E)
    {z₀ : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz₀ : Quotient.mk _ z₀ ∉
      (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).punctured) :
    ∀ᶠ z in 𝓝 z₀, ∀ y : M, x.markTermIn w α e z y = 0 := by
  have hc := α.val.2.chart.continuous_pointOf (x.φ α)
  have h0 := (CurveChart.eventually_pullbackIsoDeriv_eq_zero (w := w α)
    (α.val.2.chart.perturbationForms_le_relativeFormsVanishingNear
      (α.val.2.perturbation e).property)).filter_mono (nhds_le_nhdsSet
        (α.val.2.chart.pointOf_mem_nodes_union_markSet (x.φ α)
          ((x.domain.segment (x.start α) (x.stop α)
            (x.start_lt_stop α)).mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured
              hz₀ |>.imp_right fun ⟨l, hl⟩ ↦ ⟨l, by rw [hl, x.marking_point_inl α]⟩)))
  filter_upwards [hc.continuousAt.preimage_mem_nhds h0] with z hz y
  refine ContinuousLinearMap.ext fun d ↦ ?_
  rw [markTermIn_apply, hz (x.φ α z) (CurveChart.pointOf_def ..).symm y]
  exact ContinuousLinearMap.zero_comp _

/-- The mark term is the mark term in the direction of the motion of the extra marks
(`ThickenedTrajectory.markDirection`). -/
theorem markTerm_eq_markTermIn (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.markTerm w α e u s z y = x.markTermIn w α e z y (x.markDirection α u s) :=
  (rfl)

/-- The values of the mark term at equal points of the segment and equal target points agree. The
mark terms at `z` and `z'` act on tangent spaces at `z.2` and `z'.2`, and land in tangent spaces
at `y` and `y'`, which `rw` does not identify; both are `ℂ` and `E`. -/
theorem markTerm_apply_congr (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    {z z' : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz : z = z') {y y' : M} (hy : y = y') (V : ℂ) :
    (x.markTerm w α e u s z y V : E) = x.markTerm w α e u s z' y' V := by
  subst hz hy
  rfl

/-- Where `u` and `s` agree with `x` at the extra marks, the mark term vanishes, since the
extra marks do not move (`ThickenedTrajectory.markDirection_eq_zero`). -/
theorem markTerm_eq_zero (e : α.val.2.E) {u : x.domain.punctured → M}
    {s : x.domain.punctured → Fin n → ℝ}
    (hu : ∀ k, u (x.extraMarkPoint α k) = x.u (x.extraMarkPoint α k))
    (hs : ∀ k,
      s (x.extraMarkPoint α k) = x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k))
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.markTerm w α e u s z y = 0 := by
  rw [markTerm_def, x.markDirection_eq_zero α hu hs, map_zero]
  exact ContinuousLinearMap.zero_comp _

/-- At `x`, the mark term vanishes, since the extra marks do not move
(`ThickenedTrajectory.markDirection_self`). -/
theorem markTerm_self (e : α.val.2.E)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.markTerm w α e x.u (x.domain.simplexCoord x.flowLine) z y = 0 :=
  x.markTerm_eq_zero w α e (fun _ ↦ rfl) (fun _ ↦ rfl) z y

/-- The mark term of the zero vector is zero, since its perturbation is the zero form
(`CurveChart.pullbackIsoDeriv_zero`). -/
@[simp]
theorem markTerm_zero (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.markTerm w α 0 u s z y = 0 := by
  simp only [markTerm_def, map_zero, ZeroMemClass.coe_zero, CurveChart.pullbackIsoDeriv_zero]
  -- `rw` cannot use `zero_comp` here: the differential of `x.φ α` is typed by tangent spaces.
  exact ContinuousLinearMap.zero_comp _

/-- The mark term is additive in the vector of the obstruction space, since the perturbations
are smooth relative forms, on which the derivative in the marks is additive
(`CurveChart.pullbackIsoDeriv_add`). -/
theorem markTerm_add (e e' : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    x.markTerm w α (e + e') u s z y = x.markTerm w α e u s z y + x.markTerm w α e' u s z y := by
  simp only [markTerm_def, map_add, Submodule.coe_add]
  rw [CurveChart.pullbackIsoDeriv_add
      (α.val.2.chart.perturbationForms_le_smoothRelativeForms (α.val.2.perturbation e).property)
      (α.val.2.chart.perturbationForms_le_smoothRelativeForms (α.val.2.perturbation e').property),
    add_apply]
  -- `rw` cannot use `add_comp` here: the differential of `x.φ α` is typed by tangent spaces.
  exact ContinuousLinearMap.add_comp _ _ _

/-- The mark term is homogeneous in the vector of the obstruction space
(`CurveChart.pullbackIsoDeriv_smul`). -/
theorem markTerm_smul (t : ℝ) (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.markTerm w α (t • e) u s z y = t • x.markTerm w α e u s z y := by
  simp only [markTerm_def, map_smul, Submodule.coe_smul]
  rw [CurveChart.pullbackIsoDeriv_smul t
      (α.val.2.chart.perturbationForms_le_smoothRelativeForms (α.val.2.perturbation e).property),
    smul_apply]
  exact ContinuousLinearMap.smul_comp _ _ _

/-- The mark term (`ThickenedTrajectory.markTerm`) of a datum at a point `z` of its segment, for a
target point `y`, as a linear map of the vector of the obstruction space (`markTerm_add`,
`markTerm_smul`). -/
def markTermLinearMap (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : α.val.2.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y where
  toFun e := x.markTerm w α e u s z y
  map_add' e e' := x.markTerm_add w α e e' u s z y
  map_smul' t e := x.markTerm_smul w α t e u s z y

@[simp]
theorem markTermLinearMap_apply (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) (e : α.val.2.E) : x.markTermLinearMap w α u s z y e = x.markTerm w α e u s z y :=
  (rfl)

/-- The mark term (`ThickenedTrajectory.markTerm`) of a datum at a point `z` of its segment, for a
target point `y`, followed by a continuous linear map `T` out of the tangent space at `y`, as a
linear map of the vector of the obstruction space, with values in the continuous linear maps
on `ℂ`, the model of the tangent spaces of the domain. -/
def compMarkTermLinearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {y : M}
    (T : TangentSpace I y →L[ℝ] F) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    α.val.2.E →ₗ[ℝ] ℂ →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ ℂ E F T).toLinearMap ∘ₗ x.markTermLinearMap w α u s z y

@[simp]
theorem compMarkTermLinearMap_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : M} (T : TangentSpace I y →L[ℝ] F) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (e : α.val.2.E) :
    x.compMarkTermLinearMap w α T u s z e = (T ∘L x.markTerm w α e u s z y : ℂ →L[ℝ] F) :=
  (rfl)

theorem compMarkTermLinearMap_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : M} (T : TangentSpace I y →L[ℝ] F) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    x.compMarkTermLinearMap w α T u s z =
      (ContinuousLinearMap.compL ℝ ℂ E F T).toLinearMap ∘ₗ x.markTermLinearMap w α u s z y :=
  (rfl)

/-- **The regular term of a datum on a cylinder**, for a vector `e`, a map `u` and a simplex
coordinate `s` on the punctured domain, on the cylinder `i` at the point of coordinates `y`: the
frozen term `ThickeningDatum.cylinderPerturbation` at the fixed isomorphism `x.φ α`, plus the
reading on the cylinder (`TrajectoryDomain.segmentCylinderTerm`) of the mark term
(`ThickenedTrajectory.markTerm`) for the target point `u (cylinderPoint i y)`: when the
cylinder lies in the segment of `α`, the mark term at the point `Complex.cylinderExp (y.1, y.2)`
of the cylinder composed with the differential of the coordinates, and zero otherwise. It
depends on `u` only through its values at that point and at the extra marks, and on `s` only
through its values at the extra marks. -/
def regCylinderTerm (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) (i : Fin (x.domain.length + 1)) (y : ℝ × ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i y)) :=
  α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i y +
    x.domain.segmentCylinderTerm (x.start_lt_stop α)
      (fun z ↦ (x.markTerm w α e u s z (u (x.domain.cylinderPoint i y))).toLinearMap) i y

theorem regCylinderTerm_def (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) (i : Fin (x.domain.length + 1)) (y : ℝ × ℝ) :
    x.regCylinderTerm w α e u s i y =
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i y +
        x.domain.segmentCylinderTerm (x.start_lt_stop α)
          (fun z ↦ (x.markTerm w α e u s z (u (x.domain.cylinderPoint i y))).toLinearMap) i y :=
  (rfl)

/-- Off the segment of `α`, the regular term on a cylinder vanishes. -/
theorem regCylinderTerm_of_notMem (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {i : Fin (x.domain.length + 1)}
    (hi : x.domain.cylinders i ∉ x.domain.segmentSet (x.start α) (x.stop α)) (y : ℝ × ℝ) :
    x.regCylinderTerm w α e u s i y = 0 := by
  rw [regCylinderTerm_def, TrajectoryDomain.segmentCylinderTerm_of_notMem _ hi, add_zero,
    ThickeningDatum.cylinderPerturbation_of_notMem _ _ _ _ _ hi]

/-- On a cylinder of the segment of `α`, the regular term is the frozen term plus the mark term
at the point `Complex.cylinderExp (y.1, y.2)` of the cylinder, for the target point
`u (cylinderPoint i y)`, composed with the differential of the coordinates. -/
theorem regCylinderTerm_of_mem (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {i : Fin (x.domain.length + 1)}
    (hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)) (y : ℝ × ℝ) :
    x.regCylinderTerm w α e u s i y =
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i y +
        ((x.markTerm w α e u s ⟨(⟨x.domain.cylinders i, hi⟩ :
              x.domain.segmentSet (x.start α) (x.stop α)),
            ((Complex.cylinderExp (y.1, (y.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
            (u (x.domain.cylinderPoint i y))).toLinearMap ∘ₗ
          (OnePoint.cylinderExpDeriv y).toLinearMap :
          (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i y))) := by
  rw [regCylinderTerm_def, TrajectoryDomain.segmentCylinderTerm_of_mem _ hi y]

/-- **At `x`, the regular term on a cylinder is the frozen term**: for the map `x.u` and the
simplex coordinate of `x`, the mark term vanishes (`ThickenedTrajectory.markTerm_self`). -/
theorem regCylinderTerm_self (e : α.val.2.E) (i : Fin (x.domain.length + 1)) (y : ℝ × ℝ) :
    x.regCylinderTerm w α e x.u (x.domain.simplexCoord x.flowLine) i y =
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) x.u i y := by
  simp only [regCylinderTerm_def, markTerm_self, ContinuousLinearMap.toLinearMap_zero,
    TrajectoryDomain.segmentCylinderTerm_zero, add_zero]

/-- **The regular term of a datum on a sphere**, for a vector `e`, a map `u` and a simplex
coordinate `s` on the punctured domain, on a component `v` that is not a cylinder, at the point
`z`: the frozen term `ThickeningDatum.spherePerturbation` at the fixed isomorphism `x.φ α`, plus
the reading on `v` (`TrajectoryDomain.segmentSphereTerm`) of the mark term
(`ThickenedTrajectory.markTerm`) for the target point `u (spherePoint hv z)`: when `v` lies in
the segment of `α`, the mark term at the point `z` of `v`, and zero otherwise. -/
def regSphereTerm (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint hv z)) :=
  α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u hv z +
    x.domain.segmentSphereTerm (x.start_lt_stop α)
      (fun z' ↦ (x.markTerm w α e u s z' (u (x.domain.spherePoint hv z))).toLinearMap) v z

theorem regSphereTerm_def (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    x.regSphereTerm w α e u s hv z =
      α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u hv z +
        x.domain.segmentSphereTerm (x.start_lt_stop α)
          (fun z' ↦ (x.markTerm w α e u s z' (u (x.domain.spherePoint hv z))).toLinearMap) v z :=
  (rfl)

/-- Off the segment of `α`, the regular term on a sphere vanishes. -/
theorem regSphereTerm_of_notMem (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (hvs : v ∉ x.domain.segmentSet (x.start α) (x.stop α)) (z : OnePoint ℂ) :
    x.regSphereTerm w α e u s hv z = 0 := by
  rw [regSphereTerm_def, TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs, add_zero,
    ThickeningDatum.spherePerturbation_of_notMem _ _ _ _ _ hv hvs]

/-- On a sphere of the segment of `α`, the regular term is the frozen term plus the mark term at
the point `z`, for the target point `u (spherePoint hv z)`. -/
theorem regSphereTerm_of_mem (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (hvs : v ∈ x.domain.segmentSet (x.start α) (x.stop α)) (z : OnePoint ℂ) :
    x.regSphereTerm w α e u s hv z =
      α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u hv z +
        (x.markTerm w α e u s ⟨(⟨v, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩
          (u (x.domain.spherePoint hv z))).toLinearMap := by
  rw [regSphereTerm_def, TrajectoryDomain.segmentSphereTerm_of_mem _ hvs]

/-- **At `x`, the regular term on a sphere is the frozen term**: for the map `x.u` and the
simplex coordinate of `x`, the mark term vanishes (`ThickenedTrajectory.markTerm_self`). -/
theorem regSphereTerm_self (e : α.val.2.E) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    x.regSphereTerm w α e x.u (x.domain.simplexCoord x.flowLine) hv z =
      α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) x.u hv z := by
  simp only [regSphereTerm_def, markTerm_self, ContinuousLinearMap.toLinearMap_zero,
    TrajectoryDomain.segmentSphereTerm_zero, add_zero]

/-- **The perturbed Floer equation through the regular terms**: at the map, the simplex
coordinate and the vectors of `x`, the Floer equation on the cylinder `i` holds with the sum of
the regular terms in place of the sum of the perturbation terms. -/
theorem cylinderOperatorOfTerms_regCylinderTerm_eq_zero (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    x.domain.cylinderOperatorOfTerms σ x.u x.flowLine i z
      (fun α ↦ x.regCylinderTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) i z) = 0 := by
  simp only [regCylinderTerm_self]
  exact x.cylinderOperatorOfTerms_eq_zero i z

/-- **The perturbed pseudoholomorphic equation through the regular terms**: at the map, the
simplex coordinate and the vectors of `x`, the equation on a sphere holds with the regular terms
in place of the perturbation terms. -/
theorem sphereOperatorOfTerms_regSphereTerm_eq_zero {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.domain.sphereOperatorOfTerms σ x.u x.flowLine hv z
      (fun α ↦ x.regSphereTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) hv z) = 0 := by
  simp only [regSphereTerm_self]
  exact x.sphereOperatorOfTerms_eq_zero v hv z

/-- **The reading of a mark term on a sphere is smooth in the point and the target point.** On a
component `a` of the domain of `x`, the map that sends a tangent vector `v` at `z` and a point
`q` of `M` to the value on `v` of the reading on `a` (`TrajectoryDomain.segmentSphereTerm`) of
the mark terms `ThickenedTrajectory.markTermIn x w α e · q d` is smooth from `T(OnePoint ℂ) × M`
to `TM`. -/
theorem contMDiff_segmentSphereTerm_markTermIn_tangentBundle (e : α.val.2.E)
    (d : Fin α.val.2.r → ℂ) (a : x.domain.V) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, x.domain.segmentSphereTerm (x.start_lt_stop α)
          (fun z' ↦ (x.markTermIn w α e z' p.2 d).toLinearMap) a p.1.proj p.1.snd⟩ :
            TangentBundle I M) :=
  TrajectoryDomain.contMDiff_segmentSphereTerm_tangentBundle
    (fun q z' ↦ (x.markTermIn w α e z' q d).toLinearMap)
    (fun c ↦ (α.val.2.chart.contMDiff_pullbackIsoDeriv_comp_mfderiv_tangentBundle
      (α.val.2.chart.perturbationForms_le_smoothRelativeForms (α.val.2.perturbation e).property)
      (α.val.2.chart.perturbationForms_le_relativeFormsVanishingNear_nodes
        (α.val.2.perturbation e).property) (w α) (x.φ α) c d).congr fun p ↦ by
      rw [ContinuousLinearMap.coe_coe, markTermIn_apply]
      -- The two sides print alike and differ only in implicit instance arguments, which `rw`
      -- does not identify.
      with_reducible_and_instances rfl) a

/-- **The reading of a mark term on a cylinder is smooth in the point and the target point.** On
the cylinder `i` of the domain of `x`, the map that sends coordinates `z` on the cylinder and a
point `q` of `M` to the value on the vector `v` of the reading on the cylinder
(`TrajectoryDomain.segmentCylinderTerm`) at `z` of the mark terms
`ThickenedTrajectory.markTermIn x w α e · q d` is smooth from `(ℝ × ℝ) × M` to `TM`. -/
theorem contMDiff_uncurry_segmentCylinderTerm_markTermIn_tangentBundle (e : α.val.2.E)
    (d : Fin α.val.2.r → ℂ) (i : Fin (x.domain.length + 1)) (v : ℝ × ℝ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent (⊤ : ℕ∞) fun q : (ℝ × ℝ) × M ↦
      (⟨q.2, x.domain.segmentCylinderTerm (x.start_lt_stop α)
        (fun z' ↦ (x.markTermIn w α e z' q.2 d).toLinearMap) i q.1 v⟩ : TangentBundle I M) := by
  refine ((x.contMDiff_segmentSphereTerm_markTermIn_tangentBundle w α e d
      (x.domain.cylinders i)).comp
    (((OnePoint.contMDiff_cylinderExpDeriv_tangentBundle v).comp contMDiff_fst).prodMk
      contMDiff_snd)).congr fun q ↦ ?_
  rw [TrajectoryDomain.segmentCylinderTerm_def]
  simp only [Function.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
