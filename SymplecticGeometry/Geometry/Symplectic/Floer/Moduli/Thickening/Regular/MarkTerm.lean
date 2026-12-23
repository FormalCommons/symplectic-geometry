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

Each has its formula through any chart, the first-order statement and the uniqueness
(`cylinderMarkCorrection_apply`, `mfderiv_cylinderMarkCorrection_add_mem_ker`,
`eq_cylinderMarkCorrection_of_mfderiv_add_mem_ker`, and the same for spheres).

`Floer.ThickenedTrajectory.markCorrection x α k` puts the two together as a tangent vector of the
component `OnePoint ℂ` of the curve at the mark, as `StableMap.ThickenedMap.markCorrection` does
for stable maps: on a cylinder, the correction in `(s, t)` is carried by the derivative of
`(s, t) ↦ e^{2π(s + i t)}` at a point of coordinates of the mark, the derivative through which
`Floer.ThickeningDatum.cylinderPerturbation` reads the pullback on the cylinders
(`markCorrection_of_mem_range`, `markCorrection_of_notMem_range`). On a cylinder the result does
not depend on the cylinder or the coordinates of the mark that are used
(`markCorrection_eq_of_cylinderPoint_eq`): two coordinates of the mark differ by an integer in
`t` (`Floer.TrajectoryDomain.cylinderPoint_eq_cylinderPoint_iff`), and both the map read
through the face and `(s, t) ↦ e^{2π(s + i t)}` are invariant under that translation, so their
derivatives at the two coordinates agree (`Function.Periodic.mfderiv`).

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
  and of `s` from the simplex coordinate of `x.map`, carried to the fibre over `x.b α` by the
  differential of `x.φ α`. As `(x.φ α).perm = 1`, the `k`-th entry moves the `k`-th auxiliary
  mark of the fibre, and no reindexing is needed.
* `Floer.ThickenedTrajectory.markTerm x w α e u s z y`: the derivative in the marks of the pullback
  along `w α` (`CurveChart.pullbackIsoDeriv`) in that direction, composed with the differential
  of `x.φ α` at `z`.
* `Floer.ThickenedTrajectory.regCylinderTerm` and `Floer.ThickenedTrajectory.regSphereTerm`: the
  frozen terms at the fixed `x.φ α` plus the mark term, read on the cylinders through the
  coordinates `(s, t) ↦ e^{2π(s + i t)}` as `cylinderPerturbation` does. They vanish off the
  segment of `α`, and on it are the frozen term plus the mark term (`regCylinderTerm_of_mem`,
  `regSphereTerm_of_mem`).

Where `u` and `s` agree with `x.u` and the simplex coordinate of `x.map` at the extra marks,
both displacements vanish (`chartDisplacement_self`), so the mark terms vanish
(`markDirection_eq_zero`, `markTerm_eq_zero`). At `x` itself, the regular terms are therefore the
frozen ones (`regCylinderTerm_self`, `regSphereTerm_self`), and the thickened equations hold with
them in place of the perturbation terms (`floerOperator_add_regCylinderTerm`,
`cauchyRiemannSection_add_regSphereTerm`). The construction adapts
`SymplecticGeometry.StableMap.ThickenedMap.markDirection`,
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
  (x : ThickenedTrajectory σ p q h 𝔰 A) (α : A)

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
  (c : DivisorChart I α.val.2.divisor p')
  (hsrc : x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y) ∈ c.chart.source)

/-- The correction of an extra mark on a cylinder, through any chart `c` of the divisor whose
source contains the value of the map at the mark: minus the inverse of the `normalEquiv` of `c`
applied to the normal coordinates of the displacement read through the face. -/
theorem cylinderMarkCorrection_apply
    (d : TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ)) :
    x.cylinderMarkCorrection hk hy d =
      -((x.isTransverseAt_cylinder_extraMark hk).normalEquiv
        (x.faceMap_cylinderPoint_mem_divisor hy) c hsrc (by simp)).symm
        (c.normalDeriv _ (x.markDisplacement α (x.domain.cylinderPoint i y) d)) := by
  rw [x.cylinderMarkCorrection_eq_normalCorrection_apply hk hy]
  exact (x.isTransverseAt_cylinder_extraMark hk).normalCorrection_apply _ _ _ c hsrc _

include hsrc in
/-- **The moved mark stays on the divisor to first order**: the derivative of the map read through
the face on the cylinder `i`, at a point `y` of coordinates of the mark, applied to the correction
of a displacement `d`, plus `d` read through the face, lies in the kernel of the normal
coordinates of every chart of the divisor whose source contains the value at the mark. -/
theorem mfderiv_cylinderMarkCorrection_add_mem_ker
    (d : TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y
        (x.cylinderMarkCorrection hk hy d) +
      x.markDisplacement α (x.domain.cylinderPoint i y) d ∈ (c.normalDeriv _).ker := by
  rw [x.cylinderMarkCorrection_eq_normalCorrection_apply hk hy]
  exact (x.isTransverseAt_cylinder_extraMark hk).mfderiv_normalCorrection_add_mem_ker _ _ _ c hsrc _

include hsrc in
/-- **The correction is the only such motion**: a vector `a` of `ℝ × ℝ` whose image under the
derivative of the map read through the face on the cylinder `i`, at a point `y` of coordinates of
the mark, plus a displacement `d` read through the face, lies in the kernel of the normal
coordinates of a chart of the divisor, is the correction of `d`. -/
theorem eq_cylinderMarkCorrection_of_mfderiv_add_mem_ker {a : TangentSpace 𝓘(ℝ, ℝ × ℝ) y}
    {d : TangentSpace I (x.u (x.domain.cylinderPoint i y)) × (Fin n → ℝ)}
    (had : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y a +
      x.markDisplacement α (x.domain.cylinderPoint i y) d ∈ (c.normalDeriv _).ker) :
    a = x.cylinderMarkCorrection hk hy d := by
  rw [x.cylinderMarkCorrection_eq_normalCorrection_apply hk hy]
  exact (x.isTransverseAt_cylinder_extraMark hk).eq_normalCorrection_of_add_mem_ker _ _ _ c hsrc had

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
  (c : DivisorChart I α.val.2.divisor p')
  (hsrc : x.faceMap α.val.fst.val.e (x.domain.spherePoint hv
    (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).2) ∈ c.chart.source)

/-- The correction of an extra mark on a sphere, through any chart `c` of the divisor whose
source contains the value of the map at the mark: minus the inverse of the `normalEquiv` of `c`
applied to the normal coordinates of the displacement read through the face. -/
theorem sphereMarkCorrection_apply
    (d : TangentSpace I (x.u (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2)) × (Fin n → ℝ)) :
    x.sphereMarkCorrection hv d =
      -((x.isTransverseAt_sphere_extraMark hv).normalEquiv
        (x.faceMap_spherePoint_mem_divisor hv) c hsrc Complex.finrank_real_complex).symm
        (c.normalDeriv _ (x.markDisplacement α _ d)) := by
  rw [x.sphereMarkCorrection_eq_normalCorrection_apply hv]
  exact (x.isTransverseAt_sphere_extraMark hv).normalCorrection_apply _ _ _ c hsrc _

include hsrc in
/-- **The moved mark stays on the divisor to first order**: the derivative at the mark of the map
read through the face on its component, applied to the correction of a displacement `d`, plus `d`
read through the face, lies in the kernel of the normal coordinates of every chart of the divisor
whose source contains the value at the mark. -/
theorem mfderiv_sphereMarkCorrection_add_mem_ker
    (d : TangentSpace I (x.u (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2)) × (Fin n → ℝ)) :
    mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z))
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2
        (x.sphereMarkCorrection hv d) +
      x.markDisplacement α _ d ∈ (c.normalDeriv _).ker := by
  rw [x.sphereMarkCorrection_eq_normalCorrection_apply hv]
  exact (x.isTransverseAt_sphere_extraMark hv).mfderiv_normalCorrection_add_mem_ker _ _ _ c hsrc _

include hsrc in
/-- **The correction is the only such motion**: a tangent vector `a` of the Riemann sphere at the
mark whose image under the derivative of the map read through the face on its component, plus a
displacement `d` read through the face, lies in the kernel of the normal coordinates of a chart of
the divisor, is the correction of `d`. -/
theorem eq_sphereMarkCorrection_of_mfderiv_add_mem_ker
    {a : TangentSpace 𝓘(ℝ, ℂ) (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).2}
    {d : TangentSpace I (x.u (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2)) × (Fin n → ℝ)}
    (had : mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z))
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2 a +
      x.markDisplacement α _ d ∈ (c.normalDeriv _).ker) :
    a = x.sphereMarkCorrection hv d := by
  rw [x.sphereMarkCorrection_eq_normalCorrection_apply hv]
  exact (x.isTransverseAt_sphere_extraMark hv).eq_normalCorrection_of_add_mem_ker _ _ _ c hsrc had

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
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)) (x.extraMarkCoord α k hv) : (ℝ × ℝ) →L[ℝ] ℂ).toLinearMap ∘ₗ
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
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)) (x.extraMarkCoord α k hv)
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
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)) y (x.cylinderMarkCorrection hk hy d) := by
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
  have hexp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
        OnePoint ℂ)) y' =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)) y := by
    rw [hyδ]
    exact Function.Periodic.mfderiv (fun w ↦ by rw [(hδ w).1, (hδ w).2]) y
  -- by uniqueness, the corrections at the two points of coordinates agree
  obtain ⟨p₀, hp₀, hFp₀⟩ := x.faceMap_cylinderPoint_mem_divisor hy
  obtain ⟨c⟩ := isDivisorModel_iff.1 α.val.2.isDivisorModel_divisor p₀ hp₀
  have hFy : x.faceMap α.val.fst.val.e (x.domain.cylinderPoint (mem_range.1 hv).choose y') =
      x.faceMap α.val.fst.val.e (x.domain.cylinderPoint (mem_range.1 hv).choose y) := by
    rw [hy', hy]
  have hsrc : x.faceMap α.val.fst.val.e (x.domain.cylinderPoint (mem_range.1 hv).choose y) ∈
      c.chart.source := hFp₀ ▸ c.mem_source
  have hC : (x.cylinderMarkCorrection hk hy d : ℝ × ℝ) =
      x.cylinderMarkCorrection (mem_range.1 hv).choose_spec.symm hy' d := by
    refine x.eq_cylinderMarkCorrection_of_mfderiv_add_mem_ker _ hy' c (hFy ▸ hsrc) ?_
    have h0 := x.mfderiv_cylinderMarkCorrection_add_mem_ker hk hy c hsrc d
    rw [hF, hFy]
    -- `markDisplacement` at the two equal points of the curve has the same body
    exact h0
  rw [← hC]
  -- the tangent spaces of `ℝ × ℝ` and of `OnePoint ℂ` are `ℝ × ℝ` and `ℂ` at every point
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ ↦ L (x.cylinderMarkCorrection hk hy d)) hexp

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

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- **The motion of the extra marks** of a datum `α`, for a map `u` and a simplex coordinate `s`
on the punctured domain: the tuple whose `k`-th entry is the correction of the `k`-th extra mark
(`ThickenedTrajectory.markCorrection`) of the displacement made of the cut-off displacement of
`u` from `x.u` at the mark (`SymplecticGeometry.chartDisplacement`) and the difference of `s` and
the simplex coordinate of `x.map` at the mark, carried to the fibre over `x.b α` by the
differential of `x.φ α`. Since `x.φ α` keeps every label (`perm_φ_eq_one`), the `k`-th entry is
a tangent vector at the `k`-th auxiliary mark of the fibre. -/
def markDirection (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ) :
    Fin α.val.2.r → ℂ := fun k ↦
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k))
    (x.markCorrection α k
      ((chartDisplacement I (x.u (x.extraMarkPoint α k)) (u (x.extraMarkPoint α k)) : E),
        s (x.extraMarkPoint α k) - ((x.map (x.extraMarkPoint α k)).2.2 : Fin n → ℝ)))

theorem markDirection_apply (k : Fin α.val.2.r) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) :
    x.markDirection α u s k =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k))
        (x.markCorrection α k
          ((chartDisplacement I (x.u (x.extraMarkPoint α k)) (u (x.extraMarkPoint α k)) : E),
            s (x.extraMarkPoint α k) - ((x.map (x.extraMarkPoint α k)).2.2 : Fin n → ℝ))) :=
  (rfl)

/-- **Where `u` and `s` agree with `x` at the extra marks, the marks do not move**: if `u`
agrees with `x.u` and `s` with the simplex coordinate of `x.map` at each extra mark, both
displacements vanish (`chartDisplacement_self`), so every correction does. -/
theorem markDirection_eq_zero {u : x.domain.punctured → M} {s : x.domain.punctured → Fin n → ℝ}
    (hu : ∀ k, u (x.extraMarkPoint α k) = x.u (x.extraMarkPoint α k))
    (hs : ∀ k, s (x.extraMarkPoint α k) = ((x.map (x.extraMarkPoint α k)).2.2 : Fin n → ℝ)) :
    x.markDirection α u s = 0 := by
  funext k
  rw [markDirection_apply, hu, hs, chartDisplacement_self, sub_self]
  -- the pair `(0, 0)` is typed by `E`, the domain of the correction by a tangent space of `M`
  exact (congrArg _ (map_zero (x.markCorrection α k))).trans (map_zero _)

/-- **At `x`, the extra marks do not move**: for the map `x.u` and the simplex coordinate of
`x.map`, every correction vanishes. -/
theorem markDirection_self :
    x.markDirection α x.u (fun z ↦ ((x.map z).2.2 : Fin n → ℝ)) = 0 :=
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

/-- Where `u` and `s` agree with `x` at the extra marks, the mark term vanishes, since the
extra marks do not move (`ThickenedTrajectory.markDirection_eq_zero`). -/
theorem markTerm_eq_zero (e : α.val.2.E) {u : x.domain.punctured → M}
    {s : x.domain.punctured → Fin n → ℝ}
    (hu : ∀ k, u (x.extraMarkPoint α k) = x.u (x.extraMarkPoint α k))
    (hs : ∀ k, s (x.extraMarkPoint α k) = ((x.map (x.extraMarkPoint α k)).2.2 : Fin n → ℝ))
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.markTerm w α e u s z y = 0 := by
  rw [markTerm_def, x.markDirection_eq_zero α hu hs, map_zero]
  exact ContinuousLinearMap.zero_comp _

/-- At `x`, the mark term vanishes, since the extra marks do not move
(`ThickenedTrajectory.markDirection_self`). -/
theorem markTerm_self (e : α.val.2.E)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.markTerm w α e x.u (fun z ↦ ((x.map z).2.2 : Fin n → ℝ)) z y = 0 :=
  x.markTerm_eq_zero w α e (fun _ ↦ rfl) (fun _ ↦ rfl) z y

/-- **The regular term of a datum on a cylinder**, for a vector `e`, a map `u` and a simplex
coordinate `s` on the punctured domain, on the cylinder `i` at the point of coordinates `p`: the
frozen term `ThickeningDatum.cylinderPerturbation` at the fixed isomorphism `x.φ α`, plus, when
the cylinder lies in the segment of `α`, the mark term (`ThickenedTrajectory.markTerm`) at the
point `Complex.cylinderExp (p.1, p.2)` of the cylinder, for the target point
`u (cylinderPoint i p)`, composed with the differential of the coordinates. It depends on `u`
only through its values at that point and at the extra marks, and on `s` only through its values
at the extra marks. -/
def regCylinderTerm (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i p)) :=
  α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i p +
    (if hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α) then
      (((x.markTerm w α e u s ⟨(⟨x.domain.cylinders i, hi⟩ :
            x.domain.segmentSet (x.start α) (x.stop α)),
          ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
          (u (x.domain.cylinderPoint i p)) : ℂ →L[ℝ] E).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
          (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
            OnePoint ℂ)) p : (ℝ × ℝ) →L[ℝ] ℂ)).toLinearMap :
      (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i p)))
    else 0 : (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i p)))

theorem regCylinderTerm_def (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ) :
    x.regCylinderTerm w α e u s i p =
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i p +
        (if hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α) then
          (((x.markTerm w α e u s ⟨(⟨x.domain.cylinders i, hi⟩ :
                x.domain.segmentSet (x.start α) (x.stop α)),
              ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
              (u (x.domain.cylinderPoint i p)) : ℂ →L[ℝ] E).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
              (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
                OnePoint ℂ)) p : (ℝ × ℝ) →L[ℝ] ℂ)).toLinearMap :
          (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i p)))
        else 0 : (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i p))) :=
  (rfl)

/-- Off the segment of `α`, the regular term on a cylinder vanishes. -/
theorem regCylinderTerm_of_notMem (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {i : Fin (x.domain.length + 1)}
    (hi : x.domain.cylinders i ∉ x.domain.segmentSet (x.start α) (x.stop α)) (p : ℝ × ℝ) :
    x.regCylinderTerm w α e u s i p = 0 := by
  simp only [regCylinderTerm_def, hi, ↓reduceDIte, add_zero,
    ThickeningDatum.cylinderPerturbation_of_notMem _ _ _ _ _ hi]

/-- On a cylinder of the segment of `α`, the regular term is the frozen term plus the mark term
at the point `Complex.cylinderExp (p.1, p.2)` of the cylinder, for the target point
`u (cylinderPoint i p)`, composed with the differential of the coordinates. -/
theorem regCylinderTerm_of_mem (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {i : Fin (x.domain.length + 1)}
    (hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)) (p : ℝ × ℝ) :
    x.regCylinderTerm w α e u s i p =
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i p +
        ((x.markTerm w α e u s ⟨(⟨x.domain.cylinders i, hi⟩ :
              x.domain.segmentSet (x.start α) (x.stop α)),
            ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
            (u (x.domain.cylinderPoint i p)) : ℂ →L[ℝ] E).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
            (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
              OnePoint ℂ)) p : (ℝ × ℝ) →L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] E).toLinearMap := by
  simp only [regCylinderTerm_def, hi, ↓reduceDIte]
  -- the two sides type the mark term into `E` and into the tangent space of `M` at
  -- `u (cylinderPoint i p)`, which is `E` by definition
  rfl

/-- **At `x`, the regular term on a cylinder is the frozen term**: for the map `x.u` and the
simplex coordinate of `x.map`, the mark term vanishes (`ThickenedTrajectory.markTerm_self`). -/
theorem regCylinderTerm_self (e : α.val.2.E) (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ) :
    x.regCylinderTerm w α e x.u (fun z ↦ ((x.map z).2.2 : Fin n → ℝ)) i p =
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) x.u i p := by
  by_cases hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · simp only [regCylinderTerm_def, hi, ↓reduceDIte, markTerm_self,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.toLinearMap_zero]
    -- the zero is typed by the tangent space of `ℝ × ℝ` at `p`, the frozen term by `ℝ × ℝ`
    exact add_zero _
  · simp only [regCylinderTerm_def, hi, ↓reduceDIte, add_zero]

/-- **The regular term of a datum on a sphere**, for a vector `e`, a map `u` and a simplex
coordinate `s` on the punctured domain, on a component `v` that is not a cylinder, at the point
`z`: the frozen term `ThickeningDatum.spherePerturbation` at the fixed isomorphism `x.φ α`, plus,
when `v` lies in the segment of `α`, the mark term (`ThickenedTrajectory.markTerm`) at the point
`z` of `v`, for the target point `u (spherePoint hv z)`. -/
def regSphereTerm (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint hv z)) :=
  α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u hv z +
    if hvs : v ∈ x.domain.segmentSet (x.start α) (x.stop α) then
      (x.markTerm w α e u s
        ⟨(⟨v, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩
        (u (x.domain.spherePoint hv z))).toLinearMap
    else 0

theorem regSphereTerm_def (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    x.regSphereTerm w α e u s hv z =
      α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u hv z +
        if hvs : v ∈ x.domain.segmentSet (x.start α) (x.stop α) then
          (x.markTerm w α e u s
            ⟨(⟨v, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩
            (u (x.domain.spherePoint hv z))).toLinearMap
        else 0 :=
  (rfl)

/-- Off the segment of `α`, the regular term on a sphere vanishes. -/
theorem regSphereTerm_of_notMem (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (hvs : v ∉ x.domain.segmentSet (x.start α) (x.stop α)) (z : OnePoint ℂ) :
    x.regSphereTerm w α e u s hv z = 0 := by
  simp only [regSphereTerm_def, hvs, ↓reduceDIte, add_zero,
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
  simp only [regSphereTerm_def, hvs, ↓reduceDIte]

/-- **At `x`, the regular term on a sphere is the frozen term**: for the map `x.u` and the
simplex coordinate of `x.map`, the mark term vanishes (`ThickenedTrajectory.markTerm_self`). -/
theorem regSphereTerm_self (e : α.val.2.E) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    x.regSphereTerm w α e x.u (fun z ↦ ((x.map z).2.2 : Fin n → ℝ)) hv z =
      α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) x.u hv z := by
  by_cases hvs : v ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · simp only [regSphereTerm_def, hvs, ↓reduceDIte, markTerm_self,
      ContinuousLinearMap.toLinearMap_zero, add_zero]
  · simp only [regSphereTerm_def, hvs, ↓reduceDIte, add_zero]

/-- **The perturbed Floer equation through the regular terms**: at the map, the simplex
coordinate and the vectors of `x`, the Floer equation on the cylinder `i` holds with the sum of
the regular terms in place of the sum of the perturbation terms. -/
theorem floerOperator_add_regCylinderTerm (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    ω.floerOperator
        (fun z y ↦ (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y)
        (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine i))
        (fun z ↦ x.u (x.domain.cylinderPoint i z)) z +
      ((∑ α : A, x.regCylinderTerm w α (x.e α) x.u (fun z ↦ ((x.map z).2.2 : Fin n → ℝ)) i z)
          (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
          ((∑ α : A,
            x.regCylinderTerm w α (x.e α) x.u (fun z ↦ ((x.map z).2.2 : Fin n → ℝ)) i z)
            (0, 1))) = 0 := by
  simp only [regCylinderTerm_self]
  exact x.floerOperator_add_cylinder i z

/-- **The perturbed pseudoholomorphic equation through the regular terms**: at the map, the
simplex coordinate and the vectors of `x`, the equation on a sphere holds with the regular terms
in place of the perturbation terms. -/
theorem cauchyRiemannSection_add_regSphereTerm {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    (cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1))
        (fun z ↦ x.u (x.domain.spherePoint hv z)) z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (x.u (x.domain.spherePoint hv z))) +
      ∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1)).almostComplexStructureAt
            (x.u (x.domain.spherePoint hv z))).toLinearMap
        (x.regSphereTerm w α (x.e α) x.u (fun z ↦ ((x.map z).2.2 : Fin n → ℝ)) hv z) = 0 := by
  simp only [regSphereTerm_self]
  exact x.cauchyRiemannSection_add_sphere v hv z


end ThickenedTrajectory

end SymplecticGeometry.Floer

end
