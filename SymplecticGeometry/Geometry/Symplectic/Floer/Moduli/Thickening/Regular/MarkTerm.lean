/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark

/-!
# The regular locus of thickened Floer trajectories: the mark corrections

The regular locus of the thickened spaces of Floer trajectories ([Pardon2016], §10 and
Appendix C) varies the map `u` and the flow lines `ℓ` of a thickened trajectory `x` with its curve
fixed. The extra marks of a datum `α` are the points where the map `(u, t, ℓ)`, read through the
face of the place of `α` (`Floer.PreTrajectory.faceMap`), meets the divisor of `α`, so they move
with `u` and `ℓ`, while the coordinate `t` of a point of the fixed curve does not. This file gives
their first-order motion, the mark corrections, which the perturbation terms of the regular locus
use in place of the moving marks.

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
(`markCorrection_of_mem_range`, `markCorrection_of_notMem_range`).

The construction adapts `SymplecticGeometry.StableMap.ThickenedMap.markCorrection`, with its
first-order statement `StableMap.ThickenedMap.mfderiv_markCorrection_add_mem_range` and its
uniqueness `StableMap.ThickenedMap.eq_markCorrection_of_mfderiv_add_mem`, to the divisors of
`M × S¹ × Δⁿ` with corners and their normal coordinates.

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

/-! ### The extra marks as points of the punctured domain -/

variable (k : Fin α.val.2.r)

/-- **The `k`-th extra mark of a datum `α`** as a point of the punctured domain: the class of the
image of `(x.marking α).point (.inr k)` under `segmentIncl`
(`mk_segmentIncl_marking_point_inr_mem_punctured`). -/
def extraMarkPoint : x.domain.punctured :=
  ⟨_, x.mk_segmentIncl_marking_point_inr_mem_punctured α k⟩

theorem coe_extraMarkPoint : (x.extraMarkPoint α k : GluedCurve x.domain.data) =
    Quotient.mk _ (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))) :=
  (rfl)

/-- If the `k`-th extra mark of `α` lies on the cylinder `i`, it is the point of that cylinder of
some coordinates `(s, t)`. -/
theorem exists_cylinderPoint_eq_extraMarkPoint {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i) :
    ∃ y, x.domain.cylinderPoint i y = x.extraMarkPoint α k := by
  have hp := x.mk_segmentIncl_marking_point_inr_mem_punctured α k
  set P := x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))
  have hPeq : P = ⟨x.domain.cylinders i, P.2⟩ := Sigma.ext hk .rfl
  obtain ⟨y, hy⟩ := x.domain.exists_cylinderPoint_eq (hPeq ▸ hp)
  exact ⟨y, hy.trans (Subtype.ext (congrArg (Quotient.mk _) hPeq.symm))⟩

/-- If the `k`-th extra mark of `α` lies on a component that is not a cylinder, it is the point
`spherePoint` of its position on that component. -/
theorem spherePoint_eq_extraMarkPoint
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∉ range x.domain.cylinders) :
    x.domain.spherePoint hv (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).2 = x.extraMarkPoint α k :=
  Subtype.ext ((TrajectoryDomain.coe_spherePoint _ hv _).trans (x.coe_extraMarkPoint α k).symm)

/-! ### The correction of a mark on a cylinder -/

section Cylinder

variable {α k} {i : Fin (x.domain.length + 1)}
  (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))).1 = x.domain.cylinders i)
  {y : ℝ × ℝ} (hy : x.domain.cylinderPoint i y = x.extraMarkPoint α k)

include hk in
/-- The map read through the face of the place of `α` on the cylinder `i` is transverse to the
divisor of `α` at every point; in particular at a point of coordinates of the `k`-th extra mark,
when that mark lies on the cylinder `i`. -/
theorem isTransverseAt_cylinder_extraMark :
    IsTransverseAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y :=
  (x.isTransverse_cylinder α i (hk ▸ TrajectoryDomain.fst_segmentIncl_mem_segmentSet
    (x.start_lt_stop α) ((x.marking α).point (.inr k)))).isTransverseAt y

include hy in
/-- At a point of coordinates of the `k`-th extra mark, the map read through the face of the place
of `α` takes a value in the divisor of `α`. -/
theorem faceMap_cylinderPoint_mem_divisor :
    x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y) ∈
      simplexIncl M _ '' α.val.2.divisor :=
  hy ▸ x.faceMap_mem_divisor α k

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

/-- The map read through the face of the place of `α` on the component of the `k`-th extra mark,
when that component is not a cylinder, is transverse to the divisor of `α` at the mark. -/
theorem isTransverseAt_sphere_extraMark :
    IsTransverseAt 𝓘(ℝ, ℂ) I α.val.2.divisor
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z))
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k))).2 :=
  (x.isTransverse_sphere α _ hv (TrajectoryDomain.fst_segmentIncl_mem_segmentSet
    (x.start_lt_stop α) ((x.marking α).point (.inr k)))).isTransverseAt _

/-- At the `k`-th extra mark, on a component that is not a cylinder, the map read through the face
of the place of `α` takes a value in the divisor of `α`. -/
theorem faceMap_spherePoint_mem_divisor :
    x.faceMap α.val.fst.val.e (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2) ∈
      simplexIncl M _ '' α.val.2.divisor := by
  rw [x.spherePoint_eq_extraMarkPoint α k hv]
  exact x.faceMap_mem_divisor α k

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
cylinder: `cylinderPoint` of the cylinder of the mark takes the value the mark there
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

/-- On a sphere, the correction of an extra mark is `ThickenedTrajectory.sphereMarkCorrection`. -/
theorem markCorrection_of_notMem_range
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∉ range x.domain.cylinders)
    (d : TangentSpace I (x.u (x.extraMarkPoint α k)) × (Fin n → ℝ)) :
    x.markCorrection α k d = x.sphereMarkCorrection hv d := by
  simp only [markCorrection, hv, ↓reduceDIte]
  -- the branch is typed by the model spaces `E × ℝⁿ` and `ℂ`, the goal by tangent spaces
  rfl

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
