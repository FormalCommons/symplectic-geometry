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

When the `k`-th extra mark of `α` lies on the cylinder `i`, this continuation is carried out near
the mark, in the coordinates `(s, t)` of the cylinder
(`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_cylinder`): the continuation
of transverse intersection points with a divisor off its essential boundary
(`Floer.IsTransverseAt.exists_contMDiffOn_continuation_mfderiv`) applies to the family read
through the face, gives a smooth path `η` of coordinates of the moved mark, and keeps the moved
mark on the divisor to first order. A neighbourhood of the mark in the normalization of the
segment is the image of a neighbourhood of `η 0`, since `(s, t) ↦ e^{2π(s + i t)}` is an open
map (`Complex.isOpenMap_cylinderExp`).

The continued mark is then the only such point in the whole neighbourhood
`Floer.ThickenedTrajectory.markNbhd x w α k` of the mark, for `τ` near `0`
(`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_cylinder_mem_markNbhd`).
Away from a small neighbourhood of the mark, the closure of `markNbhd` is compact, lies over the
punctured domain, and meets no point that the map of `x` sends into the divisor
(`Floer.ThickenedTrajectory.eq_marking_point_inr_of_mem_closure_markNbhd`); since a variation is
jointly continuous on the punctured domain
(`Floer.ThickenedTrajectory.Variation.continuous_uncurry_u`), the same holds along the variation
for `τ` near `0`. This adapts the proof of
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

/-- **Continuing an extra mark near its position on a cylinder, in coordinates.** Let `v` be a
variation of `x`, let the `k`-th extra mark `m` of a datum `α` lie on the cylinder `i`, at the
point of coordinates `y₀`, and write `P y` for the point `e^{2π(s + i t)}` of the component of
`m` in the normalization of the segment of `α`, for `y = (s, t)`. Then there are a map
`η : ℝ → ℝ × ℝ` with `η 0 = y₀` and a neighbourhood `N` of `m` such that, for `τ` near `0`,
`η` is smooth at `τ`, `P (η τ)` lies in `N`, and the points of `N` that `v.u τ` and the simplex
coordinate of `v.flowLine τ` send into the divisor of `α` are exactly `P (η τ)`. Moreover, for
every chart `c` of the divisor whose source contains the value of `x` at the mark, read through
the face of the place of `α`, the derivative of that map on the cylinder at `y₀` applied to
`deriv η 0`, plus the derivative at `0` of the family of `v` read through the face at `y₀`, lies
in the kernel of the normal coordinates of `c`. -/
theorem exists_continuation_extraMark_cylinder (v : x.Variation) {α : A} {k : Fin α.val.2.r}
    {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i)
    {y₀ : ℝ × ℝ} (hy : x.domain.cylinderPoint i y₀ = x.extraMarkPoint α k) :
    ∃ η : ℝ → ℝ × ℝ, η 0 = y₀ ∧ ∃ N ∈ 𝓝 ((x.marking α).point (.inr k)),
      (∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ (⊤ : ℕ∞) η τ ∧
        (⟨((x.marking α).point (.inr k)).1,
          ((Complex.cylinderExp ((η τ).1, ((η τ).2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :
            Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) ∈
          N ∧
        ∀ z ∈ N, z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔
          z = ⟨((x.marking α).point (.inr k)).1,
            ((Complex.cylinderExp ((η τ).1, ((η τ).2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) ∧
      ∀ (p' : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin α.val.fst.val.k))
        (c : DivisorChart I α.val.2.divisor p'),
        x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀) ∈ c.chart.source →
        -- both vectors are typed as tangent vectors at the value of `x`, which is the value of
        -- the family at `(0, y₀)` only up to `cylinderFaceMap_zero`
        @HAdd.hAdd (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀)))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀)))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀))) _
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y₀ (deriv η 0))
          (mfderiv 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (fun τ ↦ v.cylinderFaceMap α.val.fst.val.e i (τ, y₀)) 0 1) ∈
          (c.normalDeriv (x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀))).ker := by
  set e := α.val.fst.val.e
  set m := (x.marking α).point (.inr k)
  set f := v.cylinderFaceMap e i
  set P : ℝ × ℝ →
      Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ :=
    fun y ↦ ⟨m.1, ((Complex.cylinderExp (y.1, (y.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
    with hP_def
  -- `P y` lies over the point of coordinates `y` of the cylinder
  have hP (y : ℝ × ℝ) : (x.domain.cylinderPoint i y : GluedCurve x.domain.data) =
      Quotient.mk _ (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) (P y)) := by
    rw [TrajectoryDomain.coe_cylinderPoint, hP_def,
      TrajectoryDomain.segmentIncl_mk (x.start_lt_stop α) m.1]
    rw [← hk, TrajectoryDomain.fst_segmentIncl]
  have hPy₀ : P y₀ = m :=
    Sigma.ext rfl (heq_of_eq (x.snd_marking_point_inr_eq_of_cylinderPoint_eq hk hy).symm)
  -- `P` is an open map
  have hPo : IsOpenMap P :=
    (isOpenMap_sigmaMk.comp OnePoint.isOpenEmbedding_coe.isOpenMap).comp
      (Complex.isOpenMap_cylinderExp.comp (IsOpenMap.id.prodMap
        (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))))
  have hf0 : (fun z ↦ f (0, z)) = fun z ↦ x.faceMap e (x.domain.cylinderPoint i z) :=
    funext fun z ↦ v.cylinderFaceMap_zero e i z
  have hf₀ : f (0, y₀) = x.faceMap e (x.domain.cylinderPoint i y₀) :=
    v.cylinderFaceMap_zero e i y₀
  have htr : IsTransverseAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor (fun z ↦ f (0, z)) y₀ :=
    hf0 ▸ x.isTransverseAt_cylinder_extraMark hk
  have hess : f (0, y₀) ∉ simplexIncl M _ '' essBoundary I α.val.2.divisor := by
    rw [← ThickeningDatum.essBoundary_def]
    refine Set.disjoint_left.1 (x.disjoint_closure_essBoundary α) (subset_closure ?_)
    refine hf₀ ▸ ⟨x.domain.cylinderPoint i y₀, ?_, rfl⟩
    rw [mem_ofPred_eq, hy, coe_extraMarkPoint]
    exact mem_image_of_mem _ (mem_range_self _)
  obtain ⟨V, hVo, hV₀, -, W, hW, η, hη₀, hη, hηV, hder⟩ :=
    htr.exists_contMDiffOn_continuation_mfderiv (k := (⊤ : ℕ∞)) (by simp) le_rfl
      α.val.2.isDivisorModel_divisor
      (Eventually.of_forall fun q ↦ (v.contMDiff_cylinderFaceMap e i).contMDiffAt)
      (Eventually.of_forall fun q ↦ v.cylinderFaceMap_mem_range_simplexIncl e.injective i q)
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (by simp)
      (hf₀ ▸ x.faceMap_cylinderPoint_mem_divisor hy) hess univ univ_mem
  refine ⟨η, hη₀, P '' interior W, ?_, ?_, fun p' c hsrc ↦ ?_⟩
  · rw [← hPy₀]
    exact (hPo _ isOpen_interior).mem_nhds (mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hW))
  · have hηc : ContinuousAt η 0 := hη.continuousOn.continuousAt (hVo.mem_nhds hV₀)
    filter_upwards [hVo.mem_nhds hV₀,
      hηc.preimage_mem_nhds (hη₀ ▸ isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hW))]
      with τ hτV hτW
    obtain ⟨-, hfη, huniq⟩ := hηV τ hτV
    refine ⟨(hη.contMDiffAt (hVo.mem_nhds hτV)).contDiffAt, mem_image_of_mem _ hτW,
      fun z hz ↦ ⟨fun hzD ↦ ?_, fun h ↦
        h ▸ (mem_divisorPoints_iff_cylinderFaceMap_mem v α τ (hP (η τ))).2 hfη⟩⟩
    obtain ⟨y, hyW, rfl⟩ := hz
    rw [mem_divisorPoints_iff_cylinderFaceMap_mem v α τ (hP y)] at hzD
    rw [huniq y (interior_subset hyW) hzD]
  · have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) η 0 1 = deriv η 0 := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (𝕜 := ℝ)
    -- the first-order condition of the continuation, for any map equal to `f (0, ·)`, so that the
    -- tangent vectors at the value of that map can be typed as at the value of `x`
    have key : ∀ g : ℝ × ℝ → M × AddCircle (1 : ℝ) × (Fin α.val.fst.val.triple.n → ℝ),
        g = (fun z ↦ f (0, z)) → g y₀ ∈ c.chart.source →
        @HAdd.hAdd (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.triple.n → ℝ))) (g y₀))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.triple.n → ℝ))) (g y₀))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.triple.n → ℝ))) (g y₀)) _
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.triple.n → ℝ))) g y₀
            (deriv η 0))
          (mfderiv 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (fun τ ↦ f (τ, y₀)) 0 1) ∈ (c.normalDeriv (g y₀)).ker := by
      rintro g rfl hs
      have h := hder p' c hs 1
      rwa [hd] at h
    exact key _ hf0.symm hsrc

/-- **Continuing an extra mark on a cylinder along a variation.** Let `v` be a variation of `x`,
let `w` be unfoldings of the charts at the points `x.b α`, let the `k`-th extra mark of a datum
`α` lie on the cylinder `i`, at the point of coordinates `y₀`, and write `P y` for the point
`e^{2π(s + i t)}` of the component of the mark in the normalization of the segment of `α`, for
`y = (s, t)`. Then there is a map `η : ℝ → ℝ × ℝ` with `η 0 = y₀` such that, for `τ` near `0`,
`η` is smooth at `τ`, `P (η τ)` lies in the `k`-th neighbourhood `x.markNbhd w α k`, and the
points of that neighbourhood that `v.u τ` and the simplex coordinate of `v.flowLine τ` send into
the divisor of `α` are exactly `P (η τ)`. Moreover, for every chart `c` of the divisor whose
source contains the value of `x` at the mark, read through the face of the place of `α`, the
derivative of that map on the cylinder at `y₀` applied to `deriv η 0`, plus the derivative at `0`
of the family of `v` read through the face at `y₀`, lies in the kernel of the normal coordinates
of `c`. -/
theorem exists_continuation_extraMark_cylinder_mem_markNbhd (v : x.Variation)
    (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) {α : A} {k : Fin α.val.2.r}
    {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i)
    {y₀ : ℝ × ℝ} (hy : x.domain.cylinderPoint i y₀ = x.extraMarkPoint α k) :
    ∃ η : ℝ → ℝ × ℝ, η 0 = y₀ ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ (⊤ : ℕ∞) η τ ∧
        (⟨((x.marking α).point (.inr k)).1,
          ((Complex.cylinderExp ((η τ).1, ((η τ).2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :
            Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) ∈
          x.markNbhd w α k ∧
        ∀ z ∈ x.markNbhd w α k,
          z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔
            z = ⟨((x.marking α).point (.inr k)).1,
              ((Complex.cylinderExp ((η τ).1, ((η τ).2 : AddCircle (1 : ℝ))) : ℂ) :
                OnePoint ℂ)⟩) ∧
      ∀ (p' : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin α.val.fst.val.k))
        (c : DivisorChart I α.val.2.divisor p'),
        x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀) ∈ c.chart.source →
        -- the two vectors are typed as in `exists_continuation_extraMark_cylinder`
        @HAdd.hAdd (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀)))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀)))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀))) _
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y₀ (deriv η 0))
          (mfderiv 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (fun τ ↦ v.cylinderFaceMap α.val.fst.val.e i (τ, y₀)) 0 1) ∈
          (c.normalDeriv (x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y₀))).ker := by
  obtain ⟨η, hη₀, N, hN, hev, hder⟩ := v.exists_continuation_extraMark_cylinder hk hy
  set m := (x.marking α).point (.inr k)
  set S := {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ | Quotient.mk (gluedRelSetoid x.domain.data)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured}
  have hSo : IsOpen S :=
    TrajectoryDomain.isOpen_setOf_mk_segmentIncl_mem_punctured (x.start_lt_stop α)
  -- the triple of `v.u τ`, the circle coordinate and the simplex coordinate of `v.flowLine τ`
  -- read in the face, at the point of the punctured domain under a point of `S`
  set F : ℝ × S → M × AddCircle (1 : ℝ) × (Fin α.val.fst.val.k → ℝ) := fun q ↦
    x.domain.faceMap (v.u q.1) (x.domain.simplexCoord (v.flowLine q.1)) α.val.fst.val.e
      ⟨_, q.2.property⟩
  have hF : Continuous F := by
    have hι : Continuous fun z : S ↦ (⟨_, z.property⟩ : x.domain.punctured) :=
      (continuous_quotient_mk'.comp ((TrajectoryDomain.continuous_segmentIncl
        (x.start_lt_stop α)).comp continuous_subtypeVal)).subtype_mk _
    have hp : Continuous fun q : ℝ × S ↦ (q.1, (⟨_, q.2.property⟩ : x.domain.punctured)) :=
      continuous_fst.prodMk (hι.comp continuous_snd)
    exact Continuous.congr ((v.continuous_uncurry_u.comp hp).prodMk
      (((continuous_snd.comp x.domain.continuous_cylinderCoord).comp
        (hι.comp continuous_snd)).prodMk
        ((contDiff_simplexFaceRetract α.val.fst.val.e (k := 0)).continuous.comp
          (v.continuous_uncurry_simplexCoord_flowLine.comp hp)))) fun q ↦
      (TrajectoryDomain.faceMap_def _ _ _ _ _).symm
  have hD : IsClosed (simplexIncl M _ '' α.val.2.divisor) :=
    (α.val.2.isCompact_divisor.image (isEmbedding_simplexIncl M _).continuous).isClosed
  -- off the interior of `N`, the closure of the neighbourhood of the mark is a compact set that
  -- `x` sends off the divisor; by joint continuity, so does `v` at `τ` for `τ` near `0`
  set K := closure (x.markNbhd w α k) \ interior N
  have hK : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z ∈ K,
      z ∉ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) := by
    refine (isClosed_closure.sdiff isOpen_interior).isCompact.eventually_forall_of_forall_eventually
      fun z ⟨hzc, hzN⟩ ↦ ?_
    have hzS : z ∈ S := x.closure_markNbhd_subset w α k hzc
    have h0 : F (0, ⟨z, hzS⟩) ∉ simplexIncl M _ '' α.val.2.divisor := fun hd ↦ by
      have hz : z ∈ x.divisorPoints α x.u (x.domain.simplexCoord x.flowLine) := by
        rw [← v.u_zero, ← v.flowLine_zero]
        exact (x.mem_divisorPoints_iff α).2 ⟨hzS, hd⟩
      exact hzN (x.eq_marking_point_inr_of_mem_closure_markNbhd w α hzc hz ▸
        mem_interior_iff_mem_nhds.2 hN)
    have hU : Prod.map id Subtype.val '' (F ⁻¹' (simplexIncl M _ '' α.val.2.divisor)ᶜ) ∈
        𝓝 ((0 : ℝ), z) :=
      ((Topology.IsOpenEmbedding.id.prodMap hSo.isOpenEmbedding_subtypeVal).isOpenMap _
        (hD.isOpen_compl.preimage hF)).mem_nhds ⟨(0, ⟨z, hzS⟩), h0, rfl⟩
    filter_upwards [hU]
    rintro _ ⟨⟨τ, z', hz'⟩, hF', rfl⟩ hzD
    exact hF' ((x.mem_divisorPoints_iff α).1 hzD).2
  have hP : Continuous fun y : ℝ × ℝ ↦ (⟨m.1,
      ((Complex.cylinderExp (y.1, (y.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :
        Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :=
    continuous_sigmaMk.comp (OnePoint.continuous_coe.comp (Complex.continuous_cylinderExp.comp
      (continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd))))
  have hζ := hP.continuousAt.comp (x := (0 : ℝ)) hev.self_of_nhds.1.continuousAt
  have hζ₀ : (⟨m.1,
      ((Complex.cylinderExp ((η 0).1, ((η 0).2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :
        Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) = m :=
    Sigma.ext rfl (heq_of_eq (hη₀ ▸ x.snd_marking_point_inr_eq_of_cylinderPoint_eq hk hy).symm)
  refine ⟨η, hη₀, ?_, hder⟩
  filter_upwards [hev, hK, hζ.preimage_mem_nhds
    ((x.isOpen_markNbhd w α k).mem_nhds (by
      rw [Function.comp_apply, hζ₀]; exact x.point_inr_mem_markNbhd w α k))]
    with τ ⟨hd, hτN, hiff⟩ hτK hτM
  refine ⟨hd, hτM, fun z hz ↦ ⟨fun hzD ↦ ?_, fun h ↦ (hiff _ (h ▸ hτN)).2 h⟩⟩
  have hzN : z ∈ interior N := by
    by_contra h
    exact hτK z ⟨subset_closure hz, h⟩ hzD
  exact (hiff z (interior_subset hzN)).1 hzD

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
