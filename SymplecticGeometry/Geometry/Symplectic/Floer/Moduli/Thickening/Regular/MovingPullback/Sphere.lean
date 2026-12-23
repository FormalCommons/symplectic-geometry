/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Continuation

/-!
# Continuing an extra mark on a sphere along a variation

For a variation `v` of a thickened Floer trajectory `x` and a datum `α`, the points of the
normalization of the segment of `α` that lie on a component `w` of the domain that is not a
cylinder, and that `v.u τ` and the simplex coordinate of the flow lines `v.flowLine τ` send into the
divisor of `α`, are read on the family of the variation read through the face of the place of `α`
on that sphere (`Floer.ThickenedTrajectory.Variation.sphereFaceMap`): a point `⟨w', z⟩` over `w`
is such a point exactly when the family takes a value in the divisor at `(τ, z)`
(`Floer.ThickenedTrajectory.Variation.mem_divisorPoints_iff_sphereFaceMap_mem`).

When the `k`-th extra mark of `α` lies on such a component, the family is jointly smooth
(`Floer.ThickenedTrajectory.Variation.contMDiff_sphereFaceMap`) and transverse to the divisor at
the mark for `τ = 0` (`Floer.ThickenedTrajectory.isTransverseAt_sphere_extraMark`), so the
continuation of transverse intersection points with a divisor off its essential boundary, read
in the normalization of the segment through the inclusion of the component of the mark
(`Floer.IsTransverseAt.exists_contMDiffAt_continuation_of_isOpenMap`), gives a smooth path `ζ`
of points of the sphere, starting at the mark, which is locally the only point sent into the
divisor, and which stays on the divisor to first order, as on a cylinder. That condition takes
the form of the hypothesis of
`Floer.ThickenedTrajectory.eq_sphereMarkCorrection_of_mfderiv_add_mem_ker`, with the derivative
in `τ` of the family at the mark in place of the displacement of the mark.

The continued mark is then the only such point in the whole neighbourhood
`Floer.ThickenedTrajectory.markNbhd x w α k` of the mark, for `τ` near `0`
(`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_sphere_mem_markNbhd`), by the
argument away from the mark shared with the cylinder case
(`ThickenedTrajectory.Variation.eventually_mem_markNbhd_and_mem_divisorPoints_iff`).
This adapts the proof of
`SymplecticGeometry.StableMap.ThickenedMap.exists_contMDiffAt_continuation_mem_markNbhd` to the
segment of a datum and to the map read through a face, as
`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_cylinder_mem_markNbhd` does
on a cylinder.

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

/-- **The points sent into the divisor along a variation, on a sphere.** Let `z` be a point of
the normalization of the segment of a datum `α` that lies over a component `w` of the domain that
is not a cylinder. Then `z` is sent into the divisor of `α` by the map `v.u τ` and the simplex
coordinate of the flow lines `v.flowLine τ` exactly when the family of `v` read through the face
of the place of `α` on `w` takes a value in the divisor at `(τ, z.2)`. -/
theorem mem_divisorPoints_iff_sphereFaceMap_mem (v : x.Variation) (α : A) (τ : ℝ)
    {w : x.domain.V} (hw : w ∉ range x.domain.cylinders)
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z).1 = w) :
    z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔
      v.sphereFaceMap α.val.fst.val.e hw (τ, z.2) ∈ simplexIncl M _ '' α.val.2.divisor := by
  have hQ : (Quotient.mk _ (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) :
      GluedCurve x.domain.data) = x.domain.spherePoint hw z.2 := by
    rw [TrajectoryDomain.coe_spherePoint]
    exact congrArg (Quotient.mk _) (Sigma.ext hz (heq_of_eq (TrajectoryDomain.snd_segmentIncl _ z)))
  -- the dimension of the face and that of the triple of the place type the two sides, which
  -- agree only up to unfolding, so `rw [sphereFaceMap_eq_faceMap]` fails
  exact (x.mem_divisorPoints_iff_of_coe_eq α hQ.symm).trans
    (Iff.of_eq (congrArg (· ∈ simplexIncl M _ '' α.val.2.divisor)
      (v.sphereFaceMap_eq_faceMap α.val.fst.val.e hw τ z.2).symm))

/-- **Continuing an extra mark on a sphere along a variation.** Let `v` be a variation of `x`,
let `w` be unfoldings of the charts at the points `x.b α`, let the `k`-th extra mark `m` of a
datum `α` lie on a component of the domain that is not a cylinder, at the point `z₀` of that
sphere, and write `⟨m.1, z⟩` for the point `z` of the component of `m` in the normalization of the
segment of `α`. Then there is a map `ζ : ℝ → OnePoint ℂ` with `ζ 0 = z₀` such that, for `τ` near
`0`, `ζ` is smooth at `τ`, `⟨m.1, ζ τ⟩` lies in the `k`-th neighbourhood `x.markNbhd w α k`, and
the points of that neighbourhood that `v.u τ` and the simplex coordinate of `v.flowLine τ` send
into the divisor of `α` are exactly `⟨m.1, ζ τ⟩`. Moreover, for every chart `c` of the divisor
whose source contains the value of `x` at the mark, read through the face of the place of `α`, the
derivative of that map on the sphere at `z₀` applied to the derivative of `ζ` at `0`, plus the
derivative at `0` of the family of `v` read through the face at `z₀`, lies in the kernel of the
normal coordinates of `c`. -/
theorem exists_continuation_extraMark_sphere_mem_markNbhd (v : x.Variation)
    (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) {α : A} {k : Fin α.val.2.r}
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∉ range x.domain.cylinders) :
    ∃ ζ : ℝ → OnePoint ℂ, ζ 0 = (x.domain.segmentIncl (x.start α) (x.stop α)
        (x.start_lt_stop α) ((x.marking α).point (.inr k))).2 ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ζ τ ∧
        (⟨((x.marking α).point (.inr k)).1, ζ τ⟩ :
            Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) ∈
          x.markNbhd w α k ∧
        ∀ z ∈ x.markNbhd w α k,
          z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔
            z = ⟨((x.marking α).point (.inr k)).1, ζ τ⟩) ∧
      ∀ (p' : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin α.val.fst.val.k))
        (c : DivisorChart I α.val.2.divisor p'),
        x.faceMap α.val.fst.val.e (x.domain.spherePoint hv (x.domain.segmentIncl (x.start α)
          (x.stop α) (x.start_lt_stop α) ((x.marking α).point (.inr k))).2) ∈ c.chart.source →
        -- both vectors are typed as tangent vectors at the value of `x`, which is the value of
        -- the family at `(0, z₀)` only up to `sphereFaceMap_zero`
        @HAdd.hAdd (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.spherePoint hv (x.domain.segmentIncl (x.start α)
              (x.stop α) (x.start_lt_stop α) ((x.marking α).point (.inr k))).2)))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.spherePoint hv (x.domain.segmentIncl (x.start α)
              (x.stop α) (x.start_lt_stop α) ((x.marking α).point (.inr k))).2)))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (x.faceMap α.val.fst.val.e (x.domain.spherePoint hv (x.domain.segmentIncl (x.start α)
              (x.stop α) (x.start_lt_stop α) ((x.marking α).point (.inr k))).2))) _
          (mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z))
            (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
              ((x.marking α).point (.inr k))).2 (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 1))
          (mfderiv 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (fun τ ↦ v.sphereFaceMap α.val.fst.val.e hv (τ, (x.domain.segmentIncl (x.start α)
              (x.stop α) (x.start_lt_stop α) ((x.marking α).point (.inr k))).2)) 0 1) ∈
          (c.normalDeriv (x.faceMap α.val.fst.val.e (x.domain.spherePoint hv
            (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
              ((x.marking α).point (.inr k))).2))).ker := by
  set e := α.val.fst.val.e
  set m := (x.marking α).point (.inr k)
  set z₀ := (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) m).2
  set f := v.sphereFaceMap e hv
  set P : OnePoint ℂ →
      Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ :=
    Sigma.mk (β := fun _ ↦ OnePoint ℂ) m.1
  -- `P z` lies over the component of the mark
  have hP (z : OnePoint ℂ) :
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) (P z)).1 =
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) m).1 := by
    rw [TrajectoryDomain.fst_segmentIncl, TrajectoryDomain.fst_segmentIncl]
  have hPz₀ : P z₀ = m := Sigma.ext rfl (heq_of_eq (TrajectoryDomain.snd_segmentIncl _ _))
  have hf0 : (fun z ↦ f (0, z)) = fun z ↦ x.faceMap e (x.domain.spherePoint hv z) :=
    funext fun z ↦ v.sphereFaceMap_zero e hv z
  have hf₀ : f (0, z₀) = x.faceMap e (x.domain.spherePoint hv z₀) := v.sphereFaceMap_zero e hv z₀
  have htr : IsTransverseAt 𝓘(ℝ, ℂ) I α.val.2.divisor (fun z ↦ f (0, z)) z₀ :=
    hf0 ▸ x.isTransverseAt_sphere_extraMark hv
  have hess : f (0, z₀) ∉ simplexIncl M _ '' essBoundary I α.val.2.divisor := by
    rw [hf₀, x.spherePoint_eq_extraMarkPoint α k hv]
    exact x.faceMap_notMem_essBoundary α k
  -- the real structure of the Riemann sphere, from its complex one
  have : IsManifold 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (OnePoint ℂ) :=
    IsManifold.restrictScalars_of_ne_zero _ (by simp : (⊤ : WithTop ℕ∞) ≠ 0) inferInstance
  obtain ⟨ζ, hζ₀, N, hN, hev, hder⟩ :=
    htr.exists_contMDiffAt_continuation_of_isOpenMap (k := (⊤ : ℕ∞)) (by simp) le_rfl
      α.val.2.isDivisorModel_divisor
      (Eventually.of_forall fun q ↦ (v.contMDiff_sphereFaceMap e hv).contMDiffAt)
      (Eventually.of_forall fun q ↦ v.sphereFaceMap_mem_range_simplexIncl e.injective hv q)
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
      Complex.finrank_real_complex (hf₀ ▸ x.faceMap_spherePoint_mem_divisor hv) hess
      isOpenMap_sigmaMk
      (T := fun τ ↦ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)))
      fun τ y ↦ mem_divisorPoints_iff_sphereFaceMap_mem v α τ hv (hP y)
  refine ⟨ζ, hζ₀, ?_, fun p' c hsrc ↦ ?_⟩
  · filter_upwards [hev, v.eventually_mem_markNbhd_and_mem_divisorPoints_iff w α k
      (continuous_sigmaMk.continuousAt.comp (x := (0 : ℝ))
        hev.self_of_nhds.1.continuousAt)
      (by rw [Function.comp_apply, hζ₀]; exact hPz₀) (by rwa [hPz₀] at hN) (hev.mono fun _ h ↦ h.2)]
      with τ hτ hτM
    exact ⟨hτ.1, hτM⟩
  · -- the first-order condition of the continuation, for any map equal to `f (0, ·)`, so that the
    -- tangent vectors at the value of that map can be typed as at the value of `x`
    have key : ∀ g : OnePoint ℂ → M × AddCircle (1 : ℝ) × (Fin α.val.fst.val.triple.n → ℝ),
        g = (fun z ↦ f (0, z)) → g z₀ ∈ c.chart.source →
        @HAdd.hAdd (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.triple.n → ℝ))) (g z₀))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.triple.n → ℝ))) (g z₀))
          (TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.triple.n → ℝ))) (g z₀)) _
          (mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.triple.n → ℝ))) g z₀
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 1))
          (mfderiv 𝓘(ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
            (fun τ ↦ f (τ, z₀)) 0 1) ∈ (c.normalDeriv (g z₀)).ker := by
      rintro g rfl hs
      exact preservesNormalAt_def.1 (hder 1) p' c hs
    exact key _ hf0.symm hsrc

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
