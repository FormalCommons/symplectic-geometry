/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.SectionDeriv
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart

/-!
# The derivative of the mark terms on a sphere at a frozen structure

On a sphere `a` of a thickened Floer trajectory `x`, freeze the structure at
`J_a = σ.J ((x.flowLine (x.domain.attachedIndex a)).curve s₀)`, the structure of the flow line of
the cylinder to which `a` is attached at the point of attachment, as in
`Sobolev/SphereFrozenTerm.lean`. Along a variation `v` of `x`, this file computes the derivative
at `τ = 0` of the sum over the data `α` of the antilinear parts, for `J_a`, of the mark terms
`Floer.ThickenedTrajectory.markTerm` of the vectors `v.e τ α`, read on the sphere
(`Floer.TrajectoryDomain.segmentSphereTerm`), for the target point `v.u τ` at the point of the
sphere. It is the sum of the antilinear parts, at `x.u`, of the mark terms of the vectors `x.e α`
in the direction of the velocity of the motion of the extra marks
(`Floer.ThickenedTrajectory.Variation.hasMFDerivAt_markDirection`): the mark term in a direction
`Floer.ThickenedTrajectory.markTermIn`. This is the piece of the comparison of the sphere
linearization with a real Cauchy–Riemann operator that the motion of the marks gives
([Pardon2016], §10 and Appendix C).

## Main results

* `Floer.ThickenedTrajectory.Variation.hasDerivAt_trivializationAt_segmentSphereTerm`: the mark
  term of one datum, read on the sphere in the trivialization at the value of `v.u 0`, vanishes
  at `0` and has there the derivative given by its mark term in the direction of the motion of
  the marks.
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_sectionInChart_sphereMarkTerms`: the chart
  reading of the family of mark terms has at `0` the derivative described above, read at the
  value `v.u 0` of the map at the point; in particular it is differentiable at `0`, which
  `StableMap.sectionDeriv_add` asks for to split the derivative of a sum.
* `Floer.ThickenedTrajectory.Variation.sectionDeriv_sphereMarkTerms`: the derivative
  `StableMap.sectionDeriv` of the family is the sum of the antilinear parts, at `x.u`, of the mark
  terms of `x.e α` in the direction of the velocity of the marks.

## Proof

The mark terms are a case of `StableMap.hasDerivAt_sectionInChart_sum_complexAntilinearPart`:
the chart reading of a finite sum of antilinear parts of terms whose readings in the
trivialization vanish at `0` has there the derivative given by the antilinear parts of their
derivatives. Here the structure is that of the simplex at the point of attachment, constant in
`τ`, and continuous in tangent coordinates
(`Floer.JHSimplex.continuousAt_inCoordinates_toEndomorphism_J`). Off the
segment of a datum its term vanishes; on it, the reading of the mark term vanishes at `τ = 0`,
since the marks do not move at `x`, and has the derivative of
`Floer.ThickenedTrajectory.Variation.hasDerivAt_markTerm_e`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing Filter
open scoped Manifold Topology TauCeti.ComplexManifold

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
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace Variation

variable (v : x.Variation) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) {a : x.domain.V}
  (ha : a ∉ range x.domain.cylinders)

/-- **The derivative of the mark term of one datum on a sphere, read in a trivialization.** Let
`v` be a variation of `x`, `α` a datum, `a` a sphere of the domain and `z` a point of it, and
`γ τ` the value of `v.u τ` at that point. Read on `a` for the target point `γ τ`, and composed
with the trivialization of the tangent bundle of `M` at `γ 0`, the mark term of `v.e τ α` along
`v` has at `τ = 0` the derivative given by the mark term of `x.e α` at `γ 0`, read on `a`, in the
direction of the velocity at `0` of the motion of the extra marks of `α`; and it vanishes at
`τ = 0`. -/
theorem hasDerivAt_trivializationAt_segmentSphereTerm (z : OnePoint ℂ) (α : A) :
    HasDerivAt (fun τ ↦ (trivializationAt E (TangentSpace I)
        (v.u 0 (x.domain.spherePoint ha z))).continuousLinearMapAt ℝ
          (v.u τ (x.domain.spherePoint ha z)) ∘L LinearMap.toContinuousLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦ (x.markTerm w α (v.e τ α)
          (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
            (v.u τ (x.domain.spherePoint ha z))).toLinearMap) a z))
      (LinearMap.toContinuousLinearMap (x.domain.segmentSphereTerm (x.start_lt_stop α)
        (fun z' ↦ (x.markTermIn w α (x.e α) z' (v.u 0 (x.domain.spherePoint ha z))
          (v.markVelocity α)).toLinearMap) a z) : ℂ →L[ℝ] E) 0 ∧
    (trivializationAt E (TangentSpace I)
        (v.u 0 (x.domain.spherePoint ha z))).continuousLinearMapAt ℝ
          (v.u 0 (x.domain.spherePoint ha z)) ∘L LinearMap.toContinuousLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦ (x.markTerm w α (v.e 0 α)
          (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z'
            (v.u 0 (x.domain.spherePoint ha z))).toLinearMap) a z) = 0 := by
  have hγ : MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ v.u τ (x.domain.spherePoint ha z)) 0 :=
    (v.contMDiff_u_apply (x.domain.spherePoint ha z)).mdifferentiableAt (by simp)
  by_cases hvs : a ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · obtain ⟨hd, h0⟩ := v.hasDerivAt_markTerm_e w α hγ
      ⟨(⟨a, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩
    simp only [TrajectoryDomain.segmentSphereTerm_of_mem _ hvs]
    -- `LinearMap.toContinuousLinearMap` of the linear map of a continuous linear map is that
    -- map, which `simp` does not see through the tangent spaces.
    exact ⟨(hd.congr_deriv (ContinuousLinearMap.ext fun _ ↦ rfl)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ContinuousLinearMap.ext fun _ ↦ rfl),
      (ContinuousLinearMap.ext fun _ ↦ rfl).trans h0⟩
  · simp only [TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs, map_zero,
      ContinuousLinearMap.comp_zero, and_true]
    -- The derivative is the zero map between the tangent spaces, which is that of `ℂ →L[ℝ] E`,
    -- their model spaces, by definition.
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ →L[ℝ] E)

/-- **The derivative of the chart reading of the mark terms on a sphere.** Let `v` be a variation
of `x`, `a` a sphere of its domain and `J_a` the structure of the flow line at the point of
attachment of `a`. At the point `z` of `a`, the reading in the chart of `M` at `v.u 0` of the
family that sends `τ` to the sum over the data `α` of the antilinear parts, for `J_a` at the value
of `v.u τ`, of the mark terms of `v.e τ α` read on `a`, has at `0` the derivative: the sum of the
antilinear parts, for `J_a` at the value of `v.u 0`, of the mark terms of `x.e α` read on `a`, in
the direction of the velocity at `0` of the motion of the extra marks of `α`. -/
theorem hasDerivAt_sectionInChart_sphereMarkTerms (z : OnePoint ℂ) :
    HasDerivAt (StableMap.sectionInChart (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (v.u 0 (x.domain.spherePoint ha z))
      (fun τ w' ↦ v.u τ (x.domain.spherePoint w'.1.prop w'.2))
      (fun τ w' ↦ LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt w'.2).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
            (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap) w'.1.val w'.2)))
      ⟨⟨a, ha⟩, z⟩)
      (LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt z).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (v.u 0 (x.domain.spherePoint ha z))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (v.u 0 (x.domain.spherePoint ha z))
            (v.markVelocity α)).toLinearMap) a z)) :
        ℂ →L[ℝ] E) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.spherePoint ha z)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.contMDiff_u_apply (x.domain.spherePoint ha z)).mdifferentiableAt (by simp)
  have hDα := v.hasDerivAt_trivializationAt_segmentSphereTerm w ha z
  -- The structure `J_a` at `γ τ`, read in the tangent coordinates at `γ 0`, is continuous at `0`.
  have hJ := σ.continuousAt_inCoordinates_toEndomorphism_J (c := fun _ : ℝ ↦
    (x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1) continuousAt_const hγ.continuousAt
  -- The operator is stated with `almostComplexStructureAt`, the lemma with `toEndomorphism`.
  simpa only [← SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] using
    StableMap.hasDerivAt_sectionInChart_sum_complexAntilinearPart
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (u := fun τ w' ↦ v.u τ (x.domain.spherePoint w'.1.prop w'.2)) (z := ⟨⟨a, ha⟩, z⟩)
      hγ.continuousAt
      (fun w' ↦ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
        (OnePoint ℂ)).almostComplexStructureAt w'.2).toLinearMap)
      (fun τ w' ↦ (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).toEndomorphism
          (v.u τ (x.domain.spherePoint w'.1.prop w'.2)))
      hJ
      (fun α τ w' ↦ x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
        (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
          (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap) w'.1.val w'.2)
      (fun α ↦ x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
        (x.markTermIn w α (x.e α) z' (γ 0) (v.markVelocity α)).toLinearMap) a z)
      (fun α ↦ (hDα α).1) (fun α ↦ (hDα α).2)

/-- **The derivative of the mark terms on a sphere at a frozen structure.** Let `v` be a
variation of `x`, `a` a sphere of its domain and `J_a` the structure of the flow line at the point
of attachment of `a`. At the point `z` of `a`, the derivative at `τ = 0` (`StableMap.sectionDeriv`,
on the sphere components) of the family that sends `τ` to the sum over the data `α` of the
antilinear parts, for `J_a` at the value of `v.u τ`, of the mark terms of `v.e τ α` read on `a`
(`TrajectoryDomain.segmentSphereTerm`), is the sum of the antilinear parts, for `J_a` at the value
of `x.u`, of the mark terms of `x.e α` read on `a`, in the direction of the velocity at `0` of the
motion of the extra marks of `α` (`Variation.hasMFDerivAt_markDirection`). -/
theorem sectionDeriv_sphereMarkTerms (z : OnePoint ℂ) :
    StableMap.sectionDeriv (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (fun τ w' ↦ v.u τ (x.domain.spherePoint w'.1.prop w'.2))
      (fun τ w' ↦ LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt w'.2).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
            (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap) w'.1.val w'.2)))
      ⟨⟨a, ha⟩, z⟩ =
      LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt z).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (x.u (x.domain.spherePoint ha z))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.spherePoint ha z))
            (v.markVelocity α)).toLinearMap) a z)) := by
  rw [StableMap.sectionDeriv_eq_deriv_self
    (v.contMDiff_u_apply (x.domain.spherePoint ha z)).continuous.continuousAt,
    (v.hasDerivAt_sectionInChart_sphereMarkTerms w ha z).deriv]
  -- The value of `v.u 0` at the point is that of `x.u`; it also occurs in the types of the
  -- tangent spaces, so it is generalized before the substitution.
  have h0 : v.u 0 (x.domain.spherePoint ha z) = x.u (x.domain.spherePoint ha z) :=
    congrFun v.u_zero _
  generalize v.u 0 (x.domain.spherePoint ha z) = y₀ at h0 ⊢
  subst h0
  rfl

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
