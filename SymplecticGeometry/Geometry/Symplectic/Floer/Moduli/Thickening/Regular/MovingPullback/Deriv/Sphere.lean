/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Analysis.Calculus.Deriv.Add
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.SectionDeriv

/-!
# The derivative of the moving terms on a sphere along a variation

Let `x` be a thickened Floer trajectory, `w` unfoldings of the charts at the points `x.b α`, and
`v` a variation of `x`. On a component `a` of the domain that is not a cylinder, Pardon's
thickened operator ([Pardon2016], §10 and Appendix C) is the Cauchy–Riemann section of the map
for the structure of the flow line of the cylinder to which `a` is attached, at the point of
attachment, plus the antilinear parts of the moving terms
`Floer.ThickenedTrajectory.movingPullback`, in which the extra marks follow the map. The
linearization `Floer.ThickenedTrajectory.sphereLinearization` uses the regular terms
`Floer.ThickenedTrajectory.regSphereTerm` in their place. This file shows that both give the
same derivative along every variation.

## Main definitions

* `Floer.ThickenedTrajectory.movingSphereOperator x w u e ℓ ha z`: the thickened operator on the
  sphere `a` at `z` with the moving terms, read on the sphere as
  `ThickeningDatum.spherePerturbation` reads the pullback (zero off the segment of each datum):
  the instance of `Floer.TrajectoryDomain.sphereOperatorOfTerms` for these terms.

## Main results

* `Floer.ThickenedTrajectory.Variation.sectionDeriv_movingSphereOperator`: along a variation
  `v`, the derivative at `τ = 0` (`StableMap.sectionDeriv`) of
  `τ ↦ x.movingSphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) ha z` is
  `x.sphereLinearization w v ha z`.

## Proof

Both families are read in the chart of `M` at the point `γ 0`, where `γ τ` is the value of
`v.u τ` at `z`, and their derivatives are those of the readings
(`StableMap.sectionDeriv_eq_deriv_self`). Both operators are instances of
`TrajectoryDomain.sphereOperatorOfTerms`, so the Cauchy–Riemann sections cancel in the
difference of the two readings (`sphereOperatorOfTerms_sub`). Off the segment of a datum both of
its terms vanish; on a sphere of the segment the regular term is the frozen term plus the mark
term (`regSphereTerm_of_mem`), and the moving term minus these, read in the trivialization at
`γ 0`, vanishes at `τ = 0` and has derivative zero there
(`Variation.hasDerivAt_movingPullback_sub`, with the identity of `ℂ`).
So the difference of the two readings is the chart reading of a sum of antilinear parts, for the
structure of the flow line at `τ`, of terms that vanish at `0` with derivative zero, and has
derivative zero (`StableMap.hasDerivAt_sectionInChart_sum_complexAntilinearPart`, whose
structure, that of the moving point of the simplex at the attachment, is continuous in tangent
coordinates by `Floer.JHSimplex.continuousAt_inCoordinates_toEndomorphism_J`); the two readings
then have the same derivative (`HasDerivAt.deriv_eq_deriv_of_sub`).

The proof adapts `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_movingPullback_eq`, in
`SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.RegPerturbationDeriv`, from
a thickened stable map, whose structure is fixed, to the spheres of a thickened trajectory, whose
structure moves with the flow lines. It compares the two operators directly, through their
difference, rather than adding up the derivatives of their summands.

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
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The thickened pseudoholomorphic operator on a sphere with the moving terms**, for a map `u`
on the punctured domain, vectors `e` of the obstruction spaces and flow lines `ℓ` of the
cylinders: `TrajectoryDomain.sphereOperatorOfTerms` for the moving terms
(`ThickenedTrajectory.movingPullback`) for the target point `u (spherePoint ha z)`, each read on
`a` (`TrajectoryDomain.segmentSphereTerm`): the moving term at the point `z` of `a` when `a` lies
in the segment of the datum, and zero otherwise. It is `ThickenedTrajectory.sphereOperator` with
the moving terms in place of the regular ones. -/
def movingSphereOperator (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (u (x.domain.spherePoint ha z)) :=
  x.domain.sphereOperatorOfTerms σ u ℓ ha z fun α ↦
    x.domain.segmentSphereTerm (x.start_lt_stop α)
      (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
        (u (x.domain.spherePoint ha z))) a z

theorem movingSphereOperator_def (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.movingSphereOperator w u e ℓ ha z = x.domain.sphereOperatorOfTerms σ u ℓ ha z fun α ↦
      x.domain.segmentSphereTerm (x.start_lt_stop α)
        (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
          (u (x.domain.spherePoint ha z))) a z :=
  (rfl)

namespace Variation

variable {x} (v : x.Variation)

/-- **The moving terms give the linearization on a sphere.** Along a variation `v` of `x`, at the
point `z` of a component `a` that is not a cylinder, the derivative at `τ = 0`
(`StableMap.sectionDeriv`, on the sphere components) of the thickened operator with the moving
terms, `τ ↦ x.movingSphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) ha z`, is the linearization
`x.sphereLinearization w v ha z`, built with the regular terms. -/
theorem sectionDeriv_movingSphereOperator {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    StableMap.sectionDeriv (I := I)
        (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z ↦ v.u τ (x.domain.spherePoint z.1.prop z.2))
        (fun τ z ↦ x.movingSphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) z.1.prop z.2)
        ⟨⟨a, ha⟩, z⟩ =
      x.sphereLinearization w v ha z := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.spherePoint ha z)
  have hγ : ContinuousAt γ 0 :=
    (v.contMDiff_u_apply (x.domain.spherePoint ha z)).continuous.continuousAt
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  -- The point of the simplex whose structure the sphere carries.
  set g : ℝ → orderPolytope (Fin n) := fun τ ↦ (v.flowLine τ (x.domain.attachedIndex a)).curve
    (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
  have hg : Continuous fun τ ↦ (g τ : Fin n → ℝ) := by
    simp only [g, SimplexFlowLine.coe_curve_apply]
    exact (v.contDiff_flowLine_apply _).continuous.comp (continuous_id.prodMk continuous_const)
  -- The moving term of each datum minus its regular term, on the spheres of the domain.
  let t : A → ∀ τ (w' : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) w'.2 →ₗ[ℝ]
        TangentSpace I (v.u τ (x.domain.spherePoint w'.1.prop w'.2)) := fun α τ w' ↦
    x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦ x.movingPullback w α (v.e τ α)
        (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
        (v.u τ (x.domain.spherePoint w'.1.prop w'.2))) w'.1.val w'.2 -
      x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) w'.1.prop w'.2
  -- At `z`, read in the trivialization at `γ 0`, it vanishes at `0` with derivative zero.
  have hDα (α : A) :
      HasDerivAt (fun τ ↦ T (γ τ) ∘L LinearMap.toContinuousLinearMap (t α τ ⟨⟨a, ha⟩, z⟩))
        (LinearMap.toContinuousLinearMap
          (0 : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (γ 0)) : ℂ →L[ℝ] E) 0 ∧
      T (γ 0) ∘L LinearMap.toContinuousLinearMap (t α 0 ⟨⟨a, ha⟩, z⟩) = 0 := by
    by_cases hvs : a ∈ x.domain.segmentSet (x.start α) (x.stop α)
    · obtain ⟨hd, h0⟩ := v.hasDerivAt_movingPullback_sub w α
        ((v.contMDiff_u_apply (x.domain.spherePoint ha z)).mdifferentiableAt (by simp))
        ⟨(⟨a, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩ (.id ℝ ℂ)
      simp only [t, TrajectoryDomain.segmentSphereTerm_of_mem _ hvs,
        regSphereTerm_of_mem (hvs := hvs), ThickeningDatum.spherePerturbation_def]
      -- On a sphere the fixed linear map is the identity of `ℂ`, the tangent space at `z`.
      exact ⟨(hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
        (ContinuousLinearMap.comp_id _).symm)).congr_deriv (map_zero _).symm,
        (ContinuousLinearMap.comp_id _).symm.trans h0⟩
    · simp only [t, TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs,
        regSphereTerm_of_notMem (hvs := hvs), sub_zero, map_zero, ContinuousLinearMap.comp_zero,
        and_true]
      -- The derivative is the zero map between the tangent spaces, which is that of `ℂ →L[ℝ] E`,
      -- their model spaces, by definition.
      exact hasDerivAt_const (0 : ℝ) (0 : ℂ →L[ℝ] E)
  -- The structure `σ.J (g τ)` at `γ τ`, read in the tangent coordinates at `γ 0`, is continuous
  -- at `0`.
  have hJ := σ.continuousAt_inCoordinates_toEndomorphism_J
    (continuous_induced_rng.2 hg).continuousAt hγ
  -- The antilinear parts of these differences have derivative zero at `0`.
  have hKD := StableMap.hasDerivAt_sectionInChart_sum_complexAntilinearPart
    (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
    (u := fun τ w' ↦ v.u τ (x.domain.spherePoint w'.1.prop w'.2)) (z := ⟨⟨a, ha⟩, z⟩) hγ
    (fun w' ↦ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).almostComplexStructureAt w'.2).toLinearMap)
    (fun τ w' ↦ (σ.J (g τ)).toEndomorphism (v.u τ (x.domain.spherePoint w'.1.prop w'.2)))
    hJ t (fun _ ↦ 0) (fun α ↦ (hDα α).1) (fun α ↦ (hDα α).2)
  -- The operators are stated with `almostComplexStructureAt`, the lemma with `toEndomorphism`.
  simp only [← SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at hKD
  rw [sphereLinearization_def, StableMap.sectionDeriv_eq_deriv_self hγ,
    StableMap.sectionDeriv_eq_deriv_self hγ]
  refine HasDerivAt.deriv_eq_deriv_of_sub
    ((hKD.congr_deriv (?_ : _ = (0 : ℂ →L[ℝ] E))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ?_))
  · simp only [map_zero]
    -- Each term is zero; the tangent spaces hide the instances of `ℂ →L[ℝ] E` from `simp`.
    exact ContinuousLinearMap.ext fun y ↦
      (LinearMap.sum_apply _ _ _).trans (Finset.sum_eq_zero fun _ _ ↦ rfl)
  -- The Cauchy–Riemann sections cancel in the difference of the two operators.
  simp only [StableMap.sectionInChart_def]
  rw [movingSphereOperator_def, sphereOperator_def]
  exact (ContinuousLinearMap.comp_sub _ _ _).symm.trans (congrArg (ContinuousLinearMap.comp _)
    (x.domain.sphereOperatorOfTerms_sub σ (v.u τ) (v.flowLine τ) ha z _ _))

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
