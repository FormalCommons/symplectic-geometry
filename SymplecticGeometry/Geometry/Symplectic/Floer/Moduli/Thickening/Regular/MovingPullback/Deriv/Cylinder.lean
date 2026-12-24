/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Trivialization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic

/-!
# The derivative of the moving terms on a cylinder along a variation

Let `x` be a thickened Floer trajectory, `w` unfoldings of the charts at the points `x.b α`, and
`v` a variation of `x`. On the cylinder `i` of the domain, Pardon's thickened operator
([Pardon2016], §10 and Appendix C) is the Floer operator of the map for the structure and the
Hamiltonian of the flow line of the cylinder, plus the sum of the moving terms
`Floer.ThickenedTrajectory.movingPullback`, in which the extra marks follow the map, on `∂ₛ`, and
the structure applied to that sum on `∂ₜ`. The linearization
`Floer.ThickenedTrajectory.cylinderLinearization` uses the regular terms
`Floer.ThickenedTrajectory.regCylinderTerm` in their place. This file shows that both give the
same linearization along every variation.

## Main definitions

* `Floer.ThickenedTrajectory.movingCylinderOperator x w u e ℓ i z`: the thickened operator on the
  cylinder `i` at the point of coordinates `z` with the moving terms, read on the cylinder as
  `ThickeningDatum.cylinderPerturbation` reads the pullback (zero off the segment of each datum):
  the instance of `Floer.TrajectoryDomain.cylinderOperatorOfTerms` for these terms.

## Main results

* `Floer.ThickenedTrajectory.Variation.sectionLinearization_movingCylinderOperator`: along a
  variation `v`, the linearization at `τ = 0` (`TauCeti.sectionLinearization`, on the unit
  tangent vector of `ℝ`) of `τ ↦ x.movingCylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z`
  along `τ ↦ v.u τ (cylinderPoint i z)` is `x.cylinderLinearization w v i z`.

## Proof

Both operators are instances of `TrajectoryDomain.cylinderOperatorOfTerms`, so the Floer
operators cancel in their difference (`cylinderOperatorOfTerms_sub`): it is the sum `D τ`,
over the data, of the moving term minus the regular term, applied to `(1, 0)`, plus the structure
of the flow line at `τ` applied to `D τ (0, 1)`. Off the segment of a datum both of its terms
vanish; on a cylinder of the segment the regular term is the frozen term plus the mark term
(`regCylinderTerm_of_mem`), and the moving term minus these, read in the trivialization at the
point `γ 0` of `M`, where `γ τ` is the value of `v.u τ` at the point, vanishes at `τ = 0` and has
derivative zero there (`Variation.hasDerivAt_movingPullback_sub` at the point
`Complex.cylinderExp z` of the segment, with the linear map `OnePoint.cylinderExpDeriv z`).
The structure read in tangent coordinates is continuous in `τ`
(`Variation.continuousAt_inCoordinates_toEndomorphism_J_flowLine`). So the reading of the
difference has derivative zero
(`SymplecticGeometry.hasDerivAt_trivializationAt_sum_apply_add_apply`, with these terms,
derivatives `0`, and the structure of the flow line at `γ τ` as `Φ τ`); then the two families
have the same linearization (`TauCeti.sectionLinearization_eq_of_hasMFDerivAt_sub`), whether or
not either one is differentiable.

The proof adapts `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_movingPullback_eq`, in
`SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.RegPerturbationDeriv`, from
a thickened stable map, whose structure is fixed, to the cylinders of a thickened trajectory, whose
structure moves with the flow lines. As for the spheres
(`Floer.ThickenedTrajectory.Variation.sectionDeriv_movingSphereOperator`), it compares the two
operators directly, through their difference, rather than adding up the derivatives of their
summands.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup TauCeti Filter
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
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The thickened Floer operator on a cylinder with the moving terms**, for a map `u` on the
punctured domain, vectors `e` of the obstruction spaces and flow lines `ℓ` of the cylinders:
`TrajectoryDomain.cylinderOperatorOfTerms` for the moving terms
(`ThickenedTrajectory.movingPullback`) for the target point `u (cylinderPoint i z)`, each read on
the cylinder (`TrajectoryDomain.segmentCylinderTerm`). It is
`ThickenedTrajectory.cylinderOperator` with the moving terms in place of the regular ones. -/
def movingCylinderOperator (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) : TangentSpace I (u (x.domain.cylinderPoint i z)) :=
  x.domain.cylinderOperatorOfTerms σ u ℓ i z fun α ↦
    x.domain.segmentCylinderTerm (x.start_lt_stop α)
      (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
        (u (x.domain.cylinderPoint i z))) i z

theorem movingCylinderOperator_def (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    x.movingCylinderOperator w u e ℓ i z = x.domain.cylinderOperatorOfTerms σ u ℓ i z fun α ↦
      x.domain.segmentCylinderTerm (x.start_lt_stop α)
        (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
          (u (x.domain.cylinderPoint i z))) i z :=
  (rfl)

namespace Variation

variable {x} (v : x.Variation)

/-- **The moving terms give the linearization on a cylinder.** Along a variation `v` of `x`, at
the point of coordinates `z` of the cylinder `i`, the linearization at `τ = 0`
(`TauCeti.sectionLinearization` along `τ ↦ v.u τ (cylinderPoint i z)`, on the unit tangent vector
of `ℝ`) of the thickened operator with the moving terms,
`τ ↦ x.movingCylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z`, is the linearization
`x.cylinderLinearization w v i z`, built with the regular terms. -/
theorem sectionLinearization_movingCylinderOperator (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    sectionLinearization 𝓘(ℝ) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
        (fun τ ↦ x.movingCylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z) 0 (1 : ℝ) =
      x.cylinderLinearization w v i z := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγ : ContinuousAt γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).continuous.continuousAt
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  -- The moving term of each datum minus its regular term: read in the trivialization at `γ 0`,
  -- it vanishes at `0` with derivative zero.
  set t : A → ∀ τ, (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (γ τ) := fun α τ ↦
    x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦ x.movingPullback w α (v.e τ α)
        (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z' (γ τ)) i z -
      x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z
  have ht (α : A) : HasDerivAt (fun τ ↦ T (γ τ) ∘L LinearMap.toContinuousLinearMap (t α τ)) 0 0 ∧
      T (γ 0) ∘L LinearMap.toContinuousLinearMap (t α 0) = 0 := by
    by_cases hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)
    · -- `OnePoint.cylinderExpDeriv z` lands in the tangent space of `OnePoint ℂ` at the point,
      -- which is `ℂ`; the `show` gives it the type that the shared lemma asks for.
      obtain ⟨hd, h0⟩ := v.hasDerivAt_movingPullback_sub w α
        ((v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp))
        ⟨(⟨x.domain.cylinders i, hi⟩ : x.domain.segmentSet (x.start α) (x.stop α)),
          ((Complex.cylinderExp (z.1, (z.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
        (show (ℝ × ℝ) →L[ℝ] ℂ from OnePoint.cylinderExpDeriv z)
      simp only [t, TrajectoryDomain.segmentCylinderTerm_of_mem _ hi,
        regCylinderTerm_of_mem (hi := hi), ThickeningDatum.cylinderPerturbation_def]
      -- Composing each term with the differential of the coordinates is composing their
      -- difference: both sides apply `T (γ τ)` to the same vector. `simp` does not see through
      -- the tangent spaces, so `rfl` unfolds the difference, sum and composite of linear maps.
      exact ⟨hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
          ContinuousLinearMap.ext fun _ ↦ rfl),
        (ContinuousLinearMap.ext fun _ ↦ rfl).trans h0⟩
    · simp only [t, TrajectoryDomain.segmentCylinderTerm_of_notMem _ hi,
        regCylinderTerm_of_notMem (hi := hi), sub_zero]
      -- `LinearMap.toContinuousLinearMap 0` is `0`, which `simp` does not see through the
      -- tangent spaces.
      refine ⟨(hasDerivAt_const (0 : ℝ) (0 : (ℝ × ℝ) →L[ℝ] E)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ ?_), ?_⟩ <;>
      exact ContinuousLinearMap.ext fun _ ↦
        (ContinuousLinearMap.comp_apply _ _ _).trans (map_zero _)
  -- With the structure of the flow line at `γ τ` as `Φ τ`, the shared lemma gives the reading of
  -- the difference of the two operators derivative zero.
  have h := hasDerivAt_trivializationAt_sum_apply_add_apply hγ
    (fun τ ↦ (σ.J ((v.flowLine τ i).curve z.1)).toEndomorphism (γ τ))
    (v.continuousAt_inCoordinates_toEndomorphism_J_flowLine i z 0) t (fun _ ↦ 0)
    (fun α ↦ (ht α).1) (fun α ↦ (ht α).2)
  have h0 := (h.congr_deriv (show _ = (0 : E) by
    rw [Finset.sum_const_zero, zero_apply, zero_apply, map_zero, add_zero]
    -- The zero of the tangent space at `γ 0` is that of `E`, its model fibre, by definition.
    rfl)).hasFDerivAt
  rw [ContinuousLinearMap.toSpanSingleton_zero] at h0
  rw [cylinderLinearization_def, sectionLinearization_eq_of_hasMFDerivAt_sub (I := 𝓘(ℝ)) (F := E)
    (s' := fun τ ↦ x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z) hγ]
  refine hasMFDerivAt_iff_hasFDerivAt.2 (h0.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_))
  -- The Floer operators cancel (`cylinderOperatorOfTerms_sub`).
  dsimp only
  rw [movingCylinderOperator_def, cylinderOperator_def,
    TrajectoryDomain.cylinderOperatorOfTerms_sub]

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
