/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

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
  `ThickeningDatum.cylinderPerturbation` reads the pullback (zero off the segment of each datum).

## Main results

* `Floer.ThickenedTrajectory.Variation.sectionLinearization_movingCylinderOperator`: along a
  variation `v`, the linearization at `τ = 0` (`TauCeti.sectionLinearization`, on the unit
  tangent vector of `ℝ`) of `τ ↦ x.movingCylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z`
  along `τ ↦ v.u τ (cylinderPoint i z)` is `x.cylinderLinearization w v i z`.

## Proof

The Floer operators are the same in both families, so the two families differ by the sum `D τ`,
over the data, of the moving term minus the regular term, applied to `(1, 0)`, plus the structure
of the flow line at `τ` applied to `D τ (0, 1)`. Off the segment of a datum both of its terms
vanish; on a cylinder of the segment the regular term is the frozen term plus the mark term
(`regCylinderTerm_of_mem`), and the moving term minus these, read in the trivialization at the
point `γ 0` of `M`, where `γ τ` is the value of `v.u τ` at the point, vanishes at `τ = 0` and has
derivative zero there (`Variation.movingPullback_zero_eq`, `Variation.hasDerivAt_movingPullback_sub`
at the point `Complex.cylinderExp z` of the segment, composed with `OnePoint.cylinderExpDeriv z`).
The structure read in tangent coordinates is continuous in `τ`
(`Variation.continuousAt_inCoordinates_toEndomorphism_J_flowLine`). So the reading of the
difference is a family of linear maps, continuous at `0`, applied to a family that vanishes at `0`
with derivative zero, and has derivative zero (`HasFDerivWithinAt.clm_apply_of_eq_zero`); then the
two families have the same linearization (`TauCeti.sectionLinearization_eq_of_hasMFDerivAt_sub`),
whether or not either one is differentiable.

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

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ γx γy β h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ γx γy β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The thickened Floer operator on a cylinder with the moving terms**, for a map `u` on the
punctured domain, vectors `e` of the obstruction spaces and flow lines `ℓ` of the cylinders: at
the point of coordinates `z` of the cylinder `i`, the Floer operator of `u` for the structure and
the Hamiltonian of the flow line `ℓ i`, plus the sum of the moving terms
(`ThickenedTrajectory.movingPullback`) for the target point `u (cylinderPoint i z)`, each read on
the cylinder (`TrajectoryDomain.segmentCylinderTerm`), on `∂ₛ`, and the structure applied to
their sum on `∂ₜ`. It is `ThickenedTrajectory.cylinderOperator` with the moving terms in place of
the regular ones. -/
def movingCylinderOperator (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) : TangentSpace I (u (x.domain.cylinderPoint i z)) :=
  ω.floerOperator (fun z y ↦ (σ.J ((ℓ i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (ℓ i)) (fun z ↦ u (x.domain.cylinderPoint i z)) z +
    ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α)
        (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
          (u (x.domain.cylinderPoint i z))) i z) (1, 0) +
      (σ.J ((ℓ i).curve z.1)).toEndomorphism (u (x.domain.cylinderPoint i z))
        ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α)
          (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
            (u (x.domain.cylinderPoint i z))) i z) (0, 1)))

theorem movingCylinderOperator_def (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    x.movingCylinderOperator w u e ℓ i z =
      ω.floerOperator (fun z y ↦ (σ.J ((ℓ i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (ℓ i)) (fun z ↦ u (x.domain.cylinderPoint i z)) z +
        ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α)
            (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
              (u (x.domain.cylinderPoint i z))) i z) (1, 0) +
          (σ.J ((ℓ i).curve z.1)).toEndomorphism (u (x.domain.cylinderPoint i z))
            ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α)
              (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
                (u (x.domain.cylinderPoint i z))) i z) (0, 1))) :=
  (rfl)

namespace Variation

variable {x} (v : x.Variation)

/-- On the cylinder `i`, the moving term of a datum `α` minus its regular term, along a
variation, at the point of coordinates `z` and for the target point
`γ τ = v.u τ (cylinderPoint i z)`, read in the trivialization of the tangent bundle of `M` at
`γ 0`, vanishes at `τ = 0` and has derivative zero there. -/
private theorem hasDerivAt_segmentCylinderTerm_sub (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)
    (α : A) :
    HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I)
          (v.u 0 (x.domain.cylinderPoint i z))).continuousLinearMapAt
          ℝ (v.u τ (x.domain.cylinderPoint i z)) ∘L
        LinearMap.toContinuousLinearMap
          (x.domain.segmentCylinderTerm (x.start_lt_stop α)
              (fun z' ↦ x.movingPullback w α (v.e τ α) (v.u τ)
                (x.domain.simplexCoord (v.flowLine τ)) z' (v.u τ (x.domain.cylinderPoint i z)))
              i z -
            x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z) :
        (ℝ × ℝ) →L[ℝ] E)) 0 0 ∧
    ((trivializationAt E (TangentSpace I)
          (v.u 0 (x.domain.cylinderPoint i z))).continuousLinearMapAt
          ℝ (v.u 0 (x.domain.cylinderPoint i z)) ∘L
        LinearMap.toContinuousLinearMap
          (x.domain.segmentCylinderTerm (x.start_lt_stop α)
              (fun z' ↦ x.movingPullback w α (v.e 0 α) (v.u 0)
                (x.domain.simplexCoord (v.flowLine 0)) z' (v.u 0 (x.domain.cylinderPoint i z)))
              i z -
            x.regCylinderTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) i z) :
        (ℝ × ℝ) →L[ℝ] E) = 0 := by
  by_cases hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · set C := OnePoint.cylinderExpDeriv z
    -- `C` lands in the tangent space of `OnePoint ℂ` at the point, which is `ℂ`; the `show`
    -- gives it the type that the composition with the maps `ℂ →L[ℝ] E` asks for.
    have hd := (v.hasDerivAt_movingPullback_sub w α
      ((v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp))
      ⟨(⟨x.domain.cylinders i, hi⟩ : x.domain.segmentSet (x.start α) (x.stop α)),
        ((Complex.cylinderExp (z.1, (z.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩).clm_comp
      (hasDerivAt_const (0 : ℝ) (show (ℝ × ℝ) →L[ℝ] ℂ from C))
    simp only [TrajectoryDomain.segmentCylinderTerm_of_mem _ hi, regCylinderTerm_of_mem (hi := hi),
      ThickeningDatum.cylinderPerturbation_def]
    have hd' := hd.congr_deriv (by
      simp only [ContinuousLinearMap.comp_zero, add_zero]
      exact ContinuousLinearMap.zero_comp _)
    refine ⟨hd'.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_), ?_⟩
    · refine ContinuousLinearMap.ext fun u ↦ ?_
      -- `LinearMap.toContinuousLinearMap L u` is `L u`, which `simp` does not see through the
      -- tangent spaces.
      exact (ContinuousLinearMap.comp_apply _ _ _).trans
        ((map_sub _ _ _).trans (congrArg₂ (· - ·) rfl (map_add _ _ _)))
    · have h0 := v.movingPullback_zero_eq w α (v.e 0 α)
        ⟨(⟨x.domain.cylinders i, hi⟩ : x.domain.segmentSet (x.start α) (x.stop α)),
          ((Complex.cylinderExp (z.1, (z.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
        (v.u 0 (x.domain.cylinderPoint i z))
      refine ContinuousLinearMap.ext fun u ↦ ?_
      -- As above, `LinearMap.toContinuousLinearMap L u` is `L u`.
      exact (ContinuousLinearMap.comp_apply _ _ _).trans
        ((congrArg _ (sub_eq_zero.2 (congrArg (fun L ↦ L (C u)) h0))).trans (map_zero _))
  · simp only [TrajectoryDomain.segmentCylinderTerm_of_notMem _ hi,
      regCylinderTerm_of_notMem (hi := hi), sub_zero]
    -- As above, `LinearMap.toContinuousLinearMap 0` is `0`.
    refine ⟨(hasDerivAt_const (0 : ℝ) (0 : (ℝ × ℝ) →L[ℝ] E)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ?_), ?_⟩ <;>
    exact ContinuousLinearMap.ext fun _ ↦ (ContinuousLinearMap.comp_apply _ _ _).trans (map_zero _)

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
  -- The structure of the flow line at `γ τ`, read in the tangent coordinates at `γ 0`.
  set Jc : ℝ → E →L[ℝ] E := fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
    (TangentSpace I) (γ 0) (γ τ) (γ 0) (γ τ)
    ((σ.J ((v.flowLine τ i).curve z.1)).toEndomorphism (γ τ))
  have hJc : ContinuousAt Jc 0 := v.continuousAt_inCoordinates_toEndomorphism_J_flowLine i z 0
  -- The sum over the data of the moving terms minus the regular terms, read in the
  -- trivialization at `γ 0`: it vanishes at `0` with derivative zero.
  set D : ℝ → (ℝ × ℝ) →L[ℝ] E := fun τ ↦ ∑ α : A, T (γ τ) ∘L LinearMap.toContinuousLinearMap
    (x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦ x.movingPullback w α (v.e τ α)
        (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z' (γ τ)) i z -
      x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z)
  have hD : HasDerivAt D 0 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      fun α _ ↦ (v.hasDerivAt_segmentCylinderTerm_sub w i z α).1
    rwa [Finset.sum_const_zero] at h
  have hD0 : D 0 = 0 :=
    Finset.sum_eq_zero fun α _ ↦ (v.hasDerivAt_segmentCylinderTerm_sub w i z α).2
  have hD' (r : ℝ × ℝ) : HasDerivAt (fun τ ↦ D τ r) 0 0 := by
    simpa using hD.clm_apply (hasDerivAt_const (0 : ℝ) r)
  have hJD : HasDerivAt (fun τ ↦ Jc τ (D τ (0, 1))) 0 0 := by
    have h := hasFDerivWithinAt_univ.1
      ((hD' (0, 1)).hasFDerivAt.hasFDerivWithinAt.clm_apply_of_eq_zero hJc.continuousWithinAt
        (by simp [hD0]))
    simpa using h.hasDerivAt
  have h1 : HasFDerivAt (fun τ ↦ D τ (1, 0) + Jc τ (D τ (0, 1))) (0 : ℝ →L[ℝ] E) 0 := by
    simpa using ((hD' (1, 0)).fun_add hJD).hasFDerivAt
  rw [cylinderLinearization_def, sectionLinearization_eq_of_hasMFDerivAt_sub (I := 𝓘(ℝ)) (F := E)
    (s' := fun τ ↦ x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z) hγ]
  refine hasMFDerivAt_iff_hasFDerivAt.2 (h1.congr_of_eventuallyEq ?_)
  filter_upwards [hγ.eventually (FiberBundle.eventually_mem_baseSet_trivializationAt E
    (TangentSpace I) (γ 0))] with τ hτ
  set e := trivializationAt E (TangentSpace I) (γ 0)
  -- The reading in the trivialization is `T (γ τ)`.
  have hT (Y : TangentSpace I (γ τ)) : (e ⟨γ τ, Y⟩).2 = T (γ τ) Y :=
    congrFun (e.coe_continuousLinearEquivAt_eq hτ) Y
  -- The trivialization carries the structure at `γ τ` to `Jc τ`.
  have hJ (Y : TangentSpace I (γ τ)) :
      Jc τ (T (γ τ) Y) = T (γ τ) ((σ.J ((v.flowLine τ i).curve z.1)).toEndomorphism (γ τ) Y) := by
    rw [← hT, ← hT]
    exact ContinuousLinearMap.inCoordinates_apply_trivializationAt hτ hτ _ Y
  -- The Floer operators cancel.
  have hlin (F₀ : TangentSpace I (γ τ)) (S R : A → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (γ τ))
      (Jm : TangentSpace I (γ τ) →L[ℝ] TangentSpace I (γ τ)) :
      T (γ τ) ((F₀ + ((∑ α, S α) (1, 0) + Jm ((∑ α, S α) (0, 1)))) -
        (F₀ + ((∑ α, R α) (1, 0) + Jm ((∑ α, R α) (0, 1))))) =
          ∑ α, T (γ τ) ((S α - R α) (1, 0)) + T (γ τ) (Jm (∑ α, (S α - R α) (0, 1))) := by
    simp only [LinearMap.sum_apply, LinearMap.sub_apply, Finset.sum_sub_distrib, map_sub, map_add,
      map_sum]
    abel
  rw [hT, movingCylinderOperator_def, cylinderOperator_def, hlin]
  simp only [D, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ← map_sum, hJ]
  -- The two sides differ only by the local definition `γ τ = v.u τ (cylinderPoint i z)`.
  rfl

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
