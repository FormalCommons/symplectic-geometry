/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The derivative of the mark terms on a cylinder along a variation

On the cylinder `i` of a thickened Floer trajectory `x`, at the point of coordinates `z`, the
regular terms of the data are the frozen terms plus the mark terms
`Floer.ThickenedTrajectory.markTerm`, read on the cylinder
(`Floer.TrajectoryDomain.segmentCylinderTerm`). In the thickened operator the sum `T` of these
terms enters as `T (1, 0) + J (T (0, 1))`, with `J` the structure of the flow line of the cylinder
at `z.1`. Along a variation `v` of `x`, this file computes the derivative at `τ = 0` of this
expression for the mark terms of the vectors `v.e τ α`, for the map `v.u τ`, at the target point
`γ τ = v.u τ (cylinderPoint i z)`, with the structure frozen at that of `x.flowLine i`: it is the
same expression for the mark terms of the vectors `x.e α` in the direction of the velocity of the
motion of the extra marks (`Floer.ThickenedTrajectory.Variation.hasMFDerivAt_markDirection`), the
mark term in a direction `Floer.ThickenedTrajectory.markTermIn`. This is the piece of the
comparison of the cylinder linearization with Tau Ceti's covariant Floer linearization that the
motion of the marks gives ([Pardon2016], §10 and Appendix C). It is the counterpart on the
cylinders of `Sobolev/SphereMarkDeriv.lean`.

## Main results

* `SymplecticGeometry.hasDerivAt_trivializationAt_sum_apply_add_apply`: for a curve `γ` in `M`
  and a field `Φ τ` of endomorphisms of the tangent spaces along it, continuous at `0` in
  tangent coordinates, the fibre coordinate in the trivialization at `γ 0` of
  `t τ (1, 0) + Φ τ (t τ (0, 1))`, for a finite sum `t τ` of terms whose readings vanish at `0`,
  has at `0` the derivative given by the derivatives of these readings and `Φ 0`.
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_trivializationAt_cylinderMarkTerms`: the fibre
  coordinate of the family in the trivialization of the tangent bundle of `M` at `γ 0` has at `0`
  the derivative described above, read at `γ 0`; in particular it is differentiable at `0`, which
  `TauCeti.sectionLinearization_add` asks for to split the linearization of a sum.
* `Floer.ThickenedTrajectory.Variation.sectionLinearization_cylinderMarkTerms`: the linearization
  `TauCeti.sectionLinearization` of the family along `γ`, on the unit tangent vector of `ℝ` at
  `0`, is that expression read at `x.u`.

## Proof

For the first result, the trivialization carries `Φ τ` to its expression in tangent coordinates
(`ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt`), which is continuous at
`0` and applied to a sum of readings that vanishes at `0`, so the motion of `Φ` does not enter
(`HasFDerivWithinAt.clm_apply_of_eq_zero`).

The family of mark terms vanishes at `τ = 0`, since the marks do not move at `x`
(`markTerm_self`), so its derivative needs no connection. Read in the trivialization at `γ 0`,
the mark terms of a datum on a cylinder of its segment are the mark terms at the point
`Complex.cylinderExp z` of the segment, composed with `OnePoint.cylinderExpDeriv z`, and their
derivative is that of `Floer.ThickenedTrajectory.Variation.hasDerivAt_markTerm_e`; off the
segment they vanish. The structure read in tangent coordinates at `γ 0` is continuous in `τ`
(`Floer.JHSimplex.continuousAt_inCoordinates_toEndomorphism_J`), so the first result applies with
`Φ τ` that structure at `γ τ`. This follows the proofs of
`Floer.ThickenedTrajectory.Variation.sectionLinearization_movingCylinderOperator` and of
`Floer.ThickenedTrajectory.Variation.hasDerivAt_sectionInChart_sphereMarkTerms`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup TauCeti Filter
open scoped Manifold Topology

namespace SymplecticGeometry

section Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I 1 M]

/-- **The derivative of a cylinder expression, read in a trivialization.** Let `γ` be a curve in
`M` continuous at `0`, `Φ τ` an endomorphism of the tangent space at `γ τ` whose expression in the
tangent coordinates at `γ 0` is continuous at `0`, and `t i τ` finitely many linear maps from
`ℝ × ℝ` to the tangent space at `γ τ`. Suppose that each `t i τ`, read in the trivialization of the
tangent bundle at `γ 0`, vanishes at `τ = 0` and has there the derivative `S i`. Then the fibre
coordinate in that trivialization of `t τ (1, 0) + Φ τ (t τ (0, 1))`, with `t τ = ∑ i, t i τ`, has
at `0` the derivative `S (1, 0) + Φ 0 (S (0, 1))`, with `S = ∑ i, S i`: since the terms vanish at
`0`, the motion of `Φ` does not enter. -/
theorem hasDerivAt_trivializationAt_sum_apply_add_apply {ι : Type*} [Fintype ι] {γ : ℝ → M}
    (hγ : ContinuousAt γ 0) (Φ : ∀ τ, TangentSpace I (γ τ) →L[ℝ] TangentSpace I (γ τ))
    (hΦ : ContinuousAt (fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
      (TangentSpace I) (γ 0) (γ τ) (γ 0) (γ τ) (Φ τ)) 0)
    (t : ι → ∀ τ, (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (γ τ))
    (S : ι → (ℝ × ℝ) →L[ℝ] TangentSpace I (γ 0))
    (ht : ∀ i, HasDerivAt (fun τ ↦
      (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
        LinearMap.toContinuousLinearMap (t i τ)) (S i) 0)
    (ht0 : ∀ i, (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) ∘L
        LinearMap.toContinuousLinearMap (t i 0) = 0) :
    HasDerivAt (fun τ ↦ (trivializationAt E (TangentSpace I) (γ 0)
        ⟨γ τ, (∑ i, t i τ) (1, 0) + Φ τ ((∑ i, t i τ) (0, 1))⟩).2)
      ((∑ i, S i) (1, 0) + Φ 0 ((∑ i, S i) (0, 1)) : E) 0 := by
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  set Φc : ℝ → E →L[ℝ] E := fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
    (TangentSpace I) (γ 0) (γ τ) (γ 0) (γ τ) (Φ τ)
  -- On the base set, the fibre coordinate is the reading `T`.
  have hT {τ : ℝ} (hτ : γ τ ∈ (trivializationAt E (TangentSpace I) (γ 0)).baseSet)
      (Y : TangentSpace I (γ τ)) : (trivializationAt E (TangentSpace I) (γ 0) ⟨γ τ, Y⟩).2 =
        T (γ τ) Y :=
    ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt_apply_of_mem ℝ hτ Y).symm
  -- The sum of the terms read in the trivialization at `γ 0`.
  set D : ℝ → (ℝ × ℝ) →L[ℝ] E := fun τ ↦ ∑ i, T (γ τ) ∘L LinearMap.toContinuousLinearMap (t i τ)
  have hD : HasDerivAt D (∑ i, S i) 0 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ht i
  have hD0 : D 0 = 0 := Finset.sum_eq_zero fun i _ ↦ ht0 i
  have hD' (r : ℝ × ℝ) : HasDerivAt (fun τ ↦ D τ r) ((∑ i, S i) r) 0 := by
    have h := hD.clm_apply (hasDerivAt_const (0 : ℝ) r)
    rwa [map_zero, add_zero] at h
  have hΦD : HasDerivAt (fun τ ↦ Φc τ (D τ (0, 1))) (Φc 0 ((∑ i, S i) (0, 1))) 0 := by
    have h := hasFDerivWithinAt_univ.1
      ((hD' (0, 1)).hasFDerivAt.hasFDerivWithinAt.clm_apply_of_eq_zero hΦ.continuousWithinAt
        (by simp [hD0]))
    exact h.hasDerivAt.congr_deriv (congrArg (Φc 0)
      ((ContinuousLinearMap.toSpanSingleton_apply ℝ _ 1).trans (one_smul ℝ _)))
  -- The sum of the readings is the reading of the sum.
  have hsum (τ : ℝ) (r : ℝ × ℝ) : D τ r = T (γ τ) ((∑ i, t i τ) r) := by
    simp only [D, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, map_sum]
  refine (((hD' (1, 0)).add hΦD).congr_deriv ?_).congr_of_eventuallyEq ?_
  · -- At `γ 0`, the trivialization at `γ 0` is the identity.
    have he : γ 0 ∈ (trivializationAt E (TangentSpace I) (γ 0)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' (γ 0)
    have hT0 (Y : TangentSpace I (γ 0)) : T (γ 0) Y = Y :=
      Manifold.continuousLinearMapAt_trivializationAt_self (γ 0) Y
    have h := ContinuousLinearMap.inCoordinates_apply_trivializationAt (F₁ := E)
      (E₁ := TangentSpace I) (F₂ := E) (E₂ := TangentSpace I) he he (Φ 0) ((∑ i, S i) (0, 1))
    rw [hT he, hT he, hT0, hT0] at h
    exact congrArg _ h
  · filter_upwards [ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt
      (F₁ := E) (F₂ := E) hγ hγ Φ (fun τ ↦ (∑ i, t i τ) (0, 1)),
      hγ.eventually (FiberBundle.eventually_mem_baseSet_trivializationAt E (TangentSpace I)
        (γ 0))] with τ hΦτ hτ
    rw [hT hτ, hT hτ] at hΦτ
    simp only [Pi.add_apply, hsum]
    rw [hT hτ, map_add]
    exact congrArg _ hΦτ.symm

end Trivialization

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

variable (v : x.Variation) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)

/-- **The derivative of the mark terms on a cylinder, read in a trivialization.** Let `v` be a
variation of `x`, `i` a cylinder of its domain and `z` a point of it, `γ τ` the value of `v.u τ` at
that point, and `J` the structure of the flow line `x.flowLine i` at `z.1`. Let `T τ` be the sum
over the data `α` of the mark terms of `v.e τ α` along `v`, read on the cylinder, for the target
point `γ τ`. Then the fibre coordinate, in the trivialization of the tangent bundle of `M` at
`γ 0`, of `T τ (1, 0) + J (T τ (0, 1))` has at `τ = 0` the derivative `Ṫ (1, 0) + J (Ṫ (0, 1))`
at `γ 0`, where `Ṫ` is the sum over `α` of the mark terms of `x.e α`, read on the cylinder, in the
direction of the velocity at `0` of the motion of the extra marks of `α`. -/
theorem hasDerivAt_trivializationAt_cylinderMarkTerms :
    HasDerivAt (fun τ ↦ (trivializationAt E (TangentSpace I) (v.u 0 (x.domain.cylinderPoint i z))
        ⟨v.u τ (x.domain.cylinderPoint i z),
          (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
              (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (1, 0) +
          (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
            ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
              (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
                (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (0, 1))⟩).2)
      ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (v.u 0 (x.domain.cylinderPoint i z))
            (ContinuousLinearMap.pi (fun j ↦ x.markDirectionL α j ∘L
              fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1)).toLinearMap) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u 0 (x.domain.cylinderPoint i z))
          ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTermIn w α (x.e α) z' (v.u 0 (x.domain.cylinderPoint i z))
              (ContinuousLinearMap.pi (fun j ↦ x.markDirectionL α j ∘L
                fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1)).toLinearMap) i z)
            (0, 1)) : E) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp)
  set e := trivializationAt E (TangentSpace I) (γ 0)
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E := fun q ↦ e.continuousLinearMapAt ℝ q
  set J := σ.J ((x.flowLine i).curve z.1)
  -- The structure at `γ τ`, read in the tangent coordinates at `γ 0`, is continuous at `0`.
  have hJc : ContinuousAt (fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
      (TangentSpace I) (γ 0) (γ τ) (γ 0) (γ τ) (J.toEndomorphism (γ τ))) 0 :=
    σ.continuousAt_inCoordinates_toEndomorphism_J (γ := γ) continuousAt_const hγ.continuousAt
  -- The velocity of the motion of the marks of each datum.
  set m' : ∀ α : A, Fin α.val.2.r → ℂ := fun α ↦ ContinuousLinearMap.pi (fun j ↦
    x.markDirectionL α j ∘L fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1
  -- The mark terms of each datum read on the cylinder, in the trivialization at `γ 0`: they
  -- vanish at `0`, with the derivative given by the mark terms at `γ 0` in the direction
  -- `m' α`.
  set Dα : A → ℝ → (ℝ × ℝ) →L[ℝ] E := fun α τ ↦ T (γ τ) ∘L LinearMap.toContinuousLinearMap
    (x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦ (x.markTerm w α (v.e τ α)
      (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z' (γ τ)).toLinearMap) i z)
  set D'α : A → (ℝ × ℝ) →L[ℝ] TangentSpace I (γ 0) := fun α ↦ LinearMap.toContinuousLinearMap
    (x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
      (x.markTermIn w α (x.e α) z' (γ 0) (m' α)).toLinearMap) i z)
  have hDα (α : A) : HasDerivAt (Dα α) (D'α α) 0 ∧ Dα α 0 = 0 := by
    by_cases hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)
    · obtain ⟨hd, h0⟩ := v.hasDerivAt_markTerm_e w α hγ
        ⟨(⟨x.domain.cylinders i, hi⟩ : x.domain.segmentSet (x.start α) (x.stop α)),
          ((Complex.cylinderExp (z.1, (z.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
      -- `OnePoint.cylinderExpDeriv z` lands in the tangent space of `OnePoint ℂ` at the point,
      -- which is `ℂ`; the `show` gives it the type that the composition asks for.
      have hd' := hd.clm_comp (hasDerivAt_const (0 : ℝ)
        (show (ℝ × ℝ) →L[ℝ] ℂ from OnePoint.cylinderExpDeriv z))
      simp only [Dα, D'α, TrajectoryDomain.segmentCylinderTerm_of_mem _ hi]
      refine ⟨(hd'.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_), ?_⟩
      · refine ContinuousLinearMap.ext fun Y ↦ ?_
        simp only [ContinuousLinearMap.comp_zero, add_zero]
        -- The composite of continuous linear maps applied to `Y` is that of the linear maps,
        -- which `simp` does not see through the tangent spaces.
        rfl
      · refine ContinuousLinearMap.ext fun Y ↦ ?_
        -- The composite of continuous linear maps applied to `Y` is that of the linear maps,
        -- which `simp` does not see through the tangent spaces.
        rfl
      · refine ContinuousLinearMap.ext fun Y ↦ ?_
        exact congrArg (fun L : ℂ →L[ℝ] E ↦ L (OnePoint.cylinderExpDeriv z Y)) h0
    · simp only [Dα, D'α, TrajectoryDomain.segmentCylinderTerm_of_notMem _ hi]
      -- `LinearMap.toContinuousLinearMap 0` is `0`, which `simp` does not see through the
      -- tangent spaces.
      have h0 : ∀ τ, T (γ τ) ∘L LinearMap.toContinuousLinearMap
          (0 : (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (γ τ)) = 0 := fun τ ↦
        ContinuousLinearMap.ext fun _ ↦ (ContinuousLinearMap.comp_apply _ _ _).trans (map_zero _)
      exact ⟨((hasDerivAt_const (0 : ℝ) (0 : (ℝ × ℝ) →L[ℝ] E)).congr_of_eventuallyEq
        (Eventually.of_forall h0)).congr_deriv (map_zero _).symm, h0 0⟩
  refine (hasDerivAt_trivializationAt_sum_apply_add_apply hγ.continuousAt
    (fun τ ↦ J.toEndomorphism (γ τ)) hJc _ D'α (fun α ↦ (hDα α).1)
    (fun α ↦ (hDα α).2)).congr_deriv ?_
  simp only [D'α, ← map_sum, LinearMap.coe_toContinuousLinearMap']
  -- The two sides differ only by the local definitions of `γ` and `m'`.
  rfl

/-- **The linearization of the mark terms on a cylinder.** Let `v` be a variation of `x`, `i` a
cylinder of its domain and `z` a point of it, and `J` the structure of the flow line `x.flowLine i`
at `z.1`. Let `T τ` be the sum over the data `α` of the mark terms of `v.e τ α` along `v`, read on
the cylinder, for the target point `v.u τ (cylinderPoint i z)`. Then the linearization at `τ = 0`
(`TauCeti.sectionLinearization` along `τ ↦ v.u τ (cylinderPoint i z)`, on the unit tangent vector
of `ℝ`) of `τ ↦ T τ (1, 0) + J (T τ (0, 1))` is `Ṫ (1, 0) + J (Ṫ (0, 1))` at the point of `x.u`,
where `Ṫ` is the sum over `α` of the mark terms of `x.e α`, read on the cylinder, in the direction
of the velocity at `0` of the motion of the extra marks of `α`. -/
theorem sectionLinearization_cylinderMarkTerms :
    sectionLinearization 𝓘(ℝ) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
        (fun τ ↦ (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
              (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (1, 0) +
          (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
            ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
              (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
                (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (0, 1))) 0 (1 : ℝ) =
      (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
            (ContinuousLinearMap.pi (fun j ↦ x.markDirectionL α j ∘L
              fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1)).toLinearMap) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
          ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
              (ContinuousLinearMap.pi (fun j ↦ x.markDirectionL α j ∘L
                fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1)).toLinearMap) i z)
            (0, 1)) := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγ : ContinuousAt γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).continuous.continuousAt
  set e := trivializationAt E (TangentSpace I) (γ 0)
  have he : γ 0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ 0)
  have hd := v.hasDerivAt_trivializationAt_cylinderMarkTerms w i z
  -- The marks do not move at `x`, so the family vanishes at `τ = 0`.
  have hm0 (α : A) z' (y : M) :
      x.markTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z' y = 0 := by
    rw [v.u_zero, v.flowLine_zero, markTerm_self]
  have h := snd_trivialization_sectionLinearization_apply hγ he
    hd.differentiableAt.mdifferentiableAt (by
      simp only [hm0, ContinuousLinearMap.toLinearMap_zero,
        TrajectoryDomain.segmentCylinderTerm_zero,
        Finset.sum_const_zero, LinearMap.zero_apply, map_zero, add_zero]) (1 : ℝ)
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv] at h
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ he,
    Manifold.continuousLinearMapAt_trivializationAt_self] at h
  rw [h]
  -- The value of `v.u 0` at the point is that of `x.u`; it also occurs in the types of the
  -- tangent spaces, so it is generalized before the substitution.
  have h0 : v.u 0 (x.domain.cylinderPoint i z) = x.u (x.domain.cylinderPoint i z) :=
    congrFun v.u_zero _
  generalize v.u 0 (x.domain.cylinderPoint i z) = y₀ at h0 ⊢
  subst h0
  -- The derivative of a function of `ℝ` on `1` is its derivative as a vector; the tangent spaces
  -- hide this from `simp`.
  exact (ContinuousLinearMap.toSpanSingleton_apply ℝ (_ : E) 1).trans (one_smul ℝ _)

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
