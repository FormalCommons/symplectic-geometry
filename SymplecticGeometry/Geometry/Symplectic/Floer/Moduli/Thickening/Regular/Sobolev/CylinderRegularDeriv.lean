/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Operator
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderMarkDeriv

/-!
# Differentiability of the cylinder operator with the regular terms at a frozen structure

Let `v` be a variation of a thickened Floer trajectory `x`, `i` a cylinder of its domain, `z` a
point of it and `γ τ = v.u τ (x.domain.cylinderPoint i z)`. Keep the structure and the
Hamiltonian of the flow line `x.flowLine i`, and consider the operator
`TrajectoryDomain.cylinderOperatorOfTerms` of the map `v.u τ`, for the flow lines of `x`, with the
regular terms `Floer.ThickenedTrajectory.regCylinderTerm` of the vectors `v.e τ α`, for the map
`v.u τ` and the simplex coordinate of the flow lines `v.flowLine τ`. This file shows that its
reading in the trivialization of the tangent bundle of `M` at `γ 0` is differentiable at `τ = 0`.
This is what `Floer.ThickenedTrajectory.Variation.cylinderLinearization_eq_sectionLinearization_add`
needs of the frozen family. It is the counterpart on the cylinders of
`Sobolev/SphereRegularDeriv.lean` ([Pardon2016], §10 and Appendix C).

## Main results

* `Variation.differentiableAt_trivializationAt_cylinderOperatorOfTerms_regCylinderTerm`:
  the reading of this family in the trivialization at `γ 0` is differentiable at `0`.

## Proof

Each regular term is the perturbation term of its datum plus the mark term read on the cylinder
(`ThickenedTrajectory.regCylinderTerm_def`). So at each `τ` the operator is the operator with the
perturbation terms, whose reading is differentiable at `0` by
`Variation.differentiableAt_trivializationAt_cylinderOperatorOfTerms_cylinderPerturbation`
(`Sobolev/CylinderFrozenDeriv.lean`), plus the mark terms, whose reading has a derivative at `0`
by `Floer.ThickenedTrajectory.Variation.hasDerivAt_trivializationAt_cylinderMarkTerms`. Inside the
base set of the trivialization its reading is linear, so the reading of the sum is the sum of the
readings near `0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti Filter Bundle
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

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

namespace ThickenedTrajectory.Variation

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} (v : x.Variation)
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **Differentiability of the cylinder operator with the regular terms at a frozen structure.**
Let `v` be a variation of `x`, `i` a cylinder of its domain, `z` a point of it and
`γ τ = v.u τ (x.domain.cylinderPoint i z)`. The fibre coordinate, in the trivialization of the
tangent bundle of `M` at `γ 0`, of the operator
`x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z` of the regular terms
(`ThickenedTrajectory.regCylinderTerm`) of the vectors `v.e τ α` for the map `v.u τ` and the
simplex coordinate of `v.flowLine τ` is differentiable at `τ = 0`. The structure and the
Hamiltonian are those of the flow line `x.flowLine i`, for every `τ`. -/
theorem differentiableAt_trivializationAt_cylinderOperatorOfTerms_regCylinderTerm
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (fun τ ↦ (trivializationAt E (TangentSpace I)
      (v.u 0 (x.domain.cylinderPoint i z)) ⟨v.u τ (x.domain.cylinderPoint i z),
        x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
          x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
            i z⟩).2) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  set e := trivializationAt E (TangentSpace I) (γ 0)
  have hx : γ 0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hγ : ContinuousAt γ 0 := (v.contMDiff_u_apply _).continuous.continuousAt
  -- The operator with the perturbation terms, plus the mark terms.
  refine ((v.differentiableAt_trivializationAt_cylinderOperatorOfTerms_cylinderPerturbation
    i z).add (v.hasDerivAt_trivializationAt_cylinderMarkTerms w i z).differentiableAt
    ).congr_of_eventuallyEq ?_
  filter_upwards [hγ.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with τ hτ
  have hτ' : γ τ ∈ e.baseSet := hτ
  -- Inside the base set, the fibre coordinate is the linear reading at `γ τ`.
  rw [Pi.add_apply, ← e.continuousLinearMapAt_apply_of_mem ℝ hτ',
    ← e.continuousLinearMapAt_apply_of_mem ℝ hτ', ← e.continuousLinearMapAt_apply_of_mem ℝ hτ',
    ← map_add]
  congr 1
  simp only [TrajectoryDomain.cylinderOperatorOfTerms_def, regCylinderTerm_def,
    Finset.sum_add_distrib, LinearMap.add_apply, map_add]
  abel

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
