/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Operator
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFrozenDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereMarkDeriv

/-!
# Differentiability of the sphere operator with the regular terms at a frozen structure

On a sphere `a` of a thickened Floer trajectory `x`, keep the structure
`J_a = σ.J ((x.flowLine (x.domain.attachedIndex a)).curve s₀)` of the flow line of `x` at the
point of attachment of `a`. Along a variation `v` of `x`, consider the operator
`TrajectoryDomain.sphereOperatorOfTerms` of the map `v.u τ`, for the flow lines of `x`, with the
regular terms `Floer.ThickenedTrajectory.regSphereTerm` of the vectors `v.e τ α`, for the map
`v.u τ` and the simplex coordinate of the flow lines `v.flowLine τ`. This file shows that its
reading in a chart of `M` at the point is differentiable at `τ = 0`. It is the hypothesis `hd`,
for the family in which the structure is frozen, that
`StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp` asks for when it compares the
sphere linearization with that family ([Pardon2016], §10 and Appendix C).

## Main results

* `differentiableAt_sectionInChart_sphereOperatorOfTerms_regSphereTerm`, in the namespace
  `Floer.ThickenedTrajectory.Variation`:
  the chart reading of this family is differentiable at `0`.

## Proof

Each regular term is the perturbation term of its datum plus the mark term read on the sphere
(`ThickenedTrajectory.regSphereTerm_def`), and the antilinear part is additive. So at each `τ`
the operator is the frozen sphere operator of
`ThickenedTrajectory.differentiableAt_sectionInChart_sphereFrozen` plus the sum of the antilinear
parts, for `J_a`, of the mark terms, whose chart reading has a derivative at `0` by
`ThickenedTrajectory.Variation.hasDerivAt_sectionInChart_sphereMarkTerms`. The chart reading of a
sum is the sum of the chart readings (`StableMap.sectionInChart_add`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing
open scoped Manifold TauCeti.ComplexManifold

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

/-- **Differentiability of the sphere operator with the regular terms at a frozen structure.**
Let `v` be a variation of `x` and `a` a sphere of its domain. At the point `z` of `a`, the reading
in the chart of `M` at `v.u 0` of the family that sends `τ` to the sphere operator
(`TrajectoryDomain.sphereOperatorOfTerms`) of `v.u τ` for the flow lines of `x`, with the regular
terms (`ThickenedTrajectory.regSphereTerm`) of the vectors `v.e τ α` for the map `v.u τ` and the
simplex coordinate of `v.flowLine τ`, is differentiable at `0`. The structure is that of the flow
line of `x` at the point of attachment of `a`, for every `τ`. -/
theorem differentiableAt_sectionInChart_sphereOperatorOfTerms_regSphereTerm (z : OnePoint ℂ) :
    DifferentiableAt ℝ (StableMap.sectionInChart (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (v.u 0 (x.domain.spherePoint ha z))
      (fun τ w' ↦ v.u τ (x.domain.spherePoint w'.1.prop w'.2))
      (fun τ w' ↦ x.domain.sphereOperatorOfTerms σ (v.u τ) x.flowLine w'.1.prop w'.2
        (fun α ↦ x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
          w'.1.prop w'.2))
      ⟨⟨a, ha⟩, z⟩) 0 := by
  -- The chart reading at the point sees the family only at the point, where the operator is the
  -- frozen sphere operator plus the antilinear parts, for the frozen structure, of the mark terms.
  refine ((differentiableAt_sectionInChart_sphereFrozen ha v z).add
    (v.hasDerivAt_sectionInChart_sphereMarkTerms w ha z).differentiableAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  refine Eq.trans ?_ (congrFun (StableMap.sectionInChart_add _ _ _ _ _) τ)
  simp only [StableMap.sectionInChart_def]
  congr 1
  simp only [TrajectoryDomain.sphereOperatorOfTerms_def, regSphereTerm_def, map_add,
    Finset.sum_add_distrib, add_assoc]


end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
