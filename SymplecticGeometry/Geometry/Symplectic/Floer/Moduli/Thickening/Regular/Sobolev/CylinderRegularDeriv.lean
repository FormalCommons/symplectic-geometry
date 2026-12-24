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
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderMarkDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowHamiltonianDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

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

* `Floer.ThickenedTrajectory.Variation.differentiableAt_trivializationAt_cylinderOperatorOfTerms`:
  the reading of this family in the trivialization at `γ 0` is differentiable at `0`.

## Proof

Each regular term is the perturbation term of its datum plus the mark term read on the cylinder
(`ThickenedTrajectory.regCylinderTerm_def`). So at each `τ` the operator is the sum of three
sections along `γ`:

* the Floer operator `∂ₛ u_τ + J (∂ₜ u_τ - X_H(γ τ))` for the frozen structure `J` and
  Hamiltonian `H`. The velocities of `v.u τ` in the two coordinates of the cylinder are smooth in
  `τ` as curves in the tangent bundle, since the family is jointly smooth on the cylinder
  (`Floer.ThickenedTrajectory.Variation.contMDiff_cylinder` and Tau Ceti's
  `ContMDiffAt.contMDiffAt_curveVelocity_snd_slice`); so is `X_H(γ τ)`
  (`Floer.ThickenedTrajectory.Variation.contMDiff_hamiltonianVectorField_flowLine`), and applying
  the smooth section `J` keeps this (`ContMDiffAt.clm_bundle_apply`);
* the frozen perturbation field `ThickenedTrajectory.cylinderFrozenField` of the vectors `v.e τ`,
  at `γ τ`. It is linear in the vectors, so expanding `v.e τ` in a basis writes it as a sum of
  smooth functions of `τ` times the smooth fields of the basis vectors along `γ`, as in the proof
  of `CovariantDerivative.alongCurve_apply_apply_of_finiteDimensional`;
* the mark terms, whose reading has a derivative at `0` by
  `Floer.ThickenedTrajectory.Variation.hasDerivAt_trivializationAt_cylinderMarkTerms`.

Inside the base set of the trivialization, its reading is linear (Tau Ceti's
`TauCeti.Manifold.sectionCoord`), so the reading of the sum is differentiable.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.Manifold Filter Bundle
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
theorem differentiableAt_trivializationAt_cylinderOperatorOfTerms
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (fun τ ↦ (trivializationAt E (TangentSpace I)
      (v.u 0 (x.domain.cylinderPoint i z)) ⟨v.u τ (x.domain.cylinderPoint i z),
        x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
          x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
            i z⟩).2) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγs : ContMDiff 𝓘(ℝ) I (⊤ : ℕ∞) γ := v.contMDiff_u_apply _
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 := hγs.mdifferentiableAt (by simp)
  set e := trivializationAt E (TangentSpace I) (γ 0)
  have hx : γ 0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  set J := σ.J ((x.flowLine i).curve z.1)
  -- The velocities of `v.u τ` at `z` in the two coordinates of the cylinder.
  have hS : ContMDiffAt 𝓘(ℝ) I.tangent 1 (fun τ ↦ TotalSpace.mk' E (γ τ)
      (curveVelocity I (fun s ↦ v.u τ (x.domain.cylinderPoint i (s, z.2))) z.1)) 0 := by
    have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2
        (fun p : ℝ × ℝ ↦ v.u p.1 (x.domain.cylinderPoint i (p.2, z.2))) (0, z.1) :=
      ((v.contMDiff_cylinder i).comp (contDiff_fst.contMDiff.prodMk
        (contDiff_snd.prodMk contDiff_const).contMDiff)).contMDiffAt.of_le (by simp)
    exact hf.contMDiffAt_curveVelocity_snd_slice
      (f := fun τ s ↦ v.u τ (x.domain.cylinderPoint i (s, z.2))) (by norm_num)
  have hT : ContMDiffAt 𝓘(ℝ) I.tangent 1 (fun τ ↦ TotalSpace.mk' E (γ τ)
      (curveVelocity I (fun t ↦ v.u τ (x.domain.cylinderPoint i (z.1, t))) z.2)) 0 := by
    have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2
        (fun p : ℝ × ℝ ↦ v.u p.1 (x.domain.cylinderPoint i (z.1, p.2))) (0, z.2) :=
      ((v.contMDiff_cylinder i).comp (contDiff_fst.contMDiff.prodMk
        (contDiff_const.prodMk contDiff_snd).contMDiff)).contMDiffAt.of_le (by simp)
    exact hf.contMDiffAt_curveVelocity_snd_slice
      (f := fun τ t ↦ v.u τ (x.domain.cylinderPoint i (z.1, t))) (by norm_num)
  -- The Hamiltonian vector field of the flow line of `x` along `γ`.
  have hX : ContMDiffAt 𝓘(ℝ) I.tangent 1 (fun τ ↦ TotalSpace.mk' E (γ τ)
      (ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z) (γ τ))) 0 := by
    rw [← v.flowLine_zero]
    exact ((v.contMDiff_hamiltonianVectorField_flowLine i z.1 z.2).comp
      (contMDiff_const.prodMk hγs)).contMDiffAt.of_le (by simp)
  -- The Floer operator for the frozen structure and Hamiltonian.
  have hJ : ContMDiffAt 𝓘(ℝ) I.tangent 1 (fun τ ↦ TotalSpace.mk' E (γ τ)
      (J.toEndomorphism (γ τ)
        (curveVelocity I (fun t ↦ v.u τ (x.domain.cylinderPoint i (z.1, t))) z.2 -
          ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z) (γ τ)))) 0 :=
    (((J.toEndomorphism.contMDiff (γ 0)).of_le (by simp)).comp 0
      ((hγs 0).of_le (by simp))).clm_bundle_apply (hT.sub_sectionAlong hX)
  have hF₀ := differentiableAt_sectionCoord (x := γ 0) _ _
    ((hS.add_sectionAlong hJ).mdifferentiableAt (by simp)) hx
  -- The frozen perturbation field of `v.e τ` along `γ`, expanded in a basis.
  set W := ∀ α : A, α.val.2.E
  set b := Module.finBasis ℝ W
  set F := x.cylinderFrozenField i z
  have hexp : (fun τ ↦ F (v.e τ) (γ τ)) =
      fun τ ↦ ∑ k, b.equivFunL (v.e τ) k • F (b k) (γ τ) := by
    funext τ
    conv_lhs => rw [← b.sum_equivFun (v.e τ)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply]
  have hP : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun τ ↦ F (v.e τ) (γ τ)) (γ 0)) 0 := by
    rw [hexp, sectionCoord_fun_sum]
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    simp only [sectionCoord_fun_smul]
    refine DifferentiableAt.smul ?_ (differentiableAt_sectionCoord _ _
      (((x.mdifferentiableAt_cylinderFrozenField i z (b k) (γ 0)).comp 0 hγ)) hx)
    exact ((ContinuousLinearMap.proj k).comp b.equivFunL.toContinuousLinearMap).differentiableAt
      |>.comp 0 ((v.contDiff_e.differentiable (by simp)) 0)
  -- The mark terms.
  have hM := (v.hasDerivAt_trivializationAt_cylinderMarkTerms w i z).differentiableAt
  -- The sum of the three readings.
  refine ((hF₀.add hP).add hM).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with τ hτ
  have hτ' : γ τ ∈ e.baseSet := hτ
  simp only [Pi.add_apply, sectionCoord_apply]
  -- Inside the base set, the fibre coordinate is the linear reading at `γ τ`.
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hτ', ← e.continuousLinearMapAt_apply_of_mem ℝ hτ',
    ← map_add, ← map_add]
  congr 1
  simp only [TrajectoryDomain.cylinderOperatorOfTerms_def, SmoothTwoForm.floerOperator_def,
    SmoothTwoForm.hamiltonianVectorField_const, regCylinderTerm_def, Finset.sum_add_distrib,
    LinearMap.add_apply, map_add, F, cylinderFrozenField_apply,
    ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _ (v.u τ), Pi.zero_apply, sub_zero, γ]
  abel

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
