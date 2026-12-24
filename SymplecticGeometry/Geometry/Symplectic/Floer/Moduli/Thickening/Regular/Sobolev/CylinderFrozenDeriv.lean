/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Operator
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Perturbation
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.ContinuousLinearMap
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowHamiltonianDeriv
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The covariant derivative of the frozen cylinder term in the target point

On the cylinder `i` of a thickened Floer trajectory `x`, at the point with coordinates `z`, the
thickened Floer operator adds to the Floer operator of the flow line the term
`P (1, 0) + J_x (P (0, 1))`, where `P` is the sum over the data `α` of their perturbation terms
`ThickeningDatum.cylinderPerturbation` and `J_x` is the structure of `x.flowLine i` at `z.1`
(`TrajectoryDomain.cylinderOperatorOfTerms`). The perturbation terms depend on the map only
through its value at the point, and on the vectors `e` of the obstruction spaces linearly. Freezing
the point, the term is a vector field on `M`; at `x` it need not vanish, so its derivative along a
variation of `x` is a covariant one, which depends on the connection. This file computes it:

* `SymplecticGeometry.Floer.ThickenedTrajectory.cylinderFrozenField`: the vector field
  `y ↦ P_e y (1, 0) + J_x y (P_e y (0, 1))` on `M`, `P_e y` the sum of the perturbation terms of
  the vectors `e α` at the constant map with value `y`, as a linear map of `e`
  (`cylinderFrozenField_apply`);
* `ThickenedTrajectory.contMDiff_cylinderFrozenField`: the field is smooth, by
  `ThickeningDatum.contMDiff_cylinderPerturbation_tangentBundle` and
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_apply`;
* `ThickenedTrajectory.cylinderFrozenDeriv`: the covariant derivative, for a connection `cov`, of
  the field at the vectors `x.e` at the point `x.u (x.domain.cylinderPoint i z)`;
* `ThickenedTrajectory.alongCurve_cylinderFrozen_variation`: along a variation `v` of `x`, the
  covariant derivative at `τ = 0` of `P_τ (1, 0) + J_x (P_τ (0, 1))`, `P_τ` the sum of the
  perturbation terms of the vectors `v.e τ α` at the map `v.u τ`, is `cylinderFrozenDeriv`
  applied to `v.cylinderVariation i z`, plus the field for `deriv v.e 0` at the point of `x.u`,
  by the product rule `CovariantDerivative.alongCurve_linearMap_apply_apply` for the linear
  family of fields `x.cylinderFrozenField i z`.

This is the part of the comparison of the thickened linearization on a cylinder with Tau Ceti's
`TauCeti.SmoothTwoForm.floerLinearization` that comes from the perturbation terms of the data.

The file also shows that the frozen cylinder operator is differentiable along a variation, the
cylinder counterpart of `differentiableAt_sectionInChart_sphereFrozen`
(`Sobolev/SphereFrozenDeriv.lean`):

* `ThickenedTrajectory.Variation.contMDiff_curveVelocity_cylinder`: the velocities of the maps of
  a variation along a smooth curve in the coordinates of a cylinder, in particular `∂ₛ u_τ` and
  `∂ₜ u_τ`, are smooth in `τ` as points of the tangent bundle, by Tau Ceti's
  `ContMDiffAt.contMDiffAt_curveVelocity_snd_slice`;
* `Variation.differentiableAt_trivializationAt_cylinderOperatorOfTerms_cylinderPerturbation`:
  the operator `TrajectoryDomain.cylinderOperatorOfTerms` of `v.u τ` with the perturbation terms
  of `v.e τ`, for the structure and the Hamiltonian of `x.flowLine i`, read in the trivialization
  of the tangent bundle at `v.u 0` of the point, is differentiable at `τ = 0`. Its Floer part is
  `C¹` in `τ` by the velocity lemma, by
  `Floer.ThickenedTrajectory.Variation.contMDiff_hamiltonianVectorField_flowLine` and by
  `ContMDiffAt.clm_bundle_apply`; its perturbation part is the linear family
  `x.cylinderFrozenField i z` applied to `v.e τ`, differentiable by
  `HasDerivAt.linearMap_apply`. Inside the base set the reading is linear (Tau Ceti's
  `TauCeti.Manifold.sectionCoord`), so the reading of the sum is differentiable.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
* M. P. do Carmo, *Riemannian Geometry*, Birkhauser, 1992, Ch. 2, Proposition 2.2.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Bundle TauCeti TauCeti.Manifold Filter
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] {ω : TauCeti.SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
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
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)

/-- **The frozen perturbation field on a cylinder.** On the cylinder `i` of a thickened
trajectory `x`, at the point with coordinates `z`, with `J_x` the structure of `x.flowLine i` at
`z.1`: for vectors `e` of the obstruction spaces of the data, the vector field on `M` whose value
at `y` is `P (1, 0) + J_x y (P (0, 1))`, where `P` is the sum over the data `α` of the
perturbation terms `ThickeningDatum.cylinderPerturbation` of `e α` at the constant map with value
`y` (`cylinderFrozenField_apply`). It is linear in `e`. -/
def cylinderFrozenField : (∀ α : A, α.val.2.E) →ₗ[ℝ] ∀ y : M, TangentSpace I y where
  toFun e y :=
    (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α)
        (fun _ ↦ y) i z) (1, 0) +
      (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y
        ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α)
          (x.φ α) (fun _ ↦ y) i z) (0, 1))
  map_add' e e' := by
    funext y
    simp only [Pi.add_apply, ThickeningDatum.cylinderPerturbation_add, Finset.sum_add_distrib,
      LinearMap.add_apply, map_add]
    abel
  map_smul' c e := by
    funext y
    simp only [Pi.smul_apply, ThickeningDatum.cylinderPerturbation_smul, ← Finset.smul_sum,
      LinearMap.smul_apply, map_smul, smul_add, RingHom.id_apply]

/-- The value of the frozen perturbation field on a cylinder at a point `y` of `M`. -/
@[simp]
theorem cylinderFrozenField_apply (e : ∀ α : A, α.val.2.E) (y : M) :
    x.cylinderFrozenField i z e y =
      (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α)
          (fun _ ↦ y) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y
          ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α)
            (x.φ α) (fun _ ↦ y) i z) (0, 1)) :=
  (rfl)

/-- **The frozen perturbation field on a cylinder is smooth**, as a section of the tangent
bundle of `M`. -/
theorem contMDiff_cylinderFrozenField (e : ∀ α : A, α.val.2.E) :
    ContMDiff I I.tangent (⊤ : ℕ∞)
      fun y : M ↦ (⟨y, x.cylinderFrozenField i z e y⟩ : TangentBundle I M) := by
  have hP (w : ℝ × ℝ) : ContMDiff I I.tangent (⊤ : ℕ∞) fun y : M ↦
      (⟨y, (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α)
        (x.φ α) (fun _ ↦ y) i z) w⟩ : TangentBundle I M) := by
    simp only [LinearMap.sum_apply]
    exact ContMDiff.sum_sectionAlong Finset.univ _ contMDiff_id fun α _ ↦
      α.val.2.contMDiff_cylinderPerturbation_tangentBundle (x.start_lt_stop α) (x.marking α)
        (e α) (x.φ α) i z w
  simp only [cylinderFrozenField_apply]
  exact (hP (1, 0)).add_sectionAlong
    ((σ.J ((x.flowLine i).curve z.1)).contMDiff_apply (b := id) (hP (0, 1)))

/-- The frozen perturbation field on a cylinder is differentiable at every point, as a section of
the tangent bundle of `M`. -/
theorem mdifferentiableAt_cylinderFrozenField (e : ∀ α : A, α.val.2.E) (y : M) :
    MDifferentiableAt I I.tangent
      (fun y : M ↦ (⟨y, x.cylinderFrozenField i z e y⟩ : TangentBundle I M)) y :=
  (x.contMDiff_cylinderFrozenField i z e y).mdifferentiableAt (by simp)

/-- **The covariant derivative of the frozen perturbation field in the target point.** For a
connection `cov` on `TM`, the covariant derivative of the frozen perturbation field
`x.cylinderFrozenField i z x.e` at the point `x.u (x.domain.cylinderPoint i z)`, an endomorphism
of the tangent space there. -/
def cylinderFrozenDeriv (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) :
    TangentSpace I (x.u (x.domain.cylinderPoint i z)) →L[ℝ]
      TangentSpace I (x.u (x.domain.cylinderPoint i z)) :=
  cov (x.cylinderFrozenField i z x.e) (x.u (x.domain.cylinderPoint i z))

theorem cylinderFrozenDeriv_def (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) :
    x.cylinderFrozenDeriv i z cov =
      cov (x.cylinderFrozenField i z x.e) (x.u (x.domain.cylinderPoint i z)) :=
  (rfl)

variable {x}

/-- **The derivative of the frozen perturbation term on a cylinder along a variation.** Let `v`
be a variation of a thickened trajectory `x`, `cov` a connection on `TM`, and `J_x` the structure
of `x.flowLine i` at `z.1`. Along the curve `τ ↦ v.u τ (x.domain.cylinderPoint i z)`, the
covariant derivative at `τ = 0` of `P_τ (1, 0) + J_x (P_τ (0, 1))`, `P_τ` the sum over the data
of the perturbation terms of the vectors `v.e τ α` at the map `v.u τ`, is
`x.cylinderFrozenDeriv i z cov` applied to the variation `v.cylinderVariation i z` of the map,
plus the frozen perturbation field for the vectors `deriv v.e 0` at the point of `x.u`. -/
theorem alongCurve_cylinderFrozen_variation (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)
    (v : x.Variation) (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) :
    CovariantDerivative.alongCurve cov (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
        (fun τ ↦
          (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α)
              (x.φ α) (v.u τ) i z) (1, 0) +
            (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
              ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α)
                (v.e τ α) (x.φ α) (v.u τ) i z) (0, 1))) 0 =
      x.cylinderFrozenDeriv i z cov (v.cylinderVariation i z) +
        x.cylinderFrozenField i z (deriv v.e 0) (x.u (x.domain.cylinderPoint i z)) := by
  have hfun : (fun τ ↦
      (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α)
          (x.φ α) (v.u τ) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
          ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α)
            (v.e τ α) (x.φ α) (v.u τ) i z) (0, 1))) =
      fun τ ↦ x.cylinderFrozenField i z (v.e τ) (v.u τ (x.domain.cylinderPoint i z)) := by
    funext τ
    simp only [cylinderFrozenField_apply, ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _
      (v.u τ)]
  rw [hfun, CovariantDerivative.alongCurve_linearMap_apply_apply cov (x.cylinderFrozenField i z)
    (fun e ↦ x.mdifferentiableAt_cylinderFrozenField i z e _)
    ((v.contMDiff_u_apply (x.domain.cylinderPoint i z) 0).mdifferentiableAt (by simp))
    ((v.contDiff_e.differentiable (by simp)) 0), cylinderFrozenDeriv_def,
    Variation.cylinderVariation_apply, v.e_zero, v.u_zero]

namespace Variation

/-- **The velocities of a variation along a curve of a cylinder are smooth in the parameter.**
Let `v` be a variation of `x`, `i` a cylinder of its domain and `c` a smooth curve in the
coordinates of the cylinder. At every `s`, the velocity at `s` of the curve
`r ↦ v.u τ (x.domain.cylinderPoint i (c r))`, as a point of the tangent bundle of `M`, is smooth
in `τ`. For `c r = (r, t)` and `c r = (s, r)` these are the velocities `∂ₛ u_τ` and `∂ₜ u_τ` of
the maps of the variation in the two coordinates of the cylinder. -/
theorem contMDiff_curveVelocity_cylinder (v : x.Variation) (i : Fin (x.domain.length + 1))
    {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (s : ℝ) :
    ContMDiff 𝓘(ℝ) I.tangent (⊤ : ℕ∞) fun τ ↦ TotalSpace.mk' E
      (v.u τ (x.domain.cylinderPoint i (c s)))
      (curveVelocity I (fun r ↦ v.u τ (x.domain.cylinderPoint i (c r))) s) := fun τ ↦
  ((v.contMDiff_cylinder i).comp (contDiff_fst.contMDiff.prodMk
    (hc.comp contDiff_snd).contMDiff)).contMDiffAt.contMDiffAt_curveVelocity_snd_slice
    (f := fun τ r ↦ v.u τ (x.domain.cylinderPoint i (c r))) (t := s) (by simp)

/-- **Differentiability of the cylinder operator with the perturbation terms at a frozen
structure.** Let `v` be a variation of `x`, `i` a cylinder of its domain, `z` a point of it and
`γ τ = v.u τ (x.domain.cylinderPoint i z)`. The fibre coordinate, in the trivialization of the
tangent bundle of `M` at `γ 0`, of the operator
`x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z` of the perturbation terms
`ThickeningDatum.cylinderPerturbation` of the vectors `v.e τ α` at the map `v.u τ` is
differentiable at `τ = 0`. The structure and the Hamiltonian are those of the flow line
`x.flowLine i`, for every `τ`. This is the cylinder counterpart of
`differentiableAt_sectionInChart_sphereFrozen`. -/
theorem differentiableAt_trivializationAt_cylinderOperatorOfTerms_cylinderPerturbation
    (v : x.Variation) (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (fun τ ↦ (trivializationAt E (TangentSpace I)
      (v.u 0 (x.domain.cylinderPoint i z)) ⟨v.u τ (x.domain.cylinderPoint i z),
        x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α : A ↦
          α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α) (x.φ α)
            (v.u τ) i z⟩).2) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγs : ContMDiff 𝓘(ℝ) I (⊤ : ℕ∞) γ := v.contMDiff_u_apply _
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 := hγs.mdifferentiableAt (by simp)
  set e := trivializationAt E (TangentSpace I) (γ 0)
  have hx : γ 0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  set J := σ.J ((x.flowLine i).curve z.1)
  -- The velocities of `v.u τ` at `z` in the two coordinates of the cylinder.
  have hS := v.contMDiff_curveVelocity_cylinder i (c := fun s ↦ (s, z.2))
    (contDiff_id.prodMk contDiff_const) z.1 0
  have hT := v.contMDiff_curveVelocity_cylinder i (c := fun t ↦ (z.1, t))
    (contDiff_const.prodMk contDiff_id) z.2 0
  -- The Hamiltonian vector field of the flow line of `x` along `γ`.
  have hX : ContMDiffAt 𝓘(ℝ) I.tangent (⊤ : ℕ∞) (fun τ ↦ TotalSpace.mk' E (γ τ)
      (ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z) (γ τ))) 0 := by
    rw [← v.flowLine_zero]
    exact ((v.contMDiff_hamiltonianVectorField_flowLine i z.1 z.2).comp
      (contMDiff_const.prodMk hγs)).contMDiffAt
  -- The Floer operator for the frozen structure and Hamiltonian.
  have hJ : ContMDiffAt 𝓘(ℝ) I.tangent 1 (fun τ ↦ TotalSpace.mk' E (γ τ)
      (J.toEndomorphism (γ τ)
        (curveVelocity I (fun t ↦ v.u τ (x.domain.cylinderPoint i (z.1, t))) z.2 -
          ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z) (γ τ)))) 0 :=
    (((J.toEndomorphism.contMDiff (γ 0)).of_le (by simp)).comp 0
      ((hγs 0).of_le (by simp))).clm_bundle_apply ((hT.of_le (by simp)).sub_sectionAlong
        (hX.of_le (by simp)))
  have hF₀ := differentiableAt_sectionCoord (x := γ 0) _ _
    (((hS.of_le (by simp)).add_sectionAlong hJ).mdifferentiableAt (by simp)) hx
  -- The frozen perturbation field of `v.e τ` along `γ`: a family of linear maps of the vectors,
  -- differentiable on each vector, applied to the differentiable curve `v.e`.
  set F := x.cylinderFrozenField i z
  set L : ℝ → (∀ α : A, α.val.2.E) →ₗ[ℝ] E := fun τ ↦
    (LinearMap.proj τ ∘ₗ LinearMap.proj (γ 0)) ∘ₗ sectionCoord ℝ (F := E) γ ∘ₗ
      LinearMap.pi fun r ↦ LinearMap.proj (γ r) ∘ₗ F
  have hP : DifferentiableAt ℝ (fun τ ↦ L τ (v.e τ)) 0 :=
    (HasDerivAt.linearMap_apply (fun f ↦ (differentiableAt_sectionCoord _ _
      ((x.mdifferentiableAt_cylinderFrozenField i z f (γ 0)).comp 0 hγ) hx).hasDerivAt)
      ((v.contDiff_e.differentiable (by simp)) 0).hasDerivAt).differentiableAt
  refine (hF₀.add hP).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with τ hτ
  have hτ' : γ τ ∈ e.baseSet := hτ
  simp only [Pi.add_apply, sectionCoord_apply, L, LinearMap.comp_apply, LinearMap.pi_apply,
    LinearMap.proj_apply]
  -- Inside the base set, the fibre coordinate is the linear reading at `γ τ`.
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hτ', ← map_add]
  congr 1
  simp only [TrajectoryDomain.cylinderOperatorOfTerms_def, SmoothTwoForm.floerOperator_def,
    SmoothTwoForm.hamiltonianVectorField_const, F, cylinderFrozenField_apply,
    ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _ (v.u τ), Pi.zero_apply, sub_zero, γ]
  abel

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
