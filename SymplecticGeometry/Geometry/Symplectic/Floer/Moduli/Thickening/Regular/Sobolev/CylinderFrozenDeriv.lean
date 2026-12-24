/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Perturbation
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The covariant derivative of the frozen cylinder term in the target point

On the cylinder `i` of a thickened Floer trajectory `x`, at the point with coordinates `z`, the
thickened Floer operator adds to the Floer operator of the flow line the term
`P (1, 0) + J_x (P (0, 1))`, where `P` is the sum over the data `α` of their perturbation terms
`ThickeningDatum.cylinderPerturbation` and `J_x` is the structure of `x.flowLine i` at `z.1`
(`TrajectoryDomain.cylinderOperatorOfTerms`). The perturbation terms depend on the map only
through its value at the point, and on the vectors `e` of the obstruction spaces linearly. Freezing
the point, the term is a vector field on `M`; at `x` it does not vanish, so its derivative along a
variation of `x` is a covariant one. This file computes it:

* `SymplecticGeometry.Floer.ThickenedTrajectory.cylinderFrozenField`: the vector field
  `y ↦ P_e y (1, 0) + J_x y (P_e y (0, 1))` on `M`, `P_e y` the sum of the perturbation terms of
  the vectors `e α` at the constant map with value `y`, as a linear map of `e`
  (`cylinderFrozenField_apply`);
* `ThickenedTrajectory.contMDiff_cylinderFrozenField`: the field is smooth, by
  `ThickeningDatum.contMDiff_cylinderPerturbation_tangentBundle` and
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_apply`;
* `ThickenedTrajectory.cylinderFrozenDeriv`: the covariant derivative, for a connection `cov`, of
  the field at the vectors `x.e` at the point `x.u (x.domain.cylinderPoint i z)`;
* `ThickenedTrajectory.alongCurve_cylinderFrozenField`: along any curve `γ` in `M` and curve `c`
  of vectors, the covariant derivative of `r ↦ (field for c r) (γ r)` is the covariant derivative
  of the field for `c t` in the direction of the velocity of `γ`, plus the field for `deriv c t`.
  This is the product rule `CovariantDerivative.alongCurve_apply_apply_of_finiteDimensional`
  followed by Tau Ceti's `CovariantDerivative.alongCurve_pullback`;
* `ThickenedTrajectory.alongCurve_cylinderFrozen_variation`: along a variation `v` of `x`, the
  covariant derivative at `τ = 0` of `P_τ (1, 0) + J_x (P_τ (0, 1))`, `P_τ` the sum of the
  perturbation terms of the vectors `v.e τ α` at the map `v.u τ`, is `cylinderFrozenDeriv`
  applied to `v.cylinderVariation i z`, plus the field for `deriv v.e 0` at the point of `x.u`.

This is the part of the comparison of the thickened linearization on a cylinder with Tau Ceti's
`TauCeti.SmoothTwoForm.floerLinearization` that comes from the perturbation terms of the data.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
* M. P. do Carmo, *Riemannian Geometry*, Birkhauser, 1992, Ch. 2, Proposition 2.2.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Bundle TauCeti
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

/-- **The frozen perturbation field along a curve.** Along a curve `γ` in `M` differentiable at
`t` and a curve `c` of vectors of the obstruction spaces differentiable at `t`, the covariant
derivative at `t` of `r ↦ x.cylinderFrozenField i z (c r) (γ r)` is the covariant derivative of
the field for `c t` at `γ t` in the direction of the velocity of `γ`, plus the field for
`deriv c t` at `γ t`. -/
theorem alongCurve_cylinderFrozenField
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) {γ : ℝ → M}
    {c : ℝ → ∀ α : A, α.val.2.E} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ t)
    (hc : DifferentiableAt ℝ c t) :
    CovariantDerivative.alongCurve cov γ (fun r ↦ x.cylinderFrozenField i z (c r) (γ r)) t =
      cov (x.cylinderFrozenField i z (c t)) (γ t) (Manifold.curveVelocity I γ t) +
        x.cylinderFrozenField i z (deriv c t) (γ t) := by
  let Φ : ∀ r, (∀ α : A, α.val.2.E) →L[ℝ] TangentSpace I (γ r) := fun r ↦
    LinearMap.toContinuousLinearMap
      ((LinearMap.proj (φ := fun y : M ↦ TangentSpace I y) (γ r)) ∘ₗ x.cylinderFrozenField i z)
  have hΦ (r : ℝ) (e : ∀ α : A, α.val.2.E) : Φ r e = x.cylinderFrozenField i z e (γ r) := by
    simp only [Φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval]
  have hfield (e : ∀ α : A, α.val.2.E) : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E))
      (fun r ↦ TotalSpace.mk' E (γ r) (x.cylinderFrozenField i z e (γ r))) t :=
    (x.mdifferentiableAt_cylinderFrozenField i z e (γ t)).comp t hγ
  have h := CovariantDerivative.alongCurve_apply_apply_of_finiteDimensional cov γ Φ c
    (fun e ↦ (Manifold.differentiableAt_sectionCoord_iff _ _ hγ
      (FiberBundle.mem_baseSet_trivializationAt' (γ t))).2 (hfield e)) hc
  simp only [hΦ] at h
  rw [h, CovariantDerivative.alongCurve_pullback cov γ (x.cylinderFrozenField i z (c t))
    (Manifold.hasMFDerivAt_curveVelocity hγ) (x.mdifferentiableAt_cylinderFrozenField i z _ _)]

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
  rw [hfun, x.alongCurve_cylinderFrozenField i z cov
    ((v.contMDiff_u_apply (x.domain.cylinderPoint i z) 0).mdifferentiableAt (by simp))
    ((v.contDiff_e.differentiable (by simp)) 0), cylinderFrozenDeriv_def,
    Variation.cylinderVariation_apply, v.e_zero, v.u_zero]

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
