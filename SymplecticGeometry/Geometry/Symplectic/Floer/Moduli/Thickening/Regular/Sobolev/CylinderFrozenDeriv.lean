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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowHamiltonianDeriv
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Family
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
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
* `ThickenedTrajectory.cylinderFrozenFieldL`: the field at the point
  `x.u (x.domain.cylinderPoint i z)`, as a continuous linear map of `e` valued in `E`;
* `ThickenedTrajectory.floerOperator_add_cylinderFrozenField_eq_zero`: at `x`, the Floer
  operator of the flow line plus the field for `x.e` vanishes, by the perturbed Floer equation;
* `ThickenedTrajectory.contMDiff_uncurry_cylinderFrozenField`,
  `ThickenedTrajectory.contMDiff_cylinderFrozenField`: the field is smooth jointly in `z` and the
  point of `M`, by `ThickeningDatum.contMDiff_uncurry_cylinderPerturbation_tangentBundle` and
  `Floer.JHSimplex.contMDiff_sum_add_toEndomorphism_J_flowLine`, and so smooth on `M` for each
  `z`;
* `ThickenedTrajectory.eventually_cylinderFrozenField_eq_zero_atTop`,
  `ThickenedTrajectory.eventually_cylinderFrozenField_eq_zero_atBot`: the field, as a linear map
  of `e`, is zero at `(s, t)` for `s` large and for `s` small enough, since the perturbation terms
  vanish near the ends of the cylinder
  (`ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atTop`);
* `ThickenedTrajectory.cylinderFrozenDeriv`: the covariant derivative, for a connection `cov`, of
  the field at the vectors `x.e` at the point `x.u (x.domain.cylinderPoint i z)`;
* `ThickenedTrajectory.eventually_cylinderFrozenDeriv_eq_zero_atTop`,
  `ThickenedTrajectory.eventually_cylinderFrozenDeriv_eq_zero_atBot`: for every connection, the
  covariant derivative is zero at `(s, t)` for `s` large and for `s` small enough, since the field
  is (`CovariantDerivative.zero`);
* `ThickenedTrajectory.continuous_cylinderFrozenDeriv_apply`: for a continuous connection,
  `z ↦ x.cylinderFrozenDeriv i z cov (ξ z)` is continuous into `TM` along any section `ξ` that
  is continuous into `TM`, by `CovariantDerivative.continuous_family_apply` applied to the joint
  smoothness above;
* `ThickenedTrajectory.contMDiff_cylinderFrozenDeriv_apply`: likewise, for a `C^k` connection
  with `k ≤ ∞`, the same map is `C^k` into `TM` along any section that is `C^k` into `TM`, by
  `CovariantDerivative.contMDiff_family_apply`;
* `ThickenedTrajectory.alongCurve_cylinderFrozen_variation`: along a variation `v` of `x`, the
  covariant derivative at `τ = 0` of `P_τ (1, 0) + J_x (P_τ (0, 1))`, `P_τ` the sum of the
  perturbation terms of the vectors `v.e τ α` at the map `v.u τ`, is `cylinderFrozenDeriv`
  applied to `v.cylinderVariation i z`, plus the field for `deriv v.e 0` at the point of `x.u`,
  by the product rule `CovariantDerivative.alongCurve_linearMap_apply_apply` for the linear
  family of fields `x.cylinderFrozenField i z`.
* `ThickenedTrajectory.differentiableAt_sectionCoord_cylinderFrozen_variation`: along `v`, the
  coordinate reading of the same term in the trivialization at the point of `x.u` is
  differentiable at `τ = 0`, by
  `CovariantDerivative.differentiableAt_sectionCoord_linearMap_apply_apply` for the same linear
  family.

This is the part of the comparison of the thickened linearization on a cylinder with Tau Ceti's
`TauCeti.SmoothTwoForm.floerLinearization` that comes from the perturbation terms of the data.

The file also shows that the frozen cylinder operator is differentiable along a variation, the
cylinder counterpart of `differentiableAt_sectionInChart_sphereFrozen`
(`Sobolev/SphereFrozenDeriv.lean`):

* `Variation.differentiableAt_trivializationAt_cylinderOperatorOfTerms_cylinderPerturbation`:
  the operator `TrajectoryDomain.cylinderOperatorOfTerms` of `v.u τ` with the perturbation terms
  of `v.e τ`, for the structure and the Hamiltonian of `x.flowLine i`, read in the trivialization
  of the tangent bundle at `v.u 0` of the point, is differentiable at `τ = 0`. Its Floer part is
  `C¹` in `τ` by `Variation.contMDiff_curveVelocity_cylinder` (`Regular/Variation.lean`), by
  `Floer.ThickenedTrajectory.Variation.contMDiff_hamiltonianVectorField_flowLine` and by
  `ContMDiffAt.clm_bundle_apply`; its perturbation part by
  `differentiableAt_sectionCoord_cylinderFrozen_variation`. Inside the base set the reading is
  linear (Tau Ceti's `TauCeti.Manifold.sectionCoord`), so the reading of the sum is
  differentiable.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2, Proposition 2.2.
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
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)

/-- **The frozen perturbation field on a cylinder.** On the cylinder `i` of a thickened
trajectory `x`, at the point with coordinates `z`, with `J_x` the structure of `x.flowLine i` at
`z.1`: for vectors `e` of the obstruction spaces of the data, the vector field on `M` whose value
at `y` is `P (1, 0) + J_x y (P (0, 1))`, where `P` is the sum over the data `α` of the
perturbation terms `ThickeningDatum.cylinderPerturbation` of `e α` at the constant map with value
`y` (`cylinderFrozenField_apply`). It is linear in `e`: at each `y` it is built from the linear
maps `ThickeningDatum.cylinderPerturbationLinearMap` of the data, composed with the projections
to their obstruction spaces, summed, and evaluated at `(1, 0)` and at `(0, 1)`. -/
def cylinderFrozenField : (∀ α : A, α.val.2.E) →ₗ[ℝ] ∀ y : M, TangentSpace I y :=
  LinearMap.pi fun y ↦
    let P : (∀ α : A, α.val.2.E) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] TangentSpace I y :=
      ∑ α : A, α.val.2.cylinderPerturbationLinearMap (x.start_lt_stop α) (x.marking α) (x.φ α)
        (fun _ ↦ y) i z ∘ₗ LinearMap.proj α
    LinearMap.applyₗ (1, 0) ∘ₗ P +
      ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism y).toLinearMap ∘ₗ
        LinearMap.applyₗ (0, 1) ∘ₗ P

/-- The value of the frozen perturbation field on a cylinder at a point `y` of `M`. -/
@[simp]
theorem cylinderFrozenField_apply (e : ∀ α : A, α.val.2.E) (y : M) :
    x.cylinderFrozenField i z e y =
      (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α)
          (fun _ ↦ y) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y
          ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α)
            (x.φ α) (fun _ ↦ y) i z) (0, 1)) := by
  simp [cylinderFrozenField]

/-- The frozen perturbation field on a cylinder, at the value of a map `u` at the point of the
cylinder, is the sum of the perturbation terms at `u` itself: they depend on the map only through
that value. -/
theorem cylinderFrozenField_apply_cylinderPoint (e : ∀ α : A, α.val.2.E)
    (u : x.domain.punctured → M) :
    x.cylinderFrozenField i z e (u (x.domain.cylinderPoint i z)) =
      (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α)
          u i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (u (x.domain.cylinderPoint i z))
          ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α)
            (x.φ α) u i z) (0, 1)) := by
  simp only [cylinderFrozenField_apply, ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _ u]

/-- **The Floer operator of the flow line plus the frozen perturbation field vanishes at `x`.**
At the point with coordinates `z` of the cylinder `i`, the Floer operator of `x.u` for the
structure and the Hamiltonian of `x.flowLine i`, plus the frozen perturbation field of the vectors
`x.e` at the point `x.u (x.domain.cylinderPoint i z)`, is zero: this is the perturbed Floer
equation of `x` (`ThickenedTrajectory.cylinderOperatorOfTerms_eq_zero`). -/
theorem floerOperator_add_cylinderFrozenField_eq_zero :
    ω.floerOperator (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
        (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (fun z' ↦ x.u (x.domain.cylinderPoint i z')) z +
      x.cylinderFrozenField i z x.e (x.u (x.domain.cylinderPoint i z)) = 0 := by
  rw [cylinderFrozenField_apply_cylinderPoint, ← TrajectoryDomain.cylinderOperatorOfTerms_def]
  exact x.cylinderOperatorOfTerms_eq_zero i z

/-- **The frozen perturbation field on a cylinder at the point of `x`, as a continuous linear
map.** The map `e ↦ x.cylinderFrozenField i z e y` at `y = x.u (x.domain.cylinderPoint i z)`,
valued in `E`, which is the tangent space of `M` at `y` by definition, so that it has an operator
norm and adds to other maps valued in `E` (`cylinderFrozenFieldL_apply`). -/
def cylinderFrozenFieldL : (∀ α : A, α.val.2.E) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    -- The field is valued in the tangent spaces, which are `E` only by definition, so the type of
    -- its value at `y` is given.
    (show (∀ α : A, α.val.2.E) →ₗ[ℝ] E from
      LinearMap.proj (φ := fun y : M ↦ TangentSpace I y) (x.u (x.domain.cylinderPoint i z)) ∘ₗ
        x.cylinderFrozenField i z)

/-- The value of the frozen perturbation field on a cylinder at the point of `x`, read in `E`. -/
@[simp]
theorem cylinderFrozenFieldL_apply (e : ∀ α : A, α.val.2.E) :
    x.cylinderFrozenFieldL i z e =
      x.cylinderFrozenField i z e (x.u (x.domain.cylinderPoint i z)) :=
  (rfl)

/-- **The frozen perturbation field on a cylinder is smooth jointly in the point of the cylinder
and the point of `M`**: `(z, y) ↦ x.cylinderFrozenField i z e y` is a smooth map from
`(ℝ × ℝ) × M` to the tangent bundle of `M`, lying over the projection to `M`. -/
theorem contMDiff_uncurry_cylinderFrozenField (e : ∀ α : A, α.val.2.E) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent (⊤ : ℕ∞)
      fun q : (ℝ × ℝ) × M ↦ (⟨q.2, x.cylinderFrozenField i q.1 e q.2⟩ : TangentBundle I M) := by
  simp only [cylinderFrozenField_apply]
  exact σ.contMDiff_sum_add_toEndomorphism_J_flowLine (x.flowLine i)
    (fun (α : A) z y ↦ α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (e α)
      (x.φ α) (fun _ ↦ y) i z)
    fun α w ↦ α.val.2.contMDiff_uncurry_cylinderPerturbation_tangentBundle (x.start_lt_stop α)
      (x.marking α) (e α) (x.φ α) i w

/-- **The frozen perturbation field on a cylinder is smooth**, as a section of the tangent
bundle of `M`. -/
theorem contMDiff_cylinderFrozenField (e : ∀ α : A, α.val.2.E) :
    ContMDiff I I.tangent (⊤ : ℕ∞)
      fun y : M ↦ (⟨y, x.cylinderFrozenField i z e y⟩ : TangentBundle I M) :=
  (x.contMDiff_uncurry_cylinderFrozenField i e).comp (contMDiff_const.prodMk contMDiff_id)

/-- The frozen perturbation field on a cylinder is differentiable at every point, as a section of
the tangent bundle of `M`. -/
theorem mdifferentiableAt_cylinderFrozenField (e : ∀ α : A, α.val.2.E) (y : M) :
    MDifferentiableAt I I.tangent
      (fun y : M ↦ (⟨y, x.cylinderFrozenField i z e y⟩ : TangentBundle I M)) y :=
  (x.contMDiff_cylinderFrozenField i z e y).mdifferentiableAt (by simp)

/-- **The frozen perturbation field on a cylinder vanishes near the end `s → +∞`.** For `s`
large, the field at the point with coordinates `(s, t)` is zero for every `t`, as a linear map of
the vectors of the obstruction spaces: every perturbation term of a datum vanishes there, for all
vectors and maps (`ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atTop`), and there are
finitely many data. -/
theorem eventually_cylinderFrozenField_eq_zero_atTop :
    ∀ᶠ s in atTop, ∀ t, x.cylinderFrozenField i (s, t) = 0 := by
  filter_upwards [x.eventually_forall_cylinderPerturbation_eq_zero_atTop i] with s hs t
  refine LinearMap.ext fun e ↦ funext fun y ↦ ?_
  simp [hs _ t]

/-- **The frozen perturbation field on a cylinder vanishes near the end `s → -∞`.** For `s`
small enough, the field at the point with coordinates `(s, t)` is zero for every `t`, as a linear
map of the vectors of the obstruction spaces: every perturbation term of a datum vanishes there,
for all vectors and maps (`ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atBot`), and
there are finitely many data. -/
theorem eventually_cylinderFrozenField_eq_zero_atBot :
    ∀ᶠ s in atBot, ∀ t, x.cylinderFrozenField i (s, t) = 0 := by
  filter_upwards [x.eventually_forall_cylinderPerturbation_eq_zero_atBot i] with s hs t
  refine LinearMap.ext fun e ↦ funext fun y ↦ ?_
  simp [hs _ t]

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

/-- **The covariant derivative of the frozen perturbation field vanishes near `+∞`**, for every
connection: so does the field (`eventually_cylinderFrozenField_eq_zero_atTop`). -/
theorem eventually_cylinderFrozenDeriv_eq_zero_atTop
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) :
    ∀ᶠ s in atTop, ∀ t, x.cylinderFrozenDeriv i (s, t) cov = 0 := by
  filter_upwards [x.eventually_cylinderFrozenField_eq_zero_atTop i] with s hs t
  rw [cylinderFrozenDeriv_def, hs t, LinearMap.zero_apply, cov.zero, Pi.zero_apply]

/-- **The covariant derivative of the frozen perturbation field vanishes near `-∞`**, for every
connection: so does the field (`eventually_cylinderFrozenField_eq_zero_atBot`). -/
theorem eventually_cylinderFrozenDeriv_eq_zero_atBot
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) :
    ∀ᶠ s in atBot, ∀ t, x.cylinderFrozenDeriv i (s, t) cov = 0 := by
  filter_upwards [x.eventually_cylinderFrozenField_eq_zero_atBot i] with s hs t
  rw [cylinderFrozenDeriv_def, hs t, LinearMap.zero_apply, cov.zero, Pi.zero_apply]

/-- The frozen perturbation field on a cylinder has period one in `t`: so do the perturbation
terms of the data (`ThickeningDatum.cylinderPerturbation_add_one`), and the structure of the flow
line depends only on `s`. -/
@[simp]
theorem cylinderFrozenField_add_one (s t : ℝ) :
    x.cylinderFrozenField i (s, t + 1) = x.cylinderFrozenField i (s, t) := by
  refine LinearMap.ext fun e ↦ funext fun y ↦ ?_
  simp only [cylinderFrozenField_apply, ThickeningDatum.cylinderPerturbation_add_one]

/-- The frozen perturbation field on a cylinder at the point of `x` has period one in `t`: so do
the field and the point. -/
@[simp]
theorem cylinderFrozenFieldL_add_one (s t : ℝ) :
    x.cylinderFrozenFieldL i (s, t + 1) = x.cylinderFrozenFieldL i (s, t) := by
  refine ContinuousLinearMap.ext fun e ↦ ?_
  rw [cylinderFrozenFieldL_apply, cylinderFrozenFieldL_apply, cylinderFrozenField_add_one]
  -- The field is read at two expressions of the same point; it is compared as a map into `E`,
  -- since the tangent spaces at these expressions are `E` only by definition.
  exact congrArg (fun y : M ↦ (x.cylinderFrozenField i (s, t) e y : E))
    (congrArg x.u (x.domain.cylinderPoint_add_one i s t))

/-- The covariant derivative of the frozen perturbation field on a cylinder has period one
in `t`. -/
@[simp]
theorem cylinderFrozenDeriv_add_one (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (s t : ℝ) : x.cylinderFrozenDeriv i (s, t + 1) cov = x.cylinderFrozenDeriv i (s, t) cov := by
  rw [cylinderFrozenDeriv_def, cylinderFrozenDeriv_def, cylinderFrozenField_add_one,
    x.domain.cylinderPoint_add_one i s t]

/-- **Continuity of the covariant derivative of the frozen perturbation field along a section.**
Let `cov` be a continuous connection on `TM`, and `ξ z` a tangent vector of `M` at the point
`x.u (x.domain.cylinderPoint i z)` for each `z`, depending continuously on `z` as a map into the
tangent bundle. Then `z ↦ x.cylinderFrozenDeriv i z cov (ξ z)` is continuous, as a map into the
tangent bundle. It is `CovariantDerivative.continuous_family_apply` for the family of fields
`x.cylinderFrozenField i z x.e`, which is smooth in `(z, y)`
(`contMDiff_uncurry_cylinderFrozenField`). -/
theorem continuous_cylinderFrozenDeriv_apply
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    [CovariantDerivative.ContMDiffCovariantDerivative cov 0]
    {ξ : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hξ : Continuous fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), ξ z⟩ : TangentBundle I M)) :
    Continuous fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), x.cylinderFrozenDeriv i z cov (ξ z)⟩ :
      TangentBundle I M) := by
  simp only [cylinderFrozenDeriv_def]
  exact cov.continuous_family_apply
    ((x.contMDiff_uncurry_cylinderFrozenField i x.e).of_le (by simp)) hξ

/-- **Smoothness of the covariant derivative of the frozen perturbation field along a section.**
Let `cov` be a `C^k` connection on `TM`, for some `k ≤ ∞`, and `ξ z` a tangent vector of `M` at
the point `x.u (x.domain.cylinderPoint i z)` for each `z`, depending `C^k` on `z` as a map into
the tangent bundle. Then `z ↦ x.cylinderFrozenDeriv i z cov (ξ z)` is `C^k`, as a map into the
tangent bundle. It is `CovariantDerivative.contMDiff_family_apply` for the family of fields
`x.cylinderFrozenField i z x.e`, which is smooth in `(z, y)`
(`contMDiff_uncurry_cylinderFrozenField`). -/
theorem contMDiff_cylinderFrozenDeriv_apply {k : WithTop ℕ∞} [ENat.LEInfty k]
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    [CovariantDerivative.ContMDiffCovariantDerivative cov k]
    {ξ : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent k
      fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), ξ z⟩ : TangentBundle I M)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent k
      fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), x.cylinderFrozenDeriv i z cov (ξ z)⟩ :
        TangentBundle I M) := by
  lift k to ℕ∞ using ENat.LEInfty.ne_top k
  simp only [cylinderFrozenDeriv_def]
  exact cov.contMDiff_family_apply
    ((x.contMDiff_uncurry_cylinderFrozenField i x.e).of_le (mod_cast le_top)) hξ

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
    rw [cylinderFrozenField_apply_cylinderPoint]
  rw [hfun, CovariantDerivative.alongCurve_linearMap_apply_apply cov (x.cylinderFrozenField i z)
    (fun e ↦ x.mdifferentiableAt_cylinderFrozenField i z e _)
    ((v.contMDiff_u_apply (x.domain.cylinderPoint i z) 0).mdifferentiableAt (by simp))
    ((v.contDiff_e.differentiable (by simp)) 0), cylinderFrozenDeriv_def,
    Variation.cylinderVariation_apply, v.e_zero, v.u_zero]

/-- **Differentiability of the frozen perturbation term on a cylinder along a variation.** Let
`v` be a variation of a thickened trajectory `x` and `J_x` the structure of `x.flowLine i` at
`z.1`. Along the curve `γ τ = v.u τ (x.domain.cylinderPoint i z)`, the fibre coordinate, in the
trivialization of the tangent bundle of `M` at `γ 0`, of `P_τ (1, 0) + J_x (P_τ (0, 1))`, `P_τ`
the sum over the data of the perturbation terms of the vectors `v.e τ α` at the map `v.u τ`, is
differentiable at `τ = 0`. -/
theorem differentiableAt_sectionCoord_cylinderFrozen_variation (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) (v : x.Variation) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
      (fun τ ↦
        (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α)
            (x.φ α) (v.u τ) i z) (1, 0) +
          (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
            ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α)
              (v.e τ α) (x.φ α) (v.u τ) i z) (0, 1)))
      (v.u 0 (x.domain.cylinderPoint i z))) 0 := by
  simp only [← cylinderFrozenField_apply_cylinderPoint]
  exact CovariantDerivative.differentiableAt_sectionCoord_linearMap_apply_apply _
    (fun e ↦ x.mdifferentiableAt_cylinderFrozenField i z e _)
    ((v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp))
    ((v.contDiff_e.differentiable (by simp)) 0)

namespace Variation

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
  have hS := v.contMDiff_curveVelocity_cylinder i (φ := fun s ↦ (s, z.2))
    (contDiff_id.prodMk contDiff_const) z.1 0
  have hT := v.contMDiff_curveVelocity_cylinder i (φ := fun t ↦ (z.1, t))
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
  -- The frozen perturbation terms of `v.e τ` along `γ`.
  have hP := differentiableAt_sectionCoord_cylinderFrozen_variation i z v
  refine (hF₀.add hP).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with τ hτ
  have hτ' : γ τ ∈ e.baseSet := hτ
  simp only [Pi.add_apply, sectionCoord_apply]
  -- Inside the base set, the fibre coordinate is the linear reading at `γ τ`.
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hτ', ← map_add]
  congr 1
  simp only [TrajectoryDomain.cylinderOperatorOfTerms_def, SmoothTwoForm.floerOperator_def,
    SmoothTwoForm.hamiltonianVectorField_const,
    ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _ (v.u τ), Pi.zero_apply, sub_zero, γ]
  abel

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
