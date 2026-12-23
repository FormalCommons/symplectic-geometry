/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization

/-!
# The linearizations of a thickened Floer trajectory and regularity

The regular locus of the thickened spaces of Floer trajectories ([Pardon2016], §10 and
Appendix C) asks that the linearized thickened operator at a thickened trajectory `x` be onto,
the curve being fixed while the map, the flow lines and the vectors of the obstruction spaces
vary. This file defines that operator along the variations of `x`
(`Floer.ThickenedTrajectory.Variation`) and the regularity of `x`.

The perturbation terms are the regular terms `Floer.ThickenedTrajectory.regCylinderTerm` and
`Floer.ThickenedTrajectory.regSphereTerm`, which depend on the map and on the flow lines only
through finitely many values, in place of the terms at the moving marks. For a map `u`, vectors
`e` and flow lines `ℓ`:

* `Floer.ThickenedTrajectory.cylinderOperator x w u e ℓ i z`: the left side of the perturbed
  Floer equation of the cylinder `i` at the point of coordinates `z`, for the structure and the
  Hamiltonian of the flow line `ℓ i`, a tangent vector of `M` at `u (cylinderPoint i z)`;
* `Floer.ThickenedTrajectory.sphereOperator x w u e ℓ ha z`: the left side of the perturbed
  pseudoholomorphic equation of the sphere `a` at `z`, for the structure of the flow line `ℓ` of
  the cylinder to which `a` is attached, at the point of attachment.

Both operators are the instances for the regular terms of
`Floer.ThickenedTrajectory.cylinderOperatorOfTerms` and
`Floer.ThickenedTrajectory.sphereOperatorOfTerms`, which take the term of each datum as an
argument, so that other terms, such as the moving ones, give operators of the same form. The
difference of two operators on a cylinder is the sum of the differences of their terms on `∂ₛ`
plus the structure applied to it on `∂ₜ` (`cylinderOperatorOfTerms_sub`); on a sphere it is the
sum of the antilinear parts of the differences of their terms (`sphereOperatorOfTerms_sub`).

At the data of `x` both vanish (`cylinderOperator_self`, `sphereOperator_self`), by the equations
of `x` with the regular terms (`floerOperator_add_regCylinderTerm`,
`cauchyRiemannSection_add_regSphereTerm`). The linearizations along a variation `v` are their
derivatives at `τ = 0` along `τ ↦ (v.u τ, v.e τ, v.flowLine τ)`:

* `Floer.ThickenedTrajectory.cylinderLinearization x w v i z`, Tau Ceti's
  `TauCeti.sectionLinearization` of the family of vectors `τ ↦ cylinderOperator … i z` along the
  curve `τ ↦ v.u τ (cylinderPoint i z)` of `M`, on the unit tangent vector of `ℝ` at `0`;
* `Floer.ThickenedTrajectory.sphereLinearization x w v ha z`, the derivative
  `SymplecticGeometry.StableMap.sectionDeriv` of the family `τ ↦ sphereOperator …` on the sphere
  components.

Both families vanish at `τ = 0` (`cylinderOperator_zero`, `sphereOperator_zero`), so their
derivatives are those of sections at a zero, which need no connection
(`TauCeti.sectionLinearization_eq_symmL_comp`). The structure and the Hamiltonian move with the
flow lines, as in Pardon's operator, so this is not Tau Ceti's covariant
`TauCeti.SmoothTwoForm.floerLinearization` along a fixed structure; how the two compare is left to
the comparison with weighted Sobolev spaces. Along the constant variation both linearizations
vanish (`cylinderLinearization_const`, `sphereLinearization_const`).

`Floer.ThickenedTrajectory.IsRegularAt x w` asks that every pair of targets be the pair of
linearizations of some variation: on the cylinders, smooth families of tangent vectors along `x.u`
of period one in `t` and zero for `|s|` large; on the spheres, smooth sections whose values are
antilinear, as in `SymplecticGeometry.StableMap.IsRegularAt`. Unlike there, the structure moves
with the flow lines, and on the cylinders, which are not compact, the targets vanish for `|s|`
large while the variations, being preimages of such targets, are only asked to decay.

## Main definitions

* `Floer.ThickenedTrajectory.cylinderOperatorOfTerms`,
  `Floer.ThickenedTrajectory.sphereOperatorOfTerms`: the thickened operators on a cylinder and
  on a sphere for a given term of each datum.
* `Floer.ThickenedTrajectory.cylinderOperator`, `Floer.ThickenedTrajectory.sphereOperator`: the
  thickened operator with the regular terms.
* `Floer.ThickenedTrajectory.cylinderLinearization`,
  `Floer.ThickenedTrajectory.sphereLinearization`: its linearizations along a variation.
* `Floer.ThickenedTrajectory.IsRegularAt`: the linearizations reach every pair of targets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C, the regular locus of the setup for gluing.
-/

public noncomputable section

open AlgebraicTopology Bundle Filter HomotopyGroup Set TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer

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

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-! ### The thickened operator with the regular terms -/

/-- **The thickened Floer operator on a cylinder for given terms**, for a map `u` on the punctured
domain, flow lines `ℓ` of the cylinders and a family `S` of real-linear maps, one for each datum: at
the point of coordinates `z` of the cylinder `i`, the Floer operator of `u` for the structure and
the Hamiltonian of the flow line `ℓ i`, plus the sum of the maps `S α` on `∂ₛ` and the structure
applied to their sum on `∂ₜ`.

With the regular terms `ThickenedTrajectory.regCylinderTerm` this is
`ThickenedTrajectory.cylinderOperator`; with the moving terms it is
`ThickenedTrajectory.movingCylinderOperator`. -/
def cylinderOperatorOfTerms (u : x.domain.punctured → M)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) (S : A → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i z))) :
    TangentSpace I (u (x.domain.cylinderPoint i z)) :=
  ω.floerOperator (fun z y ↦ (σ.J ((ℓ i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (ℓ i)) (fun z ↦ u (x.domain.cylinderPoint i z)) z +
    ((∑ α : A, S α) (1, 0) +
      (σ.J ((ℓ i).curve z.1)).toEndomorphism (u (x.domain.cylinderPoint i z))
        ((∑ α : A, S α) (0, 1)))

theorem cylinderOperatorOfTerms_def (u : x.domain.punctured → M)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) (S : A → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i z))) :
    x.cylinderOperatorOfTerms u ℓ i z S =
      ω.floerOperator (fun z y ↦ (σ.J ((ℓ i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (ℓ i)) (fun z ↦ u (x.domain.cylinderPoint i z)) z +
        ((∑ α : A, S α) (1, 0) +
          (σ.J ((ℓ i).curve z.1)).toEndomorphism (u (x.domain.cylinderPoint i z))
            ((∑ α : A, S α) (0, 1))) :=
  (rfl)

/-- **The difference of two thickened operators on a cylinder** for the same map and flow lines
and two families of terms `S` and `S'` is the sum over the data of the differences `S α - S' α` on
`∂ₛ`, plus the structure applied to that sum on `∂ₜ`: the Floer operators cancel. -/
theorem cylinderOperatorOfTerms_sub (u : x.domain.punctured → M)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) (S S' : A → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i z))) :
    x.cylinderOperatorOfTerms u ℓ i z S - x.cylinderOperatorOfTerms u ℓ i z S' =
      (∑ α : A, (S α - S' α)) (1, 0) +
        (σ.J ((ℓ i).curve z.1)).toEndomorphism (u (x.domain.cylinderPoint i z))
          ((∑ α : A, (S α - S' α)) (0, 1)) := by
  rw [cylinderOperatorOfTerms_def, cylinderOperatorOfTerms_def, add_sub_add_left_eq_sub,
    Finset.sum_sub_distrib, LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
  abel

/-- **The thickened Floer operator on a cylinder with the regular terms**, for a map `u` on the
punctured domain, vectors `e` of the obstruction spaces and flow lines `ℓ` of the cylinders:
`ThickenedTrajectory.cylinderOperatorOfTerms` for the regular terms
(`ThickenedTrajectory.regCylinderTerm`). At the point of coordinates `z` of the cylinder `i`, it is
the Floer operator of `u` for the structure and the Hamiltonian of the flow line `ℓ i`, plus the
sum of the regular terms on `∂ₛ` and the structure applied to their sum on `∂ₜ`. -/
def cylinderOperator (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) : TangentSpace I (u (x.domain.cylinderPoint i z)) :=
  x.cylinderOperatorOfTerms u ℓ i z fun α ↦
    x.regCylinderTerm w α (e α) u (x.domain.simplexCoord ℓ) i z

theorem cylinderOperator_def (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    x.cylinderOperator w u e ℓ i z = x.cylinderOperatorOfTerms u ℓ i z fun α ↦
      x.regCylinderTerm w α (e α) u (x.domain.simplexCoord ℓ) i z :=
  (rfl)

/-- **At `x`, the thickened operator on a cylinder vanishes**: this is the perturbed Floer
equation of `x` with the regular terms (`floerOperator_add_regCylinderTerm`). -/
@[simp]
theorem cylinderOperator_self (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.cylinderOperator w x.u x.e x.flowLine i z = 0 := by
  rw [cylinderOperator_def, cylinderOperatorOfTerms_def]
  exact x.floerOperator_add_regCylinderTerm w i z

/-- **The thickened pseudoholomorphic operator on a sphere for given terms**, for a map `u` on
the punctured domain, flow lines `ℓ` of the cylinders and a family `S` of real-linear maps, one for
each datum: at the point `z` of a component `a` that is not a cylinder, the Cauchy–Riemann section
of `u` for the structure of the flow line of the cylinder to which `a` is attached, at the point of
attachment, plus the sum of the antilinear parts of the maps `S α`, as a continuous linear map.

With the regular terms `ThickenedTrajectory.regSphereTerm` this is
`ThickenedTrajectory.sphereOperator`; with the moving terms it is
`ThickenedTrajectory.movingSphereOperator`. -/
def sphereOperatorOfTerms (u : x.domain.punctured → M)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ)
    (S : A → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha z))) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (u (x.domain.spherePoint ha z)) :=
  LinearMap.toContinuousLinearMap
    ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J ((ℓ (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
        (fun z ↦ u (x.domain.spherePoint ha z)) z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha z))) +
      ∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((ℓ (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (u (x.domain.spherePoint ha z))).toLinearMap
        (S α))

theorem sphereOperatorOfTerms_def (u : x.domain.punctured → M)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ)
    (S : A → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha z))) :
    x.sphereOperatorOfTerms u ℓ ha z S = LinearMap.toContinuousLinearMap
      ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J ((ℓ (x.domain.attachedIndex a)).curve
            (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
          (fun z ↦ u (x.domain.spherePoint ha z)) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha z))) +
        ∑ α : A, complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (OnePoint ℂ)).almostComplexStructureAt z).toLinearMap
          ((σ.J ((ℓ (x.domain.attachedIndex a)).curve
            (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
              (u (x.domain.spherePoint ha z))).toLinearMap
          (S α)) :=
  (rfl)

/-- **The difference of two thickened operators on a sphere** for the same map and flow lines and
two families of terms `S` and `S'` is the sum over the data of the antilinear parts of the
differences `S α - S' α`: the Cauchy–Riemann sections cancel. -/
theorem sphereOperatorOfTerms_sub (u : x.domain.punctured → M)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ)
    (S S' : A → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha z))) :
    x.sphereOperatorOfTerms u ℓ ha z S - x.sphereOperatorOfTerms u ℓ ha z S' =
      LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((ℓ (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (u (x.domain.spherePoint ha z))).toLinearMap
        (S α - S' α)) := by
  rw [sphereOperatorOfTerms_def, sphereOperatorOfTerms_def, ← map_sub, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  simp only [map_sub]

/-- **The thickened pseudoholomorphic operator on a sphere with the regular terms**, for a map
`u` on the punctured domain, vectors `e` of the obstruction spaces and flow lines `ℓ` of the
cylinders: `ThickenedTrajectory.sphereOperatorOfTerms` for the regular terms
(`ThickenedTrajectory.regSphereTerm`). At the point `z` of a component `a` that is not a cylinder,
it is the Cauchy–Riemann section of `u` for the structure of the flow line of the cylinder to which
`a` is attached, at the point of attachment, plus the antilinear parts of the regular terms. -/
def sphereOperator (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (u (x.domain.spherePoint ha z)) :=
  x.sphereOperatorOfTerms u ℓ ha z fun α ↦
    x.regSphereTerm w α (e α) u (x.domain.simplexCoord ℓ) ha z

theorem sphereOperator_def (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.sphereOperator w u e ℓ ha z = x.sphereOperatorOfTerms u ℓ ha z fun α ↦
      x.regSphereTerm w α (e α) u (x.domain.simplexCoord ℓ) ha z :=
  (rfl)

/-- **At `x`, the thickened operator on a sphere vanishes**: this is the perturbed
pseudoholomorphic equation of `x` with the regular terms
(`cauchyRiemannSection_add_regSphereTerm`). -/
@[simp]
theorem sphereOperator_self {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) : x.sphereOperator w x.u x.e x.flowLine ha z = 0 := by
  rw [sphereOperator_def, sphereOperatorOfTerms_def,
    x.cauchyRiemannSection_add_regSphereTerm w ha z, map_zero]

/-! ### The linearizations along a variation -/

/-- **The linearization of the thickened operator on a cylinder** along a variation `v` of `x`,
at the point of coordinates `z` of the cylinder `i`: the derivative at `τ = 0` of the family of
vectors `τ ↦ x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z` along the curve
`τ ↦ v.u τ (cylinderPoint i z)` of `M`, Tau Ceti's `TauCeti.sectionLinearization` on the unit
tangent vector of `ℝ` at `0`, a tangent vector of `M` at `x.u (cylinderPoint i z)`. The family
vanishes at `τ = 0` (`cylinderOperator_zero`), so the derivative needs no connection. -/
def cylinderLinearization (v : x.Variation) (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    TangentSpace I (x.u (x.domain.cylinderPoint i z)) :=
  sectionLinearization 𝓘(ℝ) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
    (fun τ ↦ x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z) 0 (1 : ℝ)

theorem cylinderLinearization_def (v : x.Variation) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    x.cylinderLinearization w v i z =
      sectionLinearization 𝓘(ℝ) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
        (fun τ ↦ x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z) 0 (1 : ℝ) :=
  (rfl)

/-- **The linearization of the thickened operator on a sphere** along a variation `v` of `x`, at
the point `z` of a component `a` that is not a cylinder: the derivative at `τ = 0`
(`StableMap.sectionDeriv`, on the sphere components) of the family of maps
`τ ↦ x.sphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) ha z`, whose structure is that of the flow
line `v.flowLine τ` at the point of attachment of `a` and so moves with `τ`. The family vanishes
at `τ = 0` (`sphereOperator_zero`), so the derivative needs no connection. -/
def sphereLinearization (v : x.Variation) {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)) :=
  StableMap.sectionDeriv (I := I) (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
    (fun τ z ↦ v.u τ (x.domain.spherePoint z.1.prop z.2))
    (fun τ z ↦ x.sphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) z.1.prop z.2) ⟨⟨a, ha⟩, z⟩

theorem sphereLinearization_def (v : x.Variation) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.sphereLinearization w v ha z =
      StableMap.sectionDeriv (I := I)
        (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z ↦ v.u τ (x.domain.spherePoint z.1.prop z.2))
        (fun τ z ↦ x.sphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) z.1.prop z.2)
        ⟨⟨a, ha⟩, z⟩ :=
  (rfl)

namespace Variation

variable {x} (v : x.Variation)

/-- At `τ = 0`, the thickened operator on a cylinder along a variation vanishes: its data are
those of `x` (`cylinderOperator_self`). -/
theorem cylinderOperator_zero (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.cylinderOperator w (v.u 0) (v.e 0) (v.flowLine 0) i z = 0 := by
  rw [v.u_zero, v.e_zero, v.flowLine_zero, cylinderOperator_self]

/-- At `τ = 0`, the thickened operator on a sphere along a variation vanishes: its data are
those of `x` (`sphereOperator_self`). -/
theorem sphereOperator_zero {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) : x.sphereOperator w (v.u 0) (v.e 0) (v.flowLine 0) ha z = 0 := by
  rw [v.u_zero, v.e_zero, v.flowLine_zero, sphereOperator_self]

end Variation

/-- **The linearization on a cylinder along the constant variation vanishes**: the family of
vectors is constant, equal to the thickened operator at `x`, which vanishes. -/
@[simp]
theorem cylinderLinearization_const (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.cylinderLinearization w (Variation.const x) i z = 0 := by
  rw [cylinderLinearization_def, sectionLinearization_congr (I := 𝓘(ℝ)) (F := E)
    (E := fun y : M ↦ TangentSpace I y) (s' := fun _ ↦ 0) (Eventually.of_forall fun τ ↦ by
      rw [Variation.const_u, Variation.const_e, Variation.flowLine_const, cylinderOperator_self]),
    sectionLinearization_zero (by simp only [Variation.const_u]; exact continuousAt_const)]
  -- the zero is typed by the tangent space at `(const x).u 0` of the point, the right side
  -- by that at `x.u` of the point; both are `E`
  rfl

/-- **The linearization on a sphere along the constant variation vanishes**: the family of maps
is constant, equal to the thickened operator at `x`, which vanishes. -/
@[simp]
theorem sphereLinearization_const {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) : x.sphereLinearization w (Variation.const x) ha z = 0 := by
  rw [sphereLinearization_def, StableMap.sectionDeriv_congr_of_eventuallyEq
    (s' := fun _ _ ↦ 0) (Eventually.of_forall fun τ ↦ by
      rw [Variation.const_u, Variation.const_e, Variation.flowLine_const, sphereOperator_self]),
    StableMap.sectionDeriv_zero (by simp only [Variation.const_u]; exact continuousAt_const)]
  -- the zero is typed by the tangent space at `(const x).u 0` of the point, the right side
  -- by that at `x.u` of the point; both are `E`
  rfl

/-! ### Regularity -/

/-- A thickened trajectory `x` is **regular for the unfoldings `w`** when its linearizations reach
every pair of targets: for every family `η i z` of tangent vectors of `M` at
`x.u (cylinderPoint i z)` on the cylinders, smooth as a map into the tangent bundle, of period
one in `t` and zero for `|s|` large, and every family `ζ a z` of real-linear maps on the spheres,
smooth as a map of tangent bundles on each sphere and antilinear for the structure of the flow
line of `x` at the point of attachment, there is a variation `v` of `x` whose linearizations
`x.cylinderLinearization w v` and `x.sphereLinearization w v` are `η` and `ζ`.

This is Pardon's surjectivity of the linearized thickened operator with the curve fixed, on
smooth variations that decay and smooth targets of compact support in `s` in place of weighted
Sobolev spaces. -/
def IsRegularAt : Prop :=
  ∀ (η : ∀ (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ),
      TangentSpace I (x.u (x.domain.cylinderPoint i z)))
    (ζ : ∀ (a : {a // a ∉ range x.domain.cylinders}) (z : OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint a.prop z))),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z : ℝ × ℝ ↦ (⟨x.u (x.domain.cylinderPoint i z), η i z⟩ : TangentBundle I M)) →
    (∀ i (z : ℝ × ℝ), η i (z.1, z.2 + 1) = η i z) →
    (∀ i, ∃ R : ℝ, ∀ z : ℝ × ℝ, R ≤ |z.1| → η i z = 0) →
    (∀ a, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞)
      fun y : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
        (⟨x.u (x.domain.spherePoint a.prop y.proj), ζ a y.proj y.snd⟩ : TangentBundle I M)) →
    (∀ a z, IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
        z).toLinearMap
      ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).almostComplexStructureAt
          (x.u (x.domain.spherePoint a.prop z))).toLinearMap
      (ζ a z).toLinearMap) →
    ∃ v : x.Variation, (∀ i z, x.cylinderLinearization w v i z = η i z) ∧
      ∀ a z, x.sphereLinearization w v a.prop z = ζ a z

/-- The characterization of a regular thickened trajectory: its linearizations reach every pair
of smooth targets, periodic in `t` and zero for `|s|` large on the cylinders, antilinear on the
spheres. -/
theorem isRegularAt_iff : x.IsRegularAt w ↔
    ∀ (η : ∀ (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ),
        TangentSpace I (x.u (x.domain.cylinderPoint i z)))
      (ζ : ∀ (a : {a // a ∉ range x.domain.cylinders}) (z : OnePoint ℂ),
        TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint a.prop z))),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
        fun z : ℝ × ℝ ↦ (⟨x.u (x.domain.cylinderPoint i z), η i z⟩ : TangentBundle I M)) →
      (∀ i (z : ℝ × ℝ), η i (z.1, z.2 + 1) = η i z) →
      (∀ i, ∃ R : ℝ, ∀ z : ℝ × ℝ, R ≤ |z.1| → η i z = 0) →
      (∀ a, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞)
        fun y : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
          (⟨x.u (x.domain.spherePoint a.prop y.proj), ζ a y.proj y.snd⟩ : TangentBundle I M)) →
      (∀ a z, IsComplexAntilinear
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).almostComplexStructureAt
            (x.u (x.domain.spherePoint a.prop z))).toLinearMap
        (ζ a z).toLinearMap) →
      ∃ v : x.Variation, (∀ i z, x.cylinderLinearization w v i z = η i z) ∧
        ∀ a z, x.sphereLinearization w v a.prop z = ζ a z :=
  Iff.rfl

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
