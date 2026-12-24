/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# The thickened operators on the domain of a Floer trajectory

The equations of a thickened Floer trajectory ([Pardon2016], Definition 10.3.2) are the Floer
equation on each cylinder and the pseudoholomorphic equation on each sphere, perturbed by a finite
family of terms, one for each thickening datum. This file states the left sides of these equations
once, on a domain `D : Floer.TrajectoryDomain`, for a family `σ` of Floer data over the simplex, a
map `u` on the punctured domain, flow lines `ℓ` of the cylinders and any finite family of terms:

* `Floer.TrajectoryDomain.cylinderOperatorOfTerms D σ u ℓ i z S`: at the point of coordinates `z`
  of the cylinder `i`, the Floer operator of `u` for the structure and the Hamiltonian of the flow
  line `ℓ i`, plus the sum of the terms `S α` on `∂ₛ` and the structure applied to their sum on
  `∂ₜ`;
* `Floer.TrajectoryDomain.sphereOperatorOfTerms D σ u ℓ ha z S`: at the point `z` of a component
  `a` that is not a cylinder, the Cauchy–Riemann section of `u` for the structure of the flow line
  of the cylinder to which `a` is attached, at the point of attachment, plus the sum of the
  antilinear parts of the terms `S α`.

The thickened trajectories (`Floer.ThickenedTrajectory`) ask that both vanish for the perturbation
terms of their data; the regular and the moving terms give operators of the same form, which
the regularity of a thickened trajectory uses. Each operator depends on the terms only through
their sum (`cylinderOperatorOfTerms_congr_sum`, `sphereOperatorOfTerms_congr_sum`), is the
unperturbed operator when every term vanishes
(`cylinderOperatorOfTerms_of_forall_eq_zero`, `sphereOperatorOfTerms_of_forall_eq_zero`), in
particular for an empty family (`cylinderOperatorOfTerms_of_isEmpty`,
`sphereOperatorOfTerms_of_isEmpty`), and the difference of two operators for the same map and flow
lines depends only on the differences of the terms (`cylinderOperatorOfTerms_sub`,
`sphereOperatorOfTerms_sub`). On a sphere, the operator is the antilinear part of the differential
plus the sum of the terms (`sphereOperatorOfTerms_eq_smul`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
-/

public noncomputable section

open Set TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.TrajectoryDomain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  (D : TrajectoryDomain) (σ : JHSimplex ω n) {ι : Type*} [Fintype ι]

/-- **The thickened Floer operator on a cylinder for given terms**, for a family `σ` of Floer data,
a map `u` on the punctured domain, flow lines `ℓ` of the cylinders and a finite family `S` of
real-linear maps: at the point of coordinates `z` of the cylinder `i`, the Floer operator of `u`
for the structure and the Hamiltonian of the flow line `ℓ i`, plus the sum of the maps `S α` on
`∂ₛ` and the structure applied to their sum on `∂ₜ`. -/
def cylinderOperatorOfTerms (u : D.punctured → M) (ℓ : Fin (D.length + 1) → SimplexFlowLine n)
    (i : Fin (D.length + 1)) (z : ℝ × ℝ)
    (S : ι → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i z))) :
    TangentSpace I (u (D.cylinderPoint i z)) :=
  ω.floerOperator (fun z y ↦ (σ.J ((ℓ i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (ℓ i)) (fun z ↦ u (D.cylinderPoint i z)) z +
    ((∑ α, S α) (1, 0) +
      (σ.J ((ℓ i).curve z.1)).toEndomorphism (u (D.cylinderPoint i z)) ((∑ α, S α) (0, 1)))

theorem cylinderOperatorOfTerms_def (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (i : Fin (D.length + 1)) (z : ℝ × ℝ)
    (S : ι → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i z))) :
    D.cylinderOperatorOfTerms σ u ℓ i z S =
      ω.floerOperator (fun z y ↦ (σ.J ((ℓ i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (ℓ i)) (fun z ↦ u (D.cylinderPoint i z)) z +
        ((∑ α, S α) (1, 0) +
          (σ.J ((ℓ i).curve z.1)).toEndomorphism (u (D.cylinderPoint i z))
            ((∑ α, S α) (0, 1))) :=
  (rfl)

/-- The thickened operator on a cylinder depends on the terms only through their sum. -/
theorem cylinderOperatorOfTerms_congr_sum {κ : Type*} [Fintype κ] (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (i : Fin (D.length + 1)) (z : ℝ × ℝ)
    {S : ι → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i z))}
    {S' : κ → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i z))}
    (h : ∑ α, S α = ∑ β, S' β) :
    D.cylinderOperatorOfTerms σ u ℓ i z S = D.cylinderOperatorOfTerms σ u ℓ i z S' := by
  rw [cylinderOperatorOfTerms_def, cylinderOperatorOfTerms_def, h]

/-- If every term vanishes, the thickened operator on a cylinder is the Floer operator. -/
theorem cylinderOperatorOfTerms_of_forall_eq_zero (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (i : Fin (D.length + 1)) (z : ℝ × ℝ)
    {S : ι → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i z))} (hS : ∀ α, S α = 0) :
    D.cylinderOperatorOfTerms σ u ℓ i z S =
      ω.floerOperator (fun z y ↦ (σ.J ((ℓ i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (ℓ i)) (fun z ↦ u (D.cylinderPoint i z)) z := by
  simp [cylinderOperatorOfTerms_def, hS]

/-- For an empty family of terms, the thickened operator on a cylinder is the Floer operator. -/
@[simp]
theorem cylinderOperatorOfTerms_of_isEmpty [IsEmpty ι] (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (i : Fin (D.length + 1)) (z : ℝ × ℝ)
    (S : ι → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i z))) :
    D.cylinderOperatorOfTerms σ u ℓ i z S =
      ω.floerOperator (fun z y ↦ (σ.J ((ℓ i).curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (ℓ i)) (fun z ↦ u (D.cylinderPoint i z)) z :=
  D.cylinderOperatorOfTerms_of_forall_eq_zero σ u ℓ i z isEmptyElim

/-- **The difference of two thickened operators on a cylinder** for the same map and flow lines
and two families of terms `S` and `S'` is the sum of the differences `S α - S' α` on `∂ₛ`, plus
the structure applied to that sum on `∂ₜ`: the Floer operators cancel. -/
theorem cylinderOperatorOfTerms_sub (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (i : Fin (D.length + 1)) (z : ℝ × ℝ)
    (S S' : ι → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i z))) :
    D.cylinderOperatorOfTerms σ u ℓ i z S - D.cylinderOperatorOfTerms σ u ℓ i z S' =
      (∑ α, (S α - S' α)) (1, 0) +
        (σ.J ((ℓ i).curve z.1)).toEndomorphism (u (D.cylinderPoint i z))
          ((∑ α, (S α - S' α)) (0, 1)) := by
  rw [cylinderOperatorOfTerms_def, cylinderOperatorOfTerms_def, add_sub_add_left_eq_sub,
    Finset.sum_sub_distrib, LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
  abel

/-- **The thickened pseudoholomorphic operator on a sphere for given terms**, for a family `σ` of
Floer data, a map `u` on the punctured domain, flow lines `ℓ` of the cylinders and a finite family
`S` of real-linear maps: at the point `z` of a component `a` that is not a cylinder, the
Cauchy–Riemann section of `u` for the structure of the flow line of the cylinder to which `a` is
attached, at the point of attachment, plus the sum of the antilinear parts of the maps `S α`, as a
continuous linear map. -/
def sphereOperatorOfTerms (u : D.punctured → M) (ℓ : Fin (D.length + 1) → SimplexFlowLine n)
    {a : D.V} (ha : a ∉ range D.cylinders) (z : OnePoint ℂ)
    (S : ι → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (u (D.spherePoint ha z)) :=
  LinearMap.toContinuousLinearMap
    ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J ((ℓ (D.attachedIndex a)).curve (OnePoint.cylinderCoord (D.attachmentPoint a)).1))
        (fun z ↦ u (D.spherePoint ha z)) z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))) +
      ∑ α, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((ℓ (D.attachedIndex a)).curve
          (OnePoint.cylinderCoord (D.attachmentPoint a)).1)).almostComplexStructureAt
            (u (D.spherePoint ha z))).toLinearMap
        (S α))

theorem sphereOperatorOfTerms_def (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) {a : D.V} (ha : a ∉ range D.cylinders)
    (z : OnePoint ℂ)
    (S : ι → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))) :
    D.sphereOperatorOfTerms σ u ℓ ha z S = LinearMap.toContinuousLinearMap
      ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J ((ℓ (D.attachedIndex a)).curve (OnePoint.cylinderCoord (D.attachmentPoint a)).1))
          (fun z ↦ u (D.spherePoint ha z)) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))) +
        ∑ α, complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (OnePoint ℂ)).almostComplexStructureAt z).toLinearMap
          ((σ.J ((ℓ (D.attachedIndex a)).curve
            (OnePoint.cylinderCoord (D.attachmentPoint a)).1)).almostComplexStructureAt
              (u (D.spherePoint ha z))).toLinearMap
          (S α)) :=
  (rfl)

/-- The thickened operator on a sphere depends on the terms only through their sum. -/
theorem sphereOperatorOfTerms_congr_sum {κ : Type*} [Fintype κ] (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) {a : D.V} (ha : a ∉ range D.cylinders)
    (z : OnePoint ℂ)
    {S : ι → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))}
    {S' : κ → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))}
    (h : ∑ α, S α = ∑ β, S' β) :
    D.sphereOperatorOfTerms σ u ℓ ha z S = D.sphereOperatorOfTerms σ u ℓ ha z S' := by
  rw [sphereOperatorOfTerms_def, sphereOperatorOfTerms_def, ← map_sum, ← map_sum, h]

/-- If every term vanishes, the thickened operator on a sphere is the Cauchy–Riemann section. -/
theorem sphereOperatorOfTerms_of_forall_eq_zero (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) {a : D.V} (ha : a ∉ range D.cylinders)
    (z : OnePoint ℂ)
    {S : ι → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))}
    (hS : ∀ α, S α = 0) :
    D.sphereOperatorOfTerms σ u ℓ ha z S =
      cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J ((ℓ (D.attachedIndex a)).curve (OnePoint.cylinderCoord (D.attachmentPoint a)).1))
        (fun z ↦ u (D.spherePoint ha z)) z := by
  ext v
  simp [sphereOperatorOfTerms_def, hS]

/-- For an empty family of terms, the thickened operator on a sphere is the Cauchy–Riemann
section. -/
@[simp]
theorem sphereOperatorOfTerms_of_isEmpty [IsEmpty ι] (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) {a : D.V} (ha : a ∉ range D.cylinders)
    (z : OnePoint ℂ)
    (S : ι → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))) :
    D.sphereOperatorOfTerms σ u ℓ ha z S =
      cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J ((ℓ (D.attachedIndex a)).curve (OnePoint.cylinderCoord (D.attachmentPoint a)).1))
        (fun z ↦ u (D.spherePoint ha z)) z :=
  D.sphereOperatorOfTerms_of_forall_eq_zero σ u ℓ ha z isEmptyElim

/-- **The difference of two thickened operators on a sphere** for the same map and flow lines and
two families of terms `S` and `S'` is the sum of the antilinear parts of the differences
`S α - S' α`: the Cauchy–Riemann sections cancel. -/
theorem sphereOperatorOfTerms_sub (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) {a : D.V} (ha : a ∉ range D.cylinders)
    (z : OnePoint ℂ)
    (S S' : ι → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))) :
    D.sphereOperatorOfTerms σ u ℓ ha z S - D.sphereOperatorOfTerms σ u ℓ ha z S' =
      LinearMap.toContinuousLinearMap (∑ α, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((ℓ (D.attachedIndex a)).curve
          (OnePoint.cylinderCoord (D.attachmentPoint a)).1)).almostComplexStructureAt
            (u (D.spherePoint ha z))).toLinearMap
        (S α - S' α)) := by
  rw [sphereOperatorOfTerms_def, sphereOperatorOfTerms_def, ← map_sub, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  simp only [map_sub]

/-- **The thickened operator on a sphere as an antilinear part.** For a map `u`, flow lines `ℓ`
and terms `S`, the thickened operator on a sphere is `½ (L + J ∘ L ∘ j)`, where `L` is the
differential of `u` on the sphere at `z` plus the sum of the terms, `J` the structure of the flow
line of the cylinder to which the sphere is attached, at the point of attachment, and `j` the
structure of the sphere. -/
theorem sphereOperatorOfTerms_eq_smul (u : D.punctured → M)
    (ℓ : Fin (D.length + 1) → SimplexFlowLine n) {a : D.V} (ha : a ∉ range D.cylinders)
    (z : OnePoint ℂ)
    (S : ι → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint ha z))) :
    D.sphereOperatorOfTerms σ u ℓ ha z S =
      (2⁻¹ : ℝ) • ((mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ u (D.spherePoint ha y)) z +
          ∑ α, LinearMap.toContinuousLinearMap (S α)) +
        (σ.J ((ℓ (D.attachedIndex a)).curve
          (OnePoint.cylinderCoord (D.attachmentPoint a)).1)).toEndomorphism
            (u (D.spherePoint ha z)) ∘L
          (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ u (D.spherePoint ha y)) z +
            ∑ α, LinearMap.toContinuousLinearMap (S α)) ∘L
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z) := by
  ext v
  simp [sphereOperatorOfTerms_def, cauchyRiemannSection_def, complexAntilinearPart_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap, map_sum, smul_add,
    Finset.smul_sum, Finset.sum_add_distrib]
  abel

end SymplecticGeometry.Floer.TrajectoryDomain

end
