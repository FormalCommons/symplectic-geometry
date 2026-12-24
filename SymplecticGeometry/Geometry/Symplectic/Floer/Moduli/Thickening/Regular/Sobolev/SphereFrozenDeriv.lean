/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFrozenTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousLinearizedOperator
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Perturbation
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# The derivative of the frozen sphere operator along a variation

On a sphere `a` of a thickened Floer trajectory `x`, freeze the structure at
`J_a = σ.J ((x.flowLine (x.domain.attachedIndex a)).curve s₀)`, as in
`Sobolev/SphereFrozenTerm.lean`, and keep the perturbation terms of the data. Along a variation
`v` of `x`, this file computes the derivative at `τ = 0` of the operator
`∂bar_{J_a} (v.u τ) + ∑ α, (spherePerturbation of v.e τ α)^{0,1}` on the sphere: it is the
linearized operator of the inhomogeneous equation of the frozen term
`x.sphereFrozenTerm ha x.e` (`SymplecticGeometry.inhomogeneousLinearizedCauchyRiemannOperator`),
applied to the variation of `v.u` on the sphere, plus the antilinear parts of the perturbation
terms of `deriv v.e 0`. This is the piece of the comparison of the sphere linearization with a
real Cauchy–Riemann operator in which neither the structure nor the marks move.

The terms are packaged as a perturbation term of the Cauchy–Riemann equation on the spheres of
the domain (`SymplecticGeometry.StableMap.Perturbation`), as
`StableMap.ThickenedMap.frozenPerturbation` and `StableMap.Datum.pullbackPerturbation` package
them for stable maps, whose constructions this file follows:

* `Floer.ThickeningDatum.isPointwiseTerm_complexAntilinearPart_spherePerturbation`:
  at fixed vector `e`, the antilinear parts, for a structure `J`, of the perturbation term of a
  datum on the spheres at the constant maps are pointwise terms, by
  `ThickeningDatum.contMDiff_complexAntilinearPart_spherePerturbation_tangentBundle`;
* `ThickeningDatum.spherePullbackPerturbation`: the perturbation term with parameters in `α.E`
  that they give, linear in `e` (`ThickeningDatum.spherePerturbation_add`,
  `ThickeningDatum.spherePerturbation_smul`), by `StableMap.Perturbation.ofPointwiseLinear`;
* `Floer.ThickenedTrajectory.sphereFrozenPerturbation`: the sum over the data of `x` of these
  terms, each read on its own vector;
* `ThickenedTrajectory.delbar_add_sphereFrozenPerturbation_toFun`: `∂bar_J` plus that term is
  the operator of `∂bar_J` and the antilinear parts of the perturbation terms of the data, as
  `TrajectoryDomain.sphereOperatorOfTerms` writes it;
* `ThickenedTrajectory.sectionDeriv_sphereFrozen_eq`: the derivative above, from
  `StableMap.linearization_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_add`,
  whose hypothesis on the term at `x.e` is
  `ThickenedTrajectory.sum_complexAntilinearPart_spherePerturbation_eq_sphereFrozenTerm`;
* `ThickenedTrajectory.differentiableAt_sectionInChart_sphereFrozen`: the chart reading of the
  family is differentiable at `0`, which `StableMap.sectionDeriv_add` asks for to split the
  derivative of a sum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Proposition 3.1.1 and Appendix B.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set Bundle TauCeti TauCeti.NodalGluing
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I (⊤ : ℕ∞) M]

namespace ThickeningDatum

variable {ω : TauCeti.SmoothTwoForm I M} {k : ℕ} (α : ThickeningDatum ω k)
  {D : TrajectoryDomain} {a b : Fin (D.length + 2)} (h : a < b)
  {m : Marking (D.segment a b h).data (Fin 2 ⊕ Fin α.r)} {b₀ : α.chart.B}
  (J : SmoothAlmostComplexStructure I M)
  (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)

variable (m) in
/-- On the spheres of `D`, the antilinear parts, for the structure of the Riemann sphere and for
`J y`, of the perturbation term of a datum at the constant map with value `y` are pointwise
terms. -/
theorem isPointwiseTerm_complexAntilinearPart_spherePerturbation (e : α.E) :
    StableMap.Perturbation.IsPointwiseTerm J
      fun (z : Σ _ : {v // v ∉ range D.cylinders}, OnePoint ℂ) (y : M) ↦
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
            z.2).toLinearMap
          (J.almostComplexStructureAt y).toLinearMap
          (α.spherePerturbation h m e φ (fun _ ↦ y) z.1.prop z.2) :
            TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I y) where
  isComplexAntilinear z y :=
    isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
      (AlmostComplexStructure.square_neg _) _
  contMDiffOn_continuousLinearMapAt_comp z y₀ := by
    let A := DomainDependentHomSection.ofContMDiffTangentBundle
      (fun q : OnePoint ℂ × M ↦ LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          q.1).toLinearMap
        (J.almostComplexStructureAt q.2).toLinearMap
        (α.spherePerturbation h m e φ (fun _ ↦ q.2) z.1.prop q.1) :
          TangentSpace 𝓘(ℝ, ℂ) q.1 →ₗ[ℝ] TangentSpace I q.2))
      (α.contMDiff_complexAntilinearPart_spherePerturbation_tangentBundle h m J e φ z.1.prop)
    refine ((A.contMDiffOn_continuousLinearMapAt_comp_tangentHom z.2 y₀).of_le (by simp)).congr
      fun y _ ↦ ?_
    have hA : A.tangentHom (z.2, y) = LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap
        (α.spherePerturbation h m e φ (fun _ ↦ y) z.1.prop z.2) :
          TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I y) :=
      DomainDependentHomSection.tangentHom_ofContMDiffTangentBundle _ _ (z.2, y)
    rw [hA]

variable (m) in
/-- **The perturbation term of a datum on the spheres, for a structure `J`.** With parameters in
the obstruction space `α.E`, its value at a map `u` on the spheres of `D`, a point `z` and a
vector `e` is the antilinear part, for the structure of the Riemann sphere and for `J` at `u z`,
of the perturbation term `ThickeningDatum.spherePerturbation` of `e` at the constant map with
value `u z` (`spherePullbackPerturbation_toFun_apply`). It is the perturbation term of the
pointwise terms of `isPointwiseTerm_complexAntilinearPart_spherePerturbation`, which are linear
in `e`. -/
def spherePullbackPerturbation :
    StableMap.Perturbation (fun _ : {v // v ∉ range D.cylinders} ↦ OnePoint ℂ) α.E J :=
  StableMap.Perturbation.ofPointwiseLinear (T := fun z y ↦
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap ∘ₗ
      { toFun := fun e ↦ α.spherePerturbation h m e φ (fun _ ↦ y) z.1.prop z.2
        map_add' := fun e e' ↦ α.spherePerturbation_add h e e' φ _ z.1.prop z.2
        map_smul' := fun c e ↦ α.spherePerturbation_smul h c e φ _ z.1.prop z.2 })
    fun e ↦ α.isPointwiseTerm_complexAntilinearPart_spherePerturbation h m J φ e

/-- The value of the perturbation term of a datum on the spheres: the antilinear part, for `J` at
`u z`, of the perturbation term of `e` at the constant map with value `u z`. -/
@[simp]
theorem spherePullbackPerturbation_toFun_apply
    (u : (Σ _ : {v // v ∉ range D.cylinders}, OnePoint ℂ) → M)
    (z : Σ _ : {v // v ∉ range D.cylinders}, OnePoint ℂ) (e : α.E) :
    (α.spherePullbackPerturbation h m J φ).toFun u z e = LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt (u z)).toLinearMap
        (α.spherePerturbation h m e φ (fun _ ↦ u z) z.1.prop z.2)) := by
  rw [spherePullbackPerturbation, StableMap.Perturbation.ofPointwiseLinear_toFun_apply]
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap]

end ThickeningDatum

/-! ### The frozen perturbation term on the spheres of a thickened trajectory -/

variable [FiniteDimensional ℝ E] {ω : TauCeti.SmoothTwoForm I M} {n : ℕ}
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
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (J : SmoothAlmostComplexStructure I M)

/-- **The frozen perturbation term on the spheres of a thickened trajectory**, for a structure
`J` of `M`: the sum over the data `α` of `x` of their perturbation terms on the spheres
(`ThickeningDatum.spherePullbackPerturbation`), along the marking `x.marking α` and the
isomorphism `x.φ α`, each read on the `α`-th vector. Its value at a map `u`, a point `z` and
vectors `e` is the sum of the antilinear parts, for `J` at `u z`, of the perturbation terms of
the `e α` (`sphereFrozenPerturbation_toFun_apply`). -/
def sphereFrozenPerturbation :
    StableMap.Perturbation (fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (∀ α : A, α.val.2.E) J :=
  ∑ α : A, (α.val.2.spherePullbackPerturbation (x.start_lt_stop α) (x.marking α) J
    (x.φ α)).comp (ContinuousLinearMap.proj α)

/-- The value of the frozen perturbation term on the spheres: the sum over the data of the
antilinear parts, for `J` at `u z`, of the perturbation terms of the vectors `e α` at the
constant map with value `u z`. -/
@[simp]
theorem sphereFrozenPerturbation_toFun_apply
    (u : (Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ) → M)
    (z : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ) (e : ∀ α : A, α.val.2.E) :
    (x.sphereFrozenPerturbation J).toFun u z e = ∑ α : A, LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt (u z)).toLinearMap
        (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α)
          (fun _ ↦ u z) z.1.prop z.2)) := by
  simp [sphereFrozenPerturbation, sum_apply]

/-- **`∂bar_J` plus the frozen perturbation term is the sphere operator.** For a map `u` on the
punctured domain and vectors `e`, at a point `z` of a sphere, `∂bar_J` of `u` on the spheres plus
the frozen perturbation term of `e` is the operator of `∂bar_J` of `u` on the sphere plus the sum
over the data of the antilinear parts, for `J`, of their perturbation terms of the `e α` at `u`,
as `TrajectoryDomain.sphereOperatorOfTerms` writes it. -/
theorem delbar_add_sphereFrozenPerturbation_toFun (u : x.domain.punctured → M)
    (e : ∀ α : A, α.val.2.E) (z : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ) :
    StableMap.delbar J (fun w : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ ↦
        u (x.domain.spherePoint w.1.prop w.2)) z +
      (x.sphereFrozenPerturbation J).toFun
        (fun w ↦ u (x.domain.spherePoint w.1.prop w.2)) z e =
      LinearMap.toContinuousLinearMap
        ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
            (fun y ↦ u (x.domain.spherePoint z.1.prop y)) z.2 :
            TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint z.1.prop z.2))) +
          ∑ α : A, complexAntilinearPart
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
              (OnePoint ℂ)).almostComplexStructureAt z.2).toLinearMap
            (J.almostComplexStructureAt (u (x.domain.spherePoint z.1.prop z.2))).toLinearMap
            (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α) u
              z.1.prop z.2)) := by
  ext v
  simp only [sphereFrozenPerturbation_toFun_apply, StableMap.delbar_def,
    add_apply, sum_apply, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
    LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply,
    ← ThickeningDatum.spherePerturbation_eq_const _ _ _ _ u]

variable {x} {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)

/-- The chart reading of the frozen sphere operator along a variation `v`, at a point of the
sphere `a`, is differentiable at `0`. The operator is that of
`delbar_add_sphereFrozenPerturbation_toFun` for the structure `J_a` of the flow line at the point
of attachment of `a`, along the maps `v.u τ` and the vectors `v.e τ`. -/
theorem differentiableAt_sectionInChart_sphereFrozen (v : x.Variation) (z : OnePoint ℂ) :
    DifferentiableAt ℝ (StableMap.sectionInChart (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (v.u 0 (x.domain.spherePoint ha z))
      (fun τ w ↦ v.u τ (x.domain.spherePoint w.1.prop w.2))
      (fun τ w ↦ LinearMap.toContinuousLinearMap
        ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
            (fun y ↦ v.u τ (x.domain.spherePoint w.1.prop y)) w.2 :
            TangentSpace 𝓘(ℝ, ℂ) w.2 →ₗ[ℝ]
              TangentSpace I (v.u τ (x.domain.spherePoint w.1.prop w.2))) +
          ∑ α : A, complexAntilinearPart
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
              (OnePoint ℂ)).almostComplexStructureAt w.2).toLinearMap
            ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
                (v.u τ (x.domain.spherePoint w.1.prop w.2))).toLinearMap
            (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α) (x.φ α)
              (v.u τ) w.1.prop w.2)))
      ⟨⟨a, ha⟩, z⟩) 0 := by
  set J := σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
    (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)
  simp only [← delbar_add_sphereFrozenPerturbation_toFun]
  rw [StableMap.sectionInChart_add]
  exact (StableMap.differentiableAt_sectionInChart_delbar
      (u := fun τ (w : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ) ↦
        v.u τ (x.domain.spherePoint w.1.prop w.2)) J
      (v.isSmoothFamily_sphere.contMDiffAt (n := 2) ⟨a, ha⟩ (0, z))).add
    ((x.sphereFrozenPerturbation J).differentiableAt_sectionInChart _ v.e ⟨⟨a, ha⟩, z⟩
      v.isSmoothFamily_sphere v.contDiff_e)

open scoped ContDiff in
/-- **The derivative of the frozen sphere operator along a variation.** Let `v` be a variation of
a thickened trajectory `x`, `a` a sphere of its domain, `J_a` the structure of the flow line at
the point of attachment of `a`, `f` a smooth map that agrees with `x.u` on the sphere, and `ξ` the
section of `J_a.pullbackComplexStructure f` whose reading through `fiberEquiv` is the variation
of `v.u` on the sphere. Then at `z` the derivative at `τ = 0` of the operator `∂bar_{J_a}` of
`v.u τ` on the sphere plus the antilinear parts, for `J_a`, of the perturbation terms of the
vectors `v.e τ α` at `v.u τ`, is the linearized operator at `f` of the inhomogeneous equation
of the frozen term `x.sphereFrozenTerm ha x.e`, applied to `ξ` and read through `fiberEquiv`,
plus the antilinear parts, for `J_a` at `x.u`, of the perturbation terms of the vectors
`deriv v.e 0 α`. -/
theorem sectionDeriv_sphereFrozen_eq (v : x.Variation) {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
    (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
    {ξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure f).Fiber y}
    (hξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
        f).fiberEquiv y (ξ y) =
      StableMap.variation I (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ w ↦ v.u τ (x.domain.spherePoint w.1.prop w.2)) ⟨⟨a, ha⟩, y⟩)
    (z : OnePoint ℂ) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    StableMap.sectionDeriv (I := I) (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (fun τ w ↦ v.u τ (x.domain.spherePoint w.1.prop w.2))
      (fun τ w ↦ LinearMap.toContinuousLinearMap
        ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
            (fun y ↦ v.u τ (x.domain.spherePoint w.1.prop y)) w.2 :
            TangentSpace 𝓘(ℝ, ℂ) w.2 →ₗ[ℝ]
              TangentSpace I (v.u τ (x.domain.spherePoint w.1.prop w.2))) +
          ∑ α : A, complexAntilinearPart
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
              (OnePoint ℂ)).almostComplexStructureAt w.2).toLinearMap
            ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
                (v.u τ (x.domain.spherePoint w.1.prop w.2))).toLinearMap
            (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α) (x.φ α)
              (v.u τ) w.1.prop w.2)))
      ⟨⟨a, ha⟩, z⟩ w =
      HAdd.hAdd (α := TangentSpace I (x.u (x.domain.spherePoint ha z)))
        (β := TangentSpace I (x.u (x.domain.spherePoint ha z)))
        (((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            f).fiberEquiv z
          (inhomogeneousLinearizedCauchyRiemannOperator f
            (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
            (x.sphereFrozenTerm ha x.e) ξ z w))
        (∑ α : A, complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (OnePoint ℂ)).almostComplexStructureAt z).toLinearMap
          ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
            (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
              (x.u (x.domain.spherePoint ha z))).toLinearMap
          (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (deriv v.e 0 α) (x.φ α)
            x.u ha z) w) := by
  set J := σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
    (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)
  have hη (u : (Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ) → M) :
      (x.sphereFrozenPerturbation J).toFun u ⟨⟨a, ha⟩, z⟩ (v.e 0) =
        (x.sphereFrozenTerm ha x.e).val.tangentHom (z, u ⟨⟨a, ha⟩, z⟩) := by
    rw [sphereFrozenPerturbation_toFun_apply, sphereFrozenTerm_tangentHom, map_sum, v.e_zero]
  have h := StableMap.linearization_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_add
    le_top (x.sphereFrozenTerm ha x.e) (x.sphereFrozenPerturbation J) v.isSmoothFamily_sphere
    v.contDiff_e hη (fun y ↦ by rw [hf y, v.u_zero]) hξ w
  have hfam : (fun τ w ↦ StableMap.delbar J
        (fun w : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ ↦
          v.u τ (x.domain.spherePoint w.1.prop w.2)) w +
      (x.sphereFrozenPerturbation J).toFun
        (fun w ↦ v.u τ (x.domain.spherePoint w.1.prop w.2)) w (v.e τ)) =
      fun τ w ↦ LinearMap.toContinuousLinearMap
        ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
            (fun y ↦ v.u τ (x.domain.spherePoint w.1.prop y)) w.2 :
            TangentSpace 𝓘(ℝ, ℂ) w.2 →ₗ[ℝ]
              TangentSpace I (v.u τ (x.domain.spherePoint w.1.prop w.2))) +
          ∑ α : A, complexAntilinearPart
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
              (OnePoint ℂ)).almostComplexStructureAt w.2).toLinearMap
            (J.almostComplexStructureAt (v.u τ (x.domain.spherePoint w.1.prop w.2))).toLinearMap
            (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α) (x.φ α)
              (v.u τ) w.1.prop w.2)) :=
    funext fun τ ↦ funext fun w ↦ x.delbar_add_sphereFrozenPerturbation_toFun J (v.u τ) (v.e τ) w
  rw [StableMap.linearization_def, hfam] at h
  refine h.trans ?_
  congr 1
  rw [sphereFrozenPerturbation_toFun_apply, sum_apply]
  -- The terms at `v.u 0` are those at `x.u`; `v.u 0` also occurs in the types of the tangent
  -- spaces, so it is generalized before the substitution.
  have h0 := v.u_zero
  generalize v.u 0 = u₀ at h0 ⊢
  subst h0
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap',
    ThickeningDatum.spherePerturbation_eq_const _ _ _ _ x.u]

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
