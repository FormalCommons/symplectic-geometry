/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousPerturbation
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Solution
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackTangentBundle
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The frozen inhomogeneous term on the spheres of a thickened Floer trajectory

On a sphere `a` of a thickened Floer trajectory `x`, a component of its domain that is not a
cylinder, the thickened equation is the Cauchy–Riemann equation for the structure
`J_a = σ.J ((x.flowLine (x.domain.attachedIndex a)).curve s₀)`, `s₀` the coordinate `s` of the
point at which `a` is attached to its cylinder, perturbed by the antilinear parts of the
perturbation terms `ThickeningDatum.spherePerturbation` of the data. At fixed vectors `e` of the
obstruction spaces these terms depend on the map only through its value at the point, so their
sum is an inhomogeneous term on `a × M` in the sense of McDuff–Salamon, Appendix B. This is the
Floer counterpart of `StableMap.ThickenedMap.frozenInhomogeneousTerm`, and the statements and
proofs follow those of `StableMap/Thickening/Regular/FrozenTerm.lean`:

* `SymplecticGeometry.contMDiff_complexAntilinearPart_tangentBundle`: for a family of real
  linear maps `P z q : T_z X → T_q M` on a complex manifold `X` that is smooth from `TX × M` to
  `TM`, so is its complex-antilinear part for the structure of `X` and an almost complex
  structure `J` of `M` at `q`; the proof is that of
  `StableMap.Datum.contMDiff_complexAntilinearPart_pullback_tangentBundle`, for any such family.
* `SymplecticGeometry.Floer.ThickeningDatum.contMDiff_spherePerturbation_tangentBundle`: the
  perturbation term of a datum on a sphere, at the constant map with value `q`, is smooth in this
  sense, jointly in the point of the sphere and in `q`, by
  `SymplecticGeometry.CurveChart.contMDiff_pullback_tangentBundle` on the segment and since it
  vanishes off it; and so is its antilinear part
  (`ThickeningDatum.contMDiff_complexAntilinearPart_spherePerturbation_tangentBundle`).
  At a point `z` the term depends on the map only through its value at `z`
  (`ThickeningDatum.spherePerturbation_eq_const`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.sphereFrozenTerm`: the inhomogeneous term for
  `J_a` on the component `⟨a, ha⟩` of the spheres of `x`, whose value at `(y, q)` is the sum of
  those antilinear parts (`sphereFrozenTerm_tangentHom`), built with
  `TauCeti.DomainDependentHomSection.ofContMDiffTangentBundle`. Along any map `u`, the sum of the
  antilinear parts of the terms at `y` is its value at `(y, u (spherePoint ha y))`
  (`sum_complexAntilinearPart_spherePerturbation_eq_sphereFrozenTerm`), the hypothesis of
  `StableMap.linearization_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_add`.
* `ThickenedTrajectory.solvesInhomogeneousCauchyRiemannAt_sphereFrozenTerm`: at the vectors
  `x.e`, the map `x.u` on the sphere solves the inhomogeneous Cauchy–Riemann equation of that
  term at every point, which is the thickened equation on the sphere.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix B.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set Bundle TauCeti TauCeti.NodalGluing
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

section AntilinearPart

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]

/-- **The antilinear part of a smooth family of linear maps is smooth.** Let `P z q` be real
linear maps from `T_z X` to `T_q M`, for a complex manifold `X`, such that
`(v, q) ↦ (q, P z q v)`, with `z` the base point of `v`, is smooth from `TX × M` to `TM`. Then
the same holds for the complex-antilinear part of `P z q` for the complex structure of `X` at `z`
and an almost complex structure `J` of `M` at `q`. -/
theorem contMDiff_complexAntilinearPart_tangentBundle (J : SmoothAlmostComplexStructure I M)
    (P : ∀ (z : X) (q : M), TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I q)
    (hP : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) X × M ↦
        (⟨p.2, P p.1.proj p.2 p.1.snd⟩ : TangentBundle I M)) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) X × M ↦
        (⟨p.2, complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).almostComplexStructureAt
            p.1.proj).toLinearMap
          (J.almostComplexStructureAt p.2).toLinearMap (P p.1.proj p.2) p.1.snd⟩ :
            TangentBundle I M) := by
  -- The complex structure of `X`, applied to the tangent vectors, is smooth on `TX`.
  have hj : ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ).tangent (⊤ : ℕ∞)
      fun v : TangentBundle 𝓘(ℝ, ℂ) X ↦ (⟨v.proj,
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ X) v.proj v.snd⟩ :
          TangentBundle 𝓘(ℝ, ℂ) X) :=
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toEndomorphism.contMDiff.comp
      (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ)))).clm_bundle_apply contMDiff_id
  -- The family on the rotated vector, and `J` at `q` applied to it.
  have h2 : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) X × M ↦
        (⟨p.2, P p.1.proj p.2
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X) p.1.proj p.1.snd)⟩ :
            TangentBundle I M) :=
    hP.comp ((hj.comp contMDiff_fst).prodMk contMDiff_snd)
  have hJ := (J.toEndomorphism.contMDiff.comp contMDiff_snd).clm_bundle_apply h2
  refine ((contMDiff_const (c := (2⁻¹ : ℝ))).smul_totalSpace (hP.add_sectionAlong hJ)).congr
    fun p ↦ ?_
  rw [complexAntilinearPart_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  simp only [ContinuousLinearMap.coe_coe]

end AntilinearPart

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I (⊤ : ℕ∞) M]

namespace ThickeningDatum

variable {ω : TauCeti.SmoothTwoForm I M} {k : ℕ} (α : ThickeningDatum ω k)
  {D : TrajectoryDomain} {a b : Fin (D.length + 2)} (h : a < b)
  {m : Marking (D.segment a b h).data (Fin 2 ⊕ Fin α.r)} {b₀ : α.chart.B}

/-- The perturbation term of a datum on a sphere at `z` depends on the map `u` only through its
value at the point `z` of the sphere. -/
theorem spherePerturbation_eq_const (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    α.spherePerturbation h m e φ u hv z =
      α.spherePerturbation h m e φ (fun _ ↦ u (D.spherePoint hv z)) hv z := by
  rw [spherePerturbation_def, spherePerturbation_def]

variable (m) in
/-- **The perturbation term of a datum on a sphere is smooth in the point and the target
point.** On a component `v` of `D` that is not a cylinder, the map that sends a tangent vector
`w` at `z` and a point `q` of `M` to the value on `w` of the perturbation term
`α.spherePerturbation h m e φ` at the constant map with value `q`, at `z`, is smooth from
`T(OnePoint ℂ) × M` to `TM`. -/
theorem contMDiff_spherePerturbation_tangentBundle (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) {v : D.V}
    (hv : v ∉ range D.cylinders) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, α.spherePerturbation h m e φ (fun _ ↦ p.2) hv p.1.proj p.1.snd⟩ :
          TangentBundle I M) := by
  by_cases hvs : v ∈ D.segmentSet a b
  · refine (α.chart.contMDiff_pullback_tangentBundle
      (α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property)
      (α.chart.perturbationForms_le_relativeFormsVanishingNear_nodes (α.perturbation e).property)
      φ (⟨v, hvs⟩ : D.segmentSet a b)).congr fun p ↦ ?_
    rw [spherePerturbation_def, TrajectoryDomain.segmentSphereTerm_of_mem _ hvs]
  · refine ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd).congr fun p ↦ ?_
    rw [spherePerturbation_of_notMem _ _ _ _ _ hv hvs]
    simp only [Function.comp_apply, zeroSection, LinearMap.zero_apply]

variable (m) in
/-- **The antilinear part of the perturbation term on a sphere is smooth in the point and the
target point.** On a component `v` of `D` that is not a cylinder, the map that sends a tangent
vector `w` at `z` and a point `q` of `M` to the value on `w` of the complex-antilinear part, for
the structure of the Riemann sphere and for `J` at `q`, of the perturbation term at the constant
map with value `q`, is smooth from `T(OnePoint ℂ) × M` to `TM`. -/
theorem contMDiff_complexAntilinearPart_spherePerturbation_tangentBundle
    (J : SmoothAlmostComplexStructure I M) (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) {v : D.V}
    (hv : v ∉ range D.cylinders) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
            p.1.proj).toLinearMap
          (J.almostComplexStructureAt p.2).toLinearMap
          (α.spherePerturbation h m e φ (fun _ ↦ p.2) hv p.1.proj) p.1.snd⟩ :
            TangentBundle I M) :=
  contMDiff_complexAntilinearPart_tangentBundle J
    (fun z q ↦ α.spherePerturbation h m e φ (fun _ ↦ q) hv z)
    (α.contMDiff_spherePerturbation_tangentBundle h m e φ hv)

end ThickeningDatum

/-! ### The frozen term on a sphere of a thickened trajectory -/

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
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q h 𝔰 A) {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)

/-- **The frozen inhomogeneous term on a sphere.** Let `x` be a thickened trajectory, `a` a
component of its domain that is not a cylinder, and `e` vectors of the obstruction spaces of its
data. With `J_a` the structure of the flow line of the cylinder to which `a` is attached, at the
coordinate `s` of the point of attachment, this is the inhomogeneous term for `J_a` on the
component `⟨a, ha⟩` of the spheres of `x` whose value at `(y, q)` is the sum over the data `α`
of the antilinear parts, for the structure of the Riemann sphere and for `J_a` at `q`, of the
perturbation terms `ThickeningDatum.spherePerturbation` of `e α` at the constant map with value
`q`, at `y` (`sphereFrozenTerm_tangentHom`). It is smooth by
`ThickeningDatum.contMDiff_complexAntilinearPart_spherePerturbation_tangentBundle`, and
antilinear since antilinear parts are. -/
def sphereFrozenTerm (e : ∀ α : A, α.val.2.E) :
    StableMap.ComponentInhomogeneousTerm (fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)) ⊤ ⟨a, ha⟩ :=
  ⟨DomainDependentHomSection.ofContMDiffTangentBundle
      (fun y ↦ LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          y.1).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            y.2).toLinearMap
        (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α)
          (fun _ ↦ y.2) ha y.1)))
      (by
        refine (ContMDiff.sum_sectionAlong Finset.univ _ contMDiff_snd fun (α : A) _ ↦
          α.val.2.contMDiff_complexAntilinearPart_spherePerturbation_tangentBundle
            (x.start_lt_stop α) (x.marking α)
            (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)) (e α) (x.φ α) ha).congr
          fun p ↦ ?_
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply]),
    (mem_inhomogeneousTerms_iff_tangentHom_isComplexAntilinear _ _ _).2 fun y ↦ by
      simp only [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt,
        ContMDiffAlmostComplexStructureFamily.freeze_const,
        DomainDependentHomSection.tangentHom_ofContMDiffTangentBundle,
        LinearMap.coe_toContinuousLinearMap]
      exact Finset.sum_induction _ (IsComplexAntilinear _ _) (fun _ _ ↦ .add)
        isComplexAntilinear_zero fun α _ ↦ isComplexAntilinear_complexAntilinearPart
          (AlmostComplexStructure.square_neg _) (AlmostComplexStructure.square_neg _) _⟩

/-- The value of the frozen inhomogeneous term on a sphere at `(y, q)`: the sum over the data of
the antilinear parts, for `J_a` at `q`, of the perturbation terms at the constant map with value
`q`, at `y`. -/
@[simp]
theorem sphereFrozenTerm_tangentHom (e : ∀ α : A, α.val.2.E) (y : OnePoint ℂ × M) :
    (x.sphereFrozenTerm ha e).val.tangentHom y =
      LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          y.1).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            y.2).toLinearMap
        (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α)
          (fun _ ↦ y.2) ha y.1)) :=
  DomainDependentHomSection.tangentHom_ofContMDiffTangentBundle _ _ y

/-- Along any map `u` on the punctured domain, the sum over the data of the antilinear parts, for
`J_a`, of the perturbation terms of the vectors `e` on the sphere `a` at `y` is the frozen
inhomogeneous term at `(y, u (spherePoint ha y))`. -/
theorem sum_complexAntilinearPart_spherePerturbation_eq_sphereFrozenTerm
    (e : ∀ α : A, α.val.2.E) (u : x.domain.punctured → M) (y : OnePoint ℂ) :
    ∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          y).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (u (x.domain.spherePoint ha y))).toLinearMap
        (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (e α) (x.φ α) u ha y) =
      ((x.sphereFrozenTerm ha e).val.tangentHom (y, u (x.domain.spherePoint ha y)) :
        TangentSpace 𝓘(ℝ, ℂ) y →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha y))) := by
  simp only [sphereFrozenTerm_tangentHom, LinearMap.coe_toContinuousLinearMap,
    ThickeningDatum.spherePerturbation_eq_const _ _ _ _ u]

/-- **The map of a thickened trajectory solves the inhomogeneous equation of its frozen term on
each sphere.** On a component `a` of the domain that is not a cylinder, the map
`y ↦ x.u (spherePoint ha y)` solves `∂bar_{J_a} f + ν(·, f) = 0` at every point, for the frozen
inhomogeneous term `ν` at the vectors `x.e`: this is the thickened equation on the sphere. -/
theorem solvesInhomogeneousCauchyRiemannAt_sphereFrozenTerm (y : OnePoint ℂ) :
    SolvesInhomogeneousCauchyRiemannAt (x.sphereFrozenTerm ha x.e)
      (fun y ↦ x.u (x.domain.spherePoint ha y)) y := by
  rw [solvesInhomogeneousCauchyRiemannAt_iff]
  ext v
  have h := congrArg (· v) (x.cauchyRiemannSection_add_sphere a ha y)
  have h2 := LinearMap.congr_fun
    (x.sum_complexAntilinearPart_spherePerturbation_eq_sphereFrozenTerm ha x.e x.u y) v
  simp only [TrajectoryDomain.sphereOperatorOfTerms_def, LinearMap.coe_toContinuousLinearMap',
    LinearMap.add_apply, h2] at h
  simpa using h

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
