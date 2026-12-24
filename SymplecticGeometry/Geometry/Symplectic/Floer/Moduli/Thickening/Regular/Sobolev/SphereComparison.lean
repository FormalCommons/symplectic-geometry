/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFiniteTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereStructureSplit
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The sphere linearization as a Cauchy–Riemann operator plus a term of finite rank

Let `x` be a thickened Floer trajectory and `a` a sphere of its domain, attached to the cylinder
`i` at the time `s₀`, and let `J_a = σ.J ((x.flowLine i).curve s₀)` be the structure of the flow
line there. Along a variation `v` of `x`, the linearization `x.sphereLinearization w v ha` of the
thickened operator on `a` is the linearized operator of the inhomogeneous Cauchy–Riemann equation
of the frozen term `x.sphereFrozenTerm ha x.e` for `J_a`, a smooth real Cauchy–Riemann operator on
the bundle `J_a.pullbackComplexStructure f`, `f` the map `x.u` on `a`, plus a term of finite rank
whose values are smooth `(0,1)`-forms. This is the form that
`StableMap.ThickenedMap.linearizationSplitting` gives on a component of a stable map; here the
term of finite rank also sees the motion of the structure with the starting point of the flow
line.

## Main definitions and results

* `Floer.ThickenedTrajectory.sphereSplittingTerm x w ha z`: the term of finite rank at the point
  `z` of the sphere `a`, linear in `((vs, ċ), ė)`, the values `vs` of a variation at the extra
  marks, the directions `ċ` of the starting points of the flow lines and the directions `ė` of
  the vectors of the obstruction spaces: `x.sphereFiniteTerm w ha z` plus
  `½ • (J̇ ∘L L₀ ∘L j)`, for `J̇` the derivative of the structure of the flow line in the direction
  `ċ i` (`JHSimplex.flowStructureDeriv`), `L₀ = x.sphereDiffRegTerms w ha z` and `j` the
  structure of the Riemann sphere at `z`. It is smooth on the sphere
  (`contMDiff_sphereSplittingTerm`) and its values are complex antilinear
  (`isComplexAntilinear_sphereSplittingTerm`).
* `Floer.ThickenedTrajectory.sphereLinearization_eq_add`: along a variation `v`, the sphere
  linearization at `z` is `inhomogeneousLinearizedCauchyRiemannOperator f J_a` of the frozen term,
  applied to the section `ξ` of `J_a.pullbackComplexStructure f` that reads the variation of
  `v.u`, read through `fiberEquiv`, plus `sphereSplittingTerm` of the variation of `v.u` at the
  extra marks, of `deriv v.c 0` and of `deriv v.e 0`.
* `Floer.ThickenedTrajectory.isRealCauchyRiemannOperator_sphereFrozenTerm` and
  `Floer.ThickenedTrajectory.contMDiffCovariantDerivativeOn_sphereFrozenTerm`: that operator is a
  real Cauchy–Riemann operator, and sends smooth sections to smooth one-forms.
* `Floer.ThickenedTrajectory.sphereSplittingForm x G w hf`: the term of finite rank as a linear
  map into the smooth one-forms with values in `J_a.pullbackComplexStructure f`
  (`SmoothAlmostComplexStructure.pullbackFormSectionₗ`), whose values are `(0,1)`-forms
  (`isZeroOneForm_sphereSplittingForm`) and which reads in `TM` as `sphereSplittingTerm`
  (`fiberEquiv_sphereSplittingForm_apply`), as the fields `K` and `isZeroOneForm` of
  `StableMap.LinearizationSplitting` ask.

## Proof

The sphere linearization is the derivative at the frozen structure plus `½ • (J̇ ∘L L₀ ∘L j)`
(`Variation.sphereLinearization_eq_sectionDeriv_add`), and the derivative at the frozen structure
is the inhomogeneous linearized operator plus `sphereFiniteTerm`
(`Variation.sectionDeriv_sphereOperatorOfTerms_regSphereTerm_eq`). The map `x.u` solves the
inhomogeneous equation of the frozen term on the sphere
(`solvesInhomogeneousCauchyRiemannAt_sphereFrozenTerm`), so the operator is a smooth real
Cauchy–Riemann operator by
`isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator`
and `contMDiffCovariantDerivativeOn_inhomogeneousLinearizedCauchyRiemannOperator`, as in
`StableMap.ThickenedMap.linearizationSplitting`. The smoothness and antilinearity of the term of
finite rank are those of its two summands (`contMDiff_sphereFiniteTerm`,
`contMDiff_smul_flowStructureDeriv_comp_tangentBundle`, `isComplexAntilinear_sphereFiniteTerm`,
`isComplexAntilinear_smul_flowStructureDeriv_comp`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Proposition 3.1.1.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set Bundle TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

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

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)

open scoped ContDiff VectorBundle.ComplexToReal

/-! ### The term of finite rank -/

/-- **The term of finite rank of the sphere linearization**, on the sphere `a` at the point `z`:
on tangent vectors `vs` of `M` at the values of `x.u` at the extra marks, directions `ċ` of the
starting points of the flow lines and directions `ė` of the vectors of the obstruction spaces,
the finite term at the frozen structure `x.sphereFiniteTerm w ha z ((vs, ċ), ė)` plus
`½ • (J̇ ∘L L₀ ∘L j)`, where `J̇ = σ.flowStructureDeriv s₀ q (x.flowLine i 0) (ċ i)` is the
derivative of the structure of the flow line `i` to which `a` is attached, at its time of
attachment `s₀` and at `q = x.u (spherePoint ha z)`, `L₀ = x.sphereDiffRegTerms w ha z` and `j`
is the structure of the Riemann sphere at `z`. -/
def sphereSplittingTerm (z : OnePoint ℂ) :
    (((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ)) ×
      (∀ α : A, α.val.2.E)) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)) where
  toFun Q := HAdd.hAdd
    (α := TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)))
    (β := TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)))
    (x.sphereFiniteTerm w ha z Q)
    ((2⁻¹ : ℝ) • (σ.flowStructureDeriv (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
        (x.u (x.domain.spherePoint ha z)) (x.flowLine (x.domain.attachedIndex a) 0)
        (Q.1.2 (x.domain.attachedIndex a)) ∘L x.sphereDiffRegTerms w ha z ∘L
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z))
  map_add' Q Q' := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, ContinuousLinearMap.add_comp,
      smul_add]
    abel
  map_smul' t Q := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      ContinuousLinearMap.smul_comp, RingHom.id_apply]
    rw [smul_comm (2⁻¹ : ℝ) t]
    exact (smul_add t _ _).symm

/-- The value of the term of finite rank on a sphere: the finite term at the frozen structure
plus `½ • (J̇ ∘L L₀ ∘L j)`, for the derivative `J̇` of the structure in the direction `ċ i` of the
starting point of the flow line to which the sphere is attached. -/
theorem sphereSplittingTerm_apply (z : OnePoint ℂ)
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    x.sphereSplittingTerm w ha z Q = HAdd.hAdd
      (α := TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)))
      (β := TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)))
      (x.sphereFiniteTerm w ha z Q)
      ((2⁻¹ : ℝ) • (σ.flowStructureDeriv (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
          (x.u (x.domain.spherePoint ha z)) (x.flowLine (x.domain.attachedIndex a) 0)
          (Q.1.2 (x.domain.attachedIndex a)) ∘L x.sphereDiffRegTerms w ha z ∘L
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z)) :=
  (rfl)

/-- **The term of finite rank is smooth on the sphere.** For fixed `Q = ((vs, ċ), ė)`, the map
`v ↦ (x.u (spherePoint ha z), sphereSplittingTerm x w ha z Q v)` from the tangent bundle of the
Riemann sphere to that of `M`, with `z` the base point of `v`, is smooth. -/
theorem contMDiff_sphereSplittingTerm
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞) fun v : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
      (⟨x.u (x.domain.spherePoint ha v.proj), x.sphereSplittingTerm w ha v.proj Q v.snd⟩ :
        TangentBundle I M) :=
  ((x.contMDiff_sphereFiniteTerm w ha Q).add_sectionAlong
    (x.contMDiff_smul_flowStructureDeriv_comp_tangentBundle w ha
      (Q.1.2 (x.domain.attachedIndex a)))).congr fun v ↦ by
    -- After unfolding, the sum of continuous linear maps is evaluated pointwise. Its two summands
    -- are typed with different targets, `E` and the tangent space of `M`, so `add_apply` does
    -- not rewrite it; it holds by definition.
    rw [sphereSplittingTerm_apply]
    rfl

/-- **The values of the term of finite rank are complex antilinear**, for the structure of the
Riemann sphere at `z` and for `J_a` at `x.u (spherePoint ha z)`. -/
theorem isComplexAntilinear_sphereSplittingTerm (z : OnePoint ℂ)
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
        z).toLinearMap
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
          (x.u (x.domain.spherePoint ha z))).toLinearMap
      (x.sphereSplittingTerm w ha z Q).toLinearMap := by
  rw [sphereSplittingTerm_apply]
  -- The linear map of a sum of continuous linear maps is the sum of their linear maps by
  -- definition; `ContinuousLinearMap.toLinearMap_add` does not match the sum, whose summands are
  -- typed with different targets, `E` and the tangent space of `M`.
  refine IsComplexAntilinear.add (x.isComplexAntilinear_sphereFiniteTerm w ha z Q) ?_
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] using
    x.isComplexAntilinear_smul_flowStructureDeriv_comp w ha (Q.1.2 (x.domain.attachedIndex a)) z

/-! ### The splitting of the sphere linearization -/

variable {x w ha}

/-- **The sphere linearization is a Cauchy–Riemann operator plus a term of finite rank.** Let `v`
be a variation of a thickened trajectory `x`, `a` a sphere of its domain, `J_a` the structure of
the flow line at the point of attachment of `a`, `f` a smooth map that agrees with `x.u` on the
sphere, and `ξ` the section of `J_a.pullbackComplexStructure f` whose reading through
`fiberEquiv` is the variation of `v.u` on the sphere. At the point `z` of `a`, the linearization
`x.sphereLinearization w v ha z` of the thickened operator is the linearized operator at `f` of
the inhomogeneous equation of the frozen term `x.sphereFrozenTerm ha x.e`, applied to `ξ` and
read through `fiberEquiv`, plus the term of finite rank `x.sphereSplittingTerm w ha z` of the
variation of `v.u` at the extra marks, of `deriv v.c 0` and of `deriv v.e 0`. That operator is a
smooth real Cauchy–Riemann operator (`isRealCauchyRiemannOperator_sphereFrozenTerm`,
`contMDiffCovariantDerivativeOn_sphereFrozenTerm`), and the values of the term of finite rank
are smooth `(0,1)`-forms (`contMDiff_sphereSplittingTerm`,
`isComplexAntilinear_sphereSplittingTerm`). -/
theorem sphereLinearization_eq_add (v : x.Variation)
    {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
    {ξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure f).Fiber y}
    (hξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
        f).fiberEquiv y (ξ y) =
      StableMap.variation I (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2)) ⟨⟨a, ha⟩, y⟩)
    (z : OnePoint ℂ) (ζ : TangentSpace 𝓘(ℝ, ℂ) z) :
    x.sphereLinearization w v ha z ζ =
      HAdd.hAdd (α := TangentSpace I (x.u (x.domain.spherePoint ha z)))
        (β := TangentSpace I (x.u (x.domain.spherePoint ha z)))
        (((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            f).fiberEquiv z
          (inhomogeneousLinearizedCauchyRiemannOperator f
            (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
            (x.sphereFrozenTerm ha x.e) ξ z ζ))
        (x.sphereSplittingTerm w ha z
          ((fun z' ↦ v.mapVariation z', deriv v.c 0), deriv v.e 0) ζ) := by
  rw [v.sphereLinearization_eq_sectionDeriv_add, sphereSplittingTerm_apply]
  -- The sums of continuous linear maps of both sides are evaluated at `ζ` by definition; their
  -- summands are typed with different targets, `E` and the tangent space of `M`, which
  -- `add_apply` does not match.
  refine (congrArg (fun y : TangentSpace I (x.u (x.domain.spherePoint ha z)) ↦ y + _)
    (v.sectionDeriv_sphereOperatorOfTerms_regSphereTerm_eq hf hξ z ζ)).trans ?_
  exact add_assoc (G := TangentSpace I (x.u (x.domain.spherePoint ha z))) _ _ _

/-! ### The Cauchy–Riemann operator and the term of finite rank as forms -/

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]

/-- A smooth map that agrees with `x.u` on the sphere `a` solves the inhomogeneous equation of the
frozen term at the vectors `x.e` at every point. -/
theorem solvesInhomogeneousCauchyRiemannAt_sphereFrozenTerm_of_eq
    {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
    (y : OnePoint ℂ) :
    SolvesInhomogeneousCauchyRiemannAt (x.sphereFrozenTerm ha x.e) f y := by
  rw [show ⇑f = fun y ↦ x.u (x.domain.spherePoint ha y) from funext hf]
  exact x.solvesInhomogeneousCauchyRiemannAt_sphereFrozenTerm ha y

/-- **The operator on a sphere is a real Cauchy–Riemann operator.** For a smooth map `f` that
agrees with `x.u` on the sphere `a`, the linearized operator at `f` of the inhomogeneous equation
of the frozen term `x.sphereFrozenTerm ha x.e`, for the structure `J_a`, is a real Cauchy–Riemann
operator on `J_a.pullbackComplexStructure f`, with model fibre `G`. -/
theorem isRealCauchyRiemannOperator_sphereFrozenTerm
    {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y)) :
    IsRealCauchyRiemannOperator G (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (inhomogeneousLinearizedCauchyRiemannOperator f
        (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
        (x.sphereFrozenTerm ha x.e)) :=
  isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator (G := G) (f := f)
    (hn := le_top)
    (hf := solvesInhomogeneousCauchyRiemannAt_sphereFrozenTerm_of_eq hf)

/-- **The operator on a sphere is smooth.** For a smooth map `f` that agrees with `x.u` on the
sphere `a`, the linearized operator at `f` of the inhomogeneous equation of the frozen term
`x.sphereFrozenTerm ha x.e` sends smooth sections of `J_a.pullbackComplexStructure f` to smooth
one-forms. -/
theorem contMDiffCovariantDerivativeOn_sphereFrozenTerm
    {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y)) :
    ContMDiffCovariantDerivativeOn G ∞
      (inhomogeneousLinearizedCauchyRiemannOperator f
        (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
        (x.sphereFrozenTerm ha x.e)) univ :=
  contMDiffCovariantDerivativeOn_inhomogeneousLinearizedCauchyRiemannOperator (G := G) (f := f)
    (hf := solvesInhomogeneousCauchyRiemannAt_sphereFrozenTerm_of_eq hf)

variable (x w) in
/-- **The term of finite rank as smooth forms.** For a smooth map `f` that agrees with `x.u` on
the sphere `a`, the linear map that sends `Q = ((vs, ċ), ė)` to the smooth one-form
`z ↦ x.sphereSplittingTerm w ha z Q` on the Riemann sphere, read in the complex bundle
`J_a.pullbackComplexStructure f` (`SmoothAlmostComplexStructure.pullbackFormSectionₗ`). -/
def sphereSplittingForm
    {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y)) :
    (((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ)) ×
      (∀ α : A, α.val.2.E)) →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ]
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            f).Fiber y⟯ :=
  (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
    (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackFormSectionₗ G f
    (fun y ↦ x.sphereSplittingTerm w ha y)
    fun Q ↦ (x.contMDiff_sphereSplittingTerm w ha Q).congr fun v ↦ by rw [hf]

/-- The term of finite rank as forms, read in `TM` through `fiberEquiv`, is
`sphereSplittingTerm`. -/
theorem fiberEquiv_sphereSplittingForm_apply
    {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E))
    (y : OnePoint ℂ) (ζ : TangentSpace 𝓘(ℝ, ℂ) y) :
    ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
        f).fiberEquiv y (x.sphereSplittingForm w G hf Q y ζ) =
      x.sphereSplittingTerm w ha y Q ζ :=
  SmoothAlmostComplexStructure.fiberEquiv_pullbackFormSectionₗ_apply
    (T := fun y ↦ x.sphereSplittingTerm w ha y) Q y ζ

/-- **The values of the term of finite rank are `(0,1)`-forms**, for the structure of the Riemann
sphere. -/
theorem isZeroOneForm_sphereSplittingForm
    {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E))
    (y : OnePoint ℂ) :
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).IsZeroOneForm
      (x.sphereSplittingForm w G hf Q y) :=
  (SmoothAlmostComplexStructure.isZeroOneForm_pullbackFormSectionₗ_apply_iff _ Q y).2
    (hf y ▸ x.isComplexAntilinear_sphereSplittingTerm w ha y Q)

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
