/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.StructureDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereChartContinuity
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereRegularDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowStructureDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFrozenTerm
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The sphere linearization: the frozen structure and the motion of the structure

Let `v` be a variation of a thickened Floer trajectory `x` and `a` a sphere of its domain, attached
to the cylinder `i = x.domain.attachedIndex a` at the time `s₀`. The thickened operator on `a`
uses the structure `σ.J ((v.flowLine τ i).curve s₀)`, which moves with `τ`. This file splits the
sphere linearization `x.sphereLinearization w v ha z` into the derivative of the same family of
operators with the structure frozen at that of `x`, and an explicit term from the motion of the
structure:

* `Floer.ThickenedTrajectory.sphereStructureTerm`: for a direction `ċ` of the starting points, the
  term `½ • (J̇ ∘L L₀ ∘L j)` at `z`, where `J̇ = σ.flowStructureDeriv s₀ q (x.flowLine i 0) ċ` is
  the derivative of the structure at `q = x.u (x.domain.spherePoint ha z)`
  (`Variation.deriv_toEndomorphism_J_flowLine` for `ċ = deriv v.χ 0 i`), `L₀` is the differential
  at `z` of `x.u` on the sphere plus the regular terms of `x`
  (`ThickenedTrajectory.sphereDiffRegTerms`), and `j` is the structure of the sphere at `z`. It
  is linear in `ċ`, as `J̇` is (`ThickenedTrajectory.sphereStructureTerm_add`,
  `ThickenedTrajectory.sphereStructureTerm_smul`), and `ThickenedTrajectory.sphereStructureTermₗ`
  is that linear map;
* `Floer.ThickenedTrajectory.Variation.sphereLinearization_eq_sectionDeriv_add`: the sphere
  linearization is `StableMap.sectionDeriv` of
  `τ ↦ x.domain.sphereOperatorOfTerms σ (v.u τ) x.flowLine ha z (regular terms at τ)`, plus
  `x.sphereStructureTerm w ha (deriv v.χ 0 i) z`;
* `Floer.ThickenedTrajectory.isComplexAntilinear_sphereStructureTerm`: for any `ċ`, that
  term is complex antilinear from `j` to the structure of `x` at `q`, since `J̇` anticommutes with
  that structure (`JHSimplex.flowStructureDeriv_comp_toEndomorphism`) and `L₀` is complex linear
  (`ThickenedTrajectory.isComplexLinear_sphereDiffRegTerms`), its antilinear part being the
  thickened operator of `x`, which vanishes (`ThickenedTrajectory.sphereOperator_self`);
* `Floer.ThickenedTrajectory.contMDiff_sphereDiffRegTerms_tangentBundle` and
  `Floer.ThickenedTrajectory.contMDiff_sphereStructureTerm_tangentBundle`: `L₀` and
  `x.sphereStructureTerm w ha ċ`, for any `ċ`, are smooth on the sphere, as maps from its tangent
  bundle to that of `M`.

## Proof

The thickened operator on a sphere is the antilinear part of the differential plus the sum of the
terms (`TrajectoryDomain.sphereOperatorOfTerms_eq_smul`), so both families have the form
`½ (L τ + J ∘ L τ ∘ j)` of `StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp`, with
the parameter `τ` itself: in the first the structure is `σ.J ((v.flowLine τ i).curve s₀)`, in the
second it is frozen at `τ = 0`. Its hypotheses are
`Variation.contMDiffAt_inCoordinates_toEndomorphism_J_flowLine`,
`ThickenedTrajectory.continuousAt_sectionInChart_mfderiv_add_regSphereTerm` and
`Variation.differentiableAt_sectionInChart_sphereOperatorOfTerms_regSphereTerm`.

At `x`, the regular terms are the perturbation terms (`ThickenedTrajectory.regSphereTerm_self`),
so the smoothness of `L₀` is that of the differential of the map of the sphere
(`ContMDiff.contMDiff_tangentMap`) plus that of the perturbation terms
(`ThickeningDatum.contMDiff_spherePerturbation_tangentBundle`). The smoothness of the term from
the motion of the structure then follows from that of `J̇` in the point of `M`
(`JHSimplex.contMDiff_flowStructureDeriv_tangentBundle`) and of the structure of the sphere.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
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
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)

/-- The differential at `z` of `x.u` on the sphere `a`, plus the regular terms of `x` there:
the map whose antilinear part, for the structure of the sphere and that of the flow line of `x`
at the point of attachment, is the thickened operator `x.sphereOperator w x.u x.e x.flowLine`. -/
def sphereDiffRegTerms (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)) :=
  mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ x.u (x.domain.spherePoint ha y)) z +
    ∑ α : A, LinearMap.toContinuousLinearMap
      (x.regSphereTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) ha z)

theorem sphereDiffRegTerms_def (z : OnePoint ℂ) :
    x.sphereDiffRegTerms w ha z =
      mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ x.u (x.domain.spherePoint ha y)) z +
        ∑ α : A, LinearMap.toContinuousLinearMap
          (x.regSphereTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) ha z) :=
  (rfl)

/-- **The term from the motion of the structure on a sphere.** For a direction `ċ` of the starting
points, the map `½ • (J̇ ∘L L₀ ∘L j)` from the tangent space of the Riemann sphere at `z` to that
of `M` at `q = x.u (x.domain.spherePoint ha z)`. Here
`J̇ = σ.flowStructureDeriv s₀ q (x.flowLine i 0) ċ` is the derivative of the structure along the
flow line `i` to which `a` is attached, at its time of attachment `s₀`, `L₀` is
`x.sphereDiffRegTerms w ha z` and `j` is the structure of the Riemann sphere at `z`. -/
def sphereStructureTerm (ċ : Fin n → ℝ) (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)) :=
  (2⁻¹ : ℝ) • (σ.flowStructureDeriv (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
      (x.u (x.domain.spherePoint ha z)) (x.flowLine (x.domain.attachedIndex a) 0) ċ ∘L
    x.sphereDiffRegTerms w ha z ∘L
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z)

theorem sphereStructureTerm_def (ċ : Fin n → ℝ) (z : OnePoint ℂ) :
    x.sphereStructureTerm w ha ċ z =
      (2⁻¹ : ℝ) • (σ.flowStructureDeriv (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
          (x.u (x.domain.spherePoint ha z)) (x.flowLine (x.domain.attachedIndex a) 0) ċ ∘L
        x.sphereDiffRegTerms w ha z ∘L
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z) :=
  (rfl)

theorem sphereStructureTerm_apply (ċ : Fin n → ℝ) (z : OnePoint ℂ)
    (t : TangentSpace 𝓘(ℝ, ℂ) z) :
    x.sphereStructureTerm w ha ċ z t =
      (2⁻¹ : ℝ) • (σ.flowStructureDeriv (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
        (x.u (x.domain.spherePoint ha z)) (x.flowLine (x.domain.attachedIndex a) 0) ċ
        (x.sphereDiffRegTerms w ha z
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z t)) :
        E) :=
  (rfl)

/-- The term from the motion of the structure is additive in the direction `ċ`, since
`JHSimplex.flowStructureDeriv` is linear in it. -/
theorem sphereStructureTerm_add (ċ ċ' : Fin n → ℝ) (z : OnePoint ℂ) :
    x.sphereStructureTerm w ha (ċ + ċ') z =
      x.sphereStructureTerm w ha ċ z + x.sphereStructureTerm w ha ċ' z := by
  simp only [sphereStructureTerm_def, map_add, ContinuousLinearMap.add_comp, smul_add]
  -- The two sides differ only in the instances of the sum: on maps into `E`, the target of
  -- `flowStructureDeriv`, and on maps into the tangent space of `M`, which is `E`.
  rfl

/-- The term from the motion of the structure is homogeneous in the direction `ċ`, since
`JHSimplex.flowStructureDeriv` is linear in it. -/
theorem sphereStructureTerm_smul (t : ℝ) (ċ : Fin n → ℝ) (z : OnePoint ℂ) :
    x.sphereStructureTerm w ha (t • ċ) z = t • x.sphereStructureTerm w ha ċ z := by
  simp only [sphereStructureTerm_def, map_smul, ContinuousLinearMap.smul_comp, smul_smul]
  -- As in `sphereStructureTerm_add`, the right side is a scalar multiple of maps into the tangent
  -- space of `M`, so `smul_smul` does not rewrite it there; `exact` sees through the types.
  rw [mul_comm]
  exact (smul_smul t (2⁻¹ : ℝ) _).symm

/-- The term from the motion of the structure at `z`, as a linear map in the direction `ċ` of the
starting points (`sphereStructureTerm_add`, `sphereStructureTerm_smul`). -/
def sphereStructureTermₗ (z : OnePoint ℂ) :
    (Fin n → ℝ) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)) where
  toFun ċ := x.sphereStructureTerm w ha ċ z
  map_add' ċ ċ' := x.sphereStructureTerm_add w ha ċ ċ' z
  map_smul' t ċ := x.sphereStructureTerm_smul w ha t ċ z

@[simp]
theorem sphereStructureTermₗ_apply (z : OnePoint ℂ) (ċ : Fin n → ℝ) :
    x.sphereStructureTermₗ w ha z ċ = x.sphereStructureTerm w ha ċ z :=
  (rfl)

/-- The term from the motion of the structure vanishes in the direction `0`. -/
@[simp]
theorem sphereStructureTerm_zero (z : OnePoint ℂ) :
    x.sphereStructureTerm w ha 0 z = 0 := by
  simpa using x.sphereStructureTerm_smul w ha 0 0 z

/-- **The differential plus the regular terms of `x` is complex linear on a sphere**, from the
structure `j` of the sphere at `z` to the structure of the flow line of `x` at the point of
attachment, at `x.u (x.domain.spherePoint ha z)`: its antilinear part is the thickened operator of
`x`, which vanishes (`sphereOperator_self`). -/
theorem isComplexLinear_sphereDiffRegTerms (z : OnePoint ℂ) :
    IsComplexLinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z)
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).toEndomorphism
          (x.u (x.domain.spherePoint ha z)) :
        TangentSpace I (x.u (x.domain.spherePoint ha z)) →ₗ[ℝ]
          TangentSpace I (x.u (x.domain.spherePoint ha z)))
      (x.sphereDiffRegTerms w ha z).toLinearMap := by
  -- `½ (L + J ∘ L ∘ j)` is the thickened operator of `x`, which vanishes.
  have h0 := x.sphereOperator_self w ha z
  rw [sphereOperator_def, TrajectoryDomain.sphereOperatorOfTerms_eq_smul,
    ← sphereDiffRegTerms_def] at h0
  refine (isComplexLinear_iff_complexAntilinearPart_eq_zero
    (LinearMap.ext fun u ↦ congrArg (fun T ↦ T u) ((σ.J _).square_neg _)) _).2
    (LinearMap.ext fun v ↦ ?_)
  -- Both sides are `½ (L v + J (L (j v)))`, by the operations on continuous linear maps.
  rw [complexAntilinearPart_apply]
  exact congrArg (fun T ↦ T v) h0

/-- **The differential plus the regular terms of `x` is smooth on a sphere.** The map
`v ↦ (x.u (spherePoint ha z), x.sphereDiffRegTerms w ha z v)` from the tangent bundle of the
Riemann sphere to that of `M`, with `z` the base point of `v`, is smooth. -/
theorem contMDiff_sphereDiffRegTerms_tangentBundle :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞) fun v : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
      (⟨x.u (x.domain.spherePoint ha v.proj), x.sphereDiffRegTerms w ha v.proj v.snd⟩ :
        TangentBundle I M) := by
  -- At `x`, the regular terms are the perturbation terms (`regSphereTerm_self`), which are smooth
  -- jointly in the point and the target point.
  have hT : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, ∑ α : A, α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (x.e α)
          (x.φ α) (fun _ ↦ p.2) ha p.1.proj p.1.snd⟩ : TangentBundle I M) :=
    ContMDiff.sum_sectionAlong Finset.univ _ contMDiff_snd fun α _ ↦
      α.val.2.contMDiff_spherePerturbation_tangentBundle (x.start_lt_stop α) (x.marking α)
        (x.e α) (x.φ α) ha
  have hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) fun y ↦ x.u (x.domain.spherePoint ha y) := by
    simpa only [← PreTrajectory.sphereMap_apply] using x.contMDiff_sphereMap ha
  refine ((hu.contMDiff_tangentMap (m := (⊤ : ℕ∞)) (by simp)).add_sectionAlong
    (hT.comp (contMDiff_id.prodMk (hu.comp (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))))))).congr
      fun v ↦ ?_
  simp only [sphereDiffRegTerms_def, regSphereTerm_self, Function.comp_apply, id_eq, add_apply,
    sum_apply, LinearMap.coe_toContinuousLinearMap']
  congr 2
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ThickeningDatum.spherePerturbation_eq_const _ _ _ _ x.u]

/-- **The term from the motion of the structure is smooth on a sphere.** For a direction `ċ` of
the starting points, the map that sends a tangent vector `v` at `z` of the Riemann sphere to
`x.sphereStructureTerm w ha ċ z v`, at `x.u (spherePoint ha z)`, is smooth from the tangent bundle
of the Riemann sphere to that of `M`. -/
theorem contMDiff_sphereStructureTerm_tangentBundle (ċ : Fin n → ℝ) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞) fun v : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
      (⟨x.u (x.domain.spherePoint ha v.proj), x.sphereStructureTerm w ha ċ v.proj v.snd⟩ :
        TangentBundle I M) := by
  -- The structure of the Riemann sphere, applied to the tangent vectors, is smooth on its
  -- tangent bundle.
  have hj : ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ).tangent (⊤ : ℕ∞)
      fun v : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
        (⟨v.proj, (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism
          v.proj v.snd⟩ : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ)) :=
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).contMDiff_apply contMDiff_id
  refine ((contMDiff_const (c := (2⁻¹ : ℝ))).smul_totalSpace
    ((σ.contMDiff_flowStructureDeriv_tangentBundle
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
      (x.flowLine (x.domain.attachedIndex a) 0) ċ).comp
        ((x.contMDiff_sphereDiffRegTerms_tangentBundle w ha).comp hj))).congr fun v ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, sphereStructureTerm_apply]
  -- The right side is the left one with the projections `.proj` and `.snd` of the composed points
  -- of the tangent bundles, which are pairs `⟨_, _⟩`, not yet reduced.
  rfl

/-- **The term from the motion of the structure is antilinear.** For any direction `ċ` of the
starting points, `x.sphereStructureTerm w ha ċ z` is complex antilinear from the structure `j` of
the sphere at `z` to the structure of the flow line `i` of `x` at the point of attachment, at
`x.u (x.domain.spherePoint ha z)`. -/
theorem isComplexAntilinear_sphereStructureTerm (ċ : Fin n → ℝ) (z : OnePoint ℂ) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z)
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).toEndomorphism
          (x.u (x.domain.spherePoint ha z)) :
        TangentSpace I (x.u (x.domain.spherePoint ha z)) →ₗ[ℝ]
          TangentSpace I (x.u (x.domain.spherePoint ha z)))
      (x.sphereStructureTerm w ha ċ z).toLinearMap := by
  rw [sphereStructureTerm_def]
  set i := x.domain.attachedIndex a
  set s₀ := (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
  set q₀ := x.u (x.domain.spherePoint ha z)
  set J := (σ.J ((x.flowLine i).curve s₀)).toEndomorphism q₀
  set K : TangentSpace I q₀ →L[ℝ] TangentSpace I q₀ :=
    σ.flowStructureDeriv s₀ q₀ (x.flowLine i 0) ċ
  -- `K` anticommutes with `J`, since the flow line through `x.flowLine i 0` is `x.flowLine i`.
  have hKJ : K ∘L J = -(J ∘L K) := by
    have h := σ.flowStructureDeriv_comp_toEndomorphism s₀ q₀
      ((x.flowLine i).apply_mem_orderPolytope 0) ċ
    rwa [SimplexFlowLine.through_apply_zero_self] at h
  -- `flowStructureDeriv` is typed on the model `E` rather than on `TangentSpace I q₀`, so
  -- evaluating `hKJ` at a vector gives the antilinearity of `K` on the tangent space.
  have hK : IsComplexAntilinear (J : TangentSpace I q₀ →ₗ[ℝ] TangentSpace I q₀)
      (J : TangentSpace I q₀ →ₗ[ℝ] TangentSpace I q₀)
      (K : TangentSpace I q₀ →ₗ[ℝ] TangentSpace I q₀) :=
    isComplexAntilinear_of_apply fun y ↦ congrArg (fun T ↦ T y) hKJ
  exact (hK.comp_isComplexLinear ((x.isComplexLinear_sphereDiffRegTerms w ha z).comp
    (isComplexLinear_of_apply fun _ ↦ rfl))).smul (2⁻¹ : ℝ)

namespace Variation

variable {x} (v : x.Variation)

/-- **The sphere linearization splits into the derivative at the frozen structure and the motion
of the structure.** Let `v` be a variation of `x` and `a` a sphere of its domain attached to the
cylinder `i` at the time `s₀`. Then `x.sphereLinearization w v ha z` is the derivative
(`StableMap.sectionDeriv`) of the family
`τ ↦ x.domain.sphereOperatorOfTerms σ (v.u τ) x.flowLine ha z` of the regular terms of `v.e τ`,
`v.u τ` and `v.flowLine τ`, whose structure is that of `x`, plus the term
`x.sphereStructureTerm w ha (deriv v.χ 0 i) z` from the motion of the structure, whose `J̇` is the
derivative at `τ = 0` of the structure `σ.J ((v.flowLine τ i).curve s₀)`. -/
theorem sphereLinearization_eq_sectionDeriv_add (z : OnePoint ℂ) :
    x.sphereLinearization w v ha z =
      HAdd.hAdd
        (α := TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)))
        (β := TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)))
        (StableMap.sectionDeriv (I := I)
          (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
          (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2))
          (fun τ z' ↦ x.domain.sphereOperatorOfTerms σ (v.u τ) x.flowLine z'.1.prop z'.2
            fun α ↦ x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
              z'.1.prop z'.2)
          ⟨⟨a, ha⟩, z⟩)
        (x.sphereStructureTerm w ha (deriv v.χ 0 (x.domain.attachedIndex a)) z) := by
  set i := x.domain.attachedIndex a
  set s₀ := (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
  set jz := (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z
  have hu : MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ v.u τ (x.domain.spherePoint ha z)) 0 :=
    (v.isSmoothFamily_sphere.contMDiff_apply_left ⟨⟨a, ha⟩, z⟩).mdifferentiableAt (by simp)
  have key := StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp (I := I)
    (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ) (IP := 𝓘(ℝ))
    (u := fun τ (z' : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ) ↦
      v.u τ (x.domain.spherePoint z'.1.prop z'.2)) (z := ⟨⟨a, ha⟩, z⟩)
    (s := fun τ z' ↦ x.sphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) z'.1.prop z'.2)
    (s₀ := fun τ z' ↦ x.domain.sphereOperatorOfTerms σ (v.u τ) x.flowLine z'.1.prop z'.2
      fun α ↦ x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
        z'.1.prop z'.2)
    (fun τ q ↦ (σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism q) (y := id)
    (fun τ z' ↦ mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ v.u τ (x.domain.spherePoint z'.1.prop y)) z'.2 +
      ∑ α : A, LinearMap.toContinuousLinearMap
        (x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'.1.prop
          z'.2))
    jz
    ((v.contMDiffAt_inCoordinates_toEndomorphism_J_flowLine i s₀ _ 0
      (mem_extChartAt_source _)).mdifferentiableAt (by simp))
    mdifferentiableAt_id hu (continuousAt_sectionInChart_mfderiv_add_regSphereTerm w ha v z)
    (Filter.Eventually.of_forall fun τ ↦ ?_) (Filter.Eventually.of_forall fun τ ↦ ?_)
    (Or.inr (v.differentiableAt_sectionInChart_sphereOperatorOfTerms_regSphereTerm w ha z))
  · -- The derivative of the structure in `τ`, and the family `L` at `τ = 0`.
    have hJd : mfderiv (M' := E →L[ℝ] E) 𝓘(ℝ) 𝓘(ℝ, E →L[ℝ] E) (fun τ ↦
        (σ.J ((v.flowLine τ i).curve s₀)).toEndomorphism (v.u 0 (x.domain.spherePoint ha z)))
          (id 0) (mfderiv 𝓘(ℝ) 𝓘(ℝ) id 0 (1 : ℝ)) =
        σ.flowStructureDeriv s₀ (x.u (x.domain.spherePoint ha z)) (x.flowLine i 0)
          (deriv v.χ 0 i) := by
      refine ((v.hasDerivAt_toEndomorphism_J_flowLine i s₀
        (v.u 0 (x.domain.spherePoint ha z))).hasFDerivAt.mfderiv_apply _).trans ?_
      rw [mfderiv_id]
      simp only [v.u_zero]
      -- The identifications of the tangent spaces of `ℝ` and of `E →L[ℝ] E` with these spaces are
      -- identities, so the left side is `1 • J̇`.
      exact one_smul ℝ (σ.flowStructureDeriv s₀ (x.u (x.domain.spherePoint ha z)) (x.flowLine i 0)
        (deriv v.χ 0 i))
    have hL : (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ v.u 0 (x.domain.spherePoint ha y)) z +
        ∑ α : A, LinearMap.toContinuousLinearMap (x.regSphereTerm w α (v.e 0 α) (v.u 0)
          (x.domain.simplexCoord (v.flowLine 0)) ha z) : ℂ →L[ℝ] E) =
        x.sphereDiffRegTerms w ha z := by
      rw [sphereDiffRegTerms_def, v.u_zero, v.e_zero, v.flowLine_zero]
    dsimp only at key
    rw [sphereLinearization_def, key, hJd, hL, sphereStructureTerm_def]
    -- The two sides differ only in the base points of the tangent spaces of `M` in their types,
    -- `v.u 0` and `x.u` at the point, both of which are `E`.
    rfl
  · rw [sphereOperator_def, TrajectoryDomain.sphereOperatorOfTerms_eq_smul, id]
  · rw [TrajectoryDomain.sphereOperatorOfTerms_eq_smul, id, v.flowLine_zero]

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
