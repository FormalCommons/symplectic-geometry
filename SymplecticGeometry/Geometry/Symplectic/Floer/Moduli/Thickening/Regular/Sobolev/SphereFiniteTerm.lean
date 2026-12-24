/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.SimplexCoordDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFrozenDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SimplexCoordDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereMarkDeriv
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The finite term of the sphere derivative at a frozen structure

On a sphere `a` of a thickened Floer trajectory `x`, freeze the structure at
`J_a = σ.J ((x.flowLine (x.domain.attachedIndex a)).curve s₀)`, as in
`Sobolev/SphereFrozenTerm.lean`. Along a variation, the derivative of the thickened operator on
`a` is the linearized operator of the frozen inhomogeneous term plus a term of finite rank, which
depends on the variation only through its values at the extra marks of the data, the velocity of
the starting points of the flow lines and the velocity of the vectors of the obstruction spaces.
This file defines that term and proves the splitting; it is the Floer counterpart of
`StableMap.ThickenedMap.extraMarks`, `StableMap.ThickenedMap.markVelocity`,
`StableMap.ThickenedMap.splittingTerm` and
`StableMap.ThickenedMap.linearization_regPerturbation_eq`, whose definitions and proofs it
follows.

## Main definitions and results

* `Floer.ThickenedTrajectory.extraMarks x`: the finite set of the extra marks
  `x.extraMarkPoint α k` of all the data, as points of the punctured domain.
* `Floer.ThickenedTrajectory.markVelocity x α`: the linear map that sends tangent vectors `vs` of
  `M` at the values of `x.u` at the extra marks and directions `ċ` of the starting points of the
  flow lines to the tuple whose `k`-th entry is `x.markDirectionL α k` of the vector at the `k`-th
  extra mark and of `x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0)` of `ċ` at that mark.
* `Floer.ThickenedTrajectory.Variation.markVelocity_eq`: along a variation `v`, the velocity of
  the extra marks `Variation.markVelocity v α`, which `Variation.hasMFDerivAt_markDirection`
  shows is the velocity of their motion, is `markVelocity x α` of the variation of `v.u` at the
  extra marks and of `deriv v.c 0`.
* `Floer.ThickenedTrajectory.sphereFiniteTerm x w ha z`: the term of finite rank at the point `z`
  of the sphere `a`, linear in `((vs, ċ), ė)`: the antilinear part, for the structure of the
  Riemann sphere and for `J_a`, of the sum over the data `α` of the perturbation term of `ė α` at
  `x.u` (`ThickeningDatum.spherePerturbation`) and of the reading on `a` of the mark term of
  `x.e α` in the direction `markVelocity x α (vs, ċ)`; its smoothness on the sphere
  (`contMDiff_sphereFiniteTerm`) and the complex antilinearity of its values
  (`isComplexAntilinear_sphereFiniteTerm`).
* `Floer.ThickenedTrajectory.Variation.sectionDeriv_sphereOperatorOfTerms_regSphereTerm_eq`:
  along a variation `v`, the derivative at `τ = 0` of the thickened operator on `a` with the
  structure frozen at `J_a` and the regular terms moving is
  `inhomogeneousLinearizedCauchyRiemannOperator` of the frozen term `x.sphereFrozenTerm ha x.e`,
  read through `fiberEquiv`, plus `sphereFiniteTerm` of the variation of `v.u` at the extra
  marks, of `deriv v.c 0` and of `deriv v.e 0`. The operator splits into the frozen operator,
  whose derivative is `ThickenedTrajectory.sectionDeriv_sphereFrozen_eq`, and the antilinear
  parts of the mark terms, whose derivative is `Variation.sectionDeriv_sphereMarkTerms`; the
  chart readings of both are differentiable, so `StableMap.sectionDeriv_add` applies.

The smoothness of the reading of the mark term on the sphere is
`ThickenedTrajectory.contMDiff_segmentSphereTerm_markTermIn_tangentBundle`, in
`Regular/MarkTerm.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set Bundle TauCeti TauCeti.NodalGluing
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.fst.val) (periodicSolutionLoop p.fst.val)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-! ### The extra marks and their velocity -/

open Classical in
/-- **The extra marks** of a thickened trajectory `x`: the finite set of the points
`x.extraMarkPoint α k` of the punctured domain, over all data `α` and all indices `k`. -/
def extraMarks : Finset x.domain.punctured :=
  Finset.univ.biUnion fun α : A ↦ Finset.univ.image fun k ↦ x.extraMarkPoint α k

/-- A point lies in the extra marks of `x` exactly when it is the `k`-th extra mark of some datum
`α`. -/
@[simp]
theorem mem_extraMarks_iff (z : x.domain.punctured) :
    z ∈ x.extraMarks ↔ ∃ (α : A) (k : Fin α.val.2.r), x.extraMarkPoint α k = z := by
  classical
  simp [extraMarks]

/-- The `k`-th extra mark of a datum lies in the extra marks of `x`. -/
theorem extraMarkPoint_mem_extraMarks (α : A) (k : Fin α.val.2.r) :
    x.extraMarkPoint α k ∈ x.extraMarks :=
  (x.mem_extraMarks_iff _).2 ⟨α, k, rfl⟩

/-- **The velocity of the auxiliary marks of a datum**, from tangent vectors `vs` of `M` at the
values of `x.u` at the extra marks and directions `ċ` of the starting points of the flow lines:
the tuple whose `k`-th entry is `ThickenedTrajectory.markDirectionL α k` applied to the vector of
`vs` at the `k`-th extra mark and to the derivative of the simplex coordinate in the starting
points (`TrajectoryDomain.simplexCoordDeriv`), at that mark, applied to `ċ`. Applied to the
variation of `v.u` at the extra marks and to `deriv v.c 0`, for a variation `v`, it gives
`Variation.markVelocity v α`, the velocity of the extra marks along `v`
(`Variation.markVelocity_eq`). -/
def markVelocity (α : A) :
    ((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ))
      →ₗ[ℝ] Fin α.val.2.r → ℂ :=
  LinearMap.pi fun k ↦ (x.markDirectionL α k).toLinearMap ∘ₗ
    ((LinearMap.proj (R := ℝ) (φ := fun z : x.extraMarks ↦ TangentSpace I (x.u z))
        ⟨_, x.extraMarkPoint_mem_extraMarks α k⟩ ∘ₗ LinearMap.fst ℝ _ _).prod
      ((x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) (x.extraMarkPoint α k)).toLinearMap ∘ₗ
        LinearMap.snd ℝ _ _))

@[simp]
theorem markVelocity_apply (α : A)
    (vs : ∀ z : x.extraMarks, TangentSpace I (x.u z))
    (ċ : Fin (x.domain.length + 1) → Fin n → ℝ) (k : Fin α.val.2.r) :
    x.markVelocity α (vs, ċ) k = x.markDirectionL α k
      (vs ⟨_, x.extraMarkPoint_mem_extraMarks α k⟩,
        x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) (x.extraMarkPoint α k) ċ) :=
  (rfl)

variable {x} in
/-- **The velocity of the marks along a variation.** Along a variation `v` of `x`, the velocity of
the extra marks of a datum `α` (`Variation.markVelocity v α`, the velocity at `0` of their motion
by `Variation.hasMFDerivAt_markDirection`) is the linear map `markVelocity x α` applied to the
variation of `v.u` at the extra marks and to `deriv v.c 0`. -/
theorem Variation.markVelocity_eq (v : x.Variation) (α : A) :
    v.markVelocity α = x.markVelocity α (fun z ↦ v.mapVariation z, deriv v.c 0) := by
  funext k
  rw [v.markVelocity_apply, (v.hasDerivAt_displacement_simplexCoordDeriv _).deriv]
  exact (x.markVelocity_apply α (fun z ↦ v.mapVariation z) (deriv v.c 0) k).symm

/-! ### The finite term on a sphere -/

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) {a : x.domain.V}
  (ha : a ∉ range x.domain.cylinders)

/-- **The sum of finite rank on a sphere**, before its antilinear part is taken: on the sphere `a`
at the point `z`, on tangent vectors `vs` of `M` at the values of `x.u` at the extra marks,
directions `ċ` of the starting points of the flow lines and directions `ė` of the vectors of the
obstruction spaces, the sum over the data `α` of the perturbation term of `ė α` at `x.u`
(`ThickeningDatum.spherePerturbation`) and of the reading on `a`
(`TrajectoryDomain.segmentSphereTerm`) of the mark term of `x.e α` in the direction
`markVelocity x α (vs, ċ)` (`ThickenedTrajectory.markTermIn`), as a real linear map. -/
def sphereFiniteSum (z : OnePoint ℂ) :
    (((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ)) ×
      (∀ α : A, α.val.2.E)) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)) :=
  ∑ α : A, (α.val.2.spherePerturbationLinearMap (x.start_lt_stop α) (x.marking α) (x.φ α) x.u
      ha z ∘ₗ LinearMap.proj α ∘ₗ LinearMap.snd ℝ _ _ +
    (x.domain.segmentSphereTermLinearMap (x.start_lt_stop α) a z ∘ₗ
        LinearMap.pi fun z' ↦ ContinuousLinearMap.coeLM ℝ ∘ₗ
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.spherePoint ha z))).toLinearMap) ∘ₗ
      x.markVelocity α ∘ₗ LinearMap.fst ℝ _ _)

@[simp]
theorem sphereFiniteSum_apply (z : OnePoint ℂ)
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    x.sphereFiniteSum w ha z Q =
      ∑ α : A, (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (Q.2 α) (x.φ α) x.u
        ha z + x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.spherePoint ha z))
            (x.markVelocity α Q.1)).toLinearMap) a z) := by
  rw [sphereFiniteSum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [LinearMap.add_apply]
  simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply,
    ThickeningDatum.spherePerturbationLinearMap_apply, LinearMap.fst_apply,
    TrajectoryDomain.segmentSphereTermLinearMap_apply]
  refine congrArg (_ + ·) (congrArg (fun f ↦ TrajectoryDomain.segmentSphereTerm _ f a z)
    (funext fun z' ↦ ?_))
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply,
    ContinuousLinearMap.coe_coe]

/-- **The term of finite rank of the sphere derivative at a frozen structure**, on the sphere `a`
at the point `z`: the antilinear part, for the structure of the Riemann sphere at `z` and for
`J_a` at `x.u (spherePoint ha z)`, of the sum `sphereFiniteSum x w ha z`. The antilinear part is
taken by `TauCeti.complexAntilinearPartContinuousLinearMap`. -/
def sphereFiniteTerm (z : OnePoint ℂ) :
    (((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ)) ×
      (∀ α : A, α.val.2.E)) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)) :=
  (complexAntilinearPartContinuousLinearMap (V := ℂ) (W := E)
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toEndomorphism z)
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).toEndomorphism
          (x.u (x.domain.spherePoint ha z)))).toLinearMap ∘ₗ
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ x.sphereFiniteSum w ha z

/-- The value of the finite term on a sphere: the antilinear part, for the structure of the
Riemann sphere at `z` and for `J_a` at `x.u (spherePoint ha z)`, of the sum over the data of the
perturbation terms of `ė α` at `x.u` and of the readings on `a` of the mark terms of `x.e α` in
the directions `markVelocity x α (vs, ċ)`. -/
@[simp]
theorem sphereFiniteTerm_apply (z : OnePoint ℂ)
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    x.sphereFiniteTerm w ha z Q = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
        z).toLinearMap
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
          (x.u (x.domain.spherePoint ha z))).toLinearMap
      (∑ α : A, (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (Q.2 α) (x.φ α) x.u
        ha z + x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.spherePoint ha z))
            (x.markVelocity α Q.1)).toLinearMap) a z))) := by
  rw [sphereFiniteTerm]
  -- `LinearMap.comp_apply` does not match the composite through the coercions here, so the
  -- composite is applied by unification in `trans`.
  refine (SmoothAlmostComplexStructure.complexAntilinearPartContinuousLinearMap_toEndomorphism_apply
    _ _ z _ _).trans ?_
  exact congrArg (fun L ↦ LinearMap.toContinuousLinearMap (complexAntilinearPart _ _ L))
    ((LinearMap.coe_toContinuousLinearMap _).trans (x.sphereFiniteSum_apply w ha z Q))

/-- **The finite term is smooth on the sphere.** For fixed `Q = ((vs, ċ), ė)`, the map
`v ↦ (x.u (spherePoint ha z), sphereFiniteTerm x w ha z Q v)` from the tangent bundle of the
Riemann sphere to that of `M`, with `z` the base point of `v`, is smooth. -/
theorem contMDiff_sphereFiniteTerm
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞) fun v : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
      (⟨x.u (x.domain.spherePoint ha v.proj), x.sphereFiniteTerm w ha v.proj Q v.snd⟩ :
        TangentBundle I M) := by
  -- The sum over the data, jointly in the point and the target point.
  have hT : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, (∑ α : A, (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (Q.2 α)
          (x.φ α) (fun _ ↦ p.2) ha p.1.proj + x.domain.segmentSphereTerm (x.start_lt_stop α)
            (fun z' ↦ (x.markTermIn w α (x.e α) z' p.2 (x.markVelocity α Q.1)).toLinearMap) a
              p.1.proj)) p.1.snd⟩ : TangentBundle I M) := by
    refine (ContMDiff.sum_sectionAlong Finset.univ _ contMDiff_snd fun (α : A) _ ↦
      (α.val.2.contMDiff_spherePerturbation_tangentBundle (x.start_lt_stop α) (x.marking α)
        (Q.2 α) (x.φ α) ha).add_sectionAlong
      (x.contMDiff_segmentSphereTerm_markTermIn_tangentBundle w α (x.e α)
        (x.markVelocity α Q.1) a)).congr fun p ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.add_apply]
  refine ((contMDiff_complexAntilinearPart_tangentBundle
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
    (fun z q ↦ ∑ α : A, (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (Q.2 α)
      (x.φ α) (fun _ ↦ q) ha z + x.domain.segmentSphereTerm (x.start_lt_stop α)
        (fun z' ↦ (x.markTermIn w α (x.e α) z' q (x.markVelocity α Q.1)).toLinearMap) a z))
    hT).comp
    (contMDiff_id.prodMk ((x.contMDiff_sphereMap ha).comp
      (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ)))))).congr fun v ↦ ?_
  simp only [Function.comp_apply, id_eq, PreTrajectory.sphereMap_apply, sphereFiniteTerm_apply,
    LinearMap.coe_toContinuousLinearMap', ← ThickeningDatum.spherePerturbation_eq_const _ _ _ _ x.u]

/-- **The values of the finite term are complex antilinear**, for the structure of the Riemann
sphere at `z` and for `J_a` at `x.u (spherePoint ha z)`. -/
theorem isComplexAntilinear_sphereFiniteTerm (z : OnePoint ℂ)
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
        z).toLinearMap
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
          (x.u (x.domain.spherePoint ha z))).toLinearMap
      (x.sphereFiniteTerm w ha z Q).toLinearMap := by
  rw [sphereFiniteTerm_apply, LinearMap.coe_toContinuousLinearMap]
  exact isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
    (AlmostComplexStructure.square_neg _) _

/-! ### The sphere derivative at a frozen structure -/

variable {x w ha} in
open scoped ContDiff in
/-- **The sphere derivative at a frozen structure.** Let `v` be a variation of a thickened
trajectory `x`, `a` a sphere of its domain, `J_a` the structure of the flow line at the point of
attachment of `a`, `f` a smooth map that agrees with `x.u` on the sphere, and `ξ` the section of
`J_a.pullbackComplexStructure f` whose reading through `fiberEquiv` is the variation of `v.u` on
the sphere. At the point `z` of `a`, the derivative at `τ = 0` (`StableMap.sectionDeriv`, on the
sphere components) of the thickened operator on `a` with the flow lines of `x`, so with the
structure `J_a` fixed, and with the regular terms of the vectors `v.e τ` at the map `v.u τ` and
the simplex coordinate of the flow lines `v.flowLine τ`, is the linearized operator at `f` of the
inhomogeneous equation of the frozen term `x.sphereFrozenTerm ha x.e`, applied to `ξ` and read
through `fiberEquiv`, plus the finite term `x.sphereFiniteTerm w ha z` of the variation of `v.u`
at the extra marks, of `deriv v.c 0` and of `deriv v.e 0`. -/
theorem Variation.sectionDeriv_sphereOperatorOfTerms_regSphereTerm_eq (v : x.Variation)
    {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
    {ξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure f).Fiber y}
    (hξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
        f).fiberEquiv y (ξ y) =
      StableMap.variation I (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2)) ⟨⟨a, ha⟩, y⟩)
    (z : OnePoint ℂ) (ζ : TangentSpace 𝓘(ℝ, ℂ) z) :
    StableMap.sectionDeriv (I := I) (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2))
      (fun τ z' ↦ x.domain.sphereOperatorOfTerms σ (v.u τ) x.flowLine z'.1.prop z'.2
        fun α ↦ x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
          z'.1.prop z'.2)
      ⟨⟨a, ha⟩, z⟩ ζ =
      HAdd.hAdd (α := TangentSpace I (x.u (x.domain.spherePoint ha z)))
        (β := TangentSpace I (x.u (x.domain.spherePoint ha z)))
        (((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            f).fiberEquiv z
          (inhomogeneousLinearizedCauchyRiemannOperator f
            (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
            (x.sphereFrozenTerm ha x.e) ξ z ζ))
        (x.sphereFiniteTerm w ha z
          ((fun z' ↦ v.mapVariation z', deriv v.c 0), deriv v.e 0) ζ) := by
  have hu : ContinuousAt (fun τ ↦ v.u τ (x.domain.spherePoint ha z)) 0 :=
    (v.contMDiff_u_apply (x.domain.spherePoint ha z)).continuous.continuousAt
  -- At the point, the operator is the frozen operator plus the antilinear parts of the mark
  -- terms, whose derivatives are `sectionDeriv_sphereFrozen_eq` and `sectionDeriv_sphereMarkTerms`.
  have hsplit := StableMap.sectionDeriv_add (I := I)
    (u := fun τ (z' : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ) ↦
      v.u τ (x.domain.spherePoint z'.1.prop z'.2)) (z := ⟨⟨a, ha⟩, z⟩) hu
    (differentiableAt_sectionInChart_sphereFrozen ha v z)
    (v.hasDerivAt_sectionInChart_sphereMarkTerms w ha z).differentiableAt
  refine (congrArg (fun L ↦ L ζ) ((StableMap.sectionDeriv_congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ ?_)).trans hsplit)).trans ?_
  · simp only [TrajectoryDomain.sphereOperatorOfTerms_def, regSphereTerm_def, map_add,
      Finset.sum_add_distrib, add_assoc]
  rw [add_apply, sectionDeriv_sphereFrozen_eq ha v hf hξ z ζ,
    v.sectionDeriv_sphereMarkTerms w ha z]
  simp only [v.markVelocity_eq]
  refine (add_assoc _ _ _).trans (congrArg (HAdd.hAdd _) ?_)
  rw [sphereFiniteTerm_apply]
  -- Over `ℂ →ₗ[ℝ] E`, which the tangent spaces of the statement unfold to, the antilinear part
  -- of a sum of terms is the sum of their antilinear parts.
  have key (Φ : (ℂ →ₗ[ℝ] E) →ₗ[ℝ] ℂ →ₗ[ℝ] E) (P S : A → ℂ →ₗ[ℝ] E) (ζ' : ℂ) :
      ∑ d, Φ (P d) ζ' + LinearMap.toContinuousLinearMap (∑ d, Φ (S d)) ζ' =
        LinearMap.toContinuousLinearMap (Φ (∑ d, (P d + S d))) ζ' := by
    simp only [map_sum, map_add, Finset.sum_add_distrib, sum_apply, add_apply,
      LinearMap.coe_toContinuousLinearMap']
  exact key _ _ _ ζ

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
