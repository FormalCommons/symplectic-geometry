/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Hom.Variation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Hom.MarkTerm
import SymplecticGeometry.Analysis.Calculus.FDeriv.Equiv
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart

/-!
# The thickened operators and their linearizations under an isomorphism

Let `f : x ⟶ y` be an isomorphism of thickened Floer trajectories, with isomorphism of domains
`ε = PreTrajectory.Iso.domainIso f.val.hom` and homeomorphism of punctured domains
`ι = TrajectoryDomain.puncturedHomeomorph ε`, and let `w` be a family of unfoldings at the points
`y.b α`, carried to the points `x.b α` along `ThickenedTrajectory.Iso.b_eq`. This file shows that
the thickened operators of `Regular/Linearization.lean`, and their linearizations along a
variation, correspond under `f`. On a cylinder `f` is the translation by
`PreTrajectory.Iso.cylinderShift f.val.hom i` in `s`, so the flow lines are translated with it; on
a sphere component `a` it is the biholomorphism `ε.toIso.componentDiffeomorph a`, so the
operators are composed with its real differential. This is the step, on the side of the
operators, of the invariance of the regular locus under isomorphisms ([Pardon2016], §10 and
Appendix C); the step on the side of the variations is `ThickenedTrajectory.Variation.map`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.cylinderOperator_comp_puncturedHomeomorph`: the
  thickened operator of `x` on the cylinder `i` at `z`, for a map `u ∘ ι` and flow lines `ℓ`, is
  that of `y` for `u` and flow lines `ℓ'` at `(z.1 + cylinderShift f i, z.2)`, when each `ℓ' i`
  translated by `cylinderShift f i` is `ℓ i`. The Floer operator is moved by
  `TauCeti.SmoothTwoForm.floerOperator_comp_add_right`, the simplex coordinate by
  `PreTrajectory.Iso.simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd`, and the regular
  terms by `ThickenedTrajectory.regCylinderTerm_comp_puncturedHomeomorph`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.sphereOperator_comp_puncturedHomeomorph`: the
  thickened operator of `x` at the point `z` of a component `a` that is not a cylinder is that of
  `y` at `ε.toIso.componentDiffeomorph a z`, composed with the real differential of that
  biholomorphism at `z`. The structure of the sphere is that of the flow line at its point of
  attachment, which `TrajectoryDomain.cylinderCoord_attachmentPoint_vertexEquiv` moves by the
  same translation; the Cauchy–Riemann section is moved by Tau Ceti's
  `TauCeti.cauchyRiemannSection_comp_of_isPseudoholomorphicAt_right`, the antilinear parts of the
  regular terms by `TauCeti.IsComplexLinear.complexAntilinearPart_comp_right` and
  `ThickenedTrajectory.regSphereTerm_comp_puncturedHomeomorph`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.cylinderLinearization_map`: the linearization of
  `y` along `Variation.map f v` on the cylinder `i` at `(s + cylinderShift f i, t)` is that of `x`
  along `v` at `(s, t)`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.sphereLinearization_map`: the linearization of
  `y` along `Variation.map f v` at `ε.toIso.componentDiffeomorph a z`, composed with the real
  differential of that biholomorphism at `z`, is that of `x` along `v` at `z`.

The proofs on the spheres adapt `SymplecticGeometry.StableMap.delbar_comp_iso` and
`SymplecticGeometry.StableMap.linearization_comp_iso`, the same steps for an isomorphism of nodal
curves, to one sphere component and to a structure that moves with the flow lines. Unlike
`SymplecticGeometry.StableMap.sectionDeriv_comp`, the derivative on a sphere asks for no
differentiability of the family in the parameter: composing with the differential of a
biholomorphism is a continuous linear equivalence, which commutes with the derivative
(`deriv_comp_continuousLinearEquiv`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C, the regular locus of the setup for gluing.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter HomotopyGroup Set TauCeti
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
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x y : ThickenedTrajectory σ p q h 𝔰 A}

/-- **The thickened operator on a cylinder under an isomorphism.** For an isomorphism `f : x ⟶ y`
of thickened trajectories, with homeomorphism of punctured domains `ι`, a family `w` of unfoldings
at the points `y.b α`, transported along `Iso.b_eq` to the points `x.b α`, a map `u` on the
punctured domain of `y`, vectors `e` of the obstruction spaces, and flow lines `ℓ` of the cylinders
of `x` and `ℓ'` of those of `y` such that `ℓ' i` translated by `cylinderShift f i` is `ℓ i`, the
thickened operator of `x` for `u ∘ ι`, `e` and `ℓ` on the cylinder `i` at `z` is that of `y` for
`u`, `e` and `ℓ'` on the cylinder of the same index at `(z.1 + cylinderShift f i, z.2)`. -/
theorem cylinderOperator_comp_puncturedHomeomorph (f : x ⟶ y)
    (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α)) (u : y.domain.punctured → M)
    (e : ∀ α : A, α.val.2.E) {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, f.val.hom.cylinderShift i +ᵥ ℓ' (Fin.cast (congrArg (· + 1)
      (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i) = ℓ i)
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.cylinderOperator (fun α ↦ Iso.b_eq f α ▸ w α)
        (u ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso) e ℓ i z =
      y.cylinderOperator w u e ℓ'
        (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i)
        (z.1 + f.val.hom.cylinderShift i, z.2) := by
  set i' := Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i
  set c := f.val.hom.cylinderShift i
  have hs : x.domain.simplexCoord ℓ =
      y.domain.simplexCoord ℓ' ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso :=
    funext fun w ↦ (PreTrajectory.Iso.simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd
      f.val.hom hℓ w).symm
  have hreg : ∑ α : A, x.regCylinderTerm (fun α ↦ Iso.b_eq f α ▸ w α) α (e α)
      (u ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso)
      (x.domain.simplexCoord ℓ) i z =
      ∑ α : A, y.regCylinderTerm w α (e α) u (y.domain.simplexCoord ℓ') i' (z.1 + c, z.2) := by
    rw [hs]
    exact Finset.sum_congr rfl fun α _ ↦ regCylinderTerm_comp_puncturedHomeomorph f w α _ u _ i z
  have hJ (s : ℝ) : (ℓ i).curve s = (ℓ' i').curve (s + c) := by
    rw [← hℓ, SimplexFlowLine.curve_vadd]
  have hu (z : ℝ × ℝ) : (u ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso)
      (x.domain.cylinderPoint i z) = u (y.domain.cylinderPoint i' (z + (c, 0))) := by
    rw [Function.comp_apply, PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint]
    exact congrArg (fun p ↦ u (y.domain.cylinderPoint i' p)) (Prod.ext rfl (add_zero _).symm)
  have hz : (z.1 + c, z.2) = z + (c, 0) := Prod.ext rfl (add_zero _).symm
  have hF := ω.floerOperator_comp_add_right
    (fun z y ↦ (σ.J ((ℓ' i').curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (ℓ' i')) (fun z ↦ u (y.domain.cylinderPoint i' z)) (c, 0) z
  rw [cylinderOperator_def, cylinderOperator_def, hreg]
  congr 1
  · rw [hz, ← hF]
    congr 1
    · funext w y
      rw [hJ, Prod.fst_add]
    · funext w
      simp only [JHSimplex.flowLineHamiltonian_def, hJ, Prod.fst_add, Prod.snd_add, add_zero]
    · exact funext hu
  · rw [hJ, hu, ← hz]

/-- **The linearization on a cylinder under an isomorphism.** For an isomorphism `f : x ⟶ y` of
thickened trajectories, a family `w` of unfoldings at the points `y.b α` and a variation `v` of
`x`, the linearization of `y` for `w` along the variation `Variation.map f v` carried along `f`,
on the cylinder `i` at `(s + cylinderShift f i, t)`, is that of `x` for the unfoldings transported
along `Iso.b_eq` along `v`, on the cylinder `i` at `(s, t)`. -/
theorem cylinderLinearization_map (f : x ⟶ y) (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α))
    (v : x.Variation) (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    y.cylinderLinearization w (v.map f)
        (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i)
        (s + f.val.hom.cylinderShift i, t) =
      x.cylinderLinearization (fun α ↦ Iso.b_eq f α ▸ w α) v i (s, t) := by
  have hu (τ : ℝ) : (v.map f).u τ ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso =
      v.u τ :=
    funext (Variation.map_u_puncturedHomeomorph f v τ)
  have hop : (fun τ ↦ y.cylinderOperator w ((v.map f).u τ) ((v.map f).e τ)
      ((v.map f).flowLine τ)
      (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i)
      (s + f.val.hom.cylinderShift i, t)) =
      fun τ ↦ x.cylinderOperator (fun α ↦ Iso.b_eq f α ▸ w α) (v.u τ) (v.e τ) (v.flowLine τ) i
        (s, t) := by
    funext τ
    rw [← hu τ, cylinderOperator_comp_puncturedHomeomorph f w _ _
      (Variation.cylinderShift_vadd_flowLine_map f v τ), Variation.map_e]
  have hγ : (fun τ ↦ (v.map f).u τ (y.domain.cylinderPoint
      (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i)
      (s + f.val.hom.cylinderShift i, t))) = fun τ ↦ v.u τ (x.domain.cylinderPoint i (s, t)) :=
    funext fun τ ↦ Variation.map_u_cylinderPoint f v τ i s t
  rw [cylinderLinearization_def, cylinderLinearization_def, hop, hγ]
  -- the instance arguments of the two sides are those of the tangent spaces at points that agree
  -- only propositionally; both are `E`
  rfl

/-- **The flow line at a point of attachment under an isomorphism.** For an isomorphism
`f : x ⟶ y` of thickened trajectories, with isomorphism of domains `ε`, and flow lines `ℓ` of the
cylinders of `x` and `ℓ'` of those of `y` such that `ℓ' i` translated by `cylinderShift f i` is
`ℓ i`, take a component `a` of `x` that is not a cylinder. The curve of the flow line of `x` at the
cylinder where `a` is attached, at the first cylindrical coordinate of the point of attachment, is
that of `y` at the corresponding point for the component `ε.toIso.vertexEquiv a`. -/
theorem curve_attachmentPoint_vertexEquiv (f : x ⟶ y)
    {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, f.val.hom.cylinderShift i +ᵥ ℓ' (Fin.cast (congrArg (· + 1)
      (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i) = ℓ i)
    {a : x.domain.V} (ha : a ∉ range x.domain.cylinders) :
    (ℓ (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1 =
      (ℓ' (y.domain.attachedIndex (f.val.hom.domainIso.toIso.vertexEquiv a))).curve
        (OnePoint.cylinderCoord
          (y.domain.attachmentPoint (f.val.hom.domainIso.toIso.vertexEquiv a))).1 := by
  rw [TrajectoryDomain.cylinderCoord_attachmentPoint_vertexEquiv _ ha,
    PreTrajectory.Iso.cylinderCoord_cylinderScaling, Prod.fst_add,
    TrajectoryDomain.attachedIndex_vertexEquiv, ← SimplexFlowLine.curve_vadd, hℓ]

/-- **The thickened operator on a sphere under an isomorphism.** For an isomorphism `f : x ⟶ y`
of thickened trajectories, with isomorphism of domains `ε` and homeomorphism of punctured domains
`ι`, a family `w` of unfoldings at the points `y.b α`, transported along `Iso.b_eq` to the points
`x.b α`, a map `u` on the punctured domain of `y`, vectors `e` of the obstruction spaces, and flow
lines `ℓ` of the cylinders of `x` and `ℓ'` of those of `y` such that `ℓ' i` translated by
`cylinderShift f i` is `ℓ i`, the thickened operator of `x` for `u ∘ ι`, `e` and `ℓ` at the point
`z` of a component `a` that is not a cylinder is that of `y` for `u`, `e` and `ℓ'` at the point
`ε.toIso.componentDiffeomorph a z` of the component `ε.toIso.vertexEquiv a`, composed with the
real differential at `z` of `ε.toIso.componentDiffeomorph a`. -/
theorem sphereOperator_comp_puncturedHomeomorph (f : x ⟶ y)
    (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α)) (u : y.domain.punctured → M)
    (e : ∀ α : A, α.val.2.E) {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, f.val.hom.cylinderShift i +ᵥ ℓ' (Fin.cast (congrArg (· + 1)
      (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i) = ℓ i)
    {a : x.domain.V} (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.sphereOperator (fun α ↦ Iso.b_eq f α ▸ w α)
        (u ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso) e ℓ ha z =
      (y.sphereOperator w u e ℓ'
          (mt (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff f.val.hom.domainIso).1 ha)
          (f.val.hom.domainIso.toIso.componentDiffeomorph a z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.val.hom.domainIso.toIso.componentDiffeomorph a) z) := by
  set ε := f.val.hom.domainIso
  set φ := ε.toIso.componentDiffeomorph a
  set ha' := mt (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff ε).1 ha
  set j := SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
  have hJ := curve_attachmentPoint_vertexEquiv f hℓ ha
  have hu : (fun z ↦ (u ∘ TrajectoryDomain.puncturedHomeomorph ε) (x.domain.spherePoint ha z)) =
      (fun z ↦ u (y.domain.spherePoint ha' z)) ∘ φ :=
    funext fun z ↦ by
      rw [Function.comp_apply, Function.comp_apply,
        TrajectoryDomain.puncturedHomeomorph_spherePoint]
  have hφ : IsPseudoholomorphicAt j j φ z :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2 (φ.mdifferentiable (by simp) z)
  have hlin : IsComplexLinear (j.almostComplexStructureAt z).toLinearMap
      (j.almostComplexStructureAt (φ z)).toLinearMap
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z).toLinearMap :=
    (isComplexLinearMap_iff_isComplexLinear _ _ _).1 hφ.mfderiv_isComplexLinear
  set Jy := σ.J ((ℓ' (y.domain.attachedIndex (ε.toIso.vertexEquiv a))).curve
    (OnePoint.cylinderCoord (y.domain.attachmentPoint (ε.toIso.vertexEquiv a))).1)
  have hcr : cauchyRiemannSection j Jy
        (fun z ↦ (u ∘ TrajectoryDomain.puncturedHomeomorph ε) (x.domain.spherePoint ha z)) z =
      (cauchyRiemannSection j Jy (fun z ↦ u (y.domain.spherePoint ha' z)) (φ z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) := by
    rw [hu]
    by_cases hU : MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z ↦ u (y.domain.spherePoint ha' z)) (φ z)
    · exact cauchyRiemannSection_comp_of_isPseudoholomorphicAt_right hU hφ
    · have hU' : ¬MDifferentiableAt 𝓘(ℝ, ℂ) I
          ((fun z ↦ u (y.domain.spherePoint ha' z)) ∘ φ) z := by
        have h := ((φ.restrictScalars' ℝ).isLocalDiffeomorph z).mdifferentiableAt_comp_iff
          (g := fun z ↦ u (y.domain.spherePoint ha' z)) (I' := I) (by simp)
        rw [Diffeomorph.coe_restrictScalars'] at h
        exact h.not.mpr hU
      rw [cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt hU',
        cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt hU]
      exact (ContinuousLinearMap.zero_comp _).symm
  have hs : x.domain.simplexCoord ℓ =
      y.domain.simplexCoord ℓ' ∘ TrajectoryDomain.puncturedHomeomorph ε :=
    funext fun w ↦ (PreTrajectory.Iso.simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd
      f.val.hom hℓ w).symm
  have hp : (u ∘ TrajectoryDomain.puncturedHomeomorph ε) (x.domain.spherePoint ha z) =
      u (y.domain.spherePoint ha' (φ z)) := by
    rw [Function.comp_apply, TrajectoryDomain.puncturedHomeomorph_spherePoint]
  rw [sphereOperator_def, sphereOperator_def, hs, hJ, hp, hcr]
  ext V
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.add_apply, ContinuousLinearMap.coe_coe, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [regSphereTerm_comp_puncturedHomeomorph f w α (e α) u _ ha z]
  exact LinearMap.congr_fun (hlin.complexAntilinearPart_comp_right _) V

/-- **The linearization on a sphere under an isomorphism.** For an isomorphism `f : x ⟶ y` of
thickened trajectories, with isomorphism of domains `ε`, a family `w` of unfoldings at the points
`y.b α` and a variation `v` of `x`, the linearization of `y` for `w` along the variation
`Variation.map f v` carried along `f`, at the point `ε.toIso.componentDiffeomorph a z` of the
component `ε.toIso.vertexEquiv a`, composed with the real differential at `z` of
`ε.toIso.componentDiffeomorph a`, is that of `x` for the unfoldings transported along `Iso.b_eq`
along `v`, at the point `z` of the component `a`. -/
theorem sphereLinearization_map (f : x ⟶ y) (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α))
    (v : x.Variation) {a : x.domain.V} (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    (y.sphereLinearization w (v.map f)
        (mt (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff f.val.hom.domainIso).1 ha)
        (f.val.hom.domainIso.toIso.componentDiffeomorph a z)).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.val.hom.domainIso.toIso.componentDiffeomorph a) z) =
      x.sphereLinearization (fun α ↦ Iso.b_eq f α ▸ w α) v ha z := by
  set ε := f.val.hom.domainIso
  set φ := ε.toIso.componentDiffeomorph a
  set ha' := mt (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff ε).1 ha
  have hpt (τ : ℝ) : v.u τ (x.domain.spherePoint ha z) =
      (v.map f).u τ (y.domain.spherePoint ha' (φ z)) := by
    rw [← Variation.map_u_puncturedHomeomorph f v τ,
      TrajectoryDomain.puncturedHomeomorph_spherePoint]
  have hop (τ : ℝ) : x.sphereOperator (fun α ↦ Iso.b_eq f α ▸ w α) (v.u τ) (v.e τ)
      (v.flowLine τ) ha z =
      (y.sphereOperator w ((v.map f).u τ) ((v.map f).e τ) ((v.map f).flowLine τ) ha'
        (φ z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) := by
    rw [← funext (Variation.map_u_puncturedHomeomorph f v τ), Variation.map_e]
    exact sphereOperator_comp_puncturedHomeomorph f w _ _
      (Variation.cylinderShift_vadd_flowLine_map f v τ) ha z
  rw [sphereLinearization_def, sphereLinearization_def,
    StableMap.sectionDeriv_eq_deriv_self
      ((StableMap.IsSmoothFamily.continuous (v.map f).isSmoothFamily_sphere _).continuousAt),
    StableMap.sectionDeriv_eq_deriv_self
      ((StableMap.IsSmoothFamily.continuous v.isSmoothFamily_sphere _).continuousAt)]
  -- composing with the differential of `φ`, an isomorphism, commutes with the derivative in `τ`
  have key (B : ℂ →L[ℝ] ℂ) (hB : B.IsInvertible) (R R' : ℝ → ℂ →L[ℝ] E)
      (hR : ∀ t, R' t = (R t).comp B) : (deriv R 0).comp B = deriv R' 0 := by
    obtain ⟨e, rfl⟩ := hB
    rw [← deriv_comp_continuousLinearEquiv, funext hR]
  have hB : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z).IsInvertible := by
    have h := (φ.restrictScalars' ℝ).isInvertible_mfderiv (x := z) (by simp)
    rwa [Diffeomorph.coe_restrictScalars'] at h
  refine key _ hB _ _ fun t ↦ ?_
  rw [StableMap.sectionInChart_def, StableMap.sectionInChart_def]
  dsimp only
  rw [hop t, hpt t, hpt 0]
  exact (ContinuousLinearMap.comp_assoc _ _ _).symm

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
