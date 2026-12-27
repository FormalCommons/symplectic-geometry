/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Geometry.Manifold.MFDeriv.FamilyVariation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineVariation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Variations of a thickened Floer trajectory

The regular locus of the thickened spaces of Floer trajectories ([Pardon2016], §10 and
Appendix C) asks that the linearized thickened operator be onto, the curve being fixed while the
map `u`, the flow lines `ℓ` and the vectors `e α` vary. This file gives the smooth families along
which the linearization is taken: the variations of a thickened trajectory `x`.

A variation (`Floer.ThickenedTrajectory.Variation x`) is a family, indexed by `τ : ℝ`, of

* maps `u τ` on the punctured domain of `x`, jointly smooth in `(τ, z)` on each cylinder and on
  each sphere, the latter as a smooth family of maps on the sphere components
  (`StableMap.IsSmoothFamily`);
* vectors `e τ` of the obstruction spaces, smooth in `τ`;
* points `χ τ i` of the simplex, smooth in `τ`, whose flow lines
  `Floer.SimplexFlowLine.through (χ τ i) _` have the start and end vertices of the flow line of
  the cylinder `i` of `x`, so that the breaking and the orbits at the ends stay fixed;

all equal to those of `x` at `τ = 0`, such that on each cylinder the variation of `u` at `τ = 0`
(`Floer.ThickenedTrajectory.Variation.cylinderVariation`, Tau Ceti's
`TauCeti.familyVariationField`) tends to the zero section of the tangent bundle of `M` at both
ends of the cylinder. The condition uses only the topology of the tangent bundle, whose zero
section is compact as `M` is, and no metric. Pardon's variations lie in Sobolev spaces with an
exponential weight at the ends; the library asks instead for smooth variations that decay, as
`ERRATA.md` records.

## Main definitions and results

* `Floer.ThickenedTrajectory.Variation x`: the variations of a thickened trajectory.
* `Floer.ThickenedTrajectory.Variation.flowLine v τ i`: the flow line of the cylinder `i` at the
  parameter `τ`, which is that of `x` at `τ = 0` (`Variation.flowLine_zero`); its derivative in
  the parameter at `τ = 0` decays at both ends (`Variation.tendsto_deriv_flowLine_atTop`,
  `Variation.tendsto_deriv_flowLine_atBot`).
* `Floer.ThickenedTrajectory.Variation.continuous_uncurry_u` and
  `Floer.ThickenedTrajectory.Variation.continuous_uncurry_simplexCoord_flowLine`: the maps `u τ`
  and the simplex coordinates of the flow lines at `τ` are jointly continuous in `τ` and the
  point of the punctured domain, although a variation asks for smoothness only on each cylinder
  and on the sphere components. So is the variation read through a face
  (`Floer.ThickenedTrajectory.Variation.continuous_uncurry_faceMap`).
* `Floer.ThickenedTrajectory.Variation.contMDiff_u_apply` and
  `Floer.ThickenedTrajectory.Variation.contDiff_simplexCoord_flowLine_apply`: at each point of the
  punctured domain, the map and the simplex coordinate are smooth in `τ`.
* `Floer.ThickenedTrajectory.Variation.contMDiff_curveVelocity_cylinder`: along a smooth curve in
  the coordinates of a cylinder, the velocity of the maps `u τ`, in particular `∂ₛ u_τ` and
  `∂ₜ u_τ`, is smooth in `τ` as a point of the tangent bundle, by Tau Ceti's
  `ContMDiffAt.contMDiffAt_curveVelocity_snd_slice`.
* `Floer.ThickenedTrajectory.Variation.continuousAt_inCoordinates_toEndomorphism_J_flowLine`: at a
  point of a cylinder, the structure of the flow line at `τ`, at the point of `u τ`, is continuous
  in `τ` when read in tangent coordinates, from
  `Floer.JHSimplex.continuousAt_inCoordinates_toEndomorphism_J`.
* `Floer.ThickenedTrajectory.Variation.cylinderVariation v i z`: the variation of `u` at the point
  `(s, t)` of the cylinder `i`, a tangent vector at `x.u` of that point, its decay
  (`Variation.tendsto_cylinderVariation`) and its smoothness as a map into the tangent bundle
  (`Variation.contMDiff_cylinderVariation`, by `TauCeti.contMDiff_familyVariationField`).
* `Floer.ThickenedTrajectory.Variation.mapVariation v z`: the variation of `u` at a point `z` of
  the punctured domain, a tangent vector at `x.u z`, which is the velocity at `0` of
  `τ ↦ u τ z` (`Variation.mapVariation_apply`, `Variation.hasMFDerivAt_u_apply`); it is smooth
  on each sphere component as a map into the tangent bundle
  (`Variation.contMDiff_mapVariation_spherePoint`, by
  `StableMap.IsSmoothFamily.contMDiff_variation`).
* `Floer.ThickenedTrajectory.Variation.cylinderFaceMap v e i`: the family read through the face `e`
  of the simplex on the cylinder `i`, the triple of `u τ`, the circle coordinate and the flow line
  at `τ` read in the face, as a map of `(τ, (s, t))`, the value of
  `Floer.TrajectoryDomain.faceMap` at `u τ` and the flow lines at `τ`
  (`Variation.cylinderFaceMap_eq_faceMap`); it is jointly smooth
  (`Variation.contMDiff_cylinderFaceMap`), lies in `M × S¹ × Δᵏ` for an injective `e`, and is the
  map of `x` read through the face at `τ = 0` (`Variation.cylinderFaceMap_zero`).
* `Floer.ThickenedTrajectory.Variation.sphereFaceMap v e hw`: the family read through the face `e`
  on a component of the domain that is not a cylinder, as a map of `(τ, z)`, the value of
  `Floer.TrajectoryDomain.faceMap` at `u τ` and the flow lines at `τ`
  (`Variation.sphereFaceMap_eq_faceMap`), whose last two coordinates depend on `τ` only
  (`Variation.sphereFaceMap_def`); it is jointly smooth (`Variation.contMDiff_sphereFaceMap`),
  lies in `M × S¹ × Δᵏ` for an injective `e`, and is the map of `x` read through the face at
  `τ = 0` (`Variation.sphereFaceMap_zero`).
* `Floer.ThickenedTrajectory.Variation.const x`: the constant variation, whose variation of `u`
  vanishes (`Variation.mapVariation_const`, `Variation.cylinderVariation_const`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C, the regular locus of the setup for gluing.
-/

public noncomputable section

open AlgebraicTopology Bundle Filter HomotopyGroup Set TauCeti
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

/-- **A variation of a thickened trajectory** `x` ([Pardon2016], §10 and Appendix C), the curve
being fixed: a family, indexed by `τ : ℝ`, of maps `u τ` on the punctured domain of `x`, vectors
`e τ` of the obstruction spaces and points `χ τ i` of the simplex, equal to `x.u`, `x.e` and the
points at time `0` of the flow lines of `x` at `τ = 0`, such that

* `(τ, z) ↦ u τ z` is smooth on each cylinder, through `cylinderPoint i`, and on the sphere
  components, through `spherePoint`, as a smooth family of maps on them
  (`StableMap.IsSmoothFamily`); as `u τ` is a map on the glued punctured curve, it matches at the
  nodes with no further condition;
* `e` and `χ` are smooth;
* the flow line `SimplexFlowLine.through (χ τ i) _` of each cylinder has the start and end vertex
  of the flow line of `x` there, so that the breaking and the orbits at the ends do not move;
* on each cylinder, the variation of `u` at `τ = 0`, a tangent vector of `M` at the point of
  `x.u` (Tau Ceti's `familyVariationField`), tends to the zero section of the tangent bundle as
  `|s| → ∞`. -/
structure Variation (x : ThickenedTrajectory σ p q β h 𝔰 A) where
  /-- The maps of the family. -/
  u : ℝ → x.domain.punctured → M
  u_zero : u 0 = x.u
  /-- The family is jointly smooth on each cylinder. -/
  contMDiff_cylinder (i : Fin (x.domain.length + 1)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I (⊤ : ℕ∞)
      fun p : ℝ × (ℝ × ℝ) ↦ u p.1 (x.domain.cylinderPoint i p.2)
  /-- The family is jointly smooth on the sphere components. -/
  isSmoothFamily_sphere : StableMap.IsSmoothFamily I
    fun τ (z : Σ _ : {v // v ∉ range x.domain.cylinders}, OnePoint ℂ) ↦
      u τ (x.domain.spherePoint z.fst.prop z.snd)
  /-- The vectors of the obstruction spaces along the family. -/
  e : ℝ → ∀ α : A, α.val.2.E
  contDiff_e : ContDiff ℝ (⊤ : ℕ∞) e
  e_zero : e 0 = x.e
  /-- The points at time `0` of the flow lines of the cylinders along the family. -/
  χ : ℝ → Fin (x.domain.length + 1) → Fin n → ℝ
  contDiff_χ : ContDiff ℝ (⊤ : ℕ∞) χ
  χ_zero : χ 0 = fun i ↦ x.flowLine i 0
  mem_orderPolytope (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    χ τ i ∈ orderPolytope (Fin n)
  /-- The flow lines of the family start at the vertices of those of `x`. -/
  startVertex_through (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    (SimplexFlowLine.through (χ τ i) (mem_orderPolytope τ i)).startVertex =
      (x.flowLine i).startVertex
  /-- The flow lines of the family end at the vertices of those of `x`. -/
  endVertex_through (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    (SimplexFlowLine.through (χ τ i) (mem_orderPolytope τ i)).endVertex =
      (x.flowLine i).endVertex
  /-- On each cylinder, the variation of `u` tends to the zero section at both ends. -/
  tendsto_cylinder (i : Fin (x.domain.length + 1)) :
    Tendsto (fun z : ℝ × ℝ ↦ (⟨x.u (x.domain.cylinderPoint i z),
        familyVariationField I u 0 (x.domain.cylinderPoint i z)⟩ :
          TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝ˢ (range (zeroSection E (TangentSpace I))))

namespace Variation

attribute [simp] u_zero e_zero χ_zero

variable {x : ThickenedTrajectory σ p q β h 𝔰 A} (v : x.Variation)

-- Stated by hand rather than generated by `@[ext]` on the structure, whose generated lemma
-- would bind `x` twice.
/-- Two variations are equal when their maps, their vectors of the obstruction spaces and their
points of the simplex agree. -/
@[ext]
theorem ext {v₁ v₂ : x.Variation} (hu : v₁.u = v₂.u) (he : v₁.e = v₂.e)
    (hs : v₁.χ = v₂.χ) : v₁ = v₂ := by
  cases v₁
  cases v₂
  cases hu
  cases he
  cases hs
  rfl

/-- The points `χ τ` of the simplex of a variation have derivative `deriv v.χ τ` at every
parameter `τ`. -/
theorem hasDerivAt_χ (τ : ℝ) : HasDerivAt v.χ (deriv v.χ τ) τ :=
  (v.contDiff_χ.differentiable (by simp) τ).hasDerivAt

/-- The point `χ τ i` of the simplex of the cylinder `i` of a variation has derivative
`deriv v.χ τ i` at every parameter `τ`. -/
theorem hasDerivAt_χ_apply (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    HasDerivAt (fun τ ↦ v.χ τ i) (deriv v.χ τ i) τ :=
  hasDerivAt_pi.1 (v.hasDerivAt_χ τ) i

/-! ### The flow lines of a variation -/

/-- The flow line of the cylinder `i` at the parameter `τ` of a variation: the flow line through
the point `χ τ i` of the simplex. -/
def flowLine (τ : ℝ) (i : Fin (x.domain.length + 1)) : SimplexFlowLine n :=
  SimplexFlowLine.through (v.χ τ i) (v.mem_orderPolytope τ i)

theorem flowLine_def (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    v.flowLine τ i = SimplexFlowLine.through (v.χ τ i) (v.mem_orderPolytope τ i) :=
  (rfl)

/-- The point at time `0` of the flow line of a variation at `τ` is `χ τ i`. -/
@[simp]
theorem flowLine_apply_zero (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    v.flowLine τ i 0 = v.χ τ i := by
  rw [flowLine_def, SimplexFlowLine.through_apply_zero]

/-- At `τ = 0` the flow lines of a variation are those of `x`. -/
@[simp]
theorem flowLine_zero : v.flowLine 0 = x.flowLine := by
  funext i
  rw [SimplexFlowLine.ext_apply_zero_iff, flowLine_apply_zero, v.χ_zero]

/-- The flow lines of a variation start at the vertices of those of `x`. -/
@[simp]
theorem startVertex_flowLine (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    (v.flowLine τ i).startVertex = (x.flowLine i).startVertex :=
  v.startVertex_through τ i

/-- The flow lines of a variation end at the vertices of those of `x`. -/
@[simp]
theorem endVertex_flowLine (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    (v.flowLine τ i).endVertex = (x.flowLine i).endVertex :=
  v.endVertex_through τ i

/-- The point at time `0` of the flow line of each cylinder is smooth in the parameter. -/
theorem contDiff_flowLine_apply_zero (i : Fin (x.domain.length + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) fun τ ↦ v.flowLine τ i 0 := by
  simpa only [flowLine_apply_zero] using contDiff_pi.1 v.contDiff_χ i

/-- The point at time `s` of the flow line of each cylinder is jointly smooth in the parameter
`τ` and the time `s`. -/
theorem contDiff_flowLine_apply (i : Fin (x.domain.length + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦ v.flowLine p.1 i p.2 :=
  contDiffOn_univ.1 ((contDiffOn_simplexFlow_comp contDiff_snd.contDiffOn
    ((v.contDiff_flowLine_apply_zero i).comp contDiff_fst).contDiffOn
    fun p _ ↦ (v.flowLine p.1 i).apply_mem_orderPolytope 0).congr fun _ _ ↦
      SimplexFlowLine.apply_eq_simplexFlow _ _)

/-- The derivative in the parameter at `τ = 0` of the point at time `s` of the flow line of a
cylinder tends to `0` as `s → ∞`. -/
theorem tendsto_deriv_flowLine_atTop (i : Fin (x.domain.length + 1)) :
    Tendsto (fun s ↦ deriv (fun τ ↦ v.flowLine τ i s) 0) atTop (𝓝 0) :=
  SimplexFlowLine.tendsto_deriv_apply_atTop
    ((v.contDiff_flowLine_apply_zero i).differentiable (by simp)).differentiableAt
    (Eventually.of_forall fun τ ↦ by rw [endVertex_flowLine, endVertex_flowLine])

/-- The derivative in the parameter at `τ = 0` of the point at time `s` of the flow line of a
cylinder tends to `0` as `s → -∞`. -/
theorem tendsto_deriv_flowLine_atBot (i : Fin (x.domain.length + 1)) :
    Tendsto (fun s ↦ deriv (fun τ ↦ v.flowLine τ i s) 0) atBot (𝓝 0) :=
  SimplexFlowLine.tendsto_deriv_apply_atBot
    ((v.contDiff_flowLine_apply_zero i).differentiable (by simp)).differentiableAt
    (Eventually.of_forall fun τ ↦ by rw [startVertex_flowLine, startVertex_flowLine])
    (Eventually.of_forall fun τ ↦ by rw [endVertex_flowLine, endVertex_flowLine])

/-! ### Joint continuity on the punctured domain -/

/-- **A variation is jointly continuous on the punctured domain**: `(τ, z) ↦ u τ z` is continuous
on `ℝ × C°`, across the nodes between components as well as on each cylinder and each sphere. -/
theorem continuous_uncurry_u : Continuous fun p : ℝ × x.domain.punctured ↦ v.u p.1 p.2 :=
  x.domain.continuous_prod_punctured (fun i ↦ (v.contMDiff_cylinder i).continuous) fun w hw ↦
    (StableMap.isSmoothFamily_iff.1 v.isSmoothFamily_sphere ⟨w, hw⟩).continuous

/-- **The simplex coordinate along a variation is jointly continuous**: the simplex coordinate
given by the flow lines of the variation at `τ`, `(τ, z) ↦ simplexCoord (flowLine v τ) z`, is
continuous on `ℝ × C°`. -/
theorem continuous_uncurry_simplexCoord_flowLine :
    Continuous fun p : ℝ × x.domain.punctured ↦ x.domain.simplexCoord (v.flowLine p.1) p.2 :=
  x.domain.continuous_prod_simplexCoord fun i ↦ (v.contDiff_flowLine_apply i).continuous

/-- **A variation read through a face is jointly continuous**: the triple of `u τ`, the circle
coordinate of the domain and the simplex coordinate of `flowLine v τ` read in the face `e`,
`(τ, z) ↦ x.domain.faceMap (u τ) (simplexCoord (flowLine v τ)) e z`, is continuous on `ℝ × C°`. -/
theorem continuous_uncurry_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) :
    Continuous fun p : ℝ × x.domain.punctured ↦
      x.domain.faceMap (v.u p.1) (x.domain.simplexCoord (v.flowLine p.1)) e p.2 :=
  Continuous.congr (v.continuous_uncurry_u.prodMk
    (((continuous_snd.comp x.domain.continuous_cylinderCoord).comp continuous_snd).prodMk
      ((contDiff_simplexFaceRetract e (k := 0)).continuous.comp
        v.continuous_uncurry_simplexCoord_flowLine))) fun _ ↦
    (TrajectoryDomain.faceMap_def _ _ _ _ _).symm

/-! ### Smoothness in the parameter at a point -/

/-- **A variation is smooth in the parameter at each point**: for every point `z` of the
punctured domain, `τ ↦ u τ z` is smooth. The point lies on a cylinder, where the family is jointly
smooth in `τ` and the coordinates `(s, t)`, or on a sphere component, where it is a smooth family
of maps. -/
theorem contMDiff_u_apply (z : x.domain.punctured) :
    ContMDiff 𝓘(ℝ) I (⊤ : ℕ∞) fun τ ↦ v.u τ z := by
  rcases x.domain.exists_cylinderPoint_eq_or_exists_spherePoint_eq z with
    ⟨i, p, rfl⟩ | ⟨w, hw, y, rfl⟩
  · exact (v.contMDiff_cylinder i).comp (contMDiff_id.prodMk contMDiff_const)
  · exact v.isSmoothFamily_sphere.contMDiff_apply_left ⟨⟨w, hw⟩, y⟩

/-- **The velocities of a variation along a curve of a cylinder are smooth in the parameter.**
Let `v` be a variation of `x`, `i` a cylinder of its domain and `φ` a smooth curve in the
coordinates of the cylinder. At every `s`, the velocity at `s` of the curve
`r ↦ v.u τ (x.domain.cylinderPoint i (φ r))`, as a point of the tangent bundle of `M`, is smooth
in `τ`. For `φ r = (r, t)` and `φ r = (s, r)` these are the velocities `∂ₛ u_τ` and `∂ₜ u_τ` of
the maps of the variation in the two coordinates of the cylinder. -/
theorem contMDiff_curveVelocity_cylinder (i : Fin (x.domain.length + 1))
    {φ : ℝ → ℝ × ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (s : ℝ) :
    ContMDiff 𝓘(ℝ) I.tangent (⊤ : ℕ∞) fun τ ↦ TotalSpace.mk' E
      (v.u τ (x.domain.cylinderPoint i (φ s)))
      (Manifold.curveVelocity I (fun r ↦ v.u τ (x.domain.cylinderPoint i (φ r))) s) := fun τ ↦
  ((v.contMDiff_cylinder i).comp (contDiff_fst.contMDiff.prodMk
    (hφ.comp contDiff_snd).contMDiff)).contMDiffAt.contMDiffAt_curveVelocity_snd_slice
    (f := fun τ r ↦ v.u τ (x.domain.cylinderPoint i (φ r))) (t := s) (by simp)

/-- **The simplex coordinate along a variation is smooth in the parameter at each point**: for
every point `z` of the punctured domain, `τ ↦ simplexCoord (flowLine v τ) z` is smooth, as it is
the point of the flow line of a cylinder at a fixed time. -/
theorem contDiff_simplexCoord_flowLine_apply (z : x.domain.punctured) :
    ContDiff ℝ (⊤ : ℕ∞) fun τ ↦ x.domain.simplexCoord (v.flowLine τ) z := by
  -- the index and the time of `z` do not depend on the parameter
  simp only [TrajectoryDomain.simplexCoord_def, x.domain.apply_alongCylinders Subtype.val,
    SimplexFlowLine.coe_curve_apply, x.domain.alongCylinders_eq_apply (X := Fin n → ℝ)]
  exact (v.contDiff_flowLine_apply _).comp (contDiff_id.prodMk contDiff_const)

/-- **Continuity in tangent coordinates of the structure of a flow line along a variation.** At a
point `z` of the cylinder `i`, the structure of the flow line of the cylinder at `τ`, taken at the
point of `u τ` there and read in the tangent coordinates at the point of `u τ₀`, is continuous in
`τ` at `τ₀`. -/
theorem continuousAt_inCoordinates_toEndomorphism_J_flowLine (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) (τ₀ : ℝ) :
    ContinuousAt (fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (v.u τ₀ (x.domain.cylinderPoint i z)) (v.u τ (x.domain.cylinderPoint i z))
      (v.u τ₀ (x.domain.cylinderPoint i z)) (v.u τ (x.domain.cylinderPoint i z))
      ((σ.J ((v.flowLine τ i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))))
      τ₀ := by
  have hc : Continuous fun τ ↦ (v.flowLine τ i).curve z.1 := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, SimplexFlowLine.coe_curve_apply]
    exact (v.contDiff_flowLine_apply i).continuous.comp
      (continuous_id.prodMk continuous_const : Continuous fun τ : ℝ ↦ (τ, z.1))
  exact σ.continuousAt_inCoordinates_toEndomorphism_J (c := fun τ ↦ (v.flowLine τ i).curve z.1)
    (γ := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)) hc.continuousAt
    (v.contMDiff_u_apply _).continuous.continuousAt

/-! ### The variation of the map at a point -/

/-- **The variation of the map at a point** `z` of the punctured domain: the derivative at
`τ = 0` of `τ ↦ u τ z`, Tau Ceti's variation field of the family `u`, a tangent vector of `M` at
`x.u z`. -/
def mapVariation (z : x.domain.punctured) : TangentSpace I (x.u z) :=
  familyVariationField I v.u 0 z

theorem mapVariation_def : v.mapVariation = familyVariationField I v.u 0 :=
  (rfl)

/-- The variation of the map at a point is the velocity at `0` of the curve of its values
there. -/
theorem mapVariation_apply (z : x.domain.punctured) :
    v.mapVariation z = Manifold.curveVelocity I (fun τ ↦ v.u τ z) 0 := by
  rw [mapVariation_def, familyVariationField_apply]

/-- The variation of the map at a point is the derivative at `0` of the curve of its values
there, on the unit vector. -/
theorem mapVariation_eq_mfderiv (z : x.domain.punctured) :
    v.mapVariation z = mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 (1 : ℝ) := by
  rw [mapVariation_apply, Manifold.curveVelocity_apply]

/-- At a point `z` of the punctured domain, the curve `τ ↦ u τ z` has derivative at `0` the map
`t ↦ t • v.mapVariation z`. -/
theorem hasMFDerivAt_u_apply (z : x.domain.punctured) :
    HasMFDerivAt 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v.mapVariation z)) := by
  rw [mapVariation_apply]
  exact Manifold.hasMFDerivAt_curveVelocity ((v.contMDiff_u_apply z).mdifferentiableAt (by simp))

/-! ### The variation of the map on the cylinders -/

/-- **The variation of the map on a cylinder**: at the point `(s, t)` of the cylinder `i`, the
variation of the map at the point `cylinderPoint i (s, t)` of the punctured domain, the
derivative at `τ = 0` of `τ ↦ u τ (cylinderPoint i (s, t))`, a tangent vector of `M` at the point
of `x.u`. -/
def cylinderVariation (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    TangentSpace I (x.u (x.domain.cylinderPoint i z)) :=
  v.mapVariation (x.domain.cylinderPoint i z)

theorem cylinderVariation_def (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    v.cylinderVariation i z = v.mapVariation (x.domain.cylinderPoint i z) :=
  (rfl)

/-- On a cylinder, the variation of the map at a point is the variation of the map on that
cylinder. -/
@[simp]
theorem mapVariation_cylinderPoint (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    v.mapVariation (x.domain.cylinderPoint i z) = v.cylinderVariation i z :=
  (rfl)

/-- The variation of the map at a point of a cylinder is the velocity at `0` of the curve of its
values there. -/
theorem cylinderVariation_apply (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    v.cylinderVariation i z =
      Manifold.curveVelocity I (fun τ ↦ v.u τ (x.domain.cylinderPoint i z)) 0 := by
  rw [cylinderVariation_def, mapVariation_apply]

/-- **Decay of a variation.** On each cylinder, the variation of the map tends to the zero
section of the tangent bundle of `M` as `|s| → ∞`. -/
theorem tendsto_cylinderVariation (i : Fin (x.domain.length + 1)) :
    Tendsto (fun z : ℝ × ℝ ↦
        (⟨x.u (x.domain.cylinderPoint i z), v.cylinderVariation i z⟩ : TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝ˢ (range (zeroSection E (TangentSpace I)))) := by
  simpa only [cylinderVariation_def, mapVariation_def] using v.tendsto_cylinder i

/-- **The variation of the map on a cylinder is smooth** as a map into the tangent bundle
of `M`. -/
theorem contMDiff_cylinderVariation (i : Fin (x.domain.length + 1)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z ↦
      (⟨x.u (x.domain.cylinderPoint i z), v.cylinderVariation i z⟩ : TangentBundle I M) := by
  have h := contMDiff_familyVariationField (I := 𝓘(ℝ, ℝ × ℝ)) (J := I)
    (Φ := fun τ z ↦ v.u τ (x.domain.cylinderPoint i z)) (m := (⊤ : ℕ∞))
    (v.contMDiff_cylinder i) le_rfl 0
  simp only [familyVariationField_apply, ← v.cylinderVariation_apply] at h
  -- the base points of the variation field at `τ = 0` are those of `x.u`
  rwa [v.u_zero] at h

/-! ### The variation of the map on the sphere components -/

/-- **The variation of the map on a sphere component is smooth** as a map into the tangent
bundle of `M`: on each component `a` of the domain that is not a cylinder,
`y ↦ v.mapVariation (spherePoint a y)`, over the point of `x.u`, is smooth on `OnePoint ℂ`. -/
theorem contMDiff_mapVariation_spherePoint
    (a : {w : x.domain.V // w ∉ range x.domain.cylinders}) :
    ContMDiff 𝓘(ℝ, ℂ) I.tangent (⊤ : ℕ∞) fun y : OnePoint ℂ ↦
      (⟨x.u (x.domain.spherePoint a.prop y), v.mapVariation (x.domain.spherePoint a.prop y)⟩ :
        TangentBundle I M) := by
  have h := v.isSmoothFamily_sphere.contMDiff_variation a
  simp only [StableMap.variation_apply, ← v.mapVariation_apply] at h
  -- the base points of the variation field at `τ = 0` are those of `x.u`
  rwa [v.u_zero] at h

/-! ### The family read through a face on a cylinder -/

/-- **The family of a variation read through a face on a cylinder**: at the parameter `τ` and the
point `y = (s, t)` of the cylinder `i`, the triple of `u τ` there, the circle coordinate `t` and
the point at time `s` of the flow line of the cylinder at `τ`, read in the coordinates of the face
`e` of the simplex by `simplexFaceRetract e`. At `τ = 0` it is the map of `x` read through the
face on that cylinder (`Variation.cylinderFaceMap_zero`). -/
def cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (i : Fin (x.domain.length + 1))
    (a : ℝ × (ℝ × ℝ)) : M × AddCircle (1 : ℝ) × (Fin k → ℝ) :=
  (v.u a.1 (x.domain.cylinderPoint i a.2), (a.2.2 : AddCircle (1 : ℝ)),
    simplexFaceRetract e (v.flowLine a.1 i a.2.1))

theorem cylinderFaceMap_def {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (a : ℝ × (ℝ × ℝ)) :
    v.cylinderFaceMap e i a =
      (v.u a.1 (x.domain.cylinderPoint i a.2), (a.2.2 : AddCircle (1 : ℝ)),
        simplexFaceRetract e (v.flowLine a.1 i a.2.1)) :=
  (rfl)

/-- The family read through a face on a cylinder, at the parameter `τ` and the point `y` of the
cylinder `i`, is the map `TrajectoryDomain.faceMap` of `v.u τ` and the simplex coordinate of the
flow lines `v.flowLine τ`, at the point `y` of that cylinder. -/
@[simp]
theorem cylinderFaceMap_eq_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (τ : ℝ) (y : ℝ × ℝ) :
    v.cylinderFaceMap e i (τ, y) = x.domain.faceMap (v.u τ)
      (x.domain.simplexCoord (v.flowLine τ)) e (x.domain.cylinderPoint i y) := by
  rw [cylinderFaceMap_def, TrajectoryDomain.faceMap_cylinderPoint,
    TrajectoryDomain.simplexCoord_cylinderPoint, SimplexFlowLine.coe_curve_apply]

@[simp]
theorem fst_cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (a : ℝ × (ℝ × ℝ)) :
    (v.cylinderFaceMap e i a).1 = v.u a.1 (x.domain.cylinderPoint i a.2) :=
  (rfl)

@[simp]
theorem fst_snd_cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (a : ℝ × (ℝ × ℝ)) :
    (v.cylinderFaceMap e i a).2.1 = (a.2.2 : AddCircle (1 : ℝ)) :=
  (rfl)

@[simp]
theorem snd_snd_cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (a : ℝ × (ℝ × ℝ)) :
    (v.cylinderFaceMap e i a).2.2 = simplexFaceRetract e (v.flowLine a.1 i a.2.1) :=
  (rfl)

/-- The family read through a face on a cylinder is jointly smooth in the parameter and the
point `(s, t)` of the cylinder. -/
theorem contMDiff_cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin k → ℝ))) (⊤ : ℕ∞)
      (v.cylinderFaceMap e i) := by
  have hℓ : ContDiff ℝ (⊤ : ℕ∞) fun a : ℝ × ℝ ↦ simplexFaceRetract e (v.flowLine a.1 i a.2) :=
    (contDiff_simplexFaceRetract e).comp (v.contDiff_flowLine_apply i)
  have hr : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin k → ℝ) (⊤ : ℕ∞)
      fun a : ℝ × ℝ ↦ simplexFaceRetract e (v.flowLine a.1 i a.2) := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hℓ
    exact hℓ
  exact (v.contMDiff_cylinder i).prodMk
    (((AddCircle.contMDiff_coe 1 _).comp (contDiff_snd.contMDiff.comp contMDiff_snd)).prodMk
      (hr.comp (contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd))))

/-- For an injective `e`, the family read through the face `e` on a cylinder takes its values in
`M × S¹ × Δᵏ`. -/
theorem cylinderFaceMap_mem_range_simplexIncl {k : ℕ} {e : Fin (k + 1) → Fin (n + 1)}
    (he : Function.Injective e) (i : Fin (x.domain.length + 1)) (a : ℝ × (ℝ × ℝ)) :
    v.cylinderFaceMap e i a ∈ range (simplexIncl M k) := by
  rw [range_simplexIncl, cylinderFaceMap_def]
  exact ⟨mem_univ _, mem_univ _,
    mapsTo_simplexFaceRetract he ((v.flowLine a.1 i).apply_mem_orderPolytope a.2.1)⟩

/-- At `τ = 0` the family read through a face on a cylinder is the map of `x` read through that
face on the cylinder. -/
theorem cylinderFaceMap_zero {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (y : ℝ × ℝ) :
    v.cylinderFaceMap e i (0, y) = x.faceMap e (x.domain.cylinderPoint i y) := by
  rw [cylinderFaceMap_eq_faceMap, u_zero, flowLine_zero, PreTrajectory.domain_faceMap]

/-! ### The family read through a face on a sphere -/

/-- **The family of a variation read through a face on a sphere**: at the parameter `τ` and the
point `z` of a component `w` of the domain that is not a cylinder, the map
`TrajectoryDomain.faceMap` of `v.u τ` and the simplex coordinate of the flow lines `v.flowLine τ`,
read through the face `e` at the point `z` of `w`. At `τ = 0` it is the map of `x` read through
the face on that component (`Variation.sphereFaceMap_zero`). -/
def sphereFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {w : x.domain.V}
    (hw : w ∉ range x.domain.cylinders) (a : ℝ × OnePoint ℂ) :
    M × AddCircle (1 : ℝ) × (Fin k → ℝ) :=
  x.domain.faceMap (v.u a.1) (x.domain.simplexCoord (v.flowLine a.1)) e
    (x.domain.spherePoint hw a.2)

/-- The family read through a face on a sphere, at the parameter `τ` and the point `z` of the
component `w`, is the map `TrajectoryDomain.faceMap` of `v.u τ` and the simplex coordinate of the
flow lines `v.flowLine τ`, at the point `z` of that component. -/
@[simp]
theorem sphereFaceMap_eq_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {w : x.domain.V}
    (hw : w ∉ range x.domain.cylinders) (τ : ℝ) (z : OnePoint ℂ) :
    v.sphereFaceMap e hw (τ, z) = x.domain.faceMap (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
      e (x.domain.spherePoint hw z) :=
  (rfl)

/-- The family read through a face on a sphere is the triple of the map `v.u τ` there, the circle
coordinate of the point of attachment of the component, and the point of the flow line of the
cylinder it is attached to at the time of that point, read in the face `e`: the last two
coordinates depend on `τ` only. -/
theorem sphereFaceMap_def {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {w : x.domain.V}
    (hw : w ∉ range x.domain.cylinders) (a : ℝ × OnePoint ℂ) :
    v.sphereFaceMap e hw a =
      (v.u a.1 (x.domain.spherePoint hw a.2),
        (OnePoint.cylinderCoord (x.domain.attachmentPoint w)).2,
        simplexFaceRetract e (v.flowLine a.1 (x.domain.attachedIndex w)
          (OnePoint.cylinderCoord (x.domain.attachmentPoint w)).1)) := by
  rw [← Prod.mk.eta (p := a), sphereFaceMap_eq_faceMap, TrajectoryDomain.faceMap_spherePoint,
    TrajectoryDomain.simplexCoord_spherePoint, SimplexFlowLine.coe_curve_apply]

@[simp]
theorem fst_sphereFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {w : x.domain.V}
    (hw : w ∉ range x.domain.cylinders) (a : ℝ × OnePoint ℂ) :
    (v.sphereFaceMap e hw a).1 = v.u a.1 (x.domain.spherePoint hw a.2) := by
  rw [sphereFaceMap_def]

@[simp]
theorem fst_snd_sphereFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {w : x.domain.V}
    (hw : w ∉ range x.domain.cylinders) (a : ℝ × OnePoint ℂ) :
    (v.sphereFaceMap e hw a).2.1 = (OnePoint.cylinderCoord (x.domain.attachmentPoint w)).2 := by
  rw [sphereFaceMap_def]

@[simp]
theorem snd_snd_sphereFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {w : x.domain.V}
    (hw : w ∉ range x.domain.cylinders) (a : ℝ × OnePoint ℂ) :
    (v.sphereFaceMap e hw a).2.2 = simplexFaceRetract e (v.flowLine a.1
      (x.domain.attachedIndex w) (OnePoint.cylinderCoord (x.domain.attachmentPoint w)).1) := by
  rw [sphereFaceMap_def]

/-- The family read through a face on a sphere is jointly smooth in the parameter and the point
of the sphere. -/
theorem contMDiff_sphereFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {w : x.domain.V}
    (hw : w ∉ range x.domain.cylinders) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin k → ℝ))) (⊤ : ℕ∞)
      (v.sphereFaceMap e hw) := by
  have hℓ : ContDiff ℝ (⊤ : ℕ∞) fun τ : ℝ ↦ simplexFaceRetract e (v.flowLine τ
      (x.domain.attachedIndex w) (OnePoint.cylinderCoord (x.domain.attachmentPoint w)).1) :=
    (contDiff_simplexFaceRetract e).comp
      ((v.contDiff_flowLine_apply _).comp (contDiff_id.prodMk contDiff_const))
  rw [show v.sphereFaceMap e hw = _ from funext (v.sphereFaceMap_def e hw)]
  exact (StableMap.isSmoothFamily_iff.1 v.isSmoothFamily_sphere ⟨w, hw⟩).prodMk
    (contMDiff_const.prodMk (hℓ.contMDiff.comp contMDiff_fst))

/-- For an injective `e`, the family read through the face `e` on a sphere takes its values in
`M × S¹ × Δᵏ`. -/
theorem sphereFaceMap_mem_range_simplexIncl {k : ℕ} {e : Fin (k + 1) → Fin (n + 1)}
    (he : Function.Injective e) {w : x.domain.V} (hw : w ∉ range x.domain.cylinders)
    (a : ℝ × OnePoint ℂ) :
    v.sphereFaceMap e hw a ∈ range (simplexIncl M k) := by
  rw [range_simplexIncl, sphereFaceMap_def]
  exact ⟨mem_univ _, mem_univ _, mapsTo_simplexFaceRetract he
    ((v.flowLine a.1 _).apply_mem_orderPolytope _)⟩

/-- At `τ = 0` the family read through a face on a sphere is the map of `x` read through that
face on the sphere. -/
theorem sphereFaceMap_zero {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {w : x.domain.V}
    (hw : w ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    v.sphereFaceMap e hw (0, z) = x.faceMap e (x.domain.spherePoint hw z) := by
  rw [sphereFaceMap_eq_faceMap, u_zero, flowLine_zero, PreTrajectory.domain_faceMap]

/-! ### The constant variation -/

variable (x) in
/-- **The constant variation** of a thickened trajectory: `u τ = x.u`, `e τ = x.e`, and the
points at time `0` of the flow lines of `x`, for every `τ`. -/
def const : x.Variation where
  u _ := x.u
  u_zero := rfl
  contMDiff_cylinder i := (x.contMDiff_cylinder i).comp contMDiff_snd
  isSmoothFamily_sphere := StableMap.isSmoothFamily_const fun w ↦ x.contMDiff_sphere w.val w.prop
  e _ := x.e
  contDiff_e := contDiff_const
  e_zero := rfl
  χ _ i := x.flowLine i 0
  contDiff_χ := contDiff_const
  χ_zero := rfl
  mem_orderPolytope _ i := (x.flowLine i).apply_mem_orderPolytope 0
  startVertex_through _ i := by rw [SimplexFlowLine.through_apply_zero_self]
  endVertex_through _ i := by rw [SimplexFlowLine.through_apply_zero_self]
  tendsto_cylinder i := by
    refine (tendsto_principal.2 (Eventually.of_forall fun z ↦ ?_)).mono_right principal_le_nhdsSet
    rw [familyVariationField_eq_zero (Eventually.of_forall fun _ ↦ rfl)]
    exact mem_range_self (f := zeroSection E (TangentSpace I)) _

@[simp]
theorem const_u (τ : ℝ) : (const x).u τ = x.u :=
  (rfl)

@[simp]
theorem const_e (τ : ℝ) : (const x).e τ = x.e :=
  (rfl)

@[simp]
theorem const_χ (τ : ℝ) (i : Fin (x.domain.length + 1)) : (const x).χ τ i = x.flowLine i 0 :=
  (rfl)

/-- The flow lines of the constant variation are those of `x`. -/
@[simp]
theorem flowLine_const (τ : ℝ) : (const x).flowLine τ = x.flowLine := by
  funext i
  rw [SimplexFlowLine.ext_apply_zero_iff, flowLine_apply_zero, const_χ]

/-- The variation of the map of the constant variation vanishes. -/
@[simp]
theorem mapVariation_const (z : x.domain.punctured) : (const x).mapVariation z = 0 := by
  rw [mapVariation_def]
  exact familyVariationField_eq_zero (Eventually.of_forall fun _ ↦ rfl)

/-- The variation of the map of the constant variation vanishes on each cylinder. -/
@[simp]
theorem cylinderVariation_const (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    (const x).cylinderVariation i z = 0 := by
  rw [cylinderVariation_def, mapVariation_const]

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
