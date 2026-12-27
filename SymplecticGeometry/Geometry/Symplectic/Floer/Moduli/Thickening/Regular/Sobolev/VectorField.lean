/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic

/-!
# The vector field of an element of the weighted domain

Let `x` be a thickened Floer trajectory and `2 < p`. An element `u = (ζ, ξ, c, ė)` of
`sobolevDomain Φ 𝒜 κ p` has a continuous section on each cylinder and on each sphere of the domain
of `x`, and these take equal values, in the model space `E`, at the two points of each node of the
punctured domain. This file glues them into one vector field along `x.u` on the punctured domain:
the value at a point `z` is `sobolevEvalL Φ 𝒜 κ p` of `u` at any point of the normalization over
`z`.

## Main definitions

* `Floer.ThickenedTrajectory.sobolevVectorFieldL`: the continuous linear map that sends `u` to its
  vector field `∀ z : x.domain.punctured, TangentSpace I (x.u z)`.

## Main results

* `Floer.ThickenedTrajectory.sobolevVectorFieldL_apply_eq_sobolevEvalL`: the value at `z` is
  `sobolevEvalL` of `u` at every point of the normalization over `z`.
* `Floer.ThickenedTrajectory.sobolevVectorFieldL_apply_cylinderPoint`: the value at
  `cylinderPoint i z` is the weighted value `(Φ i).weightedEvalL κ p z` of the section of `u` on
  the cylinder `i`, for every `z : ℝ × ℝ`, when `p ≠ ∞`.
* `Floer.ThickenedTrajectory.sobolevVectorFieldL_apply_spherePoint`: the value at
  `spherePoint a.prop y` is the value at `y` of the section of `u` on the sphere `a`, read in `E`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set TauCeti NodalGluing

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (Φ : ∀ i, x.CylinderFrame i F)
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (2 < p)]

variable {Φ 𝒜 κ p} in
/-- **The values of an element of the domain at the points of a node agree.** For `u` in
`sobolevDomain Φ 𝒜 κ p` and two points `w`, `w'` of the normalization of the domain with the same
class in the punctured domain, `sobolevEvalL` of `u` at `w` and at `w'` agree: either `w = w'`,
or `w` and `w'` are the two points of a node, where the values agree by the definition of the
domain. -/
theorem sobolevEvalL_eq_of_mk_eq {u : SobolevProduct F 𝒜 p} (hu : u ∈ sobolevDomain Φ 𝒜 κ p)
    {w w' : Σ _ : x.domain.V, OnePoint ℂ}
    (hww' : Quotient.mk (gluedRelSetoid x.domain.data) w = Quotient.mk _ w')
    (hw : Quotient.mk (gluedRelSetoid x.domain.data) w ∈ x.domain.punctured) :
    sobolevEvalL Φ 𝒜 κ p w u = sobolevEvalL Φ 𝒜 κ p w' u := by
  rcases (gluedRel_def _ _ _).1 ((gluedRelSetoid_r _ _ _).1 (Quotient.exact hww')) with rfl | hr
  · rfl
  obtain ⟨⟨e, b⟩, rfl, rfl⟩ := flagRel_iff_exists_flagPoint.1 hr
  -- Both points of the node `e` have the class of `w`, which is in the punctured domain.
  have he : Quotient.mk (gluedRelSetoid x.domain.data) (flagPoint x.domain.data (e, false)) ∈
      x.domain.punctured := by
    cases b
    · exact hw
    · rw [hww'] at hw
      simpa using hw
  have hn := (mem_sobolevDomain_iff.1 hu).1 e he
  cases b
  · exact hn
  · exact hn.symm

/-- **The vector field of an element of the domain.** The continuous linear map that sends `u` in
`sobolevDomain Φ 𝒜 κ p` to the vector field along `x.u` on the punctured domain whose value at `z`
is `sobolevEvalL Φ 𝒜 κ p` of `u` at a point of the normalization over `z`. That value does not
depend on the point
(`sobolevVectorFieldL_apply_eq_sobolevEvalL`); on the cylinder `i` it is the weighted value
`Φ i z (e^{-κ(s)} ζ_i(z))` of the section of `u` there
(`sobolevVectorFieldL_apply_cylinderPoint`), and on a sphere the value of the section of `u` there
(`sobolevVectorFieldL_apply_spherePoint`). -/
def sobolevVectorFieldL :
    sobolevDomain Φ 𝒜 κ p →L[ℝ] ∀ z : x.domain.punctured, TangentSpace I (x.u z) :=
  ContinuousLinearMap.pi fun z ↦
    (sobolevEvalL Φ 𝒜 κ p (z.val.out)).comp (sobolevDomain Φ 𝒜 κ p).subtypeL

theorem sobolevVectorFieldL_def :
    sobolevVectorFieldL Φ 𝒜 κ p = ContinuousLinearMap.pi fun z : x.domain.punctured ↦
      (sobolevEvalL Φ 𝒜 κ p (z.val.out)).comp (sobolevDomain Φ 𝒜 κ p).subtypeL :=
  (rfl)

variable {Φ 𝒜 κ p} in
/-- The value of the vector field of `u` at `z` is `sobolevEvalL` of `u` at the chosen point
`z.val.out` of the normalization over `z`. -/
theorem sobolevVectorFieldL_apply (u : sobolevDomain Φ 𝒜 κ p) (z : x.domain.punctured) :
    sobolevVectorFieldL Φ 𝒜 κ p u z = sobolevEvalL Φ 𝒜 κ p (z.val.out) u :=
  (rfl)

variable {Φ 𝒜 κ p} in
/-- The value of the vector field of `u` at `z` is `sobolevEvalL` of `u` at any point `w` of the
normalization over `z`. -/
theorem sobolevVectorFieldL_apply_eq_sobolevEvalL (u : sobolevDomain Φ 𝒜 κ p)
    {z : x.domain.punctured} {w : Σ _ : x.domain.V, OnePoint ℂ}
    (hw : Quotient.mk (gluedRelSetoid x.domain.data) w = z) :
    sobolevVectorFieldL Φ 𝒜 κ p u z = sobolevEvalL Φ 𝒜 κ p w u := by
  rw [sobolevVectorFieldL_apply]
  refine sobolevEvalL_eq_of_mk_eq u.property ?_ ?_
  · rw [Quotient.out_eq, hw]
  · rw [Quotient.out_eq]
    exact z.property

variable {Φ 𝒜 κ p} in
/-- **The vector field on a cylinder.** The value of the vector field of `u` at the point
`cylinderPoint i z` of the cylinder `i` is the weighted value `Φ i z (e^{-κ(s)} ζ_i(z))` of the
section `ζ_i = u.1 i` of `u` on that cylinder, for every `z = (s, t)`, not only for `t ∈ [0, 1)`:
for `p ≠ ∞` both sides have period `1` in `t`. -/
theorem sobolevVectorFieldL_apply_cylinderPoint (hp : p ≠ ⊤) (u : sobolevDomain Φ 𝒜 κ p)
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    sobolevVectorFieldL Φ 𝒜 κ p u (x.domain.cylinderPoint i z) =
      (Φ i).weightedEvalL κ p z (u.val.1 i) := by
  obtain ⟨s, t⟩ := z
  rw [sobolevVectorFieldL_apply_eq_sobolevEvalL u (x.domain.coe_cylinderPoint i (s, t)).symm,
    sobolevEvalL_apply_of_mem_range Φ 𝒜 κ p (mem_range_self i),
    TrajectoryDomain.attachedIndex_cylinders]
  simp only [OnePoint.cylinderCoord_coe, Complex.cylinderCoord_cylinderExp,
    CylinderFrame.weightedEvalL_apply]
  -- The representative `t₀ ∈ [0, 1)` of `t` differs from `t` by an integer.
  have ht : (AddCircle.equivIco 1 0 (t : AddCircle (1 : ℝ)) : ℝ) + ⌊t⌋ • (1 : ℝ) = t := by
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, zsmul_one, Int.fract_add_floor]
  set t₀ := (AddCircle.equivIco 1 0 (t : AddCircle (1 : ℝ)) : ℝ)
  have hΦ : Φ i (s, t) = Φ i (s, t₀) := by
    rw [← ht]
    exact Function.Periodic.zsmul (f := fun t ↦ Φ i (s, t)) ((Φ i).apply_add_one s) _ _
  have hζ : CylinderSobolev.continuousValue p (u.val.1 i) (s, t) =
      CylinderSobolev.continuousValue p (u.val.1 i) (s, t₀) := by
    rw [← ht]
    exact Function.Periodic.zsmul
      (f := fun t ↦ CylinderSobolev.continuousValue p (u.val.1 i) (s, t))
      (CylinderSobolev.continuousValue_add_one Fact.out hp _ s) _ _
  rw [hΦ, hζ]

variable {Φ 𝒜 κ p} in
/-- **The vector field on a sphere.** The value of the vector field of `u` at the point
`spherePoint a.prop y` of the sphere `a` is the value at `y` of the continuous representative of
the section `u.2.1 a` of `u` on that sphere, read in `E`. -/
theorem sobolevVectorFieldL_apply_spherePoint (u : sobolevDomain Φ 𝒜 κ p)
    (a : {a : x.domain.V // a ∉ range x.domain.cylinders}) (y : OnePoint ℂ) :
    sobolevVectorFieldL Φ 𝒜 κ p u (x.domain.spherePoint a.prop y) =
      (σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
          (f a) y (SobolevSection.toSection (u.val.2.1 a) y) := by
  rw [sobolevVectorFieldL_apply_eq_sobolevEvalL u (x.domain.coe_spherePoint a.prop y).symm,
    sobolevEvalL_of_notMem_range Φ 𝒜 κ p a.prop]

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
