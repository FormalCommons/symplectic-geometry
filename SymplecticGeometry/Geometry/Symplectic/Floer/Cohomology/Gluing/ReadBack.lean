/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.CylinderExp
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Core
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Reading sections and one-forms of the glued domain back to the cores

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `v` a component of `x.domain`. The map `g.coreIncl hr ρ₀ v` of the
core `g.deformDomain.core ρ₀ v` into the glued domain `g.glueDomain hr` (`Gluing/Core.lean`) sends
a point `z` of the core to the class `g.coreClass hr v` of `v`, at the point
`g.coreMoebius v • z` of the coordinate of that class (`GluingParam.coreIncl_eq_mk`), where
`g.coreMoebius v` is the Möbius transformation of `GluingParam.coreIncl_apply`. This file reads
sections and one-forms of the glued domain back to the core, in the coordinate of `v`:

* a section, a function `ξ` on the glued domain with values in a real vector space (such as the
  model space `E` of the target, in which the frames `CylinderFrame` read tangent vectors), is
  read back as `ξ ∘ g.coreIncl hr ρ₀ v` (`GluingParam.coreSection`), linearly in `ξ`;
* a one-form, given in the coordinate of each class `w` of the glued domain as a family
  `η w z : T_z (OnePoint ℂ) →L[ℝ] V w z`, is read back by Tau Ceti's pullback of forms
  `TauCeti.formPullback` along the Möbius transformation `z ↦ g.coreMoebius v • z`
  (`GluingParam.coreForm`). A Möbius transformation is holomorphic, so its derivative commutes
  with the complex structure of the sphere, and by Tau Ceti's `TauCeti.isZeroOneForm_formPullback`
  the read-back of a `(0,1)`-form is again a `(0,1)`-form
  (`GluingParam.isZeroOneForm_coreForm`).

On a cylinder `x.domain.cylinders i` the points of the core are `e^{2π(s + i t)}` for `(s, t)` in
the set `g.cylinderCore ρ₀ i`, and the two read-backs are also given in the coordinates `(s, t)`
in which the frames `x.CylinderFrame i F` read tangent vectors (`GluingParam.cylinderCoreSection`,
`GluingParam.cylinderCoreForm`); the form is composed with the derivative
`OnePoint.cylinderExpDeriv` of `(s, t) ↦ e^{2π(s + i t)}`, so that its value on the vector
`(1, 0)` is its value on `∂_s`.

Following [Pardon2016], §C.4, the later steps measure the read-backs on each core at the scale of
its own component.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreClass`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreMoebius`: the class of the glued
  domain into which the core of `v` maps, and the Möbius transformation of that map.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreForm`: the read-back of a section
  and of a one-form to the core of `v`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCore`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreForm`: on a cylinder, the
  core in the coordinates `(s, t)`, and the two read-backs in these coordinates.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreIncl_eq_mk`: the map of a core
  in terms of `coreClass` and `coreMoebius`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.isZeroOneForm_coreForm` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.isZeroOneForm_cylinderCoreForm`: the
  read-back of a `(0,1)`-form is a `(0,1)`-form, in the coordinate of `v` and, on a cylinder, in
  the coordinates `(s, t)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public noncomputable section

open TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam)

/-! ### The class and the Möbius transformation of a core -/

/-- **The Möbius transformation of a core**: the Möbius transformation of the component `v` of
`x.domain` onto its class in the glued domain, `g.deformDomain.smoothingMoebius`, followed by the
change of coordinate of that class, `g.deformDomain.glueCoord`. The map of the core of `v` into
the glued domain is `z ↦ g.coreMoebius v • z` in the coordinates (`coreIncl_eq_mk`). -/
def coreMoebius (v : x.domain.V) : GL (Fin 2) ℂ :=
  g.deformDomain.glueCoord g.glueBreakParam g.nodeParam
      (g.deformDomain.data.contractClass _ v) *
    g.deformDomain.smoothingMoebius g.deformDomain.centeredCoord
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) v

theorem coreMoebius_def (v : x.domain.V) :
    g.coreMoebius v = g.deformDomain.glueCoord g.glueBreakParam g.nodeParam
        (g.deformDomain.data.contractClass _ v) *
      g.deformDomain.smoothingMoebius g.deformDomain.centeredCoord
        (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) v :=
  (rfl)

variable (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-- **The class of a core**: the component of the glued domain `g.glueDomain hr` into which the
component `v` of `x.domain` falls, that of its class of the contraction of the nodes with
nonzero gluing parameter. -/
def coreClass (v : x.domain.V) : (g.glueDomain hr).V :=
  TrajectoryDomain.glueComponentEquiv hr g.glueBreakParam_nonneg
    (g.deformDomain.data.contractClass _ v)

theorem coreClass_def (v : x.domain.V) :
    g.coreClass hr v = TrajectoryDomain.glueComponentEquiv hr g.glueBreakParam_nonneg
      (g.deformDomain.data.contractClass _ v) :=
  (rfl)

/-- **The map of a core in coordinates**: a point `z` of the core of `v` goes to the class
`g.coreClass hr v`, at the point `g.coreMoebius v • z` of its coordinate. -/
theorem coreIncl_eq_mk (ρ₀ : ℝ) (v : x.domain.V) (z : g.deformDomain.core ρ₀ v) :
    g.coreIncl hr ρ₀ v z = Quotient.mk _
      (⟨g.coreClass hr v, g.coreMoebius v • (z : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) :=
  g.coreIncl_apply hr ρ₀ v z

/-! ### The read-back of sections -/

variable {W : Type*} [AddCommMonoid W] [Module ℝ W]

/-- **The read-back of a section to a core**: a function `ξ` on the glued domain `g.glueDomain hr`,
with values in a real vector space `W`, read on the core of the component `v` of `x.domain`
through the map `g.coreIncl hr ρ₀ v` of the core into the glued domain. It is linear in `ξ`. -/
def coreSection (ρ₀ : ℝ) (v : x.domain.V) :
    (NodalGluing.GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] (g.deformDomain.core ρ₀ v → W) :=
  LinearMap.funLeft ℝ W (g.coreIncl hr ρ₀ v)

/-- The read-back of a section `ξ` takes at the point `z` of the core the value of `ξ` at the
image of `z` in the glued domain. -/
@[simp]
theorem coreSection_apply (ρ₀ : ℝ) (v : x.domain.V)
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W) (z : g.deformDomain.core ρ₀ v) :
    g.coreSection hr ρ₀ v ξ z = ξ (g.coreIncl hr ρ₀ v z) :=
  (rfl)

/-- The read-back of a section `ξ` at the point `z` of the core, in the coordinate of the class
of `v`: the value of `ξ` at the point `g.coreMoebius v • z` of that class. -/
theorem coreSection_apply_eq_mk (ρ₀ : ℝ) (v : x.domain.V)
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W) (z : g.deformDomain.core ρ₀ v) :
    g.coreSection hr ρ₀ v ξ z = ξ (Quotient.mk _
      (⟨g.coreClass hr v, g.coreMoebius v • (z : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ)) := by
  rw [coreSection_apply, coreIncl_eq_mk]

/-! ### The read-back of one-forms -/

variable {V : (g.glueDomain hr).V → OnePoint ℂ → Type*} [∀ w z, AddCommGroup (V w z)]
  [∀ w z, Module ℝ (V w z)] [∀ w z, TopologicalSpace (V w z)]

/-- **The read-back of a one-form to a core**: a one-form of the glued domain `g.glueDomain hr`,
given in the coordinate of each class `w` as a family `η w z : T_z (OnePoint ℂ) →L[ℝ] V w z`,
read on the core of the component `v` of `x.domain` in the coordinate of `v`: its pullback
`TauCeti.formPullback` along the Möbius transformation `z ↦ g.coreMoebius v • z` of the core into
the class `g.coreClass hr v`. At `z` it is `η (g.coreClass hr v) (g.coreMoebius v • z)` composed
with the derivative of that transformation at `z` (`coreForm_apply`). -/
def coreForm (ρ₀ : ℝ) (v : x.domain.V)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (z : g.deformDomain.core ρ₀ v) :
    TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ) →L[ℝ]
      V (g.coreClass hr v) (g.coreMoebius v • (z : OnePoint ℂ)) :=
  formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.coreMoebius v • · : OnePoint ℂ → OnePoint ℂ)
    (η (g.coreClass hr v)) z

theorem coreForm_def (ρ₀ : ℝ) (v : x.domain.V) (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z)
    (z : g.deformDomain.core ρ₀ v) :
    g.coreForm hr ρ₀ v η z = formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (g.coreMoebius v • · : OnePoint ℂ → OnePoint ℂ) (η (g.coreClass hr v)) z :=
  (rfl)

/-- The read-back of a one-form `η` at the point `z` of the core, on a tangent vector `a`: the
value of `η` at the image `g.coreMoebius v • z` of `z`, on the image of `a` under the derivative
of the Möbius transformation. -/
@[simp]
theorem coreForm_apply (ρ₀ : ℝ) (v : x.domain.V) (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z)
    (z : g.deformDomain.core ρ₀ v) (a : TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ)) :
    g.coreForm hr ρ₀ v η z a = η (g.coreClass hr v) (g.coreMoebius v • (z : OnePoint ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.coreMoebius v • · : OnePoint ℂ → OnePoint ℂ) z a) :=
  formPullback_apply _ _ a

/-- The read-back of the sum of two one-forms is the sum of their read-backs. -/
@[simp]
theorem coreForm_add [∀ w z, IsTopologicalAddGroup (V w z)] (ρ₀ : ℝ) (v : x.domain.V)
    (η θ : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.coreForm hr ρ₀ v (η + θ) = g.coreForm hr ρ₀ v η + g.coreForm hr ρ₀ v θ := by
  funext z
  simp only [coreForm_def, Pi.add_apply]
  rw [formPullback_add]
  rfl

/-- The read-back of a constant multiple of a one-form is that multiple of its read-back. -/
@[simp]
theorem coreForm_const_smul [∀ w z, ContinuousSMul ℝ (V w z)] (ρ₀ : ℝ) (v : x.domain.V) (c : ℝ)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.coreForm hr ρ₀ v (c • η) = c • g.coreForm hr ρ₀ v η := by
  funext z
  simp only [coreForm_def, Pi.smul_apply]
  rw [formPullback_const_smul]
  rfl

/-- **The read-back of a `(0,1)`-form is a `(0,1)`-form.** If the one-form `η` of the class
`g.coreClass hr v` is complex antilinear at the image `g.coreMoebius v • z` of the point `z` of
the core, for the complex structure of the sphere and complex structures of the fibres, then its
read-back is complex antilinear at `z`. The Möbius transformation is holomorphic, so this is
Tau Ceti's `TauCeti.isZeroOneForm_formPullback`. -/
theorem isZeroOneForm_coreForm [∀ w z, Module ℂ (V w z)] (ρ₀ : ℝ) (v : x.domain.V)
    {η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z} (z : g.deformDomain.core ρ₀ v)
    (hη : OnePoint.almostComplexStructure.IsZeroOneForm
      (V := V (g.coreClass hr v)) (η (g.coreClass hr v) (g.coreMoebius v • (z : OnePoint ℂ)))) :
    OnePoint.almostComplexStructure.IsZeroOneForm
      (V := fun z ↦ V (g.coreClass hr v) (g.coreMoebius v • z)) (g.coreForm hr ρ₀ v η z) :=
  isZeroOneForm_formPullback
    ((isPseudoholomorphic_const_smul (M := OnePoint ℂ) (g.coreMoebius v)).isPseudoholomorphicAt
      _) hη

/-! ### The read-backs on a cylinder, in the coordinates `(s, t)` -/

/-- **The core of a cylinder in the coordinates `(s, t)`**: the points `(s, t)` of the plane with
`e^{2π(s + i t)}` in the core of the cylinder `x.domain.cylinders i` in the moved domain. -/
def cylinderCore (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) : Set (ℝ × ℝ) :=
  {q | ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) ∈
    g.deformDomain.core ρ₀ (x.domain.cylinders i)}

@[simp]
theorem mem_cylinderCore_iff {ρ₀ : ℝ} {i : Fin (x.domain.length + 1)} {q : ℝ × ℝ} :
    q ∈ g.cylinderCore ρ₀ i ↔
      ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) ∈
        g.deformDomain.core ρ₀ (x.domain.cylinders i) :=
  Iff.rfl

/-- The point `e^{2π(s + i t)}` of the core of the cylinder `x.domain.cylinders i` at a point
`(s, t)` of `g.cylinderCore ρ₀ i`. -/
def cylinderCorePoint {ρ₀ : ℝ} {i : Fin (x.domain.length + 1)} (q : g.cylinderCore ρ₀ i) :
    g.deformDomain.core ρ₀ (x.domain.cylinders i) :=
  ⟨_, q.property⟩

@[simp]
theorem coe_cylinderCorePoint {ρ₀ : ℝ} {i : Fin (x.domain.length + 1)} (q : g.cylinderCore ρ₀ i) :
    (g.cylinderCorePoint q : OnePoint ℂ) =
      ((Complex.cylinderExp ((q : ℝ × ℝ).1, ((q : ℝ × ℝ).2 : AddCircle (1 : ℝ))) : ℂ) :
        OnePoint ℂ) :=
  (rfl)

/-- **The read-back of a section to the core of a cylinder, in the coordinates `(s, t)`**: the
read-back `coreSection` of `ξ` to the core of `x.domain.cylinders i`, at the point
`e^{2π(s + i t)}` of the core, for `(s, t)` in `g.cylinderCore ρ₀ i`. It is linear in `ξ`. -/
def cylinderCoreSection (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    (NodalGluing.GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] (g.cylinderCore ρ₀ i → W) :=
  LinearMap.funLeft ℝ W g.cylinderCorePoint ∘ₗ g.coreSection hr ρ₀ (x.domain.cylinders i)

@[simp]
theorem cylinderCoreSection_apply (ρ₀ : ℝ) (i : Fin (x.domain.length + 1))
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W) (q : g.cylinderCore ρ₀ i) :
    g.cylinderCoreSection hr ρ₀ i ξ q =
      g.coreSection hr ρ₀ (x.domain.cylinders i) ξ (g.cylinderCorePoint q) :=
  (rfl)

/-- **The read-back of a one-form to the core of a cylinder, in the coordinates `(s, t)`**: the
read-back `coreForm` of `η` at the point `e^{2π(s + i t)}` of the core of `x.domain.cylinders i`,
composed with the derivative `OnePoint.cylinderExpDeriv` of `(s, t) ↦ e^{2π(s + i t)}`. Its
values on `(1, 0)` and `(0, 1)` are those of the read-back on `∂_s` and `∂_t`. -/
def cylinderCoreForm (ρ₀ : ℝ) (i : Fin (x.domain.length + 1))
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (q : g.cylinderCore ρ₀ i) :
    (ℝ × ℝ) →L[ℝ] V (g.coreClass hr (x.domain.cylinders i))
      (g.coreMoebius (x.domain.cylinders i) • (g.cylinderCorePoint q : OnePoint ℂ)) :=
  (g.coreForm hr ρ₀ (x.domain.cylinders i) η (g.cylinderCorePoint q)).comp
    (OnePoint.cylinderExpDeriv q)

@[simp]
theorem cylinderCoreForm_apply (ρ₀ : ℝ) (i : Fin (x.domain.length + 1))
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (q : g.cylinderCore ρ₀ i) (a : ℝ × ℝ) :
    g.cylinderCoreForm hr ρ₀ i η q a =
      g.coreForm hr ρ₀ (x.domain.cylinders i) η (g.cylinderCorePoint q)
        (OnePoint.cylinderExpDeriv q a) :=
  (rfl)

/-- **The read-back of a `(0,1)`-form to a cylinder, in the coordinates `(s, t)`, is complex
antilinear**: if `η` is a `(0,1)`-form at the image of the point `e^{2π(s + i t)}` of the core,
then the read-back in the coordinates `(s, t)` takes `(0, 1)` to `-i` times its value on
`(1, 0)`, that is `η (∂_t) = -i η (∂_s)`. -/
theorem cylinderCoreForm_apply_zero_one [∀ w z, Module ℂ (V w z)] (ρ₀ : ℝ)
    (i : Fin (x.domain.length + 1)) {η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z}
    (q : g.cylinderCore ρ₀ i)
    (hη : OnePoint.almostComplexStructure.IsZeroOneForm
      (V := V (g.coreClass hr (x.domain.cylinders i)))
      (η (g.coreClass hr (x.domain.cylinders i))
        (g.coreMoebius (x.domain.cylinders i) • (g.cylinderCorePoint q : OnePoint ℂ)))) :
    g.cylinderCoreForm hr ρ₀ i η q (0, 1) =
      -(Complex.I • g.cylinderCoreForm hr ρ₀ i η q (1, 0)) := by
  have h := g.isZeroOneForm_coreForm hr ρ₀ (x.domain.cylinders i) (g.cylinderCorePoint q) hη
  rw [SmoothAlmostComplexStructure.isZeroOneForm_iff] at h
  -- The derivative of the cylinder coordinates takes `(0, 1)` to `i` times its value on `(1, 0)`.
  have hD : OnePoint.almostComplexStructure.toEndomorphism (g.cylinderCorePoint q : OnePoint ℂ)
      (OnePoint.cylinderExpDeriv q (1, 0)) = OnePoint.cylinderExpDeriv q (0, 1) := by
    refine (SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply (E := ℂ) _ _).trans
      ?_
    rw [OnePoint.cylinderExpDeriv_apply, OnePoint.cylinderExpDeriv_apply, smul_eq_mul]
    push_cast
    ring_nf
    -- The two sides differ only in their multiplication: one is that of `ℂ`, the other that of
    -- the tangent space `TangentSpace 𝓘(ℝ, ℂ) _`, which is `ℂ` by definition.
    rfl
  have hv := h (OnePoint.cylinderExpDeriv q (1, 0))
  beta_reduce at hv
  rw [hD] at hv
  rw [cylinderCoreForm_apply, cylinderCoreForm_apply]
  exact hv

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
