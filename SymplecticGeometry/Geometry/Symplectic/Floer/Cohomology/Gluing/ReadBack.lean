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
`g.coreMoebius v • z` of the coordinate of that class (`GluingParam.coreIncl_apply`). This file
reads sections and one-forms of the glued domain back to the core, in the coordinate of `v`:

* a section, a function `ξ` on the glued domain with values in a real vector space (such as the
  model space `E` of the target, in which the frames `CylinderFrame` read tangent vectors), is
  read back as `ξ ∘ g.coreIncl hr ρ₀ v` (`GluingParam.coreSection`), linearly in `ξ`;
* a one-form, given in the coordinate of each class `w` of the glued domain as a family
  `η w z : T_z (OnePoint ℂ) →L[ℝ] V w z`, is read back by Tau Ceti's pullback of forms
  `TauCeti.formPullback` along the Möbius transformation `z ↦ g.coreMoebius v • z`
  (`GluingParam.coreForm`). This is a case of the read-back `GluingParam.classForm` of `η` along
  any Möbius transformation `z ↦ A • z` into the coordinate of a class `w`, which
  `Gluing/NeckReadBack.lean` also uses. A Möbius transformation is holomorphic, so its
  derivative commutes with the complex structure of the sphere, and by Tau Ceti's
  `TauCeti.isZeroOneForm_formPullback` the read-back of a `(0,1)`-form is again a `(0,1)`-form
  (`GluingParam.isZeroOneForm_classForm`).

On a cylinder `x.domain.cylinders i` the points of the core are `e^{2π(s + i t)}` for `(s, t)` in
the set `g.cylinderCore ρ₀ i`, and the two read-backs are also given in the coordinates `(s, t)`
in which the frames `x.CylinderFrame i F` read tangent vectors (`GluingParam.cylinderCoreSection`,
`GluingParam.cylinderCoreForm`); the form is composed with the derivative
`OnePoint.cylinderExpDeriv` of `(s, t) ↦ e^{2π(s + i t)}`, so that its value on the vector
`(1, 0)` is its value on `∂_s`.

Following [Pardon2016], §C.4, the later steps measure the read-backs on each core at the scale of
its own component.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.classForm`: the read-back of a
  one-form along a Möbius transformation into the coordinate of a class of the glued domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreForm`: the read-back of a section
  and of a one-form to the core of `v`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCore`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreForm`: on a cylinder, the
  core in the coordinates `(s, t)`, and the two read-backs in these coordinates.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.isZeroOneForm_classForm`: the
  read-back of a `(0,1)`-form along a Möbius transformation is a `(0,1)`-form.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreForm_apply_zero_one`: on
  a cylinder, the read-back of a `(0,1)`-form in the coordinates `(s, t)` takes the vector
  `(0, 1)` to `-i` times its value on `(1, 0)`, by
  `OnePoint.apply_cylinderExpDeriv_zero_one_of_isZeroOneForm`.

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
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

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
  rw [coreSection_apply, coreIncl_apply]

/-! ### The read-back of one-forms -/

variable {V : (g.glueDomain hr).V → OnePoint ℂ → Type*} [∀ w z, AddCommGroup (V w z)]
  [∀ w z, Module ℝ (V w z)] [∀ w z, TopologicalSpace (V w z)]

/-- **The read-back of a one-form along a Möbius transformation**: a one-form of the glued domain
`g.glueDomain hr`, given in the coordinate of each class `w` as a family
`η w z : T_z (OnePoint ℂ) →L[ℝ] V w z`, read in another coordinate of the class `w` that the
Möbius transformation `z ↦ A • z` sends to the coordinate of `w`: its pullback
`TauCeti.formPullback` along `z ↦ A • z`. At `z` it is `η w (A • z)` composed with the derivative
of that transformation at `z` (`classForm_apply`). The read-backs to a core (`coreForm`) and to the
coordinate centred at a flag point (`Gluing/NeckReadBack.lean`) are of this form. -/
def classForm (w : (g.glueDomain hr).V) (A : GL (Fin 2) ℂ)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w (A • z) :=
  formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A • · : OnePoint ℂ → OnePoint ℂ) (η w) z

theorem classForm_def (w : (g.glueDomain hr).V) (A : GL (Fin 2) ℂ)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (z : OnePoint ℂ) :
    g.classForm hr w A η z =
      formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A • · : OnePoint ℂ → OnePoint ℂ) (η w) z :=
  (rfl)

/-- The read-back of a one-form `η` along `z ↦ A • z` at `z`, on a tangent vector `a`: the value
of `η` at `A • z` on the image of `a` under the derivative of the Möbius transformation. -/
@[simp]
theorem classForm_apply (w : (g.glueDomain hr).V) (A : GL (Fin 2) ℂ)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (z : OnePoint ℂ)
    (a : TangentSpace 𝓘(ℝ, ℂ) z) :
    g.classForm hr w A η z a =
      η w (A • z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A • · : OnePoint ℂ → OnePoint ℂ) z a) :=
  formPullback_apply _ _ a

/-- The read-back of the sum of two one-forms is the sum of their read-backs. -/
@[simp]
theorem classForm_add [∀ w z, IsTopologicalAddGroup (V w z)] (w : (g.glueDomain hr).V)
    (A : GL (Fin 2) ℂ) (η θ : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.classForm hr w A (η + θ) = g.classForm hr w A η + g.classForm hr w A θ := by
  funext z
  simp only [classForm_def, Pi.add_apply]
  rw [formPullback_add]
  -- The two sides differ only in how the fibre is written: the pullback fibre `(f *ᵖ V) z` on
  -- the left, which is `V (f z)` by definition, on the right.
  rfl

/-- The read-back of a constant multiple of a one-form, by a scalar of any topological
`ℝ`-algebra `S` acting on the fibres (such as `ℂ`), is that multiple of its read-back. -/
@[simp]
theorem classForm_const_smul {S : Type*} [CommSemiring S] [Algebra ℝ S] [TopologicalSpace S]
    [∀ w z, Module S (V w z)] [∀ w z, IsScalarTower ℝ S (V w z)]
    [∀ w z, ContinuousSMul S (V w z)] (w : (g.glueDomain hr).V) (A : GL (Fin 2) ℂ) (c : S)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.classForm hr w A (c • η) = c • g.classForm hr w A η := by
  funext z
  simp only [classForm_def, Pi.smul_apply]
  rw [formPullback_const_smul]
  -- As in `classForm_add`, the fibres differ only in how they are written.
  rfl

/-- The read-back of the zero one-form is zero. -/
@[simp]
theorem classForm_zero (w : (g.glueDomain hr).V) (A : GL (Fin 2) ℂ) :
    g.classForm hr w A (0 : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) = 0 := by
  funext z
  simp only [classForm_def, Pi.zero_apply]
  rw [formPullback_zero]
  -- As in `classForm_add`, the fibres differ only in how they are written.
  rfl

/-- **The read-back of a `(0,1)`-form is a `(0,1)`-form.** If the one-form `η` of the class `w` is
complex antilinear at `A • z`, for the complex structure of the sphere and complex structures of
the fibres, then its read-back along `z ↦ A • z` is complex antilinear at `z`. The Möbius
transformation is holomorphic, so this is Tau Ceti's `TauCeti.isZeroOneForm_formPullback`. -/
theorem isZeroOneForm_classForm [∀ w z, Module ℂ (V w z)] (w : (g.glueDomain hr).V)
    (A : GL (Fin 2) ℂ) {η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z} (z : OnePoint ℂ)
    (hη : OnePoint.almostComplexStructure.IsZeroOneForm (V := V w) (η w (A • z))) :
    OnePoint.almostComplexStructure.IsZeroOneForm (V := fun z ↦ V w (A • z))
      (g.classForm hr w A η z) :=
  isZeroOneForm_formPullback
    ((isPseudoholomorphic_const_smul (M := OnePoint ℂ) A).isPseudoholomorphicAt _) hη

/-- **The read-back of a one-form to a core**: a one-form `η` of the glued domain `g.glueDomain hr`
read on the core of the component `v` of `x.domain` in the coordinate of `v`, that is, its
read-back `classForm` along the Möbius transformation `z ↦ g.coreMoebius v • z` of the core into
the class `g.coreClass hr v`, at the points of the core. -/
def coreForm (ρ₀ : ℝ) (v : x.domain.V)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (z : g.deformDomain.core ρ₀ v) :
    TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ) →L[ℝ]
      V (g.coreClass hr v) (g.coreMoebius v • (z : OnePoint ℂ)) :=
  g.classForm hr (g.coreClass hr v) (g.coreMoebius v) η z

@[simp]
theorem coreForm_def (ρ₀ : ℝ) (v : x.domain.V) (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z)
    (z : g.deformDomain.core ρ₀ v) :
    g.coreForm hr ρ₀ v η z = g.classForm hr (g.coreClass hr v) (g.coreMoebius v) η z :=
  (rfl)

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

/-- The core of a cylinder in the coordinates `(s, t)` is closed: it is the preimage of the
closed core (`StableCurve.TreeCurve.isClosed_core`) under the continuous map
`(s, t) ↦ e^{2π(s + i t)}`. -/
theorem isClosed_cylinderCore (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    IsClosed (g.cylinderCore ρ₀ i) :=
  StableCurve.TreeCurve.isClosed_core.preimage (OnePoint.continuous_coe.comp
    (Complex.continuous_cylinderExp.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd))))

/-- The core of a cylinder in the coordinates `(s, t)` is measurable. -/
theorem measurableSet_cylinderCore (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    MeasurableSet (g.cylinderCore ρ₀ i) :=
  (g.isClosed_cylinderCore ρ₀ i).measurableSet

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

/-- The read-back in the coordinates `(s, t)` on `a` is the read-back `coreForm` at the point
`e^{2π(s + i t)}` of the core, on the image of `a` under `OnePoint.cylinderExpDeriv`. -/
theorem cylinderCoreForm_apply_eq_coreForm (ρ₀ : ℝ) (i : Fin (x.domain.length + 1))
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (q : g.cylinderCore ρ₀ i) (a : ℝ × ℝ) :
    g.cylinderCoreForm hr ρ₀ i η q a =
      g.coreForm hr ρ₀ (x.domain.cylinders i) η (g.cylinderCorePoint q)
        (OnePoint.cylinderExpDeriv q a) :=
  (rfl)

/-- The read-back in the coordinates `(s, t)` on `a`: the value of `η`, in the class of the
cylinder, at the image `g.coreMoebius (x.domain.cylinders i) • z` of the point
`z = e^{2π(s + i t)}` of the core, on the image of `a` under `OnePoint.cylinderExpDeriv` and then
under the derivative at `z` of the Möbius transformation.

Through `cylinderCoreForm_apply_eq_coreForm`, `coreForm_def` and `classForm_apply`, `simp`
reaches this only after rewriting `OnePoint.cylinderExpDeriv q a` to a complex number by
`OnePoint.cylinderExpDeriv_apply`, which `OnePoint.apply_eq_apply_tangentSpaceCastModel_symm` then
retypes as a tangent vector at `g.cylinderCorePoint q`; this lemma keeps the vector
`OnePoint.cylinderExpDeriv q a`. -/
@[simp]
theorem cylinderCoreForm_apply (ρ₀ : ℝ) (i : Fin (x.domain.length + 1))
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (q : g.cylinderCore ρ₀ i) (a : ℝ × ℝ) :
    g.cylinderCoreForm hr ρ₀ i η q a =
      η (g.coreClass hr (x.domain.cylinders i))
        (g.coreMoebius (x.domain.cylinders i) • (g.cylinderCorePoint q : OnePoint ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (g.coreMoebius (x.domain.cylinders i) • · : OnePoint ℂ → OnePoint ℂ)
          (g.cylinderCorePoint q) (OnePoint.cylinderExpDeriv q a)) :=
  g.classForm_apply hr _ _ η _ _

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
  rw [cylinderCoreForm_apply_eq_coreForm, cylinderCoreForm_apply_eq_coreForm, coreForm_def]
  exact OnePoint.apply_cylinderExpDeriv_zero_one_of_isZeroOneForm
    (g.isZeroOneForm_classForm hr _ _ _ hη)

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
