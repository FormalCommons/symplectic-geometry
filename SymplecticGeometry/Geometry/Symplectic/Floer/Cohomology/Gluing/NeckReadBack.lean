/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.CylinderExp
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.NeckCoord
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Reading sections and one-forms of the glued domain on the neck of a node

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `e` a branch of `x.domain`, over the node `e.1`, with source `v`.
The side map `g.neckSide hr ρ₀ e` (`Gluing/NeckCoord.lean`) sends `(s, t)` to the point of the
glued domain `g.glueDomain hr` whose coordinate centred at the moved flag point of `e` is
`w = ρ₀ e^{-s - 2π i t}`. In the coordinate of the class `g.coreClass hr v` of `v` this point is
the image of `w` under one Möbius transformation, `g.sideMoebius e`: the matrix of the centred
coordinate (`GluingParam.centeredMoebius`) followed by `g.coreMoebius v`
(`GluingParam.neckSide_eq_mk`). This file reads sections and one-forms of the glued domain on the
neck `s ∈ [0, L]`, `L = g.neckLength ρ₀ e.1`, in the coordinates `(s, t)`, as
`Gluing/ReadBack.lean` does on the cores:

* a section, a function `ξ` on the glued domain with values in a real vector space, is read back
  as `ξ ∘ g.neckMap hr ρ₀ e` (`GluingParam.neckSection`), linearly in `ξ`;
* a one-form, given in the coordinate of each class `w` of the glued domain as a family
  `η w z : T_z (OnePoint ℂ) →L[ℝ] V w z`, is first read in the centred coordinate of `e`, by Tau
  Ceti's pullback `TauCeti.formPullback` along `z ↦ g.sideMoebius e • z`
  (`GluingParam.sideForm`), and then in the coordinates `(s, t)`, composed with the derivative
  `OnePoint.neckCoordDeriv` of `(s, t) ↦ ρ₀ e^{-s - 2π i t}` (`GluingParam.neckForm`), so that
  its value on `(1, 0)` is its value on `∂_s`.

A Möbius transformation is holomorphic, so the read-back of a `(0,1)`-form is a `(0,1)`-form in
the centred coordinate (`GluingParam.isZeroOneForm_sideForm`, by Tau Ceti's
`TauCeti.isZeroOneForm_formPullback`), and in the coordinates `(s, t)` it takes `(0, 1)` to
`-2π i` times its value on `(1, 0)` (`GluingParam.neckForm_apply_zero_one`): the coordinates
`(s, t)` are not conformal, but `(s, 2π t)` are.

Following [Pardon2016], §C.4 and §C.6, the later steps measure these read-backs on the necks.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sideMoebius`: the Möbius
  transformation from the coordinate centred at the moved flag point of `e` to the coordinate of
  the class of its source in the glued domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckSection`: the read-back of a
  section to the neck.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sideForm`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckForm`: the read-back of a one-form
  in the centred coordinate, and on the neck in the coordinates `(s, t)`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckSide_eq_mk`: the side map in the
  coordinate of the class of the source of `e`, through `sideMoebius`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.isZeroOneForm_sideForm`: the read-back
  of a `(0,1)`-form is a `(0,1)`-form in the centred coordinate.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckForm_apply_zero_one`: on the neck,
  the read-back of a `(0,1)`-form takes `(0, 1)` to `-2π i` times its value on `(1, 0)`, by
  `OnePoint.apply_neckCoordDeriv_zero_one_of_isZeroOneForm`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set TauCeti NodalGluing Real
open scoped Matrix Manifold TauCeti.ComplexManifold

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

/-! ### The side map through one Möbius transformation -/

/-- **The centred coordinate of a branch as a Möbius transformation**: the invertible matrix
`g.deformDomain.centeredCoord e`, centred at the moved flag point of the branch `e`. -/
def centeredMoebius (e : x.domain.Flag × Bool) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero _ (g.deformDomain.det_centeredCoord_ne_zero e)

@[simp]
theorem coe_centeredMoebius (e : x.domain.Flag × Bool) :
    (g.centeredMoebius e : Matrix (Fin 2) (Fin 2) ℂ) = g.deformDomain.centeredCoord e :=
  Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _

/-- **The Möbius transformation of a side of a node**: the centred coordinate of the branch `e`
(`centeredMoebius`), followed by the Möbius transformation `g.coreMoebius v` from the coordinate
of the source `v` of `e` to that of its class in the glued domain. -/
def sideMoebius (e : x.domain.Flag × Bool) : GL (Fin 2) ℂ :=
  g.coreMoebius ((serreGraph g.deformDomain.data).src e) * g.centeredMoebius e

theorem sideMoebius_def (e : x.domain.Flag × Bool) :
    g.sideMoebius e = g.coreMoebius ((serreGraph g.deformDomain.data).src e) *
      g.centeredMoebius e :=
  (rfl)

/-- The point at `(s, t)` on the side of `e` is the image of its centred coordinate
`w = ρ₀ e^{-s - 2π i t}` under `g.centeredMoebius e`. -/
theorem neckSidePoint_eq_smul (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (s t : ℝ) :
    g.neckSidePoint ρ₀ e s t =
      g.centeredMoebius e •
        ((ρ₀ * Complex.exp (-(s + 2 * π * t * Complex.I)) : ℂ) : OnePoint ℂ) := by
  rw [neckSidePoint_def, ← OnePoint.ofHomogeneous_mulVec_toHomogeneous, coe_centeredMoebius,
    OnePoint.toHomogeneous_coe]

variable (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-- **The side map in the centred coordinate**: the point at `(s, t)` on the side of `e` is the
point `g.sideMoebius e • w` of the class `g.coreClass hr v` of the source `v` of `e`, for
`w = ρ₀ e^{-s - 2π i t}`. -/
theorem neckSide_eq_mk (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (s t : ℝ) :
    g.neckSide hr ρ₀ e s t = Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.sideMoebius e • ((ρ₀ * Complex.exp (-(s + 2 * π * t * Complex.I)) : ℂ) : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [neckSide_apply, neckSidePoint_eq_smul, sideMoebius_def, mul_smul]

/-! ### The read-back of sections -/

variable {W : Type*} [AddCommMonoid W] [Module ℝ W]

/-- **The read-back of a section to the neck of a node**: a function `ξ` on the glued domain
`g.glueDomain hr`, with values in a real vector space `W`, read on the neck `s ∈ [0, L]`,
`L = g.neckLength ρ₀ e.1`, in the coordinates `(s, t)` of the side of `e`, through the neck map
`g.neckMap hr ρ₀ e`. It is linear in `ξ`. -/
def neckSection (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    (NodalGluing.GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ]
      (Icc 0 (g.neckLength ρ₀ e.1) × ℝ → W) :=
  LinearMap.funLeft ℝ W (g.neckMap hr ρ₀ e)

/-- The read-back of a section `ξ` takes at `(s, t)` the value of `ξ` at the image of `(s, t)`
under the side map. -/
@[simp]
theorem neckSection_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W)
    (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ) :
    g.neckSection hr ρ₀ e ξ st = ξ (g.neckSide hr ρ₀ e st.1 st.2) := by
  rw [neckSection, LinearMap.funLeft_apply, neckMap_apply]

/-- The read-back of a section `ξ` at `(s, t)`, in the coordinate of the class of the source `v`
of `e`: the value of `ξ` at the point `g.sideMoebius e • w` of that class, for
`w = ρ₀ e^{-s - 2π i t}`. -/
theorem neckSection_apply_eq_mk (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W)
    (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ) :
    g.neckSection hr ρ₀ e ξ st = ξ (Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.sideMoebius e •
          ((ρ₀ * Complex.exp (-((st.1 : ℝ) + 2 * π * st.2 * Complex.I)) : ℂ) : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ)) := by
  rw [neckSection_apply, neckSide_eq_mk]

/-! ### The read-back of one-forms in the centred coordinate -/

variable {V : (g.glueDomain hr).V → OnePoint ℂ → Type*} [∀ w z, AddCommGroup (V w z)]
  [∀ w z, Module ℝ (V w z)] [∀ w z, TopologicalSpace (V w z)]

/-- **The read-back of a one-form to the centred coordinate of a branch**: a one-form of the glued
domain `g.glueDomain hr`, given in the coordinate of each class `w` as a family
`η w z : T_z (OnePoint ℂ) →L[ℝ] V w z`, read in the coordinate centred at the moved flag point of
the branch `e`: its pullback `TauCeti.formPullback` along `z ↦ g.sideMoebius e • z`, into the
class `g.coreClass hr v` of the source `v` of `e`. -/
def sideForm (e : x.domain.Flag × Bool) (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z)
    (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
      V (g.coreClass hr ((serreGraph g.deformDomain.data).src e)) (g.sideMoebius e • z) :=
  formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.sideMoebius e • · : OnePoint ℂ → OnePoint ℂ)
    (η (g.coreClass hr ((serreGraph g.deformDomain.data).src e))) z

theorem sideForm_def (e : x.domain.Flag × Bool) (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z)
    (z : OnePoint ℂ) :
    g.sideForm hr e η z = formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (g.sideMoebius e • · : OnePoint ℂ → OnePoint ℂ)
      (η (g.coreClass hr ((serreGraph g.deformDomain.data).src e))) z :=
  (rfl)

/-- The read-back of a one-form `η` at `z`, on a tangent vector `a`: the value of `η` at
`g.sideMoebius e • z` on the image of `a` under the derivative of the Möbius transformation. -/
@[simp]
theorem sideForm_apply (e : x.domain.Flag × Bool)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (z : OnePoint ℂ)
    (a : TangentSpace 𝓘(ℝ, ℂ) z) :
    g.sideForm hr e η z a = η (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
      (g.sideMoebius e • z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.sideMoebius e • · : OnePoint ℂ → OnePoint ℂ) z a) :=
  formPullback_apply _ _ a

/-- The read-back of the sum of two one-forms is the sum of their read-backs. -/
@[simp]
theorem sideForm_add [∀ w z, IsTopologicalAddGroup (V w z)] (e : x.domain.Flag × Bool)
    (η θ : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.sideForm hr e (η + θ) = g.sideForm hr e η + g.sideForm hr e θ := by
  funext z
  simp only [sideForm_def, Pi.add_apply]
  rw [formPullback_add]
  -- The two sides differ only in how the fibre is written: the pullback fibre `(f *ᵖ V) z` on
  -- the left, which is `V (f z)` by definition, on the right.
  rfl

/-- The read-back of a constant multiple of a one-form, by a scalar of any topological
`ℝ`-algebra `S` acting on the fibres (such as `ℂ`), is that multiple of its read-back. -/
@[simp]
theorem sideForm_const_smul {S : Type*} [CommSemiring S] [Algebra ℝ S] [TopologicalSpace S]
    [∀ w z, Module S (V w z)] [∀ w z, IsScalarTower ℝ S (V w z)]
    [∀ w z, ContinuousSMul S (V w z)] (e : x.domain.Flag × Bool) (c : S)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.sideForm hr e (c • η) = c • g.sideForm hr e η := by
  funext z
  simp only [sideForm_def, Pi.smul_apply]
  rw [formPullback_const_smul]
  -- As in `sideForm_add`, the fibres differ only in how they are written.
  rfl

/-- The read-back of the zero one-form is zero. -/
@[simp]
theorem sideForm_zero (e : x.domain.Flag × Bool) :
    g.sideForm hr e (0 : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) = 0 := by
  funext z
  simp only [sideForm_def, Pi.zero_apply]
  rw [formPullback_zero]
  -- As in `sideForm_add`, the fibres differ only in how they are written.
  rfl

/-- **The read-back of a `(0,1)`-form is a `(0,1)`-form in the centred coordinate.** If the
one-form `η` of the class `g.coreClass hr v` of the source `v` of `e` is complex antilinear at
`g.sideMoebius e • z`, for the complex structure of the sphere and complex structures of the
fibres, then its read-back is complex antilinear at `z`. The Möbius transformation is
holomorphic, so this is Tau Ceti's `TauCeti.isZeroOneForm_formPullback`. -/
theorem isZeroOneForm_sideForm [∀ w z, Module ℂ (V w z)] (e : x.domain.Flag × Bool)
    {η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z} (z : OnePoint ℂ)
    (hη : OnePoint.almostComplexStructure.IsZeroOneForm
      (V := V (g.coreClass hr ((serreGraph g.deformDomain.data).src e)))
      (η (g.coreClass hr ((serreGraph g.deformDomain.data).src e)) (g.sideMoebius e • z))) :
    OnePoint.almostComplexStructure.IsZeroOneForm
      (V := fun z ↦ V (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
        (g.sideMoebius e • z))
      (g.sideForm hr e η z) :=
  isZeroOneForm_formPullback
    ((isPseudoholomorphic_const_smul (M := OnePoint ℂ) (g.sideMoebius e)).isPseudoholomorphicAt
      _) hη

/-! ### The read-back of one-forms on the neck, in the coordinates `(s, t)` -/

/-- **The read-back of a one-form to the neck of a node, in the coordinates `(s, t)`**: the
read-back `sideForm` of `η` at the centred coordinate `w = ρ₀ e^{-s - 2π i t}`, composed with the
derivative `OnePoint.neckCoordDeriv` of `(s, t) ↦ w`, for `(s, t)` on the neck `s ∈ [0, L]`,
`L = g.neckLength ρ₀ e.1`. Its values on `(1, 0)` and `(0, 1)` are those of the read-back on `∂_s`
and `∂_t`. -/
def neckForm (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z)
    (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ) :
    (ℝ × ℝ) →L[ℝ] V (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
      (g.sideMoebius e •
        ((ρ₀ * Complex.exp (-((st.1 : ℝ) + 2 * π * st.2 * Complex.I)) : ℂ) : OnePoint ℂ)) :=
  (g.sideForm hr e η _).comp (OnePoint.neckCoordDeriv ρ₀ ((st.1 : ℝ), st.2))

theorem neckForm_def (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ) :
    g.neckForm hr ρ₀ e η st =
      (g.sideForm hr e η _).comp (OnePoint.neckCoordDeriv ρ₀ ((st.1 : ℝ), st.2)) :=
  (rfl)

@[simp]
theorem neckForm_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ)
    (a : ℝ × ℝ) :
    g.neckForm hr ρ₀ e η st a =
      g.sideForm hr e η _ (OnePoint.neckCoordDeriv ρ₀ ((st.1 : ℝ), st.2) a) :=
  (rfl)

/-- The read-back on the neck of the sum of two one-forms is the sum of their read-backs. -/
@[simp]
theorem neckForm_add [∀ w z, IsTopologicalAddGroup (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η θ : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.neckForm hr ρ₀ e (η + θ) = g.neckForm hr ρ₀ e η + g.neckForm hr ρ₀ e θ := by
  funext st
  rw [Pi.add_apply, neckForm_def, neckForm_def, neckForm_def, sideForm_add, Pi.add_apply,
    ContinuousLinearMap.add_comp]

/-- The read-back on the neck of a constant multiple of a one-form, by a scalar of any topological
`ℝ`-algebra `S` acting on the fibres (such as `ℂ`), is that multiple of its read-back. -/
@[simp]
theorem neckForm_const_smul {S : Type*} [CommSemiring S] [Algebra ℝ S] [TopologicalSpace S]
    [∀ w z, Module S (V w z)] [∀ w z, IsScalarTower ℝ S (V w z)]
    [∀ w z, ContinuousSMul S (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (c : S)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.neckForm hr ρ₀ e (c • η) = c • g.neckForm hr ρ₀ e η := by
  funext st
  rw [Pi.smul_apply, neckForm_def, neckForm_def, sideForm_const_smul, Pi.smul_apply,
    ContinuousLinearMap.smul_comp]

/-- The read-back on the neck of the zero one-form is zero. -/
@[simp]
theorem neckForm_zero (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    g.neckForm hr ρ₀ e (0 : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) = 0 := by
  funext st
  rw [Pi.zero_apply, neckForm_def, sideForm_zero, Pi.zero_apply, ContinuousLinearMap.zero_comp]

/-- **The read-back of a `(0,1)`-form on the neck, in the coordinates `(s, t)`**: if `η` is a
`(0,1)`-form at the image `g.sideMoebius e • w` of the centred coordinate
`w = ρ₀ e^{-s - 2π i t}`, then its read-back takes `(0, 1)` to `-2π i` times its value on
`(1, 0)`, that is `η (∂_t) = -2π (i η (∂_s))`. -/
theorem neckForm_apply_zero_one [∀ w z, Module ℂ (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    {η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z} (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ)
    (hη : OnePoint.almostComplexStructure.IsZeroOneForm
      (V := V (g.coreClass hr ((serreGraph g.deformDomain.data).src e)))
      (η (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
        (g.sideMoebius e •
          ((ρ₀ * Complex.exp (-((st.1 : ℝ) + 2 * π * st.2 * Complex.I)) : ℂ) : OnePoint ℂ)))) :
    g.neckForm hr ρ₀ e η st (0, 1) =
      -((2 * π : ℝ) • (Complex.I • g.neckForm hr ρ₀ e η st (1, 0))) := by
  rw [neckForm_apply, neckForm_apply]
  exact OnePoint.apply_neckCoordDeriv_zero_one_of_isZeroOneForm
    (g.isZeroOneForm_sideForm hr e _ hη)

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
