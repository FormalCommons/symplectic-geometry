/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.MoebiusLog
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.CylinderExp
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.NeckCoord
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ReadBack
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Reading sections and one-forms of the glued domain on the side of a node

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `e` a branch of `x.domain`, over the node `e.1`, with source `v`.
The side map `g.neckSide hr ρ₀ e` (`Gluing/NeckCoord.lean`) sends `(s, t)` to the point of the
glued domain `g.glueDomain hr` whose coordinate centred at the moved flag point of `e` is
`w = ρ₀ e^{-s - 2π i t}`. In the coordinate of the class `g.coreClass hr v` of `v` this point is
the image of `w` under one Möbius transformation, `g.sideMoebius e`: the matrix of the centred
coordinate (`StableCurve.TreeCurve.centeredMoebius`) followed by `g.coreMoebius v`
(`GluingParam.neckSide_eq_mk`). This file reads sections and one-forms of the glued domain in
the coordinates `(s, t)` of the side of `e`, as `Gluing/ReadBack.lean` does on the cores. Like the
side map, the read-backs are defined for every `(s, t)`: the later steps use them on the neck
`s ∈ [0, L]`, `L = g.neckLength ρ₀ e.1`, of a smoothed node, and on the end `s ≥ 0` of a node
with vanishing gluing parameter (`Gluing/EndReadBack.lean`):

* a section, a function `ξ` on the glued domain with values in a real vector space, is read back
  as `(s, t) ↦ ξ (g.neckSide hr ρ₀ e s t)` (`GluingParam.neckSection`), linearly in `ξ`;
* a one-form, given in the coordinate of each class `w` of the glued domain as a family
  `η w z : T_z (OnePoint ℂ) →L[ℝ] V w z`, is first read in the centred coordinate of `e`, by the
  read-back `GluingParam.classForm` of `Gluing/ReadBack.lean` along `z ↦ g.sideMoebius e • z`
  (Tau Ceti's pullback `TauCeti.formPullback`), and then in the coordinates `(s, t)`, composed
  with the derivative `OnePoint.neckExpDeriv` of `(s, t) ↦ ρ₀ e^{-s - 2π i t}`
  (`GluingParam.neckForm`), so that its value on `(1, 0)` is its value on `∂_s`.

A Möbius transformation is holomorphic, so the read-back of a `(0,1)`-form is a `(0,1)`-form in
the centred coordinate (`GluingParam.isZeroOneForm_classForm`, by Tau Ceti's
`TauCeti.isZeroOneForm_formPullback`), and in the coordinates `(s, t)` it takes `(0, 1)` to
`-2π i` times its value on `(1, 0)` (`GluingParam.neckForm_apply_zero_one`): the coordinates
`(s, t)` are not conformal, but `(s, 2π t)` are.

Following [Pardon2016], §C.4 and §C.6, the later steps measure these read-backs on the necks and
on the ends.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sideMoebius`: the Möbius
  transformation from the coordinate centred at the moved flag point of `e` to the coordinate of
  the class of its source in the glued domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.centeredIncl`: the point of the glued
  domain of a given coordinate centred at the moved flag point of `e`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckSection`: the read-back of a
  section in the coordinates `(s, t)`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckForm`: the read-back of a
  one-form in the coordinates `(s, t)`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckSide_eq_mk`: the side map in the
  coordinate of the class of the source of `e`, through `sideMoebius`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckSide_eq_mk_cylinderExp`: where
  `g.sideMoebius e` sends the closed disc of radius `ρ₀` into `ℂ \ {0}`, the side map on `s ≥ 0`
  in cylinder coordinates, through `Matrix.GeneralLinearGroup.cylinderChart`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.neckForm_apply_zero_one`: in the
  coordinates `(s, t)`, the read-back of a `(0,1)`-form takes `(0, 1)` to `-2π i` times its
  value on `(1, 0)`, by `OnePoint.apply_neckExpDeriv_zero_one_of_isZeroOneForm`.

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

/-- **The Möbius transformation of a side of a node**: the centred coordinate of the branch `e`
(`StableCurve.TreeCurve.centeredMoebius`), followed by the Möbius transformation `g.coreMoebius v`
from the coordinate of the source `v` of `e` to that of its class in the glued domain. -/
def sideMoebius (e : x.domain.Flag × Bool) : GL (Fin 2) ℂ :=
  g.coreMoebius ((serreGraph g.deformDomain.data).src e) * g.deformDomain.centeredMoebius e

theorem sideMoebius_def (e : x.domain.Flag × Bool) :
    g.sideMoebius e = g.coreMoebius ((serreGraph g.deformDomain.data).src e) *
      g.deformDomain.centeredMoebius e :=
  (rfl)

/-- The point at `(s, t)` on the side of `e` is the image of its centred coordinate
`w = Complex.neckExp ρ₀ (s, t)` under `g.deformDomain.centeredMoebius e`
(`StableCurve.TreeCurve.snd_centeredPoint`). -/
theorem neckSidePoint_eq_smul (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (s t : ℝ) :
    g.neckSidePoint ρ₀ e s t =
      g.deformDomain.centeredMoebius e • (Complex.neckExp ρ₀ (s, t) : OnePoint ℂ) :=
  (g.neckSidePoint_def ρ₀ e s t).trans (g.deformDomain.snd_centeredPoint e _)

variable (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-- **The side map in the centred coordinate**: the point at `(s, t)` on the side of `e` is the
point `g.sideMoebius e • w` of the class `g.coreClass hr v` of the source `v` of `e`, for
`w = ρ₀ e^{-s - 2π i t}`. -/
theorem neckSide_eq_mk (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (s t : ℝ) :
    g.neckSide hr ρ₀ e s t = Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.sideMoebius e • (Complex.neckExp ρ₀ (s, t) : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [neckSide_apply, neckSidePoint_eq_smul, sideMoebius_def, mul_smul]

/-- **The side map in cylinder coordinates**: if `g.sideMoebius e` sends the closed disc of radius
`ρ₀ ≥ 0` into `ℂ \ {0}`, then for `s ≥ 0` the point at `(s, t)` on the side of `e` is the point
`exp (2π (s' + i t'))` of the class of the source of `e`, where `(s', t')` are the cylinder
coordinates `Matrix.GeneralLinearGroup.cylinderChart` of the centred coordinate
`w = ρ₀ e^{-s - 2π i t}`. -/
theorem neckSide_eq_mk_cylinderExp {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (e : x.domain.Flag × Bool)
    (he : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ₀, g.sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
      g.sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    g.neckSide hr ρ₀ e s t = Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        ((Complex.cylinderExp
          (((g.sideMoebius e).cylinderChart (Complex.neckExp ρ₀ (s, t))).1,
            (((g.sideMoebius e).cylinderChart (Complex.neckExp ρ₀ (s, t))).2 :
              AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [neckSide_eq_mk, Matrix.GeneralLinearGroup.smul_coe_eq_cylinderExp_cylinderChart he
    (Complex.neckExp_mem_closedBall hρ₀ (q := (s, t)) hs)]

/-! ### The point of the glued domain over a centred coordinate -/

/-- **The point of the glued domain over a centred coordinate**: the image in the glued domain
of the point of the source of `e` whose coordinate centred at the moved flag point of `e` is
`w`. -/
def centeredIncl (e : x.domain.Flag × Bool) (w : ℂ) : GluedCurve (g.glueDomain hr).data :=
  TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
    ⟨(serreGraph g.deformDomain.data).src e, (g.deformDomain.centeredPoint e w).2⟩

theorem centeredIncl_def (e : x.domain.Flag × Bool) (w : ℂ) :
    g.centeredIncl hr e w = TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
      ⟨(serreGraph g.deformDomain.data).src e, (g.deformDomain.centeredPoint e w).2⟩ :=
  (rfl)

/-- The point of the glued domain over a centred coordinate depends continuously on it. -/
theorem continuous_centeredIncl (e : x.domain.Flag × Bool) :
    Continuous (g.centeredIncl hr e) := by
  simp only [funext (g.centeredIncl_def hr e)]
  -- The component is the source of `e`, that of the centred point its flag point.
  exact (TrajectoryDomain.continuous_glueIncl hr g.glueBreakParam_nonneg).comp
    ((g.deformDomain.contMDiff_centeredPoint e (n := 0)).continuous.congr fun _ ↦
      Sigma.ext ((g.deformDomain.fst_centeredPoint e _).trans (serreGraph_src e).symm) HEq.rfl)

/-- The point of the glued domain over the centred coordinate `w` is the point
`g.sideMoebius e • w` of the class of the source of `e`. -/
theorem centeredIncl_eq_mk (e : x.domain.Flag × Bool) (w : ℂ) :
    g.centeredIncl hr e w = Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.sideMoebius e • (w : OnePoint ℂ)⟩ : Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [centeredIncl_def, sideMoebius_def, mul_smul, ← g.deformDomain.snd_centeredPoint e w]
  exact g.glueIncl_eq_mk hr _ _

/-- The side map of `e` at `(s, t)` is the point of the glued domain over the centred coordinate
`ρ₀ e^{-s - 2π i t}`. -/
theorem neckSide_eq_centeredIncl (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (s t : ℝ) :
    g.neckSide hr ρ₀ e s t = g.centeredIncl hr e (Complex.neckExp ρ₀ (s, t)) := by
  rw [neckSide_def, neckSidePoint_def, centeredIncl_def]

/-! ### The read-back of sections -/

variable {W : Type*} [AddCommMonoid W] [Module ℝ W]

/-- **The read-back of a section to the side of a node**: a function `ξ` on the glued domain
`g.glueDomain hr`, with values in a real vector space `W`, read in the coordinates `(s, t)` of the
side of `e` through the side map `g.neckSide hr ρ₀ e`. It is linear in `ξ`. It is defined for
every `(s, t)`; on the neck `s ∈ [0, L]`, `L = g.neckLength ρ₀ e.1`, of a smoothed node it reads
`ξ` through the neck map `g.neckMap hr ρ₀ e`, and for a node with `g.nodeParam e.1 = 0` it reads
`ξ` on the end `s ≥ 0`. -/
def neckSection (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    (NodalGluing.GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] (ℝ × ℝ → W) :=
  LinearMap.funLeft ℝ W fun st : ℝ × ℝ ↦ g.neckSide hr ρ₀ e st.1 st.2

/-- The read-back of a section `ξ` takes at `(s, t)` the value of `ξ` at the image of `(s, t)`
under the side map. -/
@[simp]
theorem neckSection_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W) (st : ℝ × ℝ) :
    g.neckSection hr ρ₀ e ξ st = ξ (g.neckSide hr ρ₀ e st.1 st.2) := by
  rw [neckSection, LinearMap.funLeft_apply]

/-- On the neck, the read-back of a section is `ξ` composed with the neck map. -/
theorem neckSection_apply_neckMap (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W)
    (st : Icc 0 (g.neckLength ρ₀ e.1) × ℝ) :
    g.neckSection hr ρ₀ e ξ ((st.1 : ℝ), st.2) = ξ (g.neckMap hr ρ₀ e st) := by
  rw [neckSection_apply, neckMap_apply]

/-- The read-back of a section `ξ` at `(s, t)`, in the coordinate of the class of the source `v`
of `e`: the value of `ξ` at the point `g.sideMoebius e • w` of that class, for
`w = ρ₀ e^{-s - 2π i t}`. -/
theorem neckSection_apply_eq_mk (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W) (st : ℝ × ℝ) :
    g.neckSection hr ρ₀ e ξ st = ξ (Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.sideMoebius e • (Complex.neckExp ρ₀ st : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ)) := by
  rw [neckSection_apply, neckSide_eq_mk]

/-! ### The read-back of one-forms on the neck, in the coordinates `(s, t)` -/

variable {V : (g.glueDomain hr).V → OnePoint ℂ → Type*} [∀ w z, AddCommGroup (V w z)]
  [∀ w z, Module ℝ (V w z)] [∀ w z, TopologicalSpace (V w z)]

/-- **The read-back of a one-form to the side of a node, in the coordinates `(s, t)`**: the
read-back `GluingParam.classForm` of `η` along `z ↦ g.sideMoebius e • z`, into the class of the
source of `e`, at the centred coordinate `w = ρ₀ e^{-s - 2π i t}`, composed with the derivative
`OnePoint.neckExpDeriv` of `(s, t) ↦ w`. It is defined for every `(s, t)`, for use on the neck
`s ∈ [0, L]`, `L = g.neckLength ρ₀ e.1`, of a smoothed node and on the end `s ≥ 0` of a node with
`g.nodeParam e.1 = 0`. Its values on `(1, 0)` and `(0, 1)` are those of the read-back on `∂_s`
and `∂_t`. -/
def neckForm (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z)
    (st : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] V (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
      (g.sideMoebius e • (Complex.neckExp ρ₀ st : OnePoint ℂ)) :=
  (g.classForm hr (g.coreClass hr ((serreGraph g.deformDomain.data).src e)) (g.sideMoebius e) η
    _).comp (OnePoint.neckExpDeriv ρ₀ st)

theorem neckForm_def (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (st : ℝ × ℝ) :
    g.neckForm hr ρ₀ e η st =
      (g.classForm hr (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
        (g.sideMoebius e) η _).comp (OnePoint.neckExpDeriv ρ₀ st) :=
  (rfl)

/-- The read-back in the coordinates `(s, t)` on `a` is the read-back
`GluingParam.classForm` at the centred coordinate `w = ρ₀ e^{-s - 2π i t}`, on the image of `a`
under `OnePoint.neckExpDeriv`. With `classForm_apply`, `simp` takes it on to the value of `η` at
the image `g.sideMoebius e • w` of that coordinate. -/
@[simp]
theorem neckForm_apply_eq_classForm (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (st : ℝ × ℝ) (a : ℝ × ℝ) :
    g.neckForm hr ρ₀ e η st a =
      g.classForm hr (g.coreClass hr ((serreGraph g.deformDomain.data).src e)) (g.sideMoebius e)
        η _ (OnePoint.neckExpDeriv ρ₀ st a) :=
  (rfl)

/-- The read-back of the sum of two one-forms is the sum of their read-backs. -/
@[simp]
theorem neckForm_add [∀ w z, IsTopologicalAddGroup (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η θ : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.neckForm hr ρ₀ e (η + θ) = g.neckForm hr ρ₀ e η + g.neckForm hr ρ₀ e θ := by
  funext st
  rw [Pi.add_apply, neckForm_def, neckForm_def, neckForm_def, classForm_add, Pi.add_apply,
    ContinuousLinearMap.add_comp]

/-- The read-back of a constant multiple of a one-form, by a scalar of any topological
`ℝ`-algebra `S` acting on the fibres (such as `ℂ`), is that multiple of its read-back. -/
@[simp]
theorem neckForm_const_smul {S : Type*} [CommSemiring S] [Algebra ℝ S] [TopologicalSpace S]
    [∀ w z, Module S (V w z)] [∀ w z, IsScalarTower ℝ S (V w z)]
    [∀ w z, ContinuousSMul S (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (c : S)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.neckForm hr ρ₀ e (c • η) = c • g.neckForm hr ρ₀ e η := by
  funext st
  rw [Pi.smul_apply, neckForm_def, neckForm_def, classForm_const_smul, Pi.smul_apply,
    ContinuousLinearMap.smul_comp]

/-- The read-back of the zero one-form is zero. -/
@[simp]
theorem neckForm_zero (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    g.neckForm hr ρ₀ e (0 : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) = 0 := by
  funext st
  rw [Pi.zero_apply, neckForm_def, classForm_zero, Pi.zero_apply, ContinuousLinearMap.zero_comp]

/-- **The read-back of a `(0,1)`-form in the coordinates `(s, t)`**: if `η` is a
`(0,1)`-form at the image `g.sideMoebius e • w` of the centred coordinate
`w = ρ₀ e^{-s - 2π i t}`, then its read-back takes `(0, 1)` to `-2π i` times its value on
`(1, 0)`, that is `η (∂_t) = -2π (i η (∂_s))`. -/
theorem neckForm_apply_zero_one [∀ w z, Module ℂ (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    {η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z} (st : ℝ × ℝ)
    (hη : OnePoint.almostComplexStructure.IsZeroOneForm
      (V := V (g.coreClass hr ((serreGraph g.deformDomain.data).src e)))
      (η (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
        (g.sideMoebius e • (Complex.neckExp ρ₀ st : OnePoint ℂ)))) :
    g.neckForm hr ρ₀ e η st (0, 1) =
      -((2 * π : ℝ) • (Complex.I • g.neckForm hr ρ₀ e η st (1, 0))) := by
  rw [neckForm_apply_eq_classForm, neckForm_apply_eq_classForm]
  exact OnePoint.apply_neckExpDeriv_zero_one_of_isZeroOneForm
    (g.isZeroOneForm_classForm hr _ _ _ hη)

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
