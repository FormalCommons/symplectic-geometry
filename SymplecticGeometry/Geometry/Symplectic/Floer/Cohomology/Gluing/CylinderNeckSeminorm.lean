/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.RestrictSeminorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Norm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ReadBack
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Zero

/-!
# The weighted seminorms on the necks and ends of the glued cylinders

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `i` a cylinder of `x.domain`. Write `D = g.deformDomain`, and `c` for
the class of the cylinder `i` in the glued domain `g.glueDomain hr` (`GluingParam.cylinderClass`):
its cylinders `j, …, k` of `D` (the run `D.glueRun`) form the cylinder
`TrajectoryDomain.glueCylinderIndex hr _ i` of the glued domain, and the coordinate `s` of that
cylinder is `s_j - c_j` on the cylinder `j`, `c_j` being the shift `TrajectoryDomain.glueShift`
(`TrajectoryDomain.glueIncl_cylinders_cylinderExp`). This file reads sections and one-forms of
the glued domain on that cylinder, in its coordinates `(s, t)`, and measures them on its necks
and ends, with the glued admissible weight of `Gluing/Norm.lean`:

* the read-back of a section `ξ`, a function on the glued domain with values in a real vector
  space, is `(s, t) ↦ ξ (e^{2π(s + i t)})` on that cylinder (`GluingParam.glueCylinderSection`);
  that of a one-form is its value at `e^{2π(s + i t)}` composed with the derivative
  `OnePoint.cylinderExpDeriv` of `(s, t) ↦ e^{2π(s + i t)}` (`GluingParam.glueCylinderForm`), so
  that its values on `(1, 0)` and `(0, 1)` are its values on `∂_s` and `∂_t`, and for a
  `(0,1)`-form the second follows from the first (`GluingParam.glueCylinderForm_apply_zero_one`);
* the ends of a cylinder, `Complex.cylinderEnds ρ₀`, are the `(s, t)` with `e^{2π(s + i t)}`
  in the disc of radius `ρ₀` about `0` or about `∞`, the two discs that the core leaves out about
  the special points `0` and `∞` of a cylinder; the ends of the glued cylinder,
  `GluingParam.glueCylinderEnds ρ₀ i`, are the `(s, t)` such that `(s + c_j, t)` lies in the ends
  of the cylinder `j` for every cylinder `j` of the run. These are the necks of the glued breaks
  and the two ends. The set misses the cores, which `Gluing/CylinderCoreSeminorm.lean` measures
  (`GluingParam.notMem_glueCylinderEnds_of_mem_cylinderCore`), and the discs about the bubble
  nodes of the cylinders of the run, which have scales of their own, wherever those discs are
  disjoint from the discs about `0` and `∞`.

As `x.sobolevDomain` measures the section `Φ i η` of a cylinder of `x.domain` by the element
`ζ = e^{κ} η` of `TauCeti.CylinderSobolev.W1p F r`, for an admissible weight `κ`, the weighted
seminorms here measure a section `ξ` of the glued domain, read in a frame
`Φ : ℝ × ℝ → F ≃L[ℝ] E` along the glued cylinder, by an element of `W1p F r` whose value agrees
on the ends with `q ↦ e^{w(q.1)} (Φ q)⁻¹ (g.glueCylinderSection hr i ξ q)`, `w` being the glued
weight `TrajectoryDomain.glueWeight D _ _ κ ε c` of width `ε`; and a one-form `η` by an element
of `Lp F r stripMeasure` that agrees there with
`q ↦ e^{w(q.1)} (Φ q)⁻¹ (g.glueCylinderForm hr i η q (1, 0))`. The seminorms are the general
seminorms on a set, `TauCeti.CylinderSobolev.W1p.restrictSeminorm F r` and
`MeasureTheory.Lp.restrictSeminorm ℝ`, on `g.glueCylinderEnds ρ₀ i`; they depend only on these
weighted read-backs
(`GluingParam.w1pRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderSection`,
`GluingParam.lpRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderForm`). The frame is a map
`ℝ × ℝ → F ≃L[ℝ] E` and not a frame `x.CylinderFrame i F` of `x`, which is a frame along the map
of the one cylinder `i`, while a glued cylinder is made of the cylinders of a whole run.

At the gluing parameter `0` every class is the one cylinder `i`
(`GluingParam.eq_of_mem_glueRun_cylinderClass_zero`), with shift `0`, the glued weight is `κ`
(`GluingParam.glueWeight_zero`), and the ends of the glued cylinder are the ends of the cylinder
`i` (`GluingParam.glueCylinderEnds_zero`). The read-back of a section at `(s, t)` is then the
value of `ξ` at the image of the point `(s, t)` of the cylinder `i` of `x.domain`
(`GluingParam.glueCylinderSection_zero_apply`), and that of a one-form is its value in the class
of the cylinder `i` (`GluingParam.glueCylinderForm_apply_eq_coreClass`, which holds for every
`g`). So with the frame `Φ.toEquiv` of a frame `Φ : x.CylinderFrame i F`, the seminorms are those
of the ends of the cylinder `i` of `x.domain`, with the weight `e^{κ}` of `x.sobolevDomain`
(`GluingParam.w1pRestrictSeminorm_cylinderEnds_zero_eq_of_glueIncl`,
`GluingParam.lpRestrictSeminorm_cylinderEnds_zero_eq_of_coreClass`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueCylinderSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueCylinderForm`: the read-backs of
  a section and of a one-form to the glued cylinder of `i`, in its coordinates `(s, t)`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueCylinderEnds`: the ends of the
  glued cylinder of `i`, built from the ends `Complex.cylinderEnds` of each cylinder of its run.

## Main results

* `GluingParam.glueCylinderSection_apply_eq_glueIncl`: the read-back of a section at `(s, t)` is
  its value at the point `(s + c_i, t)` of the cylinder `i` of `D`, through `glueIncl`.
* `GluingParam.notMem_glueCylinderEnds_of_mem_cylinderCore`: the ends of the glued cylinder miss
  the translated cores.
* `GluingParam.w1pRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderSection`,
  `GluingParam.lpRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderForm`: the weighted
  seminorms on the ends depend only on the weighted read-backs.
* `GluingParam.glueCylinderEnds_zero`: at `g = 0`, the ends of the glued cylinder of `i` are those
  of the cylinder `i`.
* `GluingParam.w1pRestrictSeminorm_cylinderEnds_zero_eq_of_glueIncl`,
  `GluingParam.lpRestrictSeminorm_cylinderEnds_zero_eq_of_coreClass`: at `g = 0`, the seminorms of
  the ends of the cylinder `i` of `x.domain` in a frame of `x`, weighted by `κ`.
* `GluingParam.ae_eq_glueCylinderForm_zero_of_coreClass`: at `g = 0`, a relation on the ends of
  the glued cylinder with the value of a one-form in the class of the cylinder `i`, weighted by
  `κ`, is the relation with its read-back `glueCylinderForm`, weighted by the glued weight.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6: weights on the necks.
-/

public noncomputable section

open MeasureTheory TauCeti
open StripSobolev (stripMeasure)
open Complex (cylinderEnds isOpen_cylinderEnds)
open scoped ENNReal Manifold TauCeti.ComplexManifold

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

/-- **The ends of a cylinder miss its core**: `0` and `∞` are special points of every cylinder
(`TrajectoryDomain.zero_mem_specialPoints_cylinders`,
`TrajectoryDomain.infty_mem_specialPoints_cylinders`), so the core lies outside the discs about
them. -/
theorem notMem_cylinderCore_of_mem_cylinderEnds {ρ₀ : ℝ} {i : Fin (x.domain.length + 1)}
    {q : ℝ × ℝ} (hq : q ∈ cylinderEnds ρ₀) : q ∉ g.cylinderCore ρ₀ i := by
  intro hc
  rw [mem_cylinderCore_iff, ← g.cylinders_deformCylinderIndex i,
    StableCurve.TreeCurve.coe_mem_core_iff] at hc
  have h0 := hc.1 0 (g.deformDomain.zero_mem_specialPoints_cylinders _)
  have h1 := hc.2 (g.deformDomain.infty_mem_specialPoints_cylinders _)
  rw [sub_zero, Complex.norm_cylinderExp] at h0
  rw [Complex.norm_cylinderExp] at h1
  rcases Complex.mem_cylinderEnds_iff.mp hq with h | h <;> linarith

/-- **The ends of a glued cylinder**, in its coordinates `(s, t)`: the points `(s, t)` such that,
for every cylinder `j` of `x.domain` in the class of `i`, the point `(s + c_j, t)` of the cylinder
`j` lies in its ends `cylinderEnds ρ₀`, `c_j` being the shift `TrajectoryDomain.glueShift` of
`j`. These are the points that each cylinder of the class sees near `0` or `∞`: the necks of the
glued breaks and the two ends of the glued cylinder. The set misses the core of each cylinder of
the class (`GluingParam.notMem_glueCylinderEnds_of_mem_cylinderCore`), and, where the discs of
radius `ρ₀` about the special points of a cylinder are disjoint, the discs about its bubble
nodes. -/
def glueCylinderEnds (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) : Set (ℝ × ℝ) :=
  {q | ∀ j, g.deformCylinderIndex j ∈
      g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i) →
    (q.1 + g.deformDomain.glueShift g.glueBreakParam g.nodeParam (g.cylinderClass i)
      (g.deformCylinderIndex j), q.2) ∈ cylinderEnds ρ₀}

theorem mem_glueCylinderEnds_iff {ρ₀ : ℝ} {i : Fin (x.domain.length + 1)} {q : ℝ × ℝ} :
    q ∈ g.glueCylinderEnds ρ₀ i ↔
      ∀ j, g.deformCylinderIndex j ∈
          g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i) →
        (q.1 + g.deformDomain.glueShift g.glueBreakParam g.nodeParam (g.cylinderClass i)
          (g.deformCylinderIndex j), q.2) ∈ cylinderEnds ρ₀ :=
  Iff.rfl

/-- The ends of a glued cylinder are open: a finite intersection of preimages of the open ends
of a cylinder under translations. -/
theorem isOpen_glueCylinderEnds (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    IsOpen (g.glueCylinderEnds ρ₀ i) := by
  have : g.glueCylinderEnds ρ₀ i = ⋂ j, ⋂ (_ : g.deformCylinderIndex j ∈
      g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i)),
      (fun q : ℝ × ℝ ↦ (q.1 + g.deformDomain.glueShift g.glueBreakParam g.nodeParam
        (g.cylinderClass i) (g.deformCylinderIndex j), q.2)) ⁻¹' cylinderEnds ρ₀ := by
    ext q
    simp only [mem_glueCylinderEnds_iff, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
    (isOpen_cylinderEnds ρ₀).preimage
      ((continuous_fst.add continuous_const).prodMk continuous_snd)

/-- The ends of a glued cylinder are measurable. -/
theorem measurableSet_glueCylinderEnds (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    MeasurableSet (g.glueCylinderEnds ρ₀ i) :=
  (g.isOpen_glueCylinderEnds ρ₀ i).measurableSet

/-- **The ends of a glued cylinder miss the translated cores**: for a point `(s, t)` of the core
of a cylinder `j` of the class of `i`, the point `(s - c_j, t)` of the glued cylinder is not in
its ends. -/
theorem notMem_glueCylinderEnds_of_mem_cylinderCore {ρ₀ : ℝ} {i j : Fin (x.domain.length + 1)}
    (hj : g.deformCylinderIndex j ∈
      g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i))
    {q : ℝ × ℝ} (hq : q ∈ g.cylinderCore ρ₀ j) :
    (q.1 - g.deformDomain.glueShift g.glueBreakParam g.nodeParam (g.cylinderClass i)
      (g.deformCylinderIndex j), q.2) ∉ g.glueCylinderEnds ρ₀ i :=
  fun h ↦ g.notMem_cylinderCore_of_mem_cylinderEnds (by simpa using h j hj) hq

/-- **At the gluing parameter `0`, the ends of the glued cylinder of `i` are the ends of the
cylinder `i`**: every class is the one cylinder `i`
(`GluingParam.eq_of_mem_glueRun_cylinderClass_zero`), with shift `0`. -/
theorem glueCylinderEnds_zero (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    (0 : x.GluingParam).glueCylinderEnds ρ₀ i = cylinderEnds ρ₀ := by
  ext q
  rw [mem_glueCylinderEnds_iff]
  refine ⟨fun hq ↦ ?_, fun hq j hj ↦ ?_⟩
  · have := hq i ((0 : x.GluingParam).deformCylinderIndex_mem_glueRun i)
    rwa [TrajectoryDomain.glueShift_of_eq_zero glueBreakParam_zero nodeParam_zero, add_zero]
      at this
  · obtain rfl := eq_of_mem_glueRun_cylinderClass_zero hj
    rwa [TrajectoryDomain.glueShift_of_eq_zero glueBreakParam_zero nodeParam_zero, add_zero]

variable (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-! ### The read-backs on a glued cylinder -/

section ReadBack

variable {W : Type*} [AddCommMonoid W] [Module ℝ W]

/-- **The read-back of a section to a glued cylinder, in its coordinates `(s, t)`**: a function
`ξ` on the glued domain `g.glueDomain hr`, with values in a real vector space `W`, read at the
point of coordinates `(s, t)` of the cylinder of the glued domain that contains the cylinder `i`
of `x.domain` (`TrajectoryDomain.cylinderPoint`). It is linear in `ξ`. -/
def glueCylinderSection (i : Fin (x.domain.length + 1)) :
    (NodalGluing.GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] (ℝ × ℝ → W) :=
  LinearMap.funLeft ℝ W fun q ↦ ((g.glueDomain hr).cylinderPoint
    (TrajectoryDomain.glueCylinderIndex hr g.glueBreakParam_nonneg (g.deformCylinderIndex i)) q :
      NodalGluing.GluedCurve (g.glueDomain hr).data)

@[simp]
theorem glueCylinderSection_apply (i : Fin (x.domain.length + 1))
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W) (q : ℝ × ℝ) :
    g.glueCylinderSection hr i ξ q = ξ ((g.glueDomain hr).cylinderPoint
      (TrajectoryDomain.glueCylinderIndex hr g.glueBreakParam_nonneg (g.deformCylinderIndex i))
        q) :=
  (rfl)

/-- **The read-back of a section to a glued cylinder in the coordinates of `x.domain`**: its value
at `(s, t)` is the value of `ξ` at the image under `TrajectoryDomain.glueIncl` of the point
`(s + c_i, t)` of the cylinder `i` of the moved domain, `c_i` being the shift of `i`. -/
theorem glueCylinderSection_apply_eq_glueIncl (i : Fin (x.domain.length + 1))
    (ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → W) (q : ℝ × ℝ) :
    g.glueCylinderSection hr i ξ q = ξ (TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
      ⟨g.deformDomain.cylinders (g.deformCylinderIndex i),
        ((Complex.cylinderExp (q.1 + g.deformDomain.glueShift g.glueBreakParam g.nodeParam
          (g.cylinderClass i) (g.deformCylinderIndex i), (q.2 : AddCircle (1 : ℝ))) : ℂ) :
            OnePoint ℂ)⟩) := by
  have := TrajectoryDomain.glueIncl_cylinders_cylinderExp (h := hr)
    (ha := g.glueBreakParam_nonneg) (g.deformCylinderIndex i)
    (q.1 + g.deformDomain.glueShift g.glueBreakParam g.nodeParam (g.cylinderClass i)
      (g.deformCylinderIndex i)) q.2
  rw [← cylinderClass_def, add_sub_cancel_right] at this
  rw [glueCylinderSection_apply, this, Prod.mk.eta]
  -- `g.glueDomain hr` is `g.deformDomain.glue _ _ hr _` by its exposed body; `glueDomain_def`
  -- cannot rewrite here, since the index of the cylinder has a type that depends on it.
  rfl

end ReadBack

variable {V : (g.glueDomain hr).V → OnePoint ℂ → Type*} [∀ w z, AddCommGroup (V w z)]
  [∀ w z, Module ℝ (V w z)] [∀ w z, TopologicalSpace (V w z)]

/-- **The read-back of a one-form to a glued cylinder, in its coordinates `(s, t)`**: a one-form
of the glued domain, given in the coordinate of each class `w` as a family
`η w z : T_z (OnePoint ℂ) →L[ℝ] V w z`, taken on the cylinder of the glued domain that contains
the cylinder `i` of `x.domain` at the point `e^{2π(s + i t)}`, and composed with the derivative
`OnePoint.cylinderExpDeriv` of `(s, t) ↦ e^{2π(s + i t)}`. Its values on `(1, 0)` and `(0, 1)` are
those of `η` on `∂_s` and `∂_t`. -/
def glueCylinderForm (i : Fin (x.domain.length + 1))
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] V ((g.glueDomain hr).cylinders
      (TrajectoryDomain.glueCylinderIndex hr g.glueBreakParam_nonneg (g.deformCylinderIndex i)))
      ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) :=
  (η _ _).comp (OnePoint.cylinderExpDeriv q)

@[simp]
theorem glueCylinderForm_apply (i : Fin (x.domain.length + 1))
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (q a : ℝ × ℝ) :
    g.glueCylinderForm hr i η q a = η _ _ (OnePoint.cylinderExpDeriv q a) :=
  (rfl)

/-- **The read-back of a `(0,1)`-form to a glued cylinder is complex antilinear**: if `η` is a
`(0,1)`-form at the point `e^{2π(s + i t)}` of the glued cylinder, then its read-back in the
coordinates `(s, t)` takes `(0, 1)` to `-i` times its value on `(1, 0)`, that is
`η (∂_t) = -i η (∂_s)`. -/
theorem glueCylinderForm_apply_zero_one [∀ w z, Module ℂ (V w z)] (i : Fin (x.domain.length + 1))
    {η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z} (q : ℝ × ℝ)
    (hη : OnePoint.almostComplexStructure.IsZeroOneForm
      (V := V ((g.glueDomain hr).cylinders
        (TrajectoryDomain.glueCylinderIndex hr g.glueBreakParam_nonneg (g.deformCylinderIndex i))))
      (η _ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ))) :
    g.glueCylinderForm hr i η q (0, 1) = -(Complex.I • g.glueCylinderForm hr i η q (1, 0)) := by
  rw [glueCylinderForm_apply, glueCylinderForm_apply]
  exact OnePoint.apply_cylinderExpDeriv_zero_one_of_isZeroOneForm hη

/-- **The read-back of a one-form to a glued cylinder, in the class of the cylinder**: for a
one-form with values in a fixed space `E'`, the read-back at `(s, t)` on `a` is the value of `η`
in the class `g.coreClass hr (x.domain.cylinders i)` of the cylinder `i`
(`GluingParam.cylinders_glueDomain_glueCylinderIndex`), at `e^{2π(s + i t)}`. -/
theorem glueCylinderForm_apply_eq_coreClass {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] (i : Fin (x.domain.length + 1))
    (η : ∀ (_ : (g.glueDomain hr).V) z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E') (q a : ℝ × ℝ) :
    g.glueCylinderForm hr i η q a = η (g.coreClass hr (x.domain.cylinders i))
      ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
      (OnePoint.cylinderExpDeriv q a) := by
  rw [glueCylinderForm_apply]
  exact congrArg (fun w ↦ η w _ (OnePoint.cylinderExpDeriv q a))
    (g.cylinders_glueDomain_glueCylinderIndex hr i)

/-! ### The weighted seminorms on the ends -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ₀ ε : ℝ} {κ : ℝ → ℝ}
  {i : Fin (x.domain.length + 1)} (Φ : ℝ × ℝ → F ≃L[ℝ] E) {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **The weighted `W^{1,r}` seminorm on the ends measures the read-back of a section**: two
elements `ζ`, `ζ'` of `W1p F r` whose values both agree almost everywhere on the ends of the glued
cylinder with the weighted read-back `q ↦ e^{w(q.1)} (Φ q)⁻¹ (g.glueCylinderSection hr i ξ q)` of
a section `ξ` of the glued domain with values in `E`, `w` being the glued weight of `κ` of width
`ε` on the class of `i`, have the same seminorm there: their derivatives then agree almost
everywhere there too, by Stampacchia's theorem
(`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq`). -/
theorem w1pRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderSection
    {ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → E} {ζ ζ' : CylinderSobolev.W1p F r}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderEnds ρ₀ i),
      ((ζ : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp (g.deformDomain.glueWeight g.glueBreakParam g.nodeParam κ ε
          (g.cylinderClass i) q.1) • (Φ q).symm (g.glueCylinderSection hr i ξ q))
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderEnds ρ₀ i),
      ((ζ' : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp (g.deformDomain.glueWeight g.glueBreakParam g.nodeParam κ ε
          (g.cylinderClass i) q.1) • (Φ q).symm (g.glueCylinderSection hr i ξ q)) :
    CylinderSobolev.W1p.restrictSeminorm F r (g.glueCylinderEnds ρ₀ i) ζ =
      CylinderSobolev.W1p.restrictSeminorm F r (g.glueCylinderEnds ρ₀ i) ζ' := by
  have := (Φ 0).toLinearEquiv.symm.finiteDimensional
  exact CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq hζ hζ'

/-- **The weighted `L^r` seminorm on the ends measures the read-back of a one-form**: two
elements `f`, `f'` of `Lp F r stripMeasure` that both agree almost everywhere on the ends of the
glued cylinder with the weighted read-back
`q ↦ e^{w(q.1)} (Φ q)⁻¹ (g.glueCylinderForm hr i η q (1, 0))` of a one-form `η` of the glued
domain with values in `E`, `w` being the glued weight of `κ` of width `ε` on the class of `i`,
have the same seminorm there. -/
theorem lpRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderForm
    {η : ∀ _ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E} {f f' : Lp F r stripMeasure}
    (hf : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderEnds ρ₀ i),
      f q = Real.exp (g.deformDomain.glueWeight g.glueBreakParam g.nodeParam κ ε
          (g.cylinderClass i) q.1) • (Φ q).symm (g.glueCylinderForm hr i η q (1, 0)))
    (hf' : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderEnds ρ₀ i),
      f' q = Real.exp (g.deformDomain.glueWeight g.glueBreakParam g.nodeParam κ ε
          (g.cylinderClass i) q.1) • (Φ q).symm (g.glueCylinderForm hr i η q (1, 0))) :
    Lp.restrictSeminorm ℝ (g.glueCylinderEnds ρ₀ i) f =
      Lp.restrictSeminorm ℝ (g.glueCylinderEnds ρ₀ i) f' :=
  Lp.restrictSeminorm_eq_of_ae_eq ℝ hf hf'

end GluingParam

/-! ### At the gluing parameter `0` -/

namespace GluingParam

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)

/-- **The read-back of a section at the gluing parameter `0`**: its value at `(s, t)` is the value
of `ξ` at the image under `TrajectoryDomain.glueIncl` of the point `(s, t)` of the cylinder `i` of
`x.domain`, since the shift vanishes. -/
theorem glueCylinderSection_zero_apply {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (i : Fin (x.domain.length + 1))
    (ξ : NodalGluing.GluedCurve ((0 : x.GluingParam).glueDomain hr).data → W) (q : ℝ × ℝ) :
    (0 : x.GluingParam).glueCylinderSection hr i ξ q =
      ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) := by
  rw [glueCylinderSection_apply_eq_glueIncl,
    TrajectoryDomain.glueShift_of_eq_zero glueBreakParam_zero nodeParam_zero, add_zero,
    cylinders_deformCylinderIndex]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ρ₀ : ℝ} {κ : ℝ → ℝ}
  {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F) {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **At the gluing parameter `0`, the weighted `W^{1,r}` seminorm on the ends is that of the ends
of the cylinder `i` of `x.domain`**: two elements `ζ`, `ζ'` of `W1p F r` whose values both agree
almost everywhere on `cylinderEnds ρ₀` with `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (ξ (s, t))`, the value of `ξ`
at the image of the point `(s, t)` of the cylinder `i` of `x.domain`, read in the frame `Φ` and
weighted by `κ` itself, as `x.sobolevDomain` weights the cylinders, have the same seminorm
there. -/
theorem w1pRestrictSeminorm_cylinderEnds_zero_eq_of_glueIncl
    {ξ : NodalGluing.GluedCurve ((0 : x.GluingParam).glueDomain hr).data → E}
    {ζ ζ' : CylinderSobolev.W1p F r}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict (cylinderEnds ρ₀),
      ((ζ : Lp (F × F × F) r stripMeasure) q).1 = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ⟨x.domain.cylinders i,
            ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩)))
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict (cylinderEnds ρ₀),
      ((ζ' : Lp (F × F × F) r stripMeasure) q).1 = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
          ⟨x.domain.cylinders i,
            ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩))) :
    CylinderSobolev.W1p.restrictSeminorm F r (cylinderEnds ρ₀) ζ =
      CylinderSobolev.W1p.restrictSeminorm F r (cylinderEnds ρ₀) ζ' := by
  have := Φ.finiteDimensional
  exact CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq hζ hζ'

/-- **At the gluing parameter `0`, the weighted `L^r` seminorm on the ends is that of the ends of
the cylinder `i` of `x.domain`**: two elements `f`, `f'` of `Lp F r stripMeasure` that both agree
almost everywhere on `cylinderEnds ρ₀` with `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (η (∂_s))`, the value on
`∂_s` of a one-form `η`, in the class `GluingParam.coreClass` of the cylinder `i` at the point
`e^{2π(s + i t)}`, read in the frame `Φ` and weighted by `κ` itself, have the same seminorm
there. -/
theorem lpRestrictSeminorm_cylinderEnds_zero_eq_of_coreClass
    {η : ∀ (_ : ((0 : x.GluingParam).glueDomain hr).V) (z : OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E} {f f' : Lp F r stripMeasure}
    (hf : ∀ᵐ q ∂stripMeasure.restrict (cylinderEnds ρ₀),
      f q = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (η ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
          (OnePoint.cylinderExpDeriv q (1, 0))))
    (hf' : ∀ᵐ q ∂stripMeasure.restrict (cylinderEnds ρ₀),
      f' q = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (η ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
          (OnePoint.cylinderExpDeriv q (1, 0)))) :
    Lp.restrictSeminorm ℝ (cylinderEnds ρ₀) f = Lp.restrictSeminorm ℝ (cylinderEnds ρ₀) f' :=
  Lp.restrictSeminorm_eq_of_ae_eq ℝ hf hf'

omit [Fact (1 ≤ r)] in
/-- **On the necks and ends at the gluing parameter `0`, the read-back in the class of the
cylinder is the read-back `glueCylinderForm`**: let `ζ` be a one-form of the glued domain of the
parameter `0` with values in `E`, and let `f` agree almost everywhere on the necks and ends of
the glued cylinder of `i` with `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (ζ (∂_s))`, the value on `∂_s` of `ζ` in
the class `GluingParam.coreClass` of the cylinder `i` at the point `e^{2π(s + i t)}`, read in the
frame `Φ` and weighted by `κ`. Then `f` agrees almost everywhere there with the read-back
`GluingParam.glueCylinderForm` of `ζ`, weighted by the glued weight of `κ` of any width `ε`: this
is the relation of `GluingParam.lpRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderForm`. At
the parameter `0` the glued weight is `κ` (`TrajectoryDomain.glueWeight_of_eq_zero`). -/
theorem ae_eq_glueCylinderForm_zero_of_coreClass (ε : ℝ)
    {ζ : ∀ (_ : ((0 : x.GluingParam).glueDomain hr).V) (z : OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E} {f : Lp F r stripMeasure}
    (hf : ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).glueCylinderEnds ρ₀ i),
      f q = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (ζ ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
          (OnePoint.cylinderExpDeriv q (1, 0)))) :
    ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).glueCylinderEnds ρ₀ i),
      f q = Real.exp ((0 : x.GluingParam).deformDomain.glueWeight
          (0 : x.GluingParam).glueBreakParam (0 : x.GluingParam).nodeParam κ ε
          ((0 : x.GluingParam).cylinderClass i) q.1) •
        (Φ.toEquiv q).symm ((0 : x.GluingParam).glueCylinderForm hr i ζ q (1, 0)) := by
  filter_upwards [hf] with q hq
  rw [TrajectoryDomain.glueWeight_of_eq_zero glueBreakParam_zero nodeParam_zero,
    glueCylinderForm_apply_eq_coreClass, hq]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
