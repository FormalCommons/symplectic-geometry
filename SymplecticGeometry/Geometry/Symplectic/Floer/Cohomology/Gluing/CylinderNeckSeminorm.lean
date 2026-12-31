/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.RestrictSeminorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Norm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ReadBack
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Zero

/-!
# The weighted seminorms on the necks and ends of the glued cylinders

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `i` a cylinder of `x.domain`. Write `D = g.deformDomain`, and `c` for
the class of the cylinder `i` in the glued domain `g.glueDomain hr`: its cylinders `j, …, k` of
`D` (the run `D.glueRun`) form the cylinder `TrajectoryDomain.glueCylinderIndex hr _ i` of the
glued domain, and the coordinate `s` of that cylinder is `s_j - c_j` on the cylinder `j`, `c_j`
being the shift `TrajectoryDomain.glueShift`
(`TrajectoryDomain.glueIncl_cylinders_cylinderExp`). This file reads sections and one-forms of
the glued domain on that cylinder, in its coordinates `(s, t)`, and measures them off the cores
of its cylinders, with the glued admissible weight of `Gluing/Norm.lean`:

* the read-back of a section `ξ`, a function on the glued domain with values in a real vector
  space, is `(s, t) ↦ ξ (e^{2π(s + i t)})` on that cylinder (`GluingParam.glueCylinderSection`);
  that of a one-form is its value at `e^{2π(s + i t)}` composed with the derivative
  `OnePoint.cylinderExpDeriv` of `(s, t) ↦ e^{2π(s + i t)}` (`GluingParam.glueCylinderForm`), so
  that its value on `(1, 0)` is its value on `∂_s`;
* the part off the cores, `GluingParam.glueCylinderOffCore`, is the set of `(s, t)` such that
  `(s + c_j, t)` lies outside the core `g.cylinderCore ρ₀ j` of `Gluing/ReadBack.lean` for every
  cylinder `j` of the run. It holds the necks of the glued breaks and the two ends, and it misses
  the cores, which `Gluing/CylinderCoreSeminorm.lean` measures, so that no core is counted twice.
  It is open (`GluingParam.isOpen_glueCylinderOffCore`).

As `x.sobolevDomain` measures the section `Φ i η` of a cylinder of `x.domain` by the element
`ζ = e^{κ} η` of `TauCeti.CylinderSobolev.W1p F r`, for an admissible weight `κ`, the weighted
seminorms here measure a section `ξ` of the glued domain, read in a frame
`Φ : ℝ × ℝ → F ≃L[ℝ] E` along the glued cylinder, by an element of `W1p F r` whose value agrees
off the cores with `q ↦ e^{w(q.1)} (Φ q)⁻¹ (g.glueCylinderSection hr i ξ q)`, `w` being the glued
weight `TrajectoryDomain.glueWeight D _ _ κ ε c` of width `ε`; and a one-form `η` by an element
of `Lp F r stripMeasure` that agrees off the cores with
`q ↦ e^{w(q.1)} (Φ q)⁻¹ (g.glueCylinderForm hr i η q (1, 0))`. The seminorms are the general
seminorms on a set, `TauCeti.CylinderSobolev.W1p.restrictSeminorm F r` and
`MeasureTheory.Lp.restrictSeminorm ℝ`, on `g.glueCylinderOffCore ρ₀ i`; they depend only on these
weighted read-backs
(`GluingParam.w1pRestrictSeminorm_glueCylinderOffCore_eq_of_glueCylinderSection`,
`GluingParam.lpRestrictSeminorm_glueCylinderOffCore_eq_of_glueCylinderForm`). The frame is a
parameter, as the cores take the frames `x.CylinderFrame i F` of `x`: at `g = 0` the frame
`Φ i` of `x.sobolevDomain` is one, and the later steps pass frames along the preglued map.

At the gluing parameter `0` every class is the one cylinder `i`, with shift `0`, the glued
weight is `κ` (`GluingParam.glueWeight_zero`), and the part off the cores is the complement of
the core of `i` (`GluingParam.glueCylinderOffCore_zero`): the seminorms are those of the ends of
the cylinder `i` of `x.domain` off its core, with the weight `e^{κ}` of `x.sobolevDomain`
(`GluingParam.w1pRestrictSeminorm_compl_cylinderCore_zero_eq_of_glueCylinderSection`,
`GluingParam.lpRestrictSeminorm_compl_cylinderCore_zero_eq_of_glueCylinderForm`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueCylinderSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueCylinderForm`: the read-backs of
  a section and of a one-form to the glued cylinder of `i`, in its coordinates `(s, t)`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueCylinderOffCore`: the part of
  that cylinder off the translated cores.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderClass`: the class of a
  cylinder of `x.domain` in the glued domain, and
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformCylinderIndex`: a cylinder of
  `x.domain` as one of the moved domain.

## Main results

* `GluingParam.glueCylinderSection_apply_eq_glueIncl`: the read-back of a section at `(s, t)` is
  its value at the point `(s + c_i, t)` of the cylinder `i` of `D`, through `glueIncl`.
* `GluingParam.w1pRestrictSeminorm_glueCylinderOffCore_eq_of_glueCylinderSection`,
  `GluingParam.lpRestrictSeminorm_glueCylinderOffCore_eq_of_glueCylinderForm`: the weighted
  seminorms off the cores depend only on the weighted read-backs.
* `GluingParam.glueCylinderOffCore_zero`: at `g = 0`, the part off the cores is the
  complement of the core.
* `GluingParam.w1pRestrictSeminorm_compl_cylinderCore_zero_eq_of_glueCylinderSection`,
  `GluingParam.lpRestrictSeminorm_compl_cylinderCore_zero_eq_of_glueCylinderForm`: at `g = 0`,
  the seminorms of the ends of a cylinder of `x.domain` off its core, weighted by `κ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6: weights on the necks.
-/

public noncomputable section

open MeasureTheory TauCeti
open StripSobolev (stripMeasure)
open scoped ENNReal Manifold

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

/-- The cylinder `i` of `x.domain` as a cylinder of the moved domain `g.deformDomain`, which has
the same components (`GluingParam.cylinders_deformDomain`). -/
def deformCylinderIndex (i : Fin (x.domain.length + 1)) : Fin (g.deformDomain.length + 1) :=
  Fin.cast (congrArg (· + 1) g.length_deformDomain.symm) i

@[simp]
theorem val_deformCylinderIndex (i : Fin (x.domain.length + 1)) :
    (g.deformCylinderIndex i : ℕ) = i :=
  (rfl)

theorem deformCylinderIndex_injective : Function.Injective g.deformCylinderIndex :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- **The class of a cylinder in the glued domain**: the class of the cylinder `i` of the moved
domain `g.deformDomain` under the contraction of the nodes that the gluing parameter smooths.
Its run `TrajectoryDomain.glueRun` is the set of cylinders that form, with `i`, one cylinder of
the glued domain. -/
def cylinderClass (i : Fin (x.domain.length + 1)) :
    g.deformDomain.data.ContractClass
      {f | g.deformDomain.glueParam g.glueBreakParam g.nodeParam f ≠ 0} :=
  g.deformDomain.data.contractClass _ (g.deformDomain.cylinders (g.deformCylinderIndex i))

theorem cylinderClass_def (i : Fin (x.domain.length + 1)) :
    g.cylinderClass i =
      g.deformDomain.data.contractClass _ (g.deformDomain.cylinders (g.deformCylinderIndex i)) :=
  (rfl)

/-- A cylinder lies in the run of its own class. -/
theorem deformCylinderIndex_mem_glueRun (i : Fin (x.domain.length + 1)) :
    g.deformCylinderIndex i ∈
      g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i) :=
  TrajectoryDomain.mem_glueRun_iff.2 rfl

/-- **The part of a glued cylinder off the cores**, in its coordinates `(s, t)`: the points
`(s, t)` such that, for every cylinder `j` of `x.domain` in the class of `i`, the point
`(s + c_j, t)` of the cylinder `j` lies outside its core `g.cylinderCore ρ₀ j`, `c_j` being the
shift `TrajectoryDomain.glueShift` of `j`. It holds the necks of the glued breaks and the two ends
of the glued cylinder. -/
def glueCylinderOffCore (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) : Set (ℝ × ℝ) :=
  {q | ∀ j, g.deformCylinderIndex j ∈
      g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i) →
    (q.1 + g.deformDomain.glueShift g.glueBreakParam g.nodeParam (g.cylinderClass i)
      (g.deformCylinderIndex j), q.2) ∉ g.cylinderCore ρ₀ j}

theorem mem_glueCylinderOffCore_iff {ρ₀ : ℝ} {i : Fin (x.domain.length + 1)} {q : ℝ × ℝ} :
    q ∈ g.glueCylinderOffCore ρ₀ i ↔
      ∀ j, g.deformCylinderIndex j ∈
          g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i) →
        (q.1 + g.deformDomain.glueShift g.glueBreakParam g.nodeParam (g.cylinderClass i)
          (g.deformCylinderIndex j), q.2) ∉ g.cylinderCore ρ₀ j :=
  Iff.rfl

/-- The part of a glued cylinder off the cores is open: a finite intersection of preimages of
the complements of the closed cores (`GluingParam.isClosed_cylinderCore`) under translations. -/
theorem isOpen_glueCylinderOffCore (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    IsOpen (g.glueCylinderOffCore ρ₀ i) := by
  have : g.glueCylinderOffCore ρ₀ i = ⋂ j, ⋂ (_ : g.deformCylinderIndex j ∈
      g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i)),
      (fun q : ℝ × ℝ ↦ (q.1 + g.deformDomain.glueShift g.glueBreakParam g.nodeParam
        (g.cylinderClass i) (g.deformCylinderIndex j), q.2)) ⁻¹' (g.cylinderCore ρ₀ j)ᶜ := by
    ext q
    simp [mem_glueCylinderOffCore_iff]
  rw [this]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
    (g.isClosed_cylinderCore ρ₀ j).isOpen_compl.preimage
      ((continuous_fst.add continuous_const).prodMk continuous_snd)

/-- The part of a glued cylinder off the cores is measurable. -/
theorem measurableSet_glueCylinderOffCore (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    MeasurableSet (g.glueCylinderOffCore ρ₀ i) :=
  (g.isOpen_glueCylinderOffCore ρ₀ i).measurableSet

/-- **The part of a glued cylinder off the cores misses the translated cores**: for a point
`(s, t)` of the core of a cylinder `j` of the class of `i`, the point `(s - c_j, t)` of the glued
cylinder is not off the cores. -/
theorem notMem_glueCylinderOffCore_of_mem_cylinderCore {ρ₀ : ℝ} {i j : Fin (x.domain.length + 1)}
    (hj : g.deformCylinderIndex j ∈
      g.deformDomain.glueRun g.glueBreakParam g.nodeParam (g.cylinderClass i))
    {q : ℝ × ℝ} (hq : q ∈ g.cylinderCore ρ₀ j) :
    (q.1 - g.deformDomain.glueShift g.glueBreakParam g.nodeParam (g.cylinderClass i)
      (g.deformCylinderIndex j), q.2) ∉ g.glueCylinderOffCore ρ₀ i :=
  fun h ↦ h j hj (by simpa using hq)

/-- **At the gluing parameter `0`, the part off the cores is the complement of the core**: every
class is the one cylinder `i`, with shift `0`. -/
theorem glueCylinderOffCore_zero (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) :
    (0 : x.GluingParam).glueCylinderOffCore ρ₀ i = ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ := by
  set D := (0 : x.GluingParam).deformDomain
  have hshift : ∀ {a : Fin D.length → ℝ} {t : D.Flag → ℂ}, a = 0 → t = 0 →
      ∀ c j, D.glueShift a t c j = 0 := by
    rintro a t rfl rfl c j
    exact TrajectoryDomain.glueShift_zero c j
  have hse : ∀ {a : Fin D.length → ℝ} {t : D.Flag → ℂ}, a = 0 → t = 0 →
      ∀ c, D.glueRunStart a t c = D.glueRunEnd a t c := by
    rintro a t rfl rfl c
    exact TrajectoryDomain.glueRunStart_eq_glueRunEnd_zero c
  have hi := (0 : x.GluingParam).deformCylinderIndex_mem_glueRun i
  have hrun : ∀ j, (0 : x.GluingParam).deformCylinderIndex j ∈ D.glueRun
      (0 : x.GluingParam).glueBreakParam (0 : x.GluingParam).nodeParam
      ((0 : x.GluingParam).cylinderClass i) → j = i := by
    intro j hj
    have h := hse glueBreakParam_zero nodeParam_zero ((0 : x.GluingParam).cylinderClass i)
    exact (0 : x.GluingParam).deformCylinderIndex_injective <|
      le_antisymm ((TrajectoryDomain.le_glueRunEnd hj).trans
        (h ▸ TrajectoryDomain.glueRunStart_le hi))
      ((TrajectoryDomain.le_glueRunEnd hi).trans (h ▸ TrajectoryDomain.glueRunStart_le hj))
  ext q
  rw [mem_glueCylinderOffCore_iff, Set.mem_compl_iff]
  constructor
  · intro hq
    have := hq i hi
    rwa [hshift glueBreakParam_zero nodeParam_zero, add_zero] at this
  · intro hq j hj
    obtain rfl := hrun j hj
    rwa [hshift glueBreakParam_zero nodeParam_zero, add_zero]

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

/-! ### The weighted seminorms off the cores -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ₀ ε : ℝ} {κ : ℝ → ℝ}
  {i : Fin (x.domain.length + 1)} (Φ : ℝ × ℝ → F ≃L[ℝ] E) {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **The weighted `W^{1,r}` seminorm off the cores measures the read-back of a section**: two
elements `ζ`, `ζ'` of `W1p F r` whose values both agree almost everywhere off the cores with the
weighted read-back `q ↦ e^{w(q.1)} (Φ q)⁻¹ (g.glueCylinderSection hr i ξ q)` of a section `ξ` of
the glued domain with values in `E`, `w` being the glued weight of `κ` of width `ε` on the class
of `i`, and whose derivatives `(∂_s, ∂_t)` agree almost everywhere off the cores, have the same
seminorm there. -/
theorem w1pRestrictSeminorm_glueCylinderOffCore_eq_of_glueCylinderSection
    {ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → E} {ζ ζ' : CylinderSobolev.W1p F r}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderOffCore ρ₀ i),
      ((ζ : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp (g.deformDomain.glueWeight g.glueBreakParam g.nodeParam κ ε
          (g.cylinderClass i) q.1) • (Φ q).symm (g.glueCylinderSection hr i ξ q))
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderOffCore ρ₀ i),
      ((ζ' : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp (g.deformDomain.glueWeight g.glueBreakParam g.nodeParam κ ε
          (g.cylinderClass i) q.1) • (Φ q).symm (g.glueCylinderSection hr i ξ q))
    (hd : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderOffCore ρ₀ i),
      ((ζ : Lp (F × F × F) r stripMeasure) q).2 = ((ζ' : Lp (F × F × F) r stripMeasure) q).2) :
    CylinderSobolev.W1p.restrictSeminorm F r (g.glueCylinderOffCore ρ₀ i) ζ =
      CylinderSobolev.W1p.restrictSeminorm F r (g.glueCylinderOffCore ρ₀ i) ζ' := by
  refine CylinderSobolev.W1p.restrictSeminorm_congr ?_
  filter_upwards [hζ, hζ', hd] with q h h' hd
  exact Prod.ext (h.trans h'.symm) hd

/-- **The weighted `L^r` seminorm off the cores measures the read-back of a one-form**: two
elements `f`, `f'` of `Lp F r stripMeasure` that both agree almost everywhere off the cores with
the weighted read-back `q ↦ e^{w(q.1)} (Φ q)⁻¹ (g.glueCylinderForm hr i η q (1, 0))` of a
one-form `η` of the glued domain with values in `E`, `w` being the glued weight of `κ` of width
`ε` on the class of `i`, have the same seminorm there. -/
theorem lpRestrictSeminorm_glueCylinderOffCore_eq_of_glueCylinderForm
    {η : ∀ _ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E} {f f' : Lp F r stripMeasure}
    (hf : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderOffCore ρ₀ i),
      f q = Real.exp (g.deformDomain.glueWeight g.glueBreakParam g.nodeParam κ ε
          (g.cylinderClass i) q.1) • (Φ q).symm (g.glueCylinderForm hr i η q (1, 0)))
    (hf' : ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderOffCore ρ₀ i),
      f' q = Real.exp (g.deformDomain.glueWeight g.glueBreakParam g.nodeParam κ ε
          (g.cylinderClass i) q.1) • (Φ q).symm (g.glueCylinderForm hr i η q (1, 0))) :
    Lp.restrictSeminorm ℝ (g.glueCylinderOffCore ρ₀ i) f =
      Lp.restrictSeminorm ℝ (g.glueCylinderOffCore ρ₀ i) f' := by
  refine Lp.restrictSeminorm_congr ℝ ?_
  filter_upwards [hf, hf'] with q h h'
  exact h.trans h'.symm

end GluingParam

/-! ### At the gluing parameter `0` -/

namespace GluingParam

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ₀ : ℝ} {κ : ℝ → ℝ}
  {i : Fin (x.domain.length + 1)} (Φ : ℝ × ℝ → F ≃L[ℝ] E) {r : ℝ≥0∞} [Fact (1 ≤ r)]
  (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)

/-- **At the gluing parameter `0`, the weighted `W^{1,r}` seminorm off the cores is that of the
ends of a cylinder of `x.domain`**: the seminorm on the complement of the core of the cylinder
`i`, of elements `ζ`, `ζ'` of `W1p F r` whose values both agree almost everywhere there with the
read-back `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (ξ q)` weighted by `κ` itself, as `x.sobolevDomain` weights the
cylinders, and whose derivatives agree there, is the same. -/
theorem w1pRestrictSeminorm_compl_cylinderCore_zero_eq_of_glueCylinderSection
    {ξ : NodalGluing.GluedCurve ((0 : x.GluingParam).glueDomain hr).data → E}
    {ζ ζ' : CylinderSobolev.W1p F r}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ,
      ((ζ : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp (κ q.1) • (Φ q).symm ((0 : x.GluingParam).glueCylinderSection hr i ξ q))
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ,
      ((ζ' : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp (κ q.1) • (Φ q).symm ((0 : x.GluingParam).glueCylinderSection hr i ξ q))
    (hd : ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ,
      ((ζ : Lp (F × F × F) r stripMeasure) q).2 = ((ζ' : Lp (F × F × F) r stripMeasure) q).2) :
    CylinderSobolev.W1p.restrictSeminorm F r ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ ζ =
      CylinderSobolev.W1p.restrictSeminorm F r ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ ζ' := by
  rw [← glueCylinderOffCore_zero] at hζ hζ' hd ⊢
  refine (0 : x.GluingParam).w1pRestrictSeminorm_glueCylinderOffCore_eq_of_glueCylinderSection hr
    Φ (κ := κ) (ε := 0) (ξ := ξ) ?_ ?_ hd <;> rwa [GluingParam.glueWeight_zero]

/-- **At the gluing parameter `0`, the weighted `L^r` seminorm off the cores is that of the ends
of a cylinder of `x.domain`**: the seminorm on the complement of the core of the cylinder `i`,
of elements `f`, `f'` of `Lp F r stripMeasure` that both agree almost everywhere there with the
read-back `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (η q (1, 0))` of a one-form weighted by `κ` itself, is the
same. -/
theorem lpRestrictSeminorm_compl_cylinderCore_zero_eq_of_glueCylinderForm
    {η : ∀ _ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E} {f f' : Lp F r stripMeasure}
    (hf : ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ,
      f q = Real.exp (κ q.1) • (Φ q).symm ((0 : x.GluingParam).glueCylinderForm hr i η q (1, 0)))
    (hf' : ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ,
      f' q = Real.exp (κ q.1) • (Φ q).symm ((0 : x.GluingParam).glueCylinderForm hr i η q (1, 0))) :
    Lp.restrictSeminorm ℝ ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ f =
      Lp.restrictSeminorm ℝ ((0 : x.GluingParam).cylinderCore ρ₀ i)ᶜ f' := by
  rw [← glueCylinderOffCore_zero] at hf hf' ⊢
  refine (0 : x.GluingParam).lpRestrictSeminorm_glueCylinderOffCore_eq_of_glueCylinderForm hr Φ
    (κ := κ) (ε := 0) (η := η) ?_ ?_ <;> rwa [GluingParam.glueWeight_zero]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
