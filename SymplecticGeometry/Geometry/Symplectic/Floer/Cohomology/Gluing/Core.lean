/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Core
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Core

/-!
# The cores of the components of the moved domain and their maps into the glued domain

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter and `ρ₀` a radius. The
moved domain `g.deformDomain` has the components of `x.domain`, with the special points moved to
the positions `y` of `g`. The core of a component `v` in the moved domain is
`g.deformDomain.core ρ₀ v`, the core `StableCurve.TreeCurve.core` of `v` in the tree of spheres
`g.deformDomain`: the points of `v` outside the open disc of radius `ρ₀` about each special point
of `v` at its moved position (`GluingParam.specialPoints_deformDomain`). Its general properties
are those of `StableCurve/Tree/Core.lean`, and on a cylinder those of
`Floer/Moduli/Trajectory/Core.lean`.

Following [Pardon2016], §C.4, the later steps of the gluing keep each old component at its own
scale, away from its special points; the cores are the parts of the components that they keep.

For radii `hr` that fit the necks, the core of `v` maps into the glued domain `g.glueDomain hr` by
`g.coreIncl hr ρ₀ v`, the restriction of `TrajectoryDomain.glueIncl` (`Trajectory/Glue/Incl.lean`)
to the points `⟨v, z⟩` with `z` in the core. In the coordinate of `v` it sends `z` to the class of
`v`, `g.coreClass hr v`, at the image of `z` under the Möbius transformation `g.coreMoebius v`
(`GluingParam.coreIncl_apply`), and it is
continuous. When the core lies off the necks and off the flag points of the nodes with vanishing
gluing parameter, it is injective, and an open embedding on the interior of the core; both follow
from `TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk`, which holds on each component.
All of this holds for every component `v` of `x.domain`, whichever class of the glued domain it
falls into, the spheres that the plumbing absorbs included.

For a branch `e` of `x.domain`, the point of the source of `e` whose coordinate centred at the
moved flag point of `e` is `w` (`StableCurve.TreeCurve.centeredPoint`) maps into the glued
domain to `g.centeredIncl hr e w` (`GluingParam.glueIncl_centeredPoint`), which the later steps
use as the one name of that point. In the coordinate of the class of the source `v` of `e` it is
the point `g.coreMoebius v • (g.deformDomain.centeredMoebius e • w)`
(`GluingParam.centeredIncl_apply` and `StableCurve.TreeCurve.snd_centeredPoint`), as for the
cores.
At a node that is not a break and has nonzero parameter `τ`, the plumbing identifies the point
over `w` on the side of `e` with the point over `w'` on the side of the reverse branch when
`w * w' = τ` (`GluingParam.centeredIncl_eq_centeredIncl_rev`, from
`StableCurve.TreeCurve.smoothingIncl_eq_smoothingIncl_of_mul_eq_centered`).

For `0 < ρ₀`, one family of radii fits the necks for all small gluing parameters, and then every
core lies off the necks and off the flag points of the nodes with vanishing gluing parameter
(`GluingParam.exists_eventually_neckDiscs_and_mem_offNecks_of_mem_core`). The second half holds
for any fixed positive radii
(`GluingParam.eventually_mem_offNecks_diff_zeroFlagPoints_of_mem_core`), by
`StableCurve.TreeCurve.mk_mem_offNecks_diff_zeroFlagPoints_of_mem_core`, since the gluing
parameters tend to `0`; the radii of `GluingParam.exists_eventually_neckDiscs_deformDomain` are
such radii.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreIncl`: the map of the core of a
  component into the glued domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreClass`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreMoebius`: the class of the glued
  domain into which the core of a component maps, and the Möbius transformation of that map.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderClass`: the class of a cylinder
  of `x.domain` under the contraction of the smoothed nodes; its run lists the cylinders of
  `x.domain` that form one cylinder of the glued domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.centeredIncl`: the point of the glued
  domain over a coordinate centred at the moved flag point of a branch.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.core_deformDomain_zero`: at `g = 0`,
  the core of `v` in the moved domain is its core in `x.domain`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueIncl_eq_mk`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreIncl_apply`: the map of a
  component, and of its core, into the glued domain, in the coordinate of its class, in terms of
  `coreClass` and `coreMoebius`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueIncl_centeredPoint`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.centeredIncl_apply`: the image of the
  point of centred coordinate `w` under `TrajectoryDomain.glueIncl` is `centeredIncl`, and that
  point in the coordinate of the class of the source of the branch.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.centeredIncl_eq_centeredIncl_rev`:
  the plumbing identification of the points over centred coordinates of the two sides of a node.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinders_glueDomain_glueCylinderIndex`:
  the cylinder of the glued domain that contains a cylinder of `x.domain` is the class of its
  core (`GluingParam.glueComponentEquiv_cylinderClass`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.eq_of_mem_glueRun_cylinderClass_zero`:
  at `g = 0` the class of a cylinder is that cylinder alone.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.injective_coreIncl` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.isOpenEmbedding_coreIncl_interior`:
  off the necks the map of a core is injective, and an open embedding on the interior of the core.
* `GluingParam.exists_eventually_neckDiscs_and_mem_offNecks_of_mem_core` (in the namespace
  `SymplecticGeometry.Floer.ThickenedTrajectory`):
  for small gluing parameters, fixed radii fit the necks and the cores lie off them.
* `GluingParam.eventually_mem_offNecks_diff_zeroFlagPoints_of_mem_core` (same namespace): for any
  fixed positive radii, the cores lie off their necks for small gluing parameters.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public noncomputable section

open Filter Set TauCeti Topology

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

/-- **The core at the parameter `0`**: the core of a component `v` in the moved domain of the
parameter `0` is its core in `x.domain`, since that parameter moves no special point. -/
@[simp]
theorem core_deformDomain_zero (ρ₀ : ℝ) (v : x.domain.V) :
    (0 : x.GluingParam).deformDomain.core ρ₀ v = x.domain.core ρ₀ v := by
  ext z
  refine StableCurve.TreeCurve.mem_core_iff.trans ?_
  rw [specialPoints_deformDomain_zero, StableCurve.TreeCurve.mem_core_iff]

/-! ### The maps of the cores into the glued domain -/

variable (g : x.GluingParam)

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

/-- **At the gluing parameter `0` the class of a cylinder is that cylinder alone**: a cylinder `j`
in the run of the class of `i` is `i`. -/
theorem eq_of_mem_glueRun_cylinderClass_zero {i j : Fin (x.domain.length + 1)}
    (hj : (0 : x.GluingParam).deformCylinderIndex j ∈
      (0 : x.GluingParam).deformDomain.glueRun (0 : x.GluingParam).glueBreakParam
        (0 : x.GluingParam).nodeParam ((0 : x.GluingParam).cylinderClass i)) : j = i :=
  (0 : x.GluingParam).deformCylinderIndex_injective <|
    TrajectoryDomain.eq_of_mem_glueRun_of_eq_zero glueBreakParam_zero nodeParam_zero hj
      ((0 : x.GluingParam).deformCylinderIndex_mem_glueRun i)

/-- **The Möbius transformation of a core**: the Möbius transformation of the component `v` of
`x.domain` onto its class in the glued domain, `g.deformDomain.smoothingMoebius`, followed by the
change of coordinate of that class, `g.deformDomain.glueCoord`. The map of the core of `v` into
the glued domain is `z ↦ g.coreMoebius v • z` in the coordinates (`coreIncl_apply`). -/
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

/-- **The map of a core into the glued domain.** For radii `hr` that fit the necks, the map from
the core of the component `v` of `x.domain` in the moved domain into the glued domain
`g.glueDomain hr`: the map `TrajectoryDomain.glueIncl` at the points `⟨v, z⟩` with `z` in the
core. -/
def coreIncl (ρ₀ : ℝ) (v : x.domain.V) (z : g.deformDomain.core ρ₀ v) :
    NodalGluing.GluedCurve (g.glueDomain hr).data :=
  TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg ⟨v, z⟩

theorem coreIncl_def (ρ₀ : ℝ) (v : x.domain.V) (z : g.deformDomain.core ρ₀ v) :
    g.coreIncl hr ρ₀ v z = TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg ⟨v, z⟩ :=
  (rfl)

/-- **The map into the glued domain in the coordinate of a component**: the point `z` of the
component `v` of the moved domain goes to the class `g.coreClass hr v` of `v` in the glued domain,
at the point `g.coreMoebius v • z` of its coordinate (`TrajectoryDomain.glueIncl_mk`). -/
theorem glueIncl_eq_mk (v : x.domain.V) (z : OnePoint ℂ) :
    TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg ⟨v, z⟩ = Quotient.mk _
      (⟨g.coreClass hr v, g.coreMoebius v • z⟩ : Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [coreClass_def, coreMoebius_def]
  exact TrajectoryDomain.glueIncl_mk hr g.glueBreakParam_nonneg v z

/-- **The map of a core in the coordinate of its component**: the point `z` of the core of `v`
goes to the class `g.coreClass hr v` of `v` in the glued domain, at the point
`g.coreMoebius v • z` of its coordinate (`GluingParam.glueIncl_eq_mk`). -/
theorem coreIncl_apply (ρ₀ : ℝ) (v : x.domain.V) (z : g.deformDomain.core ρ₀ v) :
    g.coreIncl hr ρ₀ v z = Quotient.mk _
      (⟨g.coreClass hr v, g.coreMoebius v • (z : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [coreIncl_def]
  exact g.glueIncl_eq_mk hr v z

/-- **The map of a core into the glued domain is continuous.** -/
theorem continuous_coreIncl (ρ₀ : ℝ) (v : x.domain.V) : Continuous (g.coreIncl hr ρ₀ v) :=
  (TrajectoryDomain.continuous_glueIncl hr g.glueBreakParam_nonneg).comp
    (continuous_sigmaMk.comp continuous_subtypeVal)

/-! ### The point of the glued domain over a centred coordinate -/

/-- **The point of the glued domain over a centred coordinate**: the image in the glued domain
of the point of the source of `e` whose coordinate centred at the moved flag point of `e` is
`w`. -/
def centeredIncl (e : x.domain.Flag × Bool) (w : ℂ) :
    NodalGluing.GluedCurve (g.glueDomain hr).data :=
  TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
    ⟨(NodalGluing.serreGraph g.deformDomain.data).src e, (g.deformDomain.centeredPoint e w).2⟩

theorem centeredIncl_def (e : x.domain.Flag × Bool) (w : ℂ) :
    g.centeredIncl hr e w = TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
      ⟨(NodalGluing.serreGraph g.deformDomain.data).src e, (g.deformDomain.centeredPoint e w).2⟩ :=
  (rfl)

/-- The image under `TrajectoryDomain.glueIncl` of the point of centred coordinate `w` of `e`
is the point of the glued domain over `w`. -/
theorem glueIncl_centeredPoint (e : x.domain.Flag × Bool) (w : ℂ) :
    TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg (g.deformDomain.centeredPoint e w) =
      g.centeredIncl hr e w := by
  rw [centeredIncl_def]
  -- The component of the centred point is the flag point of `e`, that is its source.
  exact congrArg _ (Sigma.ext ((g.deformDomain.fst_centeredPoint e w).trans
    (NodalGluing.serreGraph_src e).symm) HEq.rfl)

/-- **The point over a centred coordinate in the coordinate of the glued domain**: the point over
the centred coordinate `w` of `e` is the class `g.coreClass hr v` of the source `v` of `e`, at
the point `g.coreMoebius v • p` of its coordinate, for `p` the point of centred coordinate `w`
(`GluingParam.glueIncl_eq_mk`), as the points of the core of `v` are
(`GluingParam.coreIncl_apply`). -/
theorem centeredIncl_apply (e : x.domain.Flag × Bool) (w : ℂ) :
    g.centeredIncl hr e w = Quotient.mk _
      (⟨g.coreClass hr ((NodalGluing.serreGraph g.deformDomain.data).src e),
        g.coreMoebius ((NodalGluing.serreGraph g.deformDomain.data).src e) •
          (g.deformDomain.centeredPoint e w).2⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  rw [centeredIncl_def]
  exact g.glueIncl_eq_mk hr _ _

/-- The point of the glued domain over a centred coordinate depends continuously on it. -/
theorem continuous_centeredIncl (e : x.domain.Flag × Bool) :
    Continuous (g.centeredIncl hr e) := by
  simp only [← funext (g.glueIncl_centeredPoint hr e)]
  exact (TrajectoryDomain.continuous_glueIncl hr g.glueBreakParam_nonneg).comp
    (g.deformDomain.contMDiff_centeredPoint e (n := 0)).continuous

/-- **The plumbing identification over centred coordinates.** At a node `e.1` that is not a
break and whose parameter `g.nodeParam e.1` is nonzero, the point of the glued domain over the
centred coordinate `w` of `e` is the point over the centred coordinate `w'` of the reverse
branch, whenever `w * w' = g.nodeParam e.1`. -/
theorem centeredIncl_eq_centeredIncl_rev {e : x.domain.Flag × Bool}
    (he : e.1 ∉ range x.domain.breakNode) (hτ : g.nodeParam e.1 ≠ 0) {w w' : ℂ}
    (hw : w * w' = g.nodeParam e.1) :
    g.centeredIncl hr e w =
      g.centeredIncl hr ((NodalGluing.serreGraph g.deformDomain.data).rev e) w' := by
  have hτ' := g.glueParam_deformDomain_of_notMem_range he
  -- The point of centred coordinate `w` of `f` has homogeneous coordinates `Z f *ᵥ ![w, 1]`.
  have hpt (f : x.domain.Flag × Bool) (w : ℂ) :
      (g.deformDomain.centeredPoint f w).2 =
        OnePoint.ofHomogeneous ((g.deformDomain.centeredCoord f).mulVec ![w, 1]) :=
    congrArg Sigma.snd (g.deformDomain.centeredPoint_def _ _)
  rw [centeredIncl_def, centeredIncl_def g hr ((NodalGluing.serreGraph g.deformDomain.data).rev e)]
  refine ((congrArg (fun z ↦ TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
      ⟨(NodalGluing.serreGraph g.deformDomain.data).src e, z⟩) (hpt e w)).trans ?_).trans
    (congrArg (fun z ↦ TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
      ⟨(NodalGluing.serreGraph g.deformDomain.data).src
        ((NodalGluing.serreGraph g.deformDomain.data).rev e), z⟩) (hpt _ w')).symm
  -- Both sides are values of `glueIncl`, which the plumbing relation identifies.
  refine (TrajectoryDomain.glueIncl_eq_glueIncl_iff hr g.glueBreakParam_nonneg).2 ?_
  exact StableCurve.TreeCurve.smoothingIncl_eq_smoothingIncl_of_mul_eq_centered
    g.deformDomain.det_centeredCoord_ne_zero (hτ'.symm ▸ hτ) (hτ'.symm ▸ hw)

/-- **The class of a cylinder in the glued domain is the class of its core**: the component of
the glued domain that `TrajectoryDomain.glueComponentEquiv` gives the class of the cylinder `i` is
the class `g.coreClass hr` of the cylinder `x.domain.cylinders i`. -/
theorem glueComponentEquiv_cylinderClass (i : Fin (x.domain.length + 1)) :
    TrajectoryDomain.glueComponentEquiv hr g.glueBreakParam_nonneg (g.cylinderClass i) =
      g.coreClass hr (x.domain.cylinders i) := by
  rw [cylinderClass_def, cylinders_deformCylinderIndex, coreClass_def]

/-- **The glued cylinder of a cylinder is the class of its core**: the cylinder of the glued
domain that contains the cylinder `i` of `x.domain` (`TrajectoryDomain.glueCylinderIndex`) is the
component `g.coreClass hr (x.domain.cylinders i)`. -/
theorem cylinders_glueDomain_glueCylinderIndex (i : Fin (x.domain.length + 1)) :
    (g.glueDomain hr).cylinders
        (TrajectoryDomain.glueCylinderIndex hr g.glueBreakParam_nonneg (g.deformCylinderIndex i)) =
      g.coreClass hr (x.domain.cylinders i) :=
  (TrajectoryDomain.cylinders_glue hr g.glueBreakParam_nonneg _).trans
    (g.glueComponentEquiv_cylinderClass hr i)

variable {g hr}

/-- **The map of a core is injective off the necks.** If the radii `r` fit the necks and the core
of `v` lies off the necks and off the flag points of the nodes with vanishing gluing parameter,
then the map of the core into the glued domain is injective. -/
theorem injective_coreIncl {r : g.deformDomain.Flag → ℝ}
    (hn : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r) {ρ₀ : ℝ} {v : x.domain.V}
    (hcore : ∀ z ∈ g.deformDomain.core ρ₀ v, (⟨v, z⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) ∈
      g.deformDomain.offNecks g.deformDomain.centeredCoord
          (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r \
        g.deformDomain.zeroFlagPoints g.deformDomain.specialVector
          (g.deformDomain.glueParam g.glueBreakParam g.nodeParam)) :
    Function.Injective (g.coreIncl hr ρ₀ v) := by
  rw [show g.coreIncl hr ρ₀ v = _ from funext (coreIncl_def g hr ρ₀ v)]
  exact (TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk g.glueBreakParam_nonneg hn
    v).injective.comp (inclusion_injective fun z hz ↦ hcore z hz)

/-- **The map of a core is an open embedding on its interior.** If the radii `r` fit the necks
and the core of `v` lies off the necks and off the flag points of the nodes with vanishing gluing
parameter, then the map of the core into the glued domain, restricted to the interior of the core
in the sphere, is an open embedding. -/
theorem isOpenEmbedding_coreIncl_interior {r : g.deformDomain.Flag → ℝ}
    (hn : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r) {ρ₀ : ℝ} {v : x.domain.V}
    (hcore : ∀ z ∈ g.deformDomain.core ρ₀ v, (⟨v, z⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) ∈
      g.deformDomain.offNecks g.deformDomain.centeredCoord
          (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r \
        g.deformDomain.zeroFlagPoints g.deformDomain.specialVector
          (g.deformDomain.glueParam g.glueBreakParam g.nodeParam)) :
    Topology.IsOpenEmbedding (g.coreIncl hr ρ₀ v ∘ inclusion interior_subset) := by
  rw [show g.coreIncl hr ρ₀ v = _ from funext (coreIncl_def g hr ρ₀ v)]
  exact (TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk g.glueBreakParam_nonneg hn
    v).comp (.inclusion (fun z hz ↦ hcore z (interior_subset hz))
      (isOpen_interior.preimage continuous_subtypeVal))

/-! ### The cores lie off the necks for small gluing parameters -/

/-- **The cores lie off the necks for small gluing parameters, for given radii.** For `0 < ρ₀` and
positive radii `r`, for every gluing parameter `g` close enough to `0` and every component `v` of
`x.domain`, the core of `v` in the moved domain lies off the necks of radii `r` and off the flag
points of the nodes with vanishing gluing parameter. -/
theorem eventually_mem_offNecks_diff_zeroFlagPoints_of_mem_core {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {r : x.domain.Flag → ℝ} (hr : ∀ f, 0 < r f) :
    ∀ᶠ g in nearZero x, ∀ (v : x.domain.V), ∀ z ∈ g.deformDomain.core ρ₀ v,
      (⟨v, z⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) ∈
        g.deformDomain.offNecks g.deformDomain.centeredCoord
            (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r \
          g.deformDomain.zeroFlagPoints g.deformDomain.specialVector
            (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) := by
  -- The gluing parameters tend to `0`, so eventually they are small against `r f * ρ₀`.
  have hsmall : ∀ᶠ g in nearZero x, ∀ f,
      ‖x.domain.glueParam g.breakParam g.nodeParam f‖ < r f * ρ₀ :=
    Filter.eventually_all.2 fun f ↦
      (tendsto_pi_nhds.1 (tendsto_glueParam_nearZero x) f).norm.eventually
      (gt_mem_nhds (by rw [Pi.zero_apply, norm_zero]; exact mul_pos (hr f) hρ₀))
  filter_upwards [hsmall] with g hs v z hz
  rw [glueParam_deformDomain]
  exact StableCurve.TreeCurve.mk_mem_offNecks_diff_zeroFlagPoints_of_mem_core hρ₀
    (fun f _ ↦ hs f) hz

/-- **The cores lie off the necks for small gluing parameters.** For `0 < ρ₀` there are radii `r`
such that, for every gluing parameter `g` close enough to `0`, the radii `r` fit the necks of the
moved domain, and for every component `v` of `x.domain` the core of `v` lies off those necks and
off the flag points of the nodes with vanishing gluing parameter. So the hypotheses of
`GluingParam.injective_coreIncl` and `GluingParam.isOpenEmbedding_coreIncl_interior` hold
eventually, for all components at once. -/
theorem exists_eventually_neckDiscs_and_mem_offNecks_of_mem_core {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ r : x.domain.Flag → ℝ, ∀ᶠ g in nearZero x,
      g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
          (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r ∧
        ∀ (v : x.domain.V), ∀ z ∈ g.deformDomain.core ρ₀ v,
          (⟨v, z⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) ∈
            g.deformDomain.offNecks g.deformDomain.centeredCoord
                (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r \
              g.deformDomain.zeroFlagPoints g.deformDomain.specialVector
                (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) := by
  obtain ⟨r, hr⟩ := exists_eventually_neckDiscs_deformDomain (x := x)
  -- `nearZero x` is not trivial, so some parameter has necks of radii `r`, which are positive.
  obtain ⟨g, hg⟩ := hr.exists
  exact ⟨r, hr.and (eventually_mem_offNecks_diff_zeroFlagPoints_of_mem_core hρ₀ hg.pos)⟩

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
