/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Core
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl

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
`v`, at the image of `z` under a Möbius transformation (`GluingParam.coreIncl_mk`), and it is
continuous. When the core lies off the necks and off the flag points of the nodes with vanishing
gluing parameter, it is injective, and an open embedding on the interior of the core; both follow
from `TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk`, which holds on each component.
All of this holds for every component `v` of `x.domain`, whichever class of the glued domain it
falls into, the spheres that the plumbing absorbs included.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreIncl`: the map of the core of a
  component into the glued domain.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.core_deformDomain_zero`: at `g = 0`,
  the core of `v` in the moved domain is its core in `x.domain`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coreIncl_mk`: the map of a core in the
  coordinate of its component.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.injective_coreIncl` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.isOpenEmbedding_coreIncl_interior`:
  off the necks the map of a core is injective, and an open embedding on the interior of the core.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public noncomputable section

open Set TauCeti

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
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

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

/-- **The map of a core in the coordinate of its component**: the point `z` of the core of `v`
goes to the class of `v` in the glued domain, at the image of `z` under the Möbius transformation
of `v` onto its class followed by the change of coordinate of the class
(`TrajectoryDomain.glueIncl_mk`). -/
theorem coreIncl_mk (ρ₀ : ℝ) (v : x.domain.V) (z : g.deformDomain.core ρ₀ v) :
    g.coreIncl hr ρ₀ v z = Quotient.mk _
      (⟨TrajectoryDomain.glueComponentEquiv hr g.glueBreakParam_nonneg
          (g.deformDomain.data.contractClass _ v),
        (g.deformDomain.glueCoord g.glueBreakParam g.nodeParam
            (g.deformDomain.data.contractClass _ v) *
          g.deformDomain.smoothingMoebius g.deformDomain.centeredCoord
            (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) v) • (z : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) :=
  TrajectoryDomain.glueIncl_mk hr g.glueBreakParam_nonneg v z

/-- **The map of a core into the glued domain is continuous.** -/
theorem continuous_coreIncl (ρ₀ : ℝ) (v : x.domain.V) : Continuous (g.coreIncl hr ρ₀ v) :=
  (TrajectoryDomain.continuous_glueIncl hr g.glueBreakParam_nonneg).comp
    (continuous_sigmaMk.comp continuous_subtypeVal)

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
  intro z w hzw
  have := (TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk g.glueBreakParam_nonneg hn
    v).injective (a₁ := ⟨z, hcore z z.property⟩) (a₂ := ⟨w, hcore w w.property⟩) hzw
  exact Subtype.ext (Subtype.mk.inj this)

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

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
