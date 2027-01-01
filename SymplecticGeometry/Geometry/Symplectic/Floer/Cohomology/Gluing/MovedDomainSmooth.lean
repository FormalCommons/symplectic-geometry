/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Pregluing
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation.ContMDiffOnePoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Smoothness of the map on the moved domain off the neck discs

Let `x` be a thickened trajectory and `g` a gluing parameter with a small motion `hy`. This file
shows that the map `GluingParam.movedDomainMap hF hy r` on the normalization of the moved domain
`g.deformDomain` is smooth at each point `p = (v, w)` that lies in none of its closed neck discs
and whose point `(v, (g.domainMotion hy v)⁻¹ w)` has its class in the punctured domain of
`x.domain`.

* The inverse of the domain motion of each component is a smooth map of `OnePoint ℂ`, for the
  sphere regarded as a real surface: it is the inverse of an extended cut-off translation
  (`GluingParam.domainMotion_def`, `contMDiff_cutoffTranslationOnePoint_symm`).
* Off the closed neck discs, the map is `x.u` on the normalization of `x.domain`
  (`TrajectoryDomain.normalizationMap`) read through the inverse of the domain motion. The closed
  neck discs are finitely many compact sets, so this holds near a point outside them. Read on the
  normalization, `x.u` is smooth at the points whose class lies in the punctured domain
  (`TrajectoryDomain.contMDiffAt_of_contMDiff_cylinderPoint`), and so is its composite with the
  inverse of the domain motion.

## Main results

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam`:

* `contMDiff_domainMotion_symm`: the inverse of the domain motion is smooth.
* `movedDomainMap_eq_normalizationMap_of_forall_ne`: off the closed neck discs, the map on the
  moved domain is `x.u`, on the normalization of `x.domain`, read through the inverse of the
  domain motion.
* `contMDiffAt_movedDomainMap_of_forall_ne`: the map on the moved domain is smooth at the points
  off the closed neck discs whose point moved back lies in the punctured domain.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.3 and §C.6, for the pregluing.
-/

public noncomputable section

open Set Metric Filter Topology TauCeti NodalGluing
open scoped Manifold OnePoint

namespace SymplecticGeometry.Floer.ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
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

variable {g : x.GluingParam}

/-- **The inverse of the domain motion is smooth.** For a small motion `g`, the inverse of the
domain motion of each component `v` is a `C^m` map of `OnePoint ℂ`, for every `m : ℕ∞` and the
sphere regarded as a real surface: it is the inverse of an extended cut-off translation
(`GluingParam.domainMotion_def`, `contMDiff_cutoffTranslationOnePoint_symm`). -/
theorem contMDiff_domainMotion_symm (hy : g.IsSmallMotion) (v : x.domain.V) {m : ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m (g.domainMotion hy v).symm := by
  rw [domainMotion_def]
  exact contMDiff_cutoffTranslationOnePoint_symm _ _

variable (hF : Module.finrank ℝ F = Module.finrank ℝ E) (hy : g.IsSmallMotion)
  {r : x.domain.Flag → ℝ}

/-- **The map off the neck discs, on the normalization.** At a point `p = (v, w)` that lies in no
closed neck disc of radius `r e.1` at a branch `e` of a node with nonzero gluing parameter, the
map on the moved domain is `x.u` on the normalization of `x.domain`, with the value
`x.cylinderMap 0 0` off the punctured domain, at `(v, (g.domainMotion hy v)⁻¹ w)`. -/
theorem movedDomainMap_eq_normalizationMap_of_forall_ne {p : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hn : ∀ (e : x.domain.Flag × Bool) (w : ℂ),
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 → ‖w‖ ≤ r e.1 →
        g.deformDomain.centeredPoint e w ≠ p) :
    movedDomainMap hF hy r p = x.domain.normalizationMap x.u (x.cylinderMap 0 0)
      ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ := by
  classical
  rw [movedDomainMap_def,
    dite_eq_right_of_eq_false (eq_false fun ⟨e, w, he, hw, hp'⟩ ↦ hn e w he hw hp'),
    TrajectoryDomain.normalizationMap_def]

/-- **The map on the moved domain is smooth off the closed neck discs.** At a point
`p = (v, w)` of the normalization of the moved domain that lies in no closed neck disc of radius
`r e.1` at a branch `e` of a node with nonzero gluing parameter, and whose point
`(v, (g.domainMotion hy v)⁻¹ w)` has its class in the punctured domain of `x.domain`, the map
`GluingParam.movedDomainMap hF hy r` is smooth. The union of the closed neck discs is closed, so
near `p` the map is `x.u` read through the inverse of the domain motion, which is smooth at `p`
(`TrajectoryDomain.contMDiffAt_of_contMDiff_cylinderPoint`,
`GluingParam.contMDiff_domainMotion_symm`). -/
theorem contMDiffAt_movedDomainMap_of_forall_ne {p : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hn : ∀ (e : x.domain.Flag × Bool) (w : ℂ),
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 → ‖w‖ ≤ r e.1 →
        g.deformDomain.centeredPoint e w ≠ p)
    (hp : Quotient.mk (gluedRelSetoid x.domain.data)
      ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ ∈ x.domain.punctured) :
    ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (movedDomainMap hF hy r) p := by
  -- The union of the closed neck discs, each the image of a closed disc under the centred
  -- coordinate.
  let S : Set (Σ _ : g.deformDomain.V, OnePoint ℂ) :=
    ⋃ (e : x.domain.Flag × Bool)
      (_ : g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0),
      g.deformDomain.centeredPoint e '' closedBall 0 (r e.1)
  have hc (e : x.domain.Flag × Bool) : Continuous (g.deformDomain.centeredPoint e) :=
    (g.deformDomain.contMDiff_centeredPoint e (n := 0)).continuous
  have hS : IsClosed S := isClosed_iUnion_of_finite fun e ↦ isClosed_iUnion_of_finite fun _ ↦
    ((isCompact_closedBall _ _).image (hc e)).isClosed
  have hpS : p ∉ S := by
    simp only [S, mem_iUnion, mem_image, mem_closedBall_zero_iff]
    rintro ⟨e, he, w, hw, rfl⟩
    exact hn e w he hw rfl
  -- Near `p`, the map is `x.u` on the normalization read through the inverse of the domain
  -- motion.
  have heq : movedDomainMap hF hy r =ᶠ[𝓝 p] fun q ↦ x.domain.normalizationMap x.u
      (x.cylinderMap 0 0) ⟨q.1, (g.domainMotion hy q.1).symm q.2⟩ := by
    filter_upwards [hS.isOpen_compl.mem_nhds hpS] with q hq
    exact movedDomainMap_eq_normalizationMap_of_forall_ne hF hy fun e w he hw hq' ↦
      hq (mem_iUnion₂.2 ⟨e, he, w, mem_closedBall_zero_iff.2 hw, hq'⟩)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  obtain ⟨v, w⟩ := p
  have hΦ : ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (x.domain.normalizationMap x.u (x.cylinderMap 0 0))
      ⟨v, (g.domainMotion hy v).symm w⟩ :=
    TrajectoryDomain.contMDiffAt_of_contMDiff_cylinderPoint x.contMDiff_cylinder
      x.contMDiff_sphere (fun _ hq ↦ x.domain.normalizationMap_of_mem _ _ hq) hp
  rw [contMDiffAt_sigma_iff]
  exact (contMDiffAt_sigma_iff.1 hΦ).comp w (contMDiff_domainMotion_symm hy v w)

end GluingParam

end SymplecticGeometry.Floer.ThickenedTrajectory

end
