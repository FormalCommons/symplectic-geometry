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
# Smoothness of the map on the moved domain, and of the preglued map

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
  neck discs are finitely many compact sets, so this holds near a point outside them
  (`GluingParam.movedDomainMap_eq_normalizationMap_of_forall_ne`). Read on the
  normalization, `x.u` is smooth at the points whose class lies in the punctured domain
  (`TrajectoryDomain.contMDiffAt_of_contMDiff_cylinderPoint`), and so is its composite with the
  inverse of the domain motion.

It also shows that the map is smooth at the points of the circle `‖w‖ = r e.1` bounding the neck
disc of a branch `e`, at the centred coordinate `w`, where the neck map of `e` agrees with `x.u`
read through the inverse of the domain motion near `w`:

* Near such a point, the closed neck discs of the other branches are away, so read in the centred
  coordinate the map is the neck map of `e` inside the disc and `x.u` read through the inverse of
  the domain motion outside it. Both are the latter, which is smooth.
* At a bubble node `f` with nonzero parameter `τ`, `‖τ‖ < r f ^ 2 / 4` and
  `r f < 4 x.bubbleNeckRadius f`, the neck map at the scale `ρ = √‖τ‖` agrees with `x.u` read
  through the inverse of the domain motion on the annulus `2 ρ < ‖w‖ < 4 x.bubbleNeckRadius f`
  (`GluingParam.bubbleNeckMap_eq_of_two_mul_le_norm`), which contains the circle.
* At a glued break `j` with neck length `R` and chart data of heights `a₁`, `a₂`, where the radius
  `ρ` of the neck disc satisfies `1 + |log ρ| / (2π) < R`, `a₁ < -log ρ / (2π)`,
  `log ρ / (2π) < a₂` and `ρ < x.motionRadius`, the point of the neck at a centred coordinate
  `w` near the circle lies where the neck map is one of the two cylinders
  (`BreakChart.neckMap_of_le_neg_one`, `BreakChart.neckMap_of_one_le`), at the point `1 / w` or
  `w` of that cylinder, the point to which the inverse of the domain motion carries the moved
  point (`GluingParam.mk_domainMotion_symm_centeredPoint_deformDomain`,
  `GluingParam.movedNeckMap_breakNode_eq_normalizationMap`).

Putting these together with the smoothness in the open neck discs of `Gluing/Pregluing.lean`
(`GluingParam.contMDiffAt_movedDomainMap_centeredPoint_breakNode`,
`GluingParam.contMDiffAt_movedDomainMap_centeredPoint_bubble`), the map is smooth at every point
off the necks whose class lies in the punctured moved domain, for small parameters and radii.
The preglued map `ThickenedTrajectory.pregluedMap` is the punctured lift of this map, so it is
smooth on each cylinder and each sphere of the glued domain
(`TrajectoryDomain.contMDiff_gluePuncturedLift_cylinderPoint`,
`TrajectoryDomain.contMDiff_gluePuncturedLift_spherePoint`).

## Main results

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam`:

* `contMDiff_domainMotion_symm`: the inverse of the domain motion is smooth.
* `contMDiffAt_normalizationMap_domainMotion_symm`: `x.u` on the normalization, read through the
  inverse of the domain motion, is smooth where the point moved back is in the punctured domain.
* `contMDiffAt_movedDomainMap_of_forall_ne`: the map on the moved domain is smooth at the points
  off the closed neck discs whose point moved back lies in the punctured domain.
* `contMDiffAt_movedDomainMap_centeredPoint_of_eventuallyEq`: the map is smooth at a point of a
  closed neck disc near which the neck map is `x.u` read through the inverse of the domain motion.
* `contMDiffAt_movedDomainMap_centeredPoint_bubble_of_norm_eq`: the map is smooth on the circle
  bounding the neck disc of a bubble node.
* `movedNeckMap_breakNode_eq_normalizationMap`: near the circle of the neck disc of a glued break,
  the neck map is `x.u` read through the inverse of the domain motion.
* `contMDiffAt_movedDomainMap_centeredPoint_breakNode_of_norm_eq`: the map is smooth on the circle
  bounding the neck disc of a glued break.
* `contMDiffOn_movedDomainMap`: the map is smooth on the points off the necks whose class lies in
  the punctured moved domain.

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory`:

* `contMDiff_pregluedMap_cylinderPoint`, `contMDiff_pregluedMap_spherePoint`: the preglued map
  is smooth on the cylinders and on the spheres of the glued domain.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.3 and §C.6, for the pregluing.
-/

public noncomputable section

open Set Metric Filter Topology TauCeti NodalGluing
open scoped Manifold OnePoint Real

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

/-- **`x.u` read through the inverse of the domain motion is smooth.** At a point `p = (v, w)`
of the normalization of the moved domain whose point `(v, (g.domainMotion hy v)⁻¹ w)` has its
class in the punctured domain of `x.domain`, the map `x.u` on the normalization of `x.domain`,
with the value `x.cylinderMap 0 0` off the punctured domain, composed with the inverse of the
domain motion of each component, is smooth: `x.u` on the normalization is smooth there
(`TrajectoryDomain.contMDiffAt_of_contMDiff_cylinderPoint`), and so is the inverse of the domain
motion (`GluingParam.contMDiff_domainMotion_symm`). -/
theorem contMDiffAt_normalizationMap_domainMotion_symm {p : Σ _ : g.deformDomain.V, OnePoint ℂ}
    (hp : Quotient.mk (gluedRelSetoid x.domain.data)
      ⟨p.1, (g.domainMotion hy p.1).symm p.2⟩ ∈ x.domain.punctured) :
    ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (fun q : Σ _ : g.deformDomain.V, OnePoint ℂ ↦
      x.domain.normalizationMap x.u (x.cylinderMap 0 0) ⟨q.1, (g.domainMotion hy q.1).symm q.2⟩)
      p := by
  obtain ⟨v, w⟩ := p
  have hΦ : ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (x.domain.normalizationMap x.u (x.cylinderMap 0 0))
      ⟨v, (g.domainMotion hy v).symm w⟩ :=
    TrajectoryDomain.contMDiffAt_of_contMDiff_cylinderPoint x.contMDiff_cylinder
      x.contMDiff_sphere (fun _ hq ↦ x.domain.normalizationMap_of_mem _ _ hq) hp
  rw [contMDiffAt_sigma_iff]
  exact (contMDiffAt_sigma_iff.1 hΦ).comp w (contMDiff_domainMotion_symm hy v w)

/-- **The map on the moved domain is smooth off the closed neck discs.** At a point
`p = (v, w)` of the normalization of the moved domain that lies in no closed neck disc of radius
`r e.1` at a branch `e` of a node with nonzero gluing parameter, and whose point
`(v, (g.domainMotion hy v)⁻¹ w)` has its class in the punctured domain of `x.domain`, the map
`GluingParam.movedDomainMap hF hy r` is smooth. The union of the closed neck discs is closed, so
near `p` the map is `x.u` read through the inverse of the domain motion, which is smooth at `p`
(`GluingParam.contMDiffAt_normalizationMap_domainMotion_symm`). -/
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
  have hS : IsClosed S := g.deformDomain.isClosed_iUnion_centeredPoint_image_closedBall
    (fun e ↦ g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0) fun e ↦ r e.1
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
  exact (contMDiffAt_normalizationMap_domainMotion_symm hy hp).congr_of_eventuallyEq heq

/-- **The map on the circle of a neck disc.** Let the radii `r` fit the necks of the moved domain,
let `e` be a branch of a node with nonzero gluing parameter, let `‖w‖ ≤ r e.1`, and let `v` be
the component of the point at the centred coordinate `w` of `e`. Suppose that near `w`, at each
`w'`, the neck map of `e` is `x.u` on the normalization of `x.domain` at
`(v, (g.domainMotion hy v)⁻¹ w'')`, where `w''` is the point of `v` at the centred coordinate
`w'`, and that the point for `w` has its class in the punctured domain. Then
`GluingParam.movedDomainMap hF hy r` is smooth at the point at the centred coordinate `w`.

The closed neck discs of the other branches form a closed set that, the radii fitting the necks
(`StableCurve.TreeCurve.NeckDiscs.eq_of_centeredPoint_eq`), misses that point. So near `w`, read
in the centred coordinate (`StableCurve.TreeCurve.contMDiffAt_comp_centeredPoint_iff`), the map is
the neck map inside the disc of `e` and `x.u` read through the inverse of the domain motion
outside it (`StableCurve.TreeCurve.centeredPoint_injective`): in both cases `x.u` read through the
inverse of the domain motion, which is smooth there
(`GluingParam.contMDiffAt_normalizationMap_domainMotion_symm`). -/
theorem contMDiffAt_movedDomainMap_centeredPoint_of_eventuallyEq
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {e : x.domain.Flag × Bool} (he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0)
    {w : ℂ} (hw : ‖w‖ ≤ r e.1)
    (hmap : ∀ᶠ w' in 𝓝 w, g.movedNeckMap hF e w' = x.domain.normalizationMap x.u
      (x.cylinderMap 0 0) ⟨(g.deformDomain.centeredPoint e w).1,
        (g.domainMotion hy (g.deformDomain.centeredPoint e w).1).symm
          (g.deformDomain.centeredPoint e w').2⟩)
    (hp : Quotient.mk (gluedRelSetoid x.domain.data) ⟨(g.deformDomain.centeredPoint e w).1,
      (g.domainMotion hy (g.deformDomain.centeredPoint e w).1).symm
        (g.deformDomain.centeredPoint e w).2⟩ ∈ x.domain.punctured) :
    ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (movedDomainMap hF hy r) (g.deformDomain.centeredPoint e w) := by
  -- The union of the closed neck discs of the other branches.
  let S : Set (Σ _ : g.deformDomain.V, OnePoint ℂ) :=
    ⋃ (e' : x.domain.Flag × Bool)
      (_ : g.deformDomain.glueParam g.glueBreakParam g.nodeParam e'.1 ≠ 0 ∧ e' ≠ e),
      g.deformDomain.centeredPoint e' '' closedBall 0 (r e'.1)
  have hS : IsClosed S := g.deformDomain.isClosed_iUnion_centeredPoint_image_closedBall
    (fun e' ↦ g.deformDomain.glueParam g.glueBreakParam g.nodeParam e'.1 ≠ 0 ∧ e' ≠ e)
    fun e' ↦ r e'.1
  have hpS : g.deformDomain.centeredPoint e w ∉ S := by
    simp only [S, mem_iUnion, mem_image, mem_closedBall_zero_iff]
    rintro ⟨e', ⟨-, he'⟩, w', hw', h⟩
    exact he' (hr.eq_of_centeredPoint_eq hw' hw h).1
  have hU : ∀ᶠ w' in 𝓝 w, g.deformDomain.centeredPoint e w' ∉ S :=
    (g.deformDomain.continuous_centeredPoint e).continuousAt.preimage_mem_nhds
      (hS.isOpen_compl.mem_nhds hpS)
  have hG := g.deformDomain.contMDiffAt_comp_centeredPoint_iff.2
    (contMDiffAt_normalizationMap_domainMotion_symm hy hp)
  refine g.deformDomain.contMDiffAt_comp_centeredPoint_iff.1 (hG.congr_of_eventuallyEq ?_)
  filter_upwards [hU, hmap] with w' hw'S hw'map
  by_cases hw' : ‖w'‖ ≤ r e.1
  · rw [Function.comp_apply, Function.comp_apply, movedDomainMap_centeredPoint hF hy hr he hw',
      hw'map, g.deformDomain.fst_centeredPoint e w, g.deformDomain.fst_centeredPoint e w']
  · refine movedDomainMap_eq_normalizationMap_of_forall_ne hF hy fun e'' w'' he'' hw'' h ↦ ?_
    by_cases hee : e'' = e
    · subst hee
      exact hw' (g.deformDomain.centeredPoint_injective _ h ▸ hw'')
    · exact hw'S (mem_iUnion₂.2 ⟨e'', ⟨he'', hee⟩,
        w'', mem_closedBall_zero_iff.2 hw'', h⟩)

/-- **The map is smooth on the circle of the neck disc of a bubble node.** Let the radii `r` fit
the necks of the moved domain, and let `f` be a bubble node with nonzero node parameter
`τ = g.nodeParam f`, `‖τ‖ < r f ^ 2 / 4` and `r f < 4 x.bubbleNeckRadius f`. Then the map is
smooth at the point at each centred coordinate `w` with `‖w‖ = r f` of a branch `(f, b)`. For
the scale `ρ = g.bubbleNeckScale f`, `ρ ^ 2 = ‖τ‖`, so `2 ρ < r f`; on the open annulus
`2 ρ < ‖w'‖ < 4 x.bubbleNeckRadius f` around the circle, `‖τ‖ ≤ ρ ‖w'‖`, and the neck map is
`x.u` read through the inverse of the domain motion
(`GluingParam.bubbleNeckMap_eq_of_two_mul_le_norm`).

The bound on `‖τ‖` is strict: for `‖τ‖ = r f ^ 2 / 4` the circle is `‖w‖ = 2 ρ`, and the annulus
where the neck map is known to be `x.u` no longer contains a neighbourhood of it. -/
theorem contMDiffAt_movedDomainMap_centeredPoint_bubble_of_norm_eq
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}} (hf : g.nodeParam f.val ≠ 0)
    (hτ : ‖g.nodeParam f.val‖ < r f.val ^ 2 / 4) (hrf : r f.val < 4 * x.bubbleNeckRadius f)
    (b : Bool) {w : ℂ} (hw : ‖w‖ = r f.val) :
    ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (movedDomainMap hF hy r)
      (g.deformDomain.centeredPoint (f.val, b) w) := by
  have he : g.deformDomain.glueParam g.glueBreakParam g.nodeParam f.val ≠ 0 := by
    rwa [g.glueParam_deformDomain_of_notMem_range f.property]
  have hρ := g.bubbleNeckScale_pos hf
  have hρ2 := g.bubbleNeckScale_sq f.val
  have h2ρ : 2 * g.bubbleNeckScale f.val < ‖w‖ := by nlinarith [norm_nonneg w]
  -- On the annulus `2 ρ < ‖w'‖ < 4 x.bubbleNeckRadius f`, the neck map is `x.u`.
  have hend {w' : ℂ} (h₁ : 2 * g.bubbleNeckScale f.val < ‖w'‖)
      (h₂ : ‖w'‖ < 4 * x.bubbleNeckRadius f) :=
    g.bubbleNeckMap_eq_of_two_mul_le_norm hy b hρ h₁.le h₂
      (by rw [← hρ2, sq]; exact mul_le_mul_of_nonneg_left (by linarith) hρ.le)
  -- The component of the point is that of the flag point of `(f, b)` in `x.domain`.
  have hv : (g.deformDomain.centeredPoint (f.val, b) w).1 =
      (flagPoint x.domain.data (f.val, b)).1 := by
    have h := congrArg Sigma.fst (g.domainMotion_flagPoint hy (f.val, b))
    exact (g.deformDomain.fst_centeredPoint _ w).trans h
  obtain ⟨hp, -⟩ := hend h2ρ (hw ▸ hrf)
  refine contMDiffAt_movedDomainMap_centeredPoint_of_eventuallyEq hF hy hr he hw.le ?_
    (by rw [hv]; exact hp)
  have hA : IsOpen {w' : ℂ | 2 * g.bubbleNeckScale f.val < ‖w'‖ ∧
      ‖w'‖ < 4 * x.bubbleNeckRadius f} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hA.mem_nhds ⟨h2ρ, hw ▸ hrf⟩] with w' ⟨h₁, h₂⟩
  obtain ⟨h, heq⟩ := hend h₁ h₂
  rw [hv]
  refine (g.movedNeckMap_bubble hF f b w').trans ?_
  rw [heq]
  exact (x.domain.normalizationMap_of_mem _ _ h).symm

/-- **The neck map of a break is `x.u` on the ends of the neck.** Let `j` be a break with neck
length `R = g.breakNeckLength j` and chart data `x.breakChart hF j` of heights `a₁`, `a₂`, and let
`w` be a centred coordinate at a branch `e = (x.domain.breakNode j, b)` with
`0 < ‖w‖ ≤ x.motionRadius`, `1 + |c| < R`, `a₁ < -c` and `c < a₂` for `c = log ‖w‖ / (2π)`. Let
`(v, w')` be the point at the centred coordinate `w` of `e` in the moved domain. Then the point
`(v, (g.domainMotion hy v)⁻¹ w')` has its class in the punctured domain of `x.domain`, and the neck
map of `e` at `w` is `x.u` on the normalization of `x.domain` at that point.

The inverse of the domain motion carries `(v, w')` to the point of the coordinate `w` centred at
the flag point of `e` in `x.domain` (`GluingParam.mk_domainMotion_symm_centeredPoint_deformDomain`).
On the side of the cylinder `j.castSucc`, whose flag point is `∞`, that point is `1 / w`, the point
of the neck is `(-c - R, -arg w / (2π))`, and the neck map there is `x.cylinderMap j.castSucc` at
`(-c, -arg w / (2π))` (`BreakChart.neckMap_of_le_neg_one`), the value of `x.u` at `1 / w`, since
`1 / w` is the image of `(-c, -arg w / (2π))` (`Complex.cylinderExp_neg`). On the side of the
cylinder `j.succ`, whose flag point is `0`, that point is `w`, and the neck map is
`x.cylinderMap j.succ` at `(c, arg w / (2π))` (`BreakChart.neckMap_of_one_le`), the value of
`x.u` at `w`. -/
theorem movedNeckMap_breakNode_eq_normalizationMap (j : Fin x.domain.length) (b : Bool) {w : ℂ}
    (hw₀ : 0 < ‖w‖) (hw : ‖w‖ ≤ x.motionRadius)
    (hR : 1 + |Real.log ‖w‖ / (2 * π)| < g.breakNeckLength j)
    (ha₁ : (x.breakChart hF j).a₁ < -(Real.log ‖w‖ / (2 * π)))
    (ha₂ : Real.log ‖w‖ / (2 * π) < (x.breakChart hF j).a₂) :
    Quotient.mk (gluedRelSetoid x.domain.data)
        ⟨(g.deformDomain.centeredPoint (x.domain.breakNode j, b) w).1,
          (g.domainMotion hy (g.deformDomain.centeredPoint (x.domain.breakNode j, b) w).1).symm
            (g.deformDomain.centeredPoint (x.domain.breakNode j, b) w).2⟩ ∈
          x.domain.punctured ∧
      g.movedNeckMap hF (x.domain.breakNode j, b) w = x.domain.normalizationMap x.u
        (x.cylinderMap 0 0) ⟨(g.deformDomain.centeredPoint (x.domain.breakNode j, b) w).1,
          (g.domainMotion hy (g.deformDomain.centeredPoint (x.domain.breakNode j, b) w).1).symm
            (g.deformDomain.centeredPoint (x.domain.breakNode j, b) w).2⟩ := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 hw₀
  have hc := neg_abs_le (Real.log ‖w‖ / (2 * π))
  rw [movedNeckMap_breakNode]
  -- The statement elaborates the branch at the flags of `g.deformDomain`.
  set e : g.deformDomain.Flag × Bool := (x.domain.breakNode j, b) with he
  rw [g.mk_domainMotion_symm_centeredPoint_deformDomain hy e hw]
  by_cases hb : b = (x.domain.breakBranch j).2
  · -- The side of the cylinder `j`, with flag point `∞`.
    have hfp : flagPoint x.domain.data e =
        ⟨x.domain.cylinders j.castSucc, ∞⟩ := by
      rw [he, ← TrajectoryDomain.flagPoint_breakBranch]
      refine congrArg _ (Prod.ext ?_ ?_)
      exacts [TrajectoryDomain.breakNode_def _ j, hb]
    have hpt : x.domain.centeredPoint e w =
        ⟨x.domain.cylinders j.castSucc, ((1 / w : ℂ) : OnePoint ℂ)⟩ :=
      Sigma.ext ((StableCurve.TreeCurve.fst_centeredPoint _ _ w).trans (by rw [hfp]))
        (heq_of_eq (StableCurve.TreeCurve.snd_centeredPoint_of_eq_infty _ (by rw [hfp]) hw0))
    have hinv : (1 / w : ℂ) = Complex.cylinderExp
        (-(Real.log ‖w‖ / (2 * π)), ((-Complex.arg w / (2 * π) : ℝ) : AddCircle (1 : ℝ))) := by
      have hneg : (-(Real.log ‖w‖ / (2 * π)),
          ((-Complex.arg w / (2 * π) : ℝ) : AddCircle (1 : ℝ))) = -Complex.cylinderCoord w := by
        rw [Complex.cylinderCoord_def, Prod.neg_mk, neg_div, AddCircle.coe_neg]
      rw [hneg, Complex.cylinderExp_neg, Complex.cylinderExp_cylinderCoord hw0, one_div]
    rw [hpt]
    refine ⟨x.domain.mk_coe_mem_punctured _ (one_div_ne_zero hw0), ?_⟩
    rw [breakNeckCoord_of_eq g hb, Complex.cylinderCoord_fst,
      BreakChart.neckMap_of_le_neg_one _ (by linarith) (by linarith), sub_add_cancel,
      PreTrajectory.cylinderMap_apply]
    refine (x.domain.normalizationMap_eq_of_mk_eq _ _ ?_).symm
    rw [TrajectoryDomain.coe_cylinderPoint]
    dsimp only
    rw [← hinv]
  · -- The side of the cylinder `j + 1`, with flag point `0`.
    have hfp : flagPoint x.domain.data e =
        ⟨x.domain.cylinders j.succ, ((0 : ℂ) : OnePoint ℂ)⟩ := by
      rw [he, ← TrajectoryDomain.flagPoint_rev_breakBranch, serreGraph_rev]
      refine congrArg _ (Prod.ext ?_ ?_)
      exacts [TrajectoryDomain.breakNode_def _ j, Bool.eq_not.2 hb]
    have hpt : x.domain.centeredPoint e w =
        ⟨x.domain.cylinders j.succ, (w : OnePoint ℂ)⟩ := by
      refine Sigma.ext ((StableCurve.TreeCurve.fst_centeredPoint _ _ w).trans (by rw [hfp]))
        (heq_of_eq ?_)
      exact (StableCurve.TreeCurve.snd_centeredPoint_of_eq_coe _ (by rw [hfp]) w).trans
        (by rw [add_zero])
    have hexp : w = Complex.cylinderExp
        (Real.log ‖w‖ / (2 * π), ((Complex.arg w / (2 * π) : ℝ) : AddCircle (1 : ℝ))) := by
      rw [← Complex.cylinderCoord_def, Complex.cylinderExp_cylinderCoord hw0]
    rw [hpt]
    refine ⟨x.domain.mk_coe_mem_punctured _ hw0, ?_⟩
    rw [breakNeckCoord_of_ne g hb, Complex.cylinderCoord_fst,
      BreakChart.neckMap_of_one_le _ (by linarith) (by linarith), add_sub_cancel_right,
      PreTrajectory.cylinderMap_apply]
    refine (x.domain.normalizationMap_eq_of_mk_eq _ _ ?_).symm
    rw [TrajectoryDomain.coe_cylinderPoint]
    dsimp only
    rw [← hexp]

/-- **The map is smooth on the circle of the neck disc of a glued break.** Let the radii `r` fit
the necks of the moved domain, and let `j` be a break with parameter `g.breakParam j ≠ 0`, neck
length `R = g.breakNeckLength j`, chart data `x.breakChart hF j` of heights `a₁`, `a₂`, and radius
`ρ = r (x.domain.breakNode j)`, with `1 + |log ρ| / (2π) < R`, `a₁ < -log ρ / (2π)`,
`log ρ / (2π) < a₂` and `ρ < x.motionRadius`. Then the map is smooth at the point at each centred
coordinate `w` with `‖w‖ = ρ` of a branch `(x.domain.breakNode j, b)`.

The inequalities are strict, so they hold at each `w'` near `w`, where the neck map is `x.u` read
through the inverse of the domain motion
(`GluingParam.movedNeckMap_breakNode_eq_normalizationMap`). -/
theorem contMDiffAt_movedDomainMap_centeredPoint_breakNode_of_norm_eq
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {j : Fin x.domain.length} (hj : g.breakParam j ≠ 0)
    (hR : 1 + |Real.log (r (x.domain.breakNode j))| / (2 * π) < g.breakNeckLength j)
    (ha₁ : (x.breakChart hF j).a₁ < -(Real.log (r (x.domain.breakNode j)) / (2 * π)))
    (ha₂ : Real.log (r (x.domain.breakNode j)) / (2 * π) < (x.breakChart hF j).a₂)
    (hρ : r (x.domain.breakNode j) < x.motionRadius) (b : Bool) {w : ℂ}
    (hw : ‖w‖ = r (x.domain.breakNode j)) :
    ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (movedDomainMap hF hy r)
      (g.deformDomain.centeredPoint (x.domain.breakNode j, b) w) := by
  have hw₀ : 0 < ‖w‖ := hw ▸ hr.pos _
  rw [← hw] at hR
  rw [← hw] at ha₁ ha₂ hρ
  -- The inequalities, all strict, hold near `w`.
  have hc : ContinuousAt (fun w' : ℂ ↦ Real.log ‖w'‖ / (2 * π)) w :=
    ((Real.continuousAt_log hw₀.ne').comp continuous_norm.continuousAt).div_const _
  have hnear : ∀ᶠ w' in 𝓝 w, 0 < ‖w'‖ ∧ ‖w'‖ < x.motionRadius ∧
      1 + |Real.log ‖w'‖ / (2 * π)| < g.breakNeckLength j ∧
      (x.breakChart hF j).a₁ < -(Real.log ‖w'‖ / (2 * π)) ∧
      Real.log ‖w'‖ / (2 * π) < (x.breakChart hF j).a₂ := by
    refine (continuousAt_const.eventually_lt continuous_norm.continuousAt hw₀).and <|
      (continuous_norm.continuousAt.eventually_lt continuousAt_const hρ).and <|
      ((continuousAt_const.add hc.abs).eventually_lt continuousAt_const ?_).and <|
      (continuousAt_const.eventually_lt hc.neg ha₁).and
      (hc.eventually_lt continuousAt_const ha₂)
    simp only [Pi.add_apply]
    rwa [abs_div, abs_of_pos Real.two_pi_pos]
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hnear.self_of_nhds
  refine contMDiffAt_movedDomainMap_centeredPoint_of_eventuallyEq hF hy hr
    (g.glueParam_deformDomain_breakNode_ne_zero hj) hw.le ?_
    (g.movedNeckMap_breakNode_eq_normalizationMap hF hy j b h₀ h₁.le h₂ h₃ h₄).1
  filter_upwards [hnear] with w' ⟨h₀, h₁, h₂, h₃, h₄⟩
  have h := (g.movedNeckMap_breakNode_eq_normalizationMap hF hy j b h₀ h₁.le h₂ h₃ h₄).2
  rw [g.deformDomain.fst_centeredPoint] at h ⊢
  exact h

/-- **The map on the moved domain is smooth off the necks.** Let the radii `r` fit the necks of
the moved domain. Suppose that at each break `j` with `g.breakParam j ≠ 0`, of neck length
`R = g.breakNeckLength j`, chart data `x.breakChart hF j` of heights `a₁`, `a₂` and radius
`ρ = r (x.domain.breakNode j)`, the neck map is smooth on the neck `a₁ - R < s < a₂ + R` (as for
small break parameter, `BreakChart.eventually_contMDiffOn_neckMap`), `1 + |log ρ| / (2π) < R`,
`a₁ < -log ρ / (2π)`, `log ρ / (2π) < a₂` and `ρ < x.motionRadius`; and that at each bubble node
`f` with `τ = g.nodeParam f ≠ 0`, `‖τ‖ < r f ^ 2 / 4` and `r f < 4 x.bubbleNeckRadius f`. Then
`GluingParam.movedDomainMap hF hy r` is smooth on the points off the necks whose class lies in the
punctured moved domain.

Such a point lies in no closed neck disc
(`GluingParam.contMDiffAt_movedDomainMap_of_forall_ne`, with
`GluingParam.mk_domainMotion_symm_mem_punctured`), or at a centred coordinate `w` of a branch of
a glued break or of a bubble node with nonzero parameter, inside the open neck disc
(`GluingParam.contMDiffAt_movedDomainMap_centeredPoint_breakNode`,
`GluingParam.contMDiffAt_movedDomainMap_centeredPoint_bubble`) or on its circle
(`GluingParam.contMDiffAt_movedDomainMap_centeredPoint_breakNode_of_norm_eq`,
`GluingParam.contMDiffAt_movedDomainMap_centeredPoint_bubble_of_norm_eq`). -/
theorem contMDiffOn_movedDomainMap
    (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
      (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    (hR : ∀ j, g.breakParam j ≠ 0 → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      ((x.breakChart hF j).neckMap (g.breakNeckLength j))
      (Ioo ((x.breakChart hF j).a₁ - g.breakNeckLength j)
        ((x.breakChart hF j).a₂ + g.breakNeckLength j) ×ˢ univ))
    (hRρ : ∀ j, g.breakParam j ≠ 0 →
      1 + |Real.log (r (x.domain.breakNode j))| / (2 * π) < g.breakNeckLength j)
    (ha₁ : ∀ j, g.breakParam j ≠ 0 →
      (x.breakChart hF j).a₁ < -(Real.log (r (x.domain.breakNode j)) / (2 * π)))
    (ha₂ : ∀ j, g.breakParam j ≠ 0 →
      Real.log (r (x.domain.breakNode j)) / (2 * π) < (x.breakChart hF j).a₂)
    (hρ : ∀ j, g.breakParam j ≠ 0 → r (x.domain.breakNode j) < x.motionRadius)
    (hτ : ∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}, g.nodeParam f.val ≠ 0 →
      ‖g.nodeParam f.val‖ < r f.val ^ 2 / 4)
    (hrf : ∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}, g.nodeParam f.val ≠ 0 →
      r f.val < 4 * x.bubbleNeckRadius f) :
    ContMDiffOn 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (movedDomainMap hF hy r)
      (g.deformDomain.offNecks g.deformDomain.centeredCoord
        (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r ∩
        Quotient.mk _ ⁻¹' (g.deformDomain.punctured : Set (GluedCurve g.deformDomain.data))) := by
  rintro p ⟨hp, hpD⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hn : ∃ (e : x.domain.Flag × Bool) (w : ℂ),
      g.deformDomain.glueParam g.glueBreakParam g.nodeParam e.1 ≠ 0 ∧ ‖w‖ ≤ r e.1 ∧
        g.deformDomain.centeredPoint e w = p
  swap
  · -- Off the closed neck discs.
    exact contMDiffAt_movedDomainMap_of_forall_ne hF hy (fun e w he hw h ↦ hn ⟨e, w, he, hw, h⟩)
      (mk_domainMotion_symm_mem_punctured hy hpD)
  obtain ⟨⟨f, b⟩, w, he, hw, rfl⟩ := hn
  by_cases hf : f ∈ range x.domain.breakNode
  · -- At a glued break.
    obtain ⟨j, rfl⟩ := hf
    have hj : g.breakParam j ≠ 0 := by
      rw [glueParam_deformDomain] at he
      exact (TrajectoryDomain.glueParam_breakNode_eq_zero_iff (t := g.nodeParam)
        (ha := g.breakParam_nonneg j)).not.1 he
    rcases hw.lt_or_eq with hw | hw
    · exact contMDiffAt_movedDomainMap_centeredPoint_breakNode hF hy hr hj (hR j hj)
        (ha₁ j hj).le (ha₂ j hj).le b hp hw
    · exact contMDiffAt_movedDomainMap_centeredPoint_breakNode_of_norm_eq hF hy hr hj
        (hRρ j hj) (ha₁ j hj) (ha₂ j hj) (hρ j hj) b hw
  · -- At a bubble node.
    have hf' : g.nodeParam (⟨f, hf⟩ : {f : x.domain.Flag // f ∉ range x.domain.breakNode}).val
        ≠ 0 := by
      rwa [← g.glueParam_deformDomain_of_notMem_range hf]
    rcases hw.lt_or_eq with hw | hw
    · exact contMDiffAt_movedDomainMap_centeredPoint_bubble hF hy hr (f := ⟨f, hf⟩) hf'
        (hrf _ hf') b hp hw
    · exact contMDiffAt_movedDomainMap_centeredPoint_bubble_of_norm_eq hF hy hr (f := ⟨f, hf⟩)
        hf' (hτ _ hf') (hrf _ hf') b hw

end GluingParam

/-! ### Smoothness of the preglued map on the cylinders and spheres -/

open GluingParam

variable (hF : Module.finrank ℝ F = Module.finrank ℝ E) {g : x.GluingParam}
  {r : x.domain.Flag → ℝ}
  (hr : g.deformDomain.NeckDiscs g.deformDomain.centeredCoord g.deformDomain.specialVector
    (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  (hy : g.IsSmallMotion)

/-- **The preglued map is smooth on the cylinders.** Under the hypotheses of
`GluingParam.contMDiffOn_movedDomainMap` on the break parameters, the node parameters and the
radii `r`, on each cylinder `i` of the glued domain `g.glueDomain ⟨r, hr⟩` the preglued map
read at `(g.glueDomain ⟨r, hr⟩).cylinderPoint i (s, t)` is a smooth function of `(s, t)`: the
map on the moved domain is smooth off the necks and agrees across the plumbing
(`GluingParam.movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks`), so its punctured lift is smooth
on the cylinders (`TrajectoryDomain.contMDiff_gluePuncturedLift_cylinderPoint`). -/
theorem contMDiff_pregluedMap_cylinderPoint
    (hR : ∀ j, g.breakParam j ≠ 0 → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      ((x.breakChart hF j).neckMap (g.breakNeckLength j))
      (Ioo ((x.breakChart hF j).a₁ - g.breakNeckLength j)
        ((x.breakChart hF j).a₂ + g.breakNeckLength j) ×ˢ univ))
    (hRρ : ∀ j, g.breakParam j ≠ 0 →
      1 + |Real.log (r (x.domain.breakNode j))| / (2 * π) < g.breakNeckLength j)
    (ha₁ : ∀ j, g.breakParam j ≠ 0 →
      (x.breakChart hF j).a₁ < -(Real.log (r (x.domain.breakNode j)) / (2 * π)))
    (ha₂ : ∀ j, g.breakParam j ≠ 0 →
      Real.log (r (x.domain.breakNode j)) / (2 * π) < (x.breakChart hF j).a₂)
    (hρ : ∀ j, g.breakParam j ≠ 0 → r (x.domain.breakNode j) < x.motionRadius)
    (hτ : ∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}, g.nodeParam f.val ≠ 0 →
      ‖g.nodeParam f.val‖ < r f.val ^ 2 / 4)
    (hrf : ∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}, g.nodeParam f.val ≠ 0 →
      r f.val < 4 * x.bubbleNeckRadius f)
    (i : Fin ((g.glueDomain ⟨r, hr⟩).length + 1)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      fun z ↦ x.pregluedMap hF g hr hy ((g.glueDomain ⟨r, hr⟩).cylinderPoint i z) := by
  rw [pregluedMap_def]
  exact TrajectoryDomain.contMDiff_gluePuncturedLift_cylinderPoint
    (fun _ hp _ _ hq _ hpq ↦ movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks hF hy hr hp hq hpq)
    (contMDiffOn_movedDomainMap hF hy hr hR hRρ ha₁ ha₂ hρ hτ hrf) i

/-- **The preglued map is smooth on the spheres.** Under the hypotheses of
`GluingParam.contMDiffOn_movedDomainMap` on the break parameters, the node parameters and the
radii `r`, on each component `v` of the glued domain `g.glueDomain ⟨r, hr⟩` that is not a
cylinder the preglued map read at `(g.glueDomain ⟨r, hr⟩).spherePoint hv z` is a smooth function
of `z`: the map on the moved domain is smooth off the necks and agrees across the plumbing
(`GluingParam.movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks`), so its punctured lift is smooth
on the spheres (`TrajectoryDomain.contMDiff_gluePuncturedLift_spherePoint`). -/
theorem contMDiff_pregluedMap_spherePoint
    (hR : ∀ j, g.breakParam j ≠ 0 → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      ((x.breakChart hF j).neckMap (g.breakNeckLength j))
      (Ioo ((x.breakChart hF j).a₁ - g.breakNeckLength j)
        ((x.breakChart hF j).a₂ + g.breakNeckLength j) ×ˢ univ))
    (hRρ : ∀ j, g.breakParam j ≠ 0 →
      1 + |Real.log (r (x.domain.breakNode j))| / (2 * π) < g.breakNeckLength j)
    (ha₁ : ∀ j, g.breakParam j ≠ 0 →
      (x.breakChart hF j).a₁ < -(Real.log (r (x.domain.breakNode j)) / (2 * π)))
    (ha₂ : ∀ j, g.breakParam j ≠ 0 →
      Real.log (r (x.domain.breakNode j)) / (2 * π) < (x.breakChart hF j).a₂)
    (hρ : ∀ j, g.breakParam j ≠ 0 → r (x.domain.breakNode j) < x.motionRadius)
    (hτ : ∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}, g.nodeParam f.val ≠ 0 →
      ‖g.nodeParam f.val‖ < r f.val ^ 2 / 4)
    (hrf : ∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}, g.nodeParam f.val ≠ 0 →
      r f.val < 4 * x.bubbleNeckRadius f)
    {v : (g.glueDomain ⟨r, hr⟩).V} (hv : v ∉ range (g.glueDomain ⟨r, hr⟩).cylinders) :
    ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞)
      fun z ↦ x.pregluedMap hF g hr hy ((g.glueDomain ⟨r, hr⟩).spherePoint hv z) := by
  rw [pregluedMap_def]
  exact TrajectoryDomain.contMDiff_gluePuncturedLift_spherePoint
    (fun _ hp _ _ hq _ hpq ↦ movedDomainMap_eq_of_glueIncl_eq_of_mem_offNecks hF hy hr hp hq hpq)
    (contMDiffOn_movedDomainMap hF hy hr hR hRρ ha₁ ha₂ hρ hτ hrf) hv

end SymplecticGeometry.Floer.ThickenedTrajectory

end
