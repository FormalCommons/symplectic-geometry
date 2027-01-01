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
# Smoothness of the map on the moved domain off the neck discs and on their circles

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

## Main results

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam`:

* `contMDiff_domainMotion_symm`: the inverse of the domain motion is smooth.
* `contMDiffAt_normalizationMap_domainMotion_symm`: `x.u` on the normalization, read through the
  inverse of the domain motion, is smooth where the point moved back is in the punctured domain.
* `movedDomainMap_eq_normalizationMap_of_forall_ne`: off the closed neck discs, the map on the
  moved domain is `x.u`, on the normalization of `x.domain`, read through the inverse of the
  domain motion.
* `contMDiffAt_movedDomainMap_of_forall_ne`: the map on the moved domain is smooth at the points
  off the closed neck discs whose point moved back lies in the punctured domain.
* `contMDiffAt_movedDomainMap_centeredPoint_of_eventuallyEq`: the map is smooth at a point of a
  closed neck disc near which the neck map is `x.u` read through the inverse of the domain motion.
* `contMDiffAt_movedDomainMap_centeredPoint_bubble_of_norm_eq`: the map is smooth on the circle
  bounding the neck disc of a bubble node.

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
      (_ : g.deformDomain.glueParam g.glueBreakParam g.nodeParam e'.1 ≠ 0) (_ : e' ≠ e),
      g.deformDomain.centeredPoint e' '' closedBall 0 (r e'.1)
  have hc (e : x.domain.Flag × Bool) : Continuous (g.deformDomain.centeredPoint e) :=
    (g.deformDomain.contMDiff_centeredPoint e (n := 0)).continuous
  have hS : IsClosed S := isClosed_iUnion_of_finite fun e' ↦ isClosed_iUnion_of_finite fun _ ↦
    isClosed_iUnion_of_finite fun _ ↦ ((isCompact_closedBall _ _).image (hc e')).isClosed
  have hpS : g.deformDomain.centeredPoint e w ∉ S := by
    simp only [S, mem_iUnion, mem_image, mem_closedBall_zero_iff]
    rintro ⟨e', -, he', w', hw', h⟩
    exact he' (hr.eq_of_centeredPoint_eq hw' hw h).1
  have hU : ∀ᶠ w' in 𝓝 w, g.deformDomain.centeredPoint e w' ∉ S :=
    (hc e).continuousAt.preimage_mem_nhds (hS.isOpen_compl.mem_nhds hpS)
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
    · exact hw'S (mem_iUnion₂.2 ⟨e'', he'', mem_iUnion.2
        ⟨hee, w'', mem_closedBall_zero_iff.2 hw'', h⟩⟩)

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

end GluingParam

end SymplecticGeometry.Floer.ThickenedTrajectory

end
