/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.EndDecay
public import TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# The preglued map on the neck of a break

Let `x` be a thickened Floer trajectory and `j` one of its breaks, between the cylinders
`j.castSucc` and `j.succ`, at the orbit `γ = (x.orbit j.castSucc.succ).2`. Near `γ` both cylinders
are read in one periodic family `κ` of Darboux charts along `γ`
(`ThickenedTrajectory.exists_loopChart_cylinderMap_castSucc_atTop_succ_atBot`, in the namespace
`SymplecticGeometry.Floer`):
the cylinder `j.castSucc` is `κ (t, v₁ (s, t))` for `s > a₁` and the cylinder `j.succ` is
`κ (t, v₂ (s, t))` for `s < a₂`, with `v₁` and `v₂` tending to `0` exponentially fast. In the chart
the orbit is `0`, so the two cylinders are glued with gluing parameter `R` by Tau Ceti's linear
pregluing `TauCeti.Floer.preglue 0 v₁ v₂ R`, and the preglued map on the neck is
`(s, t) ↦ κ (t, preglue 0 v₁ v₂ R (s, t))`. The shifts are those of
`SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_cylinders_cylinderExp`: the point `(s, t)` of
the neck is the point `(s + R, t)` of the cylinder `j.castSucc` and `(s - R, t)` of the cylinder
`j.succ`, a break of parameter `e^{-2R}` shifting them by `R` and `-R`.

## Main definitions

In the namespace `SymplecticGeometry.Floer.ThickenedTrajectory`:

* `BreakChart F j`: chart data at the break `j`, one `ρ`, `ψ` and `κ` with `a₁ v₁` for the
  positive end of the cylinder `j.castSucc` (`SymplecticGeometry.Floer.IsLoopChartAtTop`) and
  `a₂ v₂` for the negative end of the cylinder `j.succ`
  (`SymplecticGeometry.Floer.IsLoopChartAtBot`). The exponential decay of `v₁` and `v₂` with
  their first and second derivatives is a field of these two predicates, so it stays available
  with the chosen data.
* `breakChart hF j`: a choice of such data.
* `BreakChart.neckMap b R`: the preglued map `(s, t) ↦ κ (t, preglue 0 v₁ v₂ R (s, t))`.

## Main results

* `BreakChart.neckMap_of_le_neg_one` and `BreakChart.neckMap_of_one_le`: for `s ≤ -1` with
  `a₁ < s + R` the neck map is the cylinder `j.castSucc` at `(s + R, t)`, and for `1 ≤ s` with
  `s - R < a₂` it is the cylinder `j.succ` at `(s - R, t)`.
* `BreakChart.neckMap_add_one`: the neck map has period one in `t`.
* `BreakChart.eventually_norm_preglue_lt`: for `R` large, on the neck `a₁ - R < s < a₂ + R` the
  preglued map in the chart stays in the ball of radius `ρ`, where the charts are defined, so
  that the neck map is in the image of the chart (`BreakChart.eventually_neckMap_mem_image`) and
  can be read back in `F`.
* `BreakChart.contDiffOn_preglue` and `BreakChart.eventually_contMDiffOn_neckMap`: the preglued
  map in the chart and, for `R` large, the neck map are smooth on the neck.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.3, for the pregluing of Floer
  trajectories at a break; there the cylinders are glued through the exponential map, here
  through Tau Ceti's linear pregluing in a Darboux chart, `TauCeti.Floer.preglue`
  (`TauCeti/Geometry/Symplectic/Floer/Pregluing.lean`), whose lemmas
  `TauCeti.Floer.preglue_of_le_neg_one`, `TauCeti.Floer.preglue_of_one_le`,
  `TauCeti.Floer.periodic_preglue`, `TauCeti.Floer.norm_preglue_sub_le` and
  `TauCeti.Floer.contDiffAt_preglue` give the pieces, the period, the bound and the smoothness of
  the neck map. `TauCeti.Floer.preglueEndChart` reads the same pregluing in the chart of a
  cylindrical end of a Riemann surface.
-/

public section

open Filter Function Set TauCeti
open scoped Manifold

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
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

variable (F) in
/-- **Chart data at a break.** At the break `j` of `x`, with orbit
`γ = (x.orbit j.castSucc.succ).2` and vertex `v = (x.orbit j.castSucc.succ).1`: a radius `ρ`, a
loop `ψ` of unitary frames along `γ` and a periodic family `κ` of Darboux charts along it, with
`a₁ v₁` chart data for the positive end of the cylinder `j.castSucc` and `a₂ v₂` chart data for
the negative end of the cylinder `j.succ`, both for the structure `σ.vertexJ v`. -/
@[ext]
structure BreakChart (j : Fin x.domain.length) where
  /-- The radius of the ball on which the charts are defined. -/
  ρ : ℝ
  /-- The loop of unitary frames along the orbit of the break. -/
  ψ : ℝ → F →L[ℝ] E
  /-- The periodic family of Darboux charts along the orbit of the break. -/
  κ : ℝ × F → M
  /-- The height past which the cylinder `j.castSucc` is read in the charts. -/
  a₁ : ℝ
  /-- The cylinder `j.castSucc` in the charts. -/
  v₁ : ℝ × ℝ → F
  /-- The height below which the cylinder `j.succ` is read in the charts. -/
  a₂ : ℝ
  /-- The cylinder `j.succ` in the charts. -/
  v₂ : ℝ × ℝ → F
  /-- The data are chart data for the cylinder `j.castSucc` at its positive end. -/
  isLoopChartAtTop : IsLoopChartAtTop ω (σ.vertexJ (x.orbit j.castSucc.succ).1)
    (x.orbit j.castSucc.succ).2.val (x.cylinderMap j.castSucc) ρ ψ κ a₁ v₁
  /-- The data are chart data for the cylinder `j.succ` at its negative end. -/
  isLoopChartAtBot : IsLoopChartAtBot ω (σ.vertexJ (x.orbit j.castSucc.succ).1)
    (x.orbit j.castSucc.succ).2.val (x.cylinderMap j.succ) ρ ψ κ a₂ v₂

/-- **A choice of chart data at a break**, for `F` a finite-dimensional complex inner product
space of the real dimension of `M`, from `exists_loopChart_cylinderMap_castSucc_atTop_succ_atBot`.
-/
noncomputable def breakChart (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (j : Fin x.domain.length) : x.BreakChart F j :=
  Classical.choice <| by
    obtain ⟨ρ, ψ, κ, a₁, v₁, a₂, v₂, h₁, h₂⟩ :=
      x.exists_loopChart_cylinderMap_castSucc_atTop_succ_atBot j hF
    exact ⟨⟨ρ, ψ, κ, a₁, v₁, a₂, v₂, h₁, h₂⟩⟩

namespace BreakChart

variable {x} {j : Fin x.domain.length} (b : x.BreakChart F j)

/-- **The preglued map on the neck of a break**, with gluing parameter `R`: the two cylinders of
the break, read in the charts `κ` as `v₁` and `v₂`, are preglued around the orbit, which is `0` in
the charts, by `TauCeti.Floer.preglue`, and the result is read back through `κ`:
`(s, t) ↦ κ (t, preglue 0 v₁ v₂ R (s, t))`. -/
noncomputable def neckMap (R : ℝ) (z : ℝ × ℝ) : M :=
  b.κ (z.2, Floer.preglue 0 b.v₁ b.v₂ R z)

theorem neckMap_def (R : ℝ) (z : ℝ × ℝ) :
    b.neckMap R z = b.κ (z.2, Floer.preglue 0 b.v₁ b.v₂ R z) :=
  (rfl)

/-- **The neck map on the side of the cylinder `j.castSucc`.** For `s ≤ -1` with `a₁ < s + R`,
the neck map at `(s, t)` is the cylinder `j.castSucc` at `(s + R, t)`. -/
theorem neckMap_of_le_neg_one {R s : ℝ} (hs : s ≤ -1) (ha : b.a₁ < s + R) (t : ℝ) :
    b.neckMap R (s, t) = x.cylinderMap j.castSucc (s + R, t) := by
  rw [neckMap_def, Floer.preglue_of_le_neg_one hs, Prod.mk_add_mk, add_zero,
    b.isLoopChartAtTop.apply_eq _ ha]

/-- **The neck map on the side of the cylinder `j.succ`.** For `1 ≤ s` with `s - R < a₂`, the
neck map at `(s, t)` is the cylinder `j.succ` at `(s - R, t)`. -/
theorem neckMap_of_one_le {R s : ℝ} (hs : 1 ≤ s) (ha : s - R < b.a₂) (t : ℝ) :
    b.neckMap R (s, t) = x.cylinderMap j.succ (s - R, t) := by
  rw [neckMap_def, Floer.preglue_of_one_le hs, Prod.mk_sub_mk, sub_zero,
    b.isLoopChartAtBot.apply_eq _ ha]

/-- **The neck map has period one in `t`.** -/
theorem neckMap_add_one (R s t : ℝ) : b.neckMap R (s, t + 1) = b.neckMap R (s, t) := by
  have hp : Floer.preglue 0 b.v₁ b.v₂ R (s, t + 1) = Floer.preglue 0 b.v₁ b.v₂ R (s, t) :=
    Floer.periodic_preglue (fun _ ↦ by simp only [Pi.zero_apply])
      b.isLoopChartAtTop.periodic_snd b.isLoopChartAtBot.periodic_snd s t
  rw [neckMap_def, neckMap_def, hp]
  exact b.isLoopChartAtTop.periodic t _

/-- **The preglued map stays in the ball of the charts.** For `R` large, at every point `(s, t)`
of the neck `a₁ - R < s < a₂ + R` the preglued map of the break in the charts has norm less than
`ρ`. -/
theorem eventually_norm_preglue_lt :
    ∀ᶠ R in atTop, ∀ s ∈ Ioo (b.a₁ - R) (b.a₂ + R), ∀ t,
      ‖Floer.preglue 0 b.v₁ b.v₂ R (s, t)‖ < b.ρ := by
  have hρ : 0 < b.ρ / 2 := half_pos b.isLoopChartAtTop.pos
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (b.isLoopChartAtTop.eventually_norm_lt _ hρ)
  obtain ⟨S₂, hS₂⟩ := eventually_atBot.1 (b.isLoopChartAtBot.eventually_norm_lt _ hρ)
  filter_upwards [eventually_ge_atTop (S₁ + 1), eventually_ge_atTop (1 - S₂)]
    with R hR₁ hR₂ s hs t
  rcases le_or_gt s (-1) with hs₁ | hs₁
  · rw [Floer.preglue_of_le_neg_one hs₁, Prod.mk_add_mk, add_zero]
    exact b.isLoopChartAtTop.norm_lt _ (by linarith [hs.1]) t
  rcases le_or_gt 1 s with hs₂ | hs₂
  · rw [Floer.preglue_of_one_le hs₂, Prod.mk_sub_mk, sub_zero]
    exact b.isLoopChartAtBot.norm_lt _ (by linarith [hs.2]) t
  have h := Floer.norm_preglue_sub_le (x := (0 : ℝ → F)) (u := b.v₁) (v := b.v₂) (R := R)
    (z := (s, t))
  simp only [Pi.zero_apply, sub_zero, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero] at h
  linarith [hS₁ (s + R) (by linarith) t, hS₂ (s - R) (by linarith) t]

/-- **The neck map is in the image of the charts.** For `R` large, at every point `(s, t)` of the
neck `a₁ - R < s < a₂ + R`, the neck map is the image under the chart `κ t` of a point of the
ball of radius `ρ`, so that it can be read back in `F`. -/
theorem eventually_neckMap_mem_image :
    ∀ᶠ R in atTop, ∀ s ∈ Ioo (b.a₁ - R) (b.a₂ + R), ∀ t,
      b.neckMap R (s, t) ∈ (fun y ↦ b.κ (t, y)) '' Metric.ball 0 b.ρ := by
  filter_upwards [b.eventually_norm_preglue_lt] with R hR s hs t
  exact ⟨_, mem_ball_zero_iff.2 (hR s hs t), (b.neckMap_def R (s, t)).symm⟩

/-- **The preglued map of the break is smooth on the neck.** If `a₁ + 1 < R` and `1 - a₂ < R`,
the preglued map in the charts is smooth on the neck `a₁ - R < s < a₂ + R`. -/
theorem contDiffOn_preglue {R : ℝ} (hR₁ : b.a₁ + 1 < R) (hR₂ : 1 - b.a₂ < R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Floer.preglue 0 b.v₁ b.v₂ R) (Ioo (b.a₁ - R) (b.a₂ + R) ×ˢ univ) := by
  have hv₁ : ∀ z : ℝ × ℝ, b.a₁ < z.1 → ContDiffAt ℝ (⊤ : ℕ∞) b.v₁ z := fun z hz ↦
    b.isLoopChartAtTop.contDiffOn.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)
  have hv₂ : ∀ z : ℝ × ℝ, z.1 < b.a₂ → ContDiffAt ℝ (⊤ : ℕ∞) b.v₂ z := fun z hz ↦
    b.isLoopChartAtBot.contDiffOn.contDiffAt
      ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)
  intro z hz
  obtain ⟨⟨hz₁, hz₂⟩, -⟩ := hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge z.1 (-1) with hs₁ | hs₁
  · exact ((hv₁ _ (by simp; linarith)).comp z (contDiffAt_id.add contDiffAt_const))
      |>.congr_of_eventuallyEq (Floer.preglue_eventuallyEq_of_lt_neg_one hs₁)
  rcases lt_or_ge 1 z.1 with hs₂ | hs₂
  · exact ((hv₂ _ (by simp; linarith)).comp z (contDiffAt_id.sub contDiffAt_const))
      |>.congr_of_eventuallyEq (Floer.preglue_eventuallyEq_of_one_lt hs₂)
  exact Floer.contDiffAt_preglue contDiff_zero_fun.contDiffAt
    (hv₁ _ (by simp; linarith [hs₁, hR₁])) (hv₂ _ (by simp; linarith [hs₂, hR₂]))

/-- **The neck map is smooth.** For `R` large, the neck map is smooth on the neck
`a₁ - R < s < a₂ + R`. -/
theorem eventually_contMDiffOn_neckMap :
    ∀ᶠ R in atTop,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (b.neckMap R) (Ioo (b.a₁ - R) (b.a₂ + R) ×ˢ univ) := by
  filter_upwards [b.eventually_norm_preglue_lt, eventually_gt_atTop (b.a₁ + 1),
    eventually_gt_atTop (1 - b.a₂)] with R hR hR₁ hR₂
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ, F)) (⊤ : ℕ∞)
      (fun z : ℝ × ℝ ↦ (z.2, Floer.preglue 0 b.v₁ b.v₂ R z))
      (Ioo (b.a₁ - R) (b.a₂ + R) ×ˢ univ) :=
    contDiff_snd.contMDiff.contMDiffOn.prodMk (b.contDiffOn_preglue hR₁ hR₂).contMDiffOn
  exact b.isLoopChartAtTop.contMDiffOn.comp hg fun z hz ↦
    ⟨trivial, mem_ball_zero_iff.2 (hR z.1 hz.1 z.2)⟩

end BreakChart

end SymplecticGeometry.Floer.ThickenedTrajectory

end
