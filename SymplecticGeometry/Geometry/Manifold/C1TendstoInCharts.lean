/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# `C¹` convergence read in a chart and through a partial diffeomorphism

Let `u v : X → M` be maps from a normed space into a manifold without boundary, `L` a filter on
`X`, and `m` a point of `M`. Suppose that, along `L`, the values `u p` lie in the source of the
chart `φ = extChartAt I m`, `v p → m`, and `u` converges to `v` in `C¹` read in `φ`:
`‖φ (u p) - φ (v p)‖ + ‖d(φ ∘ u)(p) - d(φ ∘ v)(p)‖ → 0`, while `d(φ ∘ v)(p)` converges. Then the
same convergence holds when read through any `C¹` partial diffeomorphism `Φ` from `M` to a normed
space whose source contains `m`: near `m`, `Φ = (Φ ∘ φ.symm) ∘ φ`, the transition map
`Φ ∘ φ.symm` is `C¹` near `φ m`, and the chain rule and the continuity of its derivative carry the
convergence over.

## Main results

* `PartialDiffeomorph.eventually_mem_source_and_tendsto_of_extChartAt`: the statement above.
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] {n : WithTop ℕ∞}

/-- **`C¹` convergence carries over from a chart to a partial diffeomorphism.** Let `u v : X → M`
be differentiable along a filter `L`, with `u p` in the source of `φ = extChartAt I m`,
`v p → m`, `d(φ ∘ v)(p) → A`, and
`‖φ (u p) - φ (v p)‖ + ‖d(φ ∘ u)(p) - d(φ ∘ v)(p)‖ → 0` along `L`. If `Φ` is a `C¹` partial
diffeomorphism from `M` to a normed space whose source contains `m`, then eventually along `L`,
`u p` lies in the source of `Φ`, and
`‖Φ (u p) - Φ (v p)‖ + ‖d(Φ ∘ u)(p) - d(Φ ∘ v)(p)‖ → 0` along `L`. -/
theorem eventually_mem_source_and_tendsto_of_extChartAt (Φ : PartialDiffeomorph I 𝓘(𝕜, V) M V n)
    (hn : 1 ≤ n) {m : M} (hm : m ∈ Φ.source) {L : Filter X} {u v : X → M} {A : X →L[𝕜] E}
    (hu : ∀ᶠ p in L, MDifferentiableAt 𝓘(𝕜, X) I u p)
    (hv : ∀ᶠ p in L, MDifferentiableAt 𝓘(𝕜, X) I v p)
    (hsrc : ∀ᶠ p in L, u p ∈ (extChartAt I m).source) (hvm : Tendsto v L (𝓝 m))
    (hvA : Tendsto (fun p ↦ fderiv 𝕜 (extChartAt I m ∘ v) p) L (𝓝 A))
    (hconv : Tendsto (fun p ↦ ‖extChartAt I m (u p) - extChartAt I m (v p)‖ +
        ‖fderiv 𝕜 (extChartAt I m ∘ u) p - fderiv 𝕜 (extChartAt I m ∘ v) p‖) L (𝓝 0)) :
    (∀ᶠ p in L, u p ∈ Φ.source) ∧
      Tendsto (fun p ↦ ‖Φ (u p) - Φ (v p)‖ + ‖fderiv 𝕜 (Φ ∘ u) p - fderiv 𝕜 (Φ ∘ v) p‖) L
        (𝓝 0) := by
  set e := extChartAt I m
  -- The transition map `g = Φ ∘ φ.symm` is `C¹` on the open set `D`.
  set g : E → V := Φ ∘ e.symm
  set D := e.target ∩ e.symm ⁻¹' Φ.source
  have hD : IsOpen D := (continuousOn_extChartAt_symm m).isOpen_inter_preimage
    (isOpen_extChartAt_target m) Φ.open_source
  have hg : ContDiffOn 𝕜 1 g D := Φ.contDiffOn_comp_of_contMDiffOn hn
    ((contMDiffOn_extChartAt_symm (n := 1) m).mono inter_subset_left) fun _ hp ↦ hp.2
  have hgd {q : E} (hq : q ∈ D) : DifferentiableAt 𝕜 g q :=
    (hg.differentiableOn one_ne_zero q hq).differentiableAt (hD.mem_nhds hq)
  have hq₀ : e m ∈ D := ⟨mem_extChartAt_target m, by
    rw [mem_preimage, extChartAt_to_inv]; exact hm⟩
  have hgc : ContinuousAt g (e m) := (hgd hq₀).continuousAt
  have hgc' : ContinuousAt (fderiv 𝕜 g) (e m) :=
    (hg.continuousOn_fderiv_of_isOpen hD le_rfl).continuousAt (hD.mem_nhds hq₀)
  -- The values and derivatives of `φ ∘ u` converge to the same limits as those of `φ ∘ v`.
  have hq : Tendsto (fun p ↦ e (v p)) L (𝓝 (e m)) :=
    (continuousAt_extChartAt m).tendsto.comp hvm
  have h₁ : Tendsto (fun p ↦ e (u p) - e (v p)) L (𝓝 0) :=
    squeeze_zero_norm (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) hconv
  have h₂ : Tendsto (fun p ↦ fderiv 𝕜 (e ∘ u) p - fderiv 𝕜 (e ∘ v) p) L (𝓝 0) :=
    squeeze_zero_norm (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) hconv
  have hP : Tendsto (fun p ↦ e (u p)) L (𝓝 (e m)) := by simpa using h₁.add hq
  have hA : Tendsto (fun p ↦ fderiv 𝕜 (e ∘ u) p) L (𝓝 A) := by simpa using h₂.add hvA
  have hPD : ∀ᶠ p in L, e (u p) ∈ D := hP (hD.mem_nhds hq₀)
  have hvD : ∀ᶠ p in L, v p ∈ e.source ∧ e (v p) ∈ D :=
    (hvm.eventually_mem (extChartAt_source_mem_nhds m)).and (hq (hD.mem_nhds hq₀))
  have hsrcΦ : ∀ᶠ p in L, u p ∈ Φ.source := by
    filter_upwards [hsrc, hPD] with p hp hpD
    simpa only [mem_preimage, e.left_inv hp] using hpD.2
  refine ⟨hsrcΦ, ?_⟩
  -- Far out, the quantity for `Φ` is that for `φ` pushed forward by `g`, by the chain rule.
  have hlim : Tendsto (fun p ↦ ‖g (e (u p)) - g (e (v p))‖ +
      ‖fderiv 𝕜 g (e (u p)) ∘L fderiv 𝕜 (e ∘ u) p - fderiv 𝕜 g (e (v p)) ∘L fderiv 𝕜 (e ∘ v) p‖)
      L (𝓝 0) := by
    have hcomp := (continuous_fst.clm_comp continuous_snd :
      Continuous fun q : (E →L[𝕜] V) × (X →L[𝕜] E) ↦ q.1 ∘L q.2).tendsto (fderiv 𝕜 g (e m), A)
    simpa using ((hgc.tendsto.comp hP).sub (hgc.tendsto.comp hq)).norm.add
      ((hcomp.comp ((hgc'.tendsto.comp hP).prodMk_nhds hA)).sub
        (hcomp.comp ((hgc'.tendsto.comp hq).prodMk_nhds hvA))).norm
  refine hlim.congr' ?_
  -- At a point where `w ∈ {u, v}` is differentiable with `w p` in the chart source,
  -- `Φ ∘ w = g ∘ (φ ∘ w)` near `p`.
  have hchain {w : X → M} {p : X} (hw : MDifferentiableAt 𝓘(𝕜, X) I w p) (hp : w p ∈ e.source)
      (hpD : e (w p) ∈ D) :
      fderiv 𝕜 (Φ ∘ w) p = fderiv 𝕜 g (e (w p)) ∘L fderiv 𝕜 (e ∘ w) p := by
    have hgw : Φ ∘ w =ᶠ[𝓝 p] g ∘ (e ∘ w) := eventually_of_mem
      (hw.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source m).mem_nhds hp))
      fun z hz ↦ by simp only [g, Function.comp_apply, e.left_inv hz]
    have hdw : DifferentiableAt 𝕜 (e ∘ w) p := mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp p hw)
    rw [hgw.fderiv_eq, fderiv_comp p (hgd hpD) hdw, Function.comp_apply]
  filter_upwards [hu, hv, hsrc, hPD, hvD] with p hup hvp hp hpD ⟨hvs, hvpD⟩
  rw [hchain hup hp hpD, hchain hvp hvs hvpD]
  simp only [g, Function.comp_apply, e.left_inv hp, e.left_inv hvs]

end PartialDiffeomorph

end
