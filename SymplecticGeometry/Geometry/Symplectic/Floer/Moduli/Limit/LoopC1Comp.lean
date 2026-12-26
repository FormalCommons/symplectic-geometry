/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp

/-!
# `C¹` convergence of the cylinder `K (t, v (s, t))` to the loop `K (t, 0)`

Let `K : ℝ × F → N` be a `C¹` map into a manifold on `univ ×ˢ ball 0 ρ`, and `v : ℝ × ℝ → F` a
cylinder whose values and first derivatives tend to `0` uniformly in `t` as `s` runs along a
filter `l`. Then the cylinder `(s, t) ↦ K (t, v (s, t))` converges in `C¹` to the loop
`t ↦ K (t, 0)` along `l`, in the extended charts of `N` at the points of the loop
(`SymplecticGeometry.Floer.tendstoLoopC1_comp_of_forall_eventually_norm_add_norm_fderiv_lt`).
This is how a convergence statement on a family of charts along a loop, such as the decay of a
Floer half-cylinder read in charts along a periodic orbit, is carried back to the manifold.

The proof reads `K` in the extended chart `φ` at `K (t₀, 0)`: `T = φ ∘ K` is `C¹` on an open set
containing `(t₀, 0)`. The cylinder read in that chart is `T ∘ w` for `w (s, t) = (t, v (s, t))`,
and the stationary cylinder `(s, t) ↦ φ (K (t, 0))` is `T ∘ w₀` for `w₀ (s, t) = (t, 0)`. By
Heine–Cantor (`IsCompact.uniformContinuousAt_of_continuousAt`), `T` and its derivative vary
little between `(t, 0)` and `(t, y)`, uniformly for `t` in a compact interval about `t₀`, once
`y` is small, and the chain rule for two composites with the same outer map
(`SymplecticGeometry.norm_fderiv_comp_sub_fderiv_comp_le`) bounds the difference of the
derivatives of `T ∘ w` and `T ∘ w₀` by that oscillation plus `‖DT‖ ‖Dv‖`; this pointwise bound,
for any map `φ` in place of the chart, is
`SymplecticGeometry.Floer.loopC1Dist_le_norm_sub_add_norm_fderiv_sub_mul_add`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2.
-/

public section

open Set Filter Metric
open scoped Manifold Topology

namespace SymplecticGeometry.Floer

variable {F E' H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- **The `C¹` distance of `K (t, v (s, t))` to `K (t, 0)`, by the chain rule.** Let
`T = φ ∘ K` be differentiable at `(t, 0)` and `(t, v (s, t))`, and `v` at `(s, t)`. Then the
`C¹` distance through `φ` at `(s, t)` between the cylinder `(s, t) ↦ K (t, v (s, t))` and the loop
`t ↦ K (t, 0)` is at most
`‖T (t, v (s, t)) - T (t, 0)‖ + ‖DT (t, v (s, t)) - DT (t, 0)‖ max 1 ‖Dv (s, t)‖ +
‖DT (t, 0)‖ ‖Dv (s, t)‖`. -/
theorem loopC1Dist_le_norm_sub_add_norm_fderiv_sub_mul_add {M V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {φ : M → V} {K : ℝ × F → M} {v : ℝ × ℝ → F} {s t : ℝ}
    (h₀ : DifferentiableAt ℝ (φ ∘ K) (t, 0)) (h₁ : DifferentiableAt ℝ (φ ∘ K) (t, v (s, t)))
    (hv : DifferentiableAt ℝ v (s, t)) :
    loopC1Dist φ (fun z ↦ K (z.2, v z)) (fun t ↦ K (t, 0)) s t ≤
      ‖φ (K (t, v (s, t))) - φ (K (t, 0))‖ +
        ‖fderiv ℝ (φ ∘ K) (t, v (s, t)) - fderiv ℝ (φ ∘ K) (t, 0)‖ *
          max 1 ‖fderiv ℝ v (s, t)‖ +
        ‖fderiv ℝ (φ ∘ K) (t, 0)‖ * ‖fderiv ℝ v (s, t)‖ := by
  -- the cylinder read through `φ` is `(φ ∘ K) ∘ w`, the stationary one `(φ ∘ K) ∘ w₀`
  set w : ℝ × ℝ → ℝ × F := fun z ↦ (z.2, v z)
  set w₀ : ℝ × ℝ → ℝ × F := fun z ↦ (z.2, 0)
  set L := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hw : HasFDerivAt w (L.prod (fderiv ℝ v (s, t))) (s, t) :=
    hasFDerivAt_snd.prodMk hv.hasFDerivAt
  have hw₀ : HasFDerivAt w₀ (L.prod 0) (s, t) := hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _)
  have hcomp := norm_fderiv_comp_sub_fderiv_comp_le (x := (s, t)) h₀ h₁ hw₀.differentiableAt
    hw.differentiableAt
  rw [hw.fderiv, hw₀.fderiv] at hcomp
  have hn₁ : ‖L.prod (fderiv ℝ v (s, t))‖ ≤ max 1 ‖fderiv ℝ v (s, t)‖ := by
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) le_rfl
  have hn₂ : ‖L.prod (fderiv ℝ v (s, t)) - L.prod 0‖ ≤ ‖fderiv ℝ v (s, t)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    simpa [Prod.norm_def] using (fderiv ℝ v (s, t)).le_opNorm z
  -- the derivative of the stationary cylinder
  have hx : DifferentiableAt ℝ (φ ∘ fun t' ↦ K (t', 0)) t :=
    h₀.comp (g := φ ∘ K) (f := fun t' : ℝ ↦ ((t', 0) : ℝ × F)) t
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hdw₀ : fderiv ℝ ((φ ∘ K) ∘ w₀) (s, t) = L.smulRight (deriv (φ ∘ fun t' ↦ K (t', 0)) t) :=
    (hx.hasDerivAt.hasFDerivAt_comp_snd (z := (s, t))).fderiv
  have hu : φ ∘ (fun z : ℝ × ℝ ↦ K (z.2, v z)) = (φ ∘ K) ∘ w := rfl
  rw [loopC1Dist_def, hu, ← hdw₀]
  grw [hcomp, hn₁, hn₂]
  -- `w (s, t) = (t, v (s, t))` and `w₀ (s, t) = (t, 0)` by definition
  exact (add_assoc _ _ _).symm.le

/-- **`C¹` convergence of `K (t, v (s, t))` to the loop `K (t, 0)`.** Let `K : ℝ × F → N` be a
`C¹` map into a manifold on `univ ×ˢ ball 0 ρ`, with `ρ > 0`, and `v : ℝ × ℝ → F` such that, for
every `ε > 0`, eventually along the filter `l`, for every `t`, `v` is differentiable at `(s, t)`
and `‖v (s, t)‖ + ‖Dv (s, t)‖ < ε`. Then the cylinder `(s, t) ↦ K (t, v (s, t))` converges in `C¹`
to the loop `t ↦ K (t, 0)` along `l`, in the extended charts at the points of the loop. -/
theorem tendstoLoopC1_comp_of_forall_eventually_norm_add_norm_fderiv_lt [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    {K : ℝ × F → N} {ρ : ℝ} (hρ : 0 < ρ)
    (hK : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I' 1 K (univ ×ˢ ball 0 ρ)) {l : Filter ℝ}
    {v : ℝ × ℝ → F} (hv : ∀ ε > 0, ∀ᶠ s in l, ∀ t, DifferentiableAt ℝ v (s, t) ∧
      ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ < ε) :
    TendstoLoopC1 I' (fun z ↦ K (z.2, v z)) (fun t ↦ K (t, 0)) l := by
  refine tendstoLoopC1_iff.2 fun t₀ ↦ ?_
  set φ := extChartAt I' (K (t₀, 0))
  -- `φ ∘ K` is `C¹` on an open set `U` containing `(t₀, 0)`
  set U := univ ×ˢ ball (0 : F) ρ ∩ K ⁻¹' φ.source
  have hUo : IsOpen U := hK.continuousOn.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball)
    (isOpen_extChartAt_source _)
  have hT (p : ℝ × F) (hp : p ∈ U) : ContDiffAt ℝ 1 (φ ∘ K) p := by
    have hKp := (hK p hp.1).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hp.1)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hKp
    exact hKp.contDiffAt_extChartAt_comp hp.2
  have h0U : ((t₀, 0) : ℝ × F) ∈ U := ⟨⟨trivial, mem_ball_self hρ⟩, mem_extChartAt_source _⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ h0U
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ, 0 < δ ∧ δ < r := ⟨r / 2, half_pos hr, half_lt_self hr⟩
  have hmem {t : ℝ} {y : F} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) (hy : ‖y‖ < r) :
      ((t, y) : ℝ × F) ∈ U := by
    refine hrU ?_
    rw [← ball_prod_same, mem_prod, Real.ball_eq_Ioo]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simpa using hy⟩
  -- the compact set `S = [t₀ - δ, t₀ + δ] × {0}` lies in `U`
  set S := Icc (t₀ - δ) (t₀ + δ) ×ˢ ({0} : Set F)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_singleton
  have hSU (p : ℝ × F) (hp : p ∈ S) : p ∈ U := by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨hp₁, hp₂ : p₂ = 0⟩ := hp
    subst hp₂
    exact hmem hp₁ (by simpa using hr)
  have hDT (p : ℝ × F) (hp : p ∈ S) : ContinuousAt (fderiv ℝ (φ ∘ K)) p :=
    ((hT p (hSU p hp)).fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn fun p hp ↦ (hDT p hp).continuousWithinAt
  refine ⟨δ, hδ, ?_, ?_⟩
  · filter_upwards [hv r hr] with s hs t ht
    exact (hmem ht (by linarith [(hs t).2, norm_nonneg (fderiv ℝ v (s, t))])).2
  simp only [Metric.tendstoUniformlyOn_iff, Pi.zero_apply, dist_zero_left,
    Real.norm_of_nonneg (loopC1Dist_nonneg _ _)]
  intro ε hε
  -- by Heine–Cantor, `φ ∘ K` and its derivative vary by less than `ε / 3` within `η` of `S`
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨η₀, hη₀, hη₀T⟩ := Metric.mem_uniformity_dist.1
    (hS.uniformContinuousAt_of_continuousAt _ (fun p hp ↦ (hT p (hSU p hp)).continuousAt)
      (Metric.dist_mem_uniformity hε₃))
  obtain ⟨η₁, hη₁, hη₁T⟩ := Metric.mem_uniformity_dist.1
    (hS.uniformContinuousAt_of_continuousAt _ hDT (Metric.dist_mem_uniformity hε₃))
  set B' := max B 0 + 1
  have hB' : 0 < B' := by positivity
  filter_upwards [hv _ (lt_min (lt_min hr one_pos) (lt_min (lt_min hη₀ hη₁) (div_pos hε₃ hB')))]
    with s hs t ht
  obtain ⟨hvd, hvs⟩ := hs t
  have hv₀ := norm_nonneg (v (s, t))
  have hv₁ := norm_nonneg (fderiv ℝ v (s, t))
  simp only [lt_min_iff] at hvs
  obtain ⟨⟨hs₁, hs₂⟩, ⟨hs₃, hs₄⟩, hs₅⟩ := hvs
  have hvr : ‖v (s, t)‖ < r := by linarith
  have hDv : max 1 ‖fderiv ℝ v (s, t)‖ = 1 := max_eq_left (by linarith)
  have hDvB : B' * ‖fderiv ℝ v (s, t)‖ < ε / 3 := by
    rw [← lt_div_iff₀' hB']
    linarith
  -- `φ ∘ K` and its derivative at `(t, v (s, t))` are close to their values at `(t, 0) ∈ S`
  have h0S : ((t, 0) : ℝ × F) ∈ S := ⟨ht, rfl⟩
  have hdist : dist ((t, 0) : ℝ × F) (t, v (s, t)) < min η₀ η₁ := by
    rw [Prod.dist_eq, dist_self, dist_zero_left, max_eq_right hv₀, lt_min_iff]
    constructor <;> linarith
  have hval : ‖φ (K (t, v (s, t))) - φ (K (t, 0))‖ < ε / 3 := by
    rw [← dist_eq_norm, dist_comm]
    exact hη₀T (hdist.trans_le (min_le_left _ _)) h0S
  have hdiff : ‖fderiv ℝ (φ ∘ K) (t, v (s, t)) - fderiv ℝ (φ ∘ K) (t, 0)‖ < ε / 3 := by
    rw [← dist_eq_norm, dist_comm]
    exact hη₁T (hdist.trans_le (min_le_right _ _)) h0S
  have hB0 : ‖fderiv ℝ (φ ∘ K) (t, 0)‖ ≤ B' :=
    (hB _ h0S).trans (by linarith [le_max_left B 0])
  have h := loopC1Dist_le_norm_sub_add_norm_fderiv_sub_mul_add
    ((hT _ (hSU _ h0S)).differentiableAt one_ne_zero)
    ((hT _ (hmem ht hvr)).differentiableAt one_ne_zero) hvd
  rw [hDv, mul_one] at h
  have := mul_le_mul_of_nonneg_right hB0 hv₁
  linarith

end SymplecticGeometry.Floer

end
