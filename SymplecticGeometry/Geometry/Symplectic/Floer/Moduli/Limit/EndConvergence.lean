/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Rotation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndGradient

/-!
# `C¹` convergence in local charts at the ends of a finite-energy Floer half-cylinder

Let `u` be a smooth solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on a
half-cylinder, with Tau Ceti's sign `ι(X_{H_t}) ω = dH_t`, whose loops `u (s, ·)` converge to a loop
`x` as `s` runs to the end, in the sense that `u (s, t') → x t` as `s` runs to the end and
`t' → t`. Fix `t₀` and the chart `e = extChartAt I (x t₀)`. This file shows that, for `t` close to
`t₀`, the points `u (s, t)` eventually lie in the source of `e`, and
`‖e (u (s, t)) - e (x t)‖ + ‖d(e ∘ u)(s, t) - dt ⊗ (e ∘ x)'(t)‖ → 0` uniformly in `t`: the loops
converge to `x` in `C¹` in the chart, and the limit is the stationary cylinder `(s, t) ↦ x t`.

* `SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer`: the statement
  along any countably generated filter `l` on `s` that is invariant under translations, such as
  `atTop` and `atBot`, given a bound on the derivative of `e ∘ u` on the boxes
  `(s - r, s + r) × (t₀ - r, t₀ + r)` for `s` far out along `l`.
* `SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop`
  and `..._atBot`: the statement at the two ends of a finite-energy Floer half-cylinder in a closed
  manifold, under the hypotheses of
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`, where the
  bound on the derivative is that of `SymplecticGeometry.Floer.Moduli.Limit.EndGradient`.

The proof goes through sequences. For `sₙ` tending to the end, the translates
`(s, t) ↦ e (u (s + sₙ, t))` on a box around `(0, t₀)` solve the Floer equation read in the chart,
have bounded derivatives, and converge pointwise to the stationary cylinder `(s, t) ↦ e (x t)`. By
Tau Ceti's `C¹` convergence theorem for solutions of the coordinate Floer equation,
`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub`, their derivatives
converge locally uniformly to that of the limit; the values then converge uniformly as well
(Mathlib's `uniformCauchySeqOn_ball_of_fderiv`). Convergence along every sequence gives
convergence along the filter. Nondegeneracy of `x` is not used, nor is `x` assumed to be an orbit:
the limit of the derivatives is computed from the limit itself.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (convergence away from the bubbling points)
-/

public section

open Filter Function Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {e : M → F}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {a : ℝ}
  {x : ℝ → M} {t₀ : ℝ}

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- If `u (s, t') → x t` as `s` tends along `l` and `t' → t`, for every `t`, then `x t` lies in
the source of the chart `extChartAt I (x t₀)` for `t` close to `t₀`. -/
private theorem eventually_mem_extChartAt_source [T2Space M] {l : Filter ℝ} [l.NeBot]
    (hlim : ∀ t, Tendsto u (l ×ˢ 𝓝 t) (𝓝 (x t))) :
    ∀ᶠ t in 𝓝 t₀, x t ∈ (extChartAt I (x t₀)).source := by
  set e := extChartAt I (x t₀)
  -- A compact, hence closed, neighbourhood `K` of `x t₀` inside the chart source.
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, closedBall (e (x t₀)) ε ⊆ e.target :=
    nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (x t₀))
  set K := e.symm '' closedBall (e (x t₀)) ε
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm (x t₀)).mono hεK)).isClosed
  have hKs : K ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hεK hy)
  have hV : e.source ∩ e ⁻¹' closedBall (e (x t₀)) ε ⊆ K := fun y hy ↦
    ⟨e y, hy.2, e.left_inv hy.1⟩
  have hKn : K ∈ 𝓝 (x t₀) := mem_of_superset (inter_mem (extChartAt_source_mem_nhds (x t₀))
    ((continuousAt_extChartAt (x t₀)).preimage_mem_nhds (closedBall_mem_nhds _ hε))) hV
  obtain ⟨S₁, hS₁, S₂, hS₂, hsub⟩ := mem_prod_iff.1 (hlim t₀ hKn)
  filter_upwards [hS₂] with t ht
  refine hKs (hKc.mem_of_tendsto ((hlim t).comp (tendsto_id.prodMk tendsto_const_nhds)) ?_)
  filter_upwards [hS₁] with s hs
  exact hsub (mk_mem_prod hs ht)

/-- The sequence step: for a sequence of translations `σ n`, the translates
`z ↦ extChartAt I (x t₀) (u (z + (σ n, 0)))` on the box `ball (0, t₀) r` converge in `C¹` to the
stationary cylinder of `x`, uniformly on `[t₀ - r / 4, t₀ + r / 4]` at `s = 0`. -/
private theorem tendstoUniformlyOn_seq_of_floer
    (hJ : ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I (x t₀) fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I (x t₀)).target))
    (hX : ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt (x t₀) fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I (x t₀)).target))
    {U : Set (ℝ × ℝ)} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    {r B : ℝ} (hr : 0 < r) {σ : ℕ → ℝ}
    (hbox : ∀ n, ∀ z ∈ ball ((0 : ℝ), t₀) r, z + (σ n, 0) ∈ U ∧
      u (z + (σ n, 0)) ∈ (extChartAt I (x t₀)).source ∧
      ‖fderiv ℝ (extChartAt I (x t₀) ∘ u) (z + (σ n, 0))‖ ≤ B)
    (hx : ∀ z ∈ ball ((0 : ℝ), t₀) r, x z.2 ∈ (extChartAt I (x t₀)).source)
    (hlim : ∀ z ∈ ball ((0 : ℝ), t₀) r, Tendsto (fun n ↦ u (z + (σ n, 0))) atTop (𝓝 (x z.2))) :
    TendstoUniformlyOn (fun n t ↦ extChartAt I (x t₀) (u (σ n, t))) (extChartAt I (x t₀) ∘ x)
        atTop (Icc (t₀ - r / 4) (t₀ + r / 4)) ∧
      TendstoUniformlyOn (fun n t ↦ fderiv ℝ (extChartAt I (x t₀) ∘ u) (σ n, t))
        (fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I (x t₀) ∘ x) t))
        atTop (Icc (t₀ - r / 4) (t₀ + r / 4)) := by
  set e := extChartAt I (x t₀)
  set Ω := ball ((0 : ℝ), t₀) r
  set w : ℕ → ℝ × ℝ → M := fun n z ↦ u (z + (σ n, 0))
  set v : ℝ × ℝ → E := fun z ↦ e (x z.2)
  -- The translates are smooth Floer solutions on `Ω` with values in the chart source.
  have hw (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (w n) Ω :=
    hu.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz ↦ (hbox n z hz).1
  have hwfl (n : ℕ) : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (w n z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (w n) z).toLinearMap := by
    intro z hz
    have h := ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right (z := z) (c := (σ n, 0)) rfl
      (by simp) (hfl _ (hbox n z hz).1)
    have h2 : (z + (σ n, (0 : ℝ))).2 = z.2 := by simp
    rwa [h2] at h
  have hchart (n : ℕ) := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub isOpen_ball
    (hw n) (by simp) (fun z hz ↦ (hbox n z hz).2.1) (hwfl n)
  have hfd (n : ℕ) (z : ℝ × ℝ) :
      fderiv ℝ (e ∘ w n) z = fderiv ℝ (e ∘ u) (z + (σ n, 0)) :=
    fderiv_comp_add_right (f := e ∘ u) (σ n, (0 : ℝ))
  -- Tau Ceti's `C¹` convergence theorem in the chart.
  obtain ⟨hv, hconv, -⟩ := Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub
    (W := univ ×ˢ e.target) (u := fun n ↦ e ∘ w n) (v := v)
    (isOpen_univ.prod (isOpen_extChartAt_target (x t₀))) hJ
    (SmoothTwoForm.contDiffOn_hamiltonianOneFormInChartAt
      (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero _) hX)
    isOpen_ball (fun z hz ↦ ⟨mem_univ _, e.map_source (hx z hz)⟩) (fun n ↦ (hchart n).1)
    (fun n z hz ↦ Floer.almostComplexInChartAt_apply_apply (e.map_source (hbox n z hz).2.1) z)
    (fun n ↦ (hchart n).2)
    (fun C _ hC ↦ ⟨B, fun n z hz ↦ (hfd n z).symm ▸ (hbox n z (hC hz)).2.2⟩)
    (fun z hz ↦ ((continuousAt_extChartAt' (hx z hz)).tendsto.comp (hlim z hz)))
  -- Uniform convergence of the derivatives on a compact ball, and then of the values.
  have hK : TendstoUniformlyOn (fun n ↦ fderiv ℝ (e ∘ w n)) (fderiv ℝ v) atTop
      (closedBall ((0 : ℝ), t₀) (r / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _
      (closedBall_subset_ball (half_lt_self hr)) (isCompact_closedBall _ _)
  have hΩ2 : ball ((0 : ℝ), t₀) (r / 2) ⊆ Ω := ball_subset_ball (half_le_self hr.le)
  have hval : TendstoUniformlyOn (fun n ↦ e ∘ w n) v atTop (ball ((0 : ℝ), t₀) (r / 2)) :=
    (uniformCauchySeqOn_ball_of_fderiv (hK.mono ball_subset_closedBall).uniformCauchySeqOn
      (fun n y hy ↦ (((hchart n).1.differentiableOn (by simp) y (hΩ2 hy)).differentiableAt
        (isOpen_ball.mem_nhds (hΩ2 hy))).hasFDerivAt)
      ((((continuousAt_extChartAt' (hx _ (mem_ball_self hr))).tendsto.comp
        (hlim _ (mem_ball_self hr)))).cauchy_map)).tendstoUniformlyOn_of_tendsto
      fun y hy ↦ (continuousAt_extChartAt' (hx y (hΩ2 hy))).tendsto.comp (hlim y (hΩ2 hy))
  -- Restrict to the segment `s = 0`.
  set g : ℝ → ℝ × ℝ := fun t ↦ ((0 : ℝ), t)
  have hg : Icc (t₀ - r / 4) (t₀ + r / 4) ⊆ g ⁻¹' ball ((0 : ℝ), t₀) (r / 2) := by
    intro t ht
    simp only [g, mem_preimage, mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_lt (half_pos hr) ?_
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hgt (n : ℕ) (t : ℝ) : g t + (σ n, 0) = (σ n, t) := by simp [g]
  have hgΩ {t : ℝ} (ht : t ∈ Icc (t₀ - r / 4) (t₀ + r / 4)) : g t ∈ Ω := hΩ2 (hg ht)
  refine ⟨(hval.comp g).mono hg |>.congr (Eventually.of_forall fun n t _ ↦ ?_), ?_⟩
  · simp only [comp_apply, w, hgt]
  refine (((hK.mono ball_subset_closedBall).comp g).mono hg).congr
    (Eventually.of_forall fun n t _ ↦ ?_) |>.congr_right fun t ht ↦ ?_
  · simp only [comp_apply, hfd, hgt]
  -- The derivative of the stationary cylinder `v = (e ∘ x) ∘ snd`.
  have hvd : DifferentiableAt ℝ v (g t) :=
    (hv.differentiableOn (by simp) _ (hgΩ ht)).differentiableAt (isOpen_ball.mem_nhds (hgΩ ht))
  have hxd : DifferentiableAt ℝ (e ∘ x) t :=
    hvd.comp t ((differentiableAt_const _).prodMk differentiableAt_id)
  have hvx : v = (e ∘ x) ∘ Prod.snd := rfl
  simp only [comp_apply]
  rw [hvx, fderiv_comp _ hxd differentiableAt_snd, fderiv_snd]
  ext <;> simp [g]

/-- **`C¹` convergence in a local chart along a filter.** Let `u` be a smooth solution, on an open
set `U`, of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` (with Tau Ceti's sign,
`ι(X_{H_t}) ω = dH_t`), and let `J_t` and `X_{H_t}`, read in the chart `e = extChartAt I (x t₀)`,
be `C¹` on its target. Let `l` be a countably generated filter on `ℝ`, invariant under
translations, such as `atTop` or `atBot`. Suppose that `u (s, t') → x t` as `s` tends along `l`
and `t' → t`, for every `t`, and that for `s` far out along `l` the box
`(s - r, s + r) × (t₀ - r, t₀ + r)` lies in `U`, `u` maps it into the source of `e`, and the
derivative of `e ∘ u` is at most `B` on it. Then there is `ρ > 0` such that, for `s` far out along
`l` and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the source of `e`, and
`‖e (u (s, t)) - e (x t)‖ + ‖d(e ∘ u)(s, t) - dt ⊗ (e ∘ x)'(t)‖ → 0` along `l`, uniformly in
`t ∈ [t₀ - ρ, t₀ + ρ]`. -/
theorem exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer [T2Space M]
    (hJ : ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I (x t₀) fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I (x t₀)).target))
    (hX : ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt (x t₀) fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I (x t₀)).target))
    {U : Set (ℝ × ℝ)} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    {l : Filter ℝ} [l.IsCountablyGenerated] [l.NeBot] (hl : ∀ c, Tendsto (· + c) l l)
    {r B : ℝ} (hr : 0 < r)
    (hbox : ∀ᶠ s in l, ∀ z ∈ ball ((0 : ℝ), t₀) r, z + (s, 0) ∈ U ∧
      u (z + (s, 0)) ∈ (extChartAt I (x t₀)).source ∧
      ‖fderiv ℝ (extChartAt I (x t₀) ∘ u) (z + (s, 0))‖ ≤ B)
    (hlim : ∀ t, Tendsto u (l ×ˢ 𝓝 t) (𝓝 (x t))) :
    ∃ ρ > 0, (∀ᶠ s in l, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
      TendstoUniformlyOn (fun s t ↦ ‖extChartAt I (x t₀) (u (s, t)) - extChartAt I (x t₀) (x t)‖ +
        ‖fderiv ℝ (extChartAt I (x t₀) ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I (x t₀) ∘ x) t)‖)
        0 l (Icc (t₀ - ρ) (t₀ + ρ)) := by
  set e := extChartAt I (x t₀)
  -- Shrink the box so that `x t` lies in the chart source along it.
  obtain ⟨r₁, hr₁, hx₁⟩ := Metric.eventually_nhds_iff.1
    (eventually_mem_extChartAt_source (I := I) (t₀ := t₀) hlim)
  set r₂ := min r r₁
  have hr₂ : 0 < r₂ := lt_min hr hr₁
  have hball : ball ((0 : ℝ), t₀) r₂ ⊆ ball ((0 : ℝ), t₀) r := ball_subset_ball (min_le_left _ _)
  have hx : ∀ z ∈ ball ((0 : ℝ), t₀) r₂, x z.2 ∈ e.source := fun z hz ↦ by
    rw [mem_ball, Prod.dist_eq] at hz
    exact hx₁ ((le_max_right _ _).trans_lt hz |>.trans_le (min_le_right _ _))
  have hbox₂ : ∀ᶠ s in l, ∀ z ∈ ball ((0 : ℝ), t₀) r₂, z + (s, 0) ∈ U ∧ u (z + (s, 0)) ∈ e.source ∧
      ‖fderiv ℝ (e ∘ u) (z + (s, 0))‖ ≤ B :=
    hbox.mono fun s hs z hz ↦ hs z (hball hz)
  -- Convergence along every sequence tending along `l`.
  have hseq (σ : ℕ → ℝ) (hσ : Tendsto σ atTop l) :
      TendstoUniformlyOn (fun n t ↦ e (u (σ n, t))) (e ∘ x) atTop
          (Icc (t₀ - r₂ / 4) (t₀ + r₂ / 4)) ∧
        TendstoUniformlyOn (fun n t ↦ fderiv ℝ (e ∘ u) (σ n, t))
          (fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) t)) atTop
          (Icc (t₀ - r₂ / 4) (t₀ + r₂ / 4)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ.eventually hbox₂)
    -- Replace `σ n` by `σ (max n N)`, which agrees with it for `n ≥ N`.
    have hσN : Tendsto (fun n ↦ σ (max n N)) atTop l :=
      hσ.comp (tendsto_atTop_mono (fun n ↦ le_max_left n N) tendsto_id)
    obtain ⟨h₁, h₂⟩ := tendstoUniformlyOn_seq_of_floer (σ := fun n ↦ σ (max n N)) hJ hX hu hfl
      hr₂ (fun n ↦ hN _ (le_max_right n N)) hx fun z _ ↦ by
        have hz : Tendsto (fun n ↦ (σ (max n N) + z.1, z.2)) atTop (l ×ˢ 𝓝 z.2) :=
          ((hl z.1).comp hσN).prodMk tendsto_const_nhds
        refine ((hlim z.2).comp hz).congr fun n ↦ ?_
        simp only [comp_apply]
        congr 1
        ext <;> simp [add_comm]
    have hmax : ∀ᶠ n in atTop, σ (max n N) = σ n :=
      eventually_atTop.2 ⟨N, fun n hn ↦ by rw [max_eq_left hn]⟩
    exact ⟨h₁.congr (hmax.mono fun n hn t _ ↦ by simp only [hn]; rfl),
      h₂.congr (hmax.mono fun n hn t _ ↦ by simp only [hn]; rfl)⟩
  have hv := tendstoUniformlyOn_of_seq_tendstoUniformlyOn (F := fun s t ↦ e (u (s, t)))
    fun σ hσ ↦ (hseq σ hσ).1
  have hd := tendstoUniformlyOn_of_seq_tendstoUniformlyOn
    (F := fun s t ↦ fderiv ℝ (e ∘ u) (s, t)) fun σ hσ ↦ (hseq σ hσ).2
  have hsub : Icc (t₀ - r₂ / 4) (t₀ + r₂ / 4) ⊆ Ioo (t₀ - r₂) (t₀ + r₂) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨r₂ / 4, by positivity, hbox₂.mono fun s hs t ht ↦ ?_, ?_⟩
  · have hz : ((0 : ℝ), t) ∈ ball ((0 : ℝ), t₀) r₂ := by
      simp only [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hr₂ (abs_sub_lt_iff.2 ⟨by linarith [(hsub ht).2], by linarith [(hsub ht).1]⟩)
    simpa using (hs _ hz).2.1
  rw [Metric.tendstoUniformlyOn_iff] at hv hd ⊢
  intro ε hε
  filter_upwards [hv (ε / 2) (half_pos hε), hd (ε / 2) (half_pos hε)] with s hvs hds t ht
  have h₁ := hvs t ht
  have h₂ := hds t ht
  rw [dist_comm, dist_eq_norm] at h₁ h₂
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (by positivity)]
  simp only [comp_apply] at h₁
  linarith

/-- **`C¹` convergence in a local chart at the positive end of a Floer half-cylinder.** Under the
hypotheses of `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`,
with `M` Hausdorff, let `u` be a smooth finite-energy solution of the Floer equation
`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` (with Tau Ceti's sign, `ι(X_{H_t}) ω = dH_t`) on the
half-cylinder `(a, ∞) × ℝ`, of period one in `t`, and let `u (s, t') → x t` as `s → ∞` and
`t' → t`, for every `t`. Then for every `t₀`, with `e = extChartAt I (x t₀)`, there is `ρ > 0`
such that, for `s` large and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the source of
`e`, and `‖e (u (s, t)) - e (x t)‖ + ‖d(e ∘ u)(s, t) - dt ⊗ (e ∘ x)'(t)‖ → 0` as `s → ∞`,
uniformly in `t ∈ [t₀ - ρ, t₀ + ρ]`. -/
theorem exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop
    [CompactSpace M] [T2Space M] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x t))) (t₀ : ℝ) :
    ∃ ρ > 0, (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
      TendstoUniformlyOn (fun s t ↦ ‖extChartAt I (x t₀) (u (s, t)) - extChartAt I (x t₀) (x t)‖ +
        ‖fderiv ℝ (extChartAt I (x t₀) ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I (x t₀) ∘ x) t)‖)
        0 atTop (Icc (t₀ - ρ) (t₀ + ρ)) := by
  obtain ⟨r, hr, S, B, hS⟩ :=
    exists_pos_forall_norm_fderiv_extChartAt_comp_le_of_floer_of_tendsto_atTop
    hω hH hHper hJ hX he he_inj hde hc hJc (hu.of_le (by simp)) hper hfl hE
    (hlim t₀)
  refine exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer (B := B)
    ((hJ _).of_le (by norm_num))
    ((hX _).of_le (by norm_num)) hu hfl (fun c ↦ tendsto_atTop_add_const_right _ c tendsto_id) hr
    ?_ hlim
  filter_upwards [eventually_ge_atTop (max S a + r)] with s hs z hz
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt,
    abs_lt] at hz
  have heq : z + (s, 0) = (z.1 + s, z.2) := by ext <;> simp
  rw [heq]
  refine ⟨⟨mem_Ioi.2 ?_, mem_univ _⟩, hS _ ?_ _ ⟨?_, ?_⟩⟩ <;>
    linarith [le_max_left S a, le_max_right S a, hz.1.1]

/-- **`C¹` convergence in a local chart at the negative end of a Floer half-cylinder.** The
statement of `exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop` for a
smooth finite-energy Floer half-cylinder `u` on `(-∞, a) × ℝ`, of period one in `t`, with
`u (s, t') → x t` as `s → -∞` and `t' → t`: for every `t₀`, with `e = extChartAt I (x t₀)`, there
is `ρ > 0` such that, for `s` small and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the
source of `e`, and `‖e (u (s, t)) - e (x t)‖ + ‖d(e ∘ u)(s, t) - dt ⊗ (e ∘ x)'(t)‖ → 0` as
`s → -∞`, uniformly in `t ∈ [t₀ - ρ, t₀ + ρ]`. Here `H` has Tau Ceti's sign,
`ι(X_{H_t}) ω = dH_t`. -/
theorem exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atBot
    [CompactSpace M] [T2Space M] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (x t))) (t₀ : ℝ) :
    ∃ ρ > 0, (∀ᶠ s in atBot, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
      TendstoUniformlyOn (fun s t ↦ ‖extChartAt I (x t₀) (u (s, t)) - extChartAt I (x t₀) (x t)‖ +
        ‖fderiv ℝ (extChartAt I (x t₀) ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I (x t₀) ∘ x) t)‖)
        0 atBot (Icc (t₀ - ρ) (t₀ + ρ)) := by
  obtain ⟨r, hr, S, B, hS⟩ :=
    exists_pos_forall_norm_fderiv_extChartAt_comp_le_of_floer_of_tendsto_atBot
    hω hH hHper hJ hX he he_inj hde hc hJc (hu.of_le (by simp)) hper hfl hE
    (hlim t₀)
  refine exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer (B := B)
    ((hJ _).of_le (by norm_num))
    ((hX _).of_le (by norm_num)) hu hfl (fun c ↦ tendsto_atBot_add_const_right _ c tendsto_id) hr
    ?_ hlim
  filter_upwards [eventually_le_atBot (min S a - r)] with s hs z hz
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt,
    abs_lt] at hz
  have heq : z + (s, 0) = (z.1 + s, z.2) := by ext <;> simp
  rw [heq]
  refine ⟨⟨mem_Iio.2 ?_, mem_univ _⟩, hS _ ?_ _ ⟨?_, ?_⟩⟩ <;>
    linarith [min_le_left S a, min_le_right S a, hz.1.2]

end SymplecticGeometry.Floer

end
