/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Topology.ContinuousOn.JointLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndGradient

/-!
# `C¹` convergence in local charts at the ends of a finite-energy Floer half-cylinder

Let `u` be a smooth solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on a
half-cylinder, with Tau Ceti's sign `ι(X_{H_t}) ω = dH_t`, whose loops `u (s, ·)` converge to a loop
`x` as `s` runs to the end, in the sense that `u (s, t') → x t` as `s` runs to the end and
`t' → t`. Fix `t₀` and the chart `φ = extChartAt I (x t₀)`. This file shows that, for `t` close to
`t₀`, the points `u (s, t)` eventually lie in the source of `φ`, and
`‖φ (u (s, t)) - φ (x t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)‖ → 0` uniformly in `t`: the loops
converge to `x` in `C¹` in the chart, and the limit is the stationary cylinder `(s, t) ↦ x t`.

* `SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer`: the statement
  along any countably generated filter `l` on `s` that is invariant under translations, such as
  `atTop` and `atBot`, given a bound on the derivative of `φ ∘ u` on the boxes
  `(s - r, s + r) × (t₀ - r, t₀ + r)` for `s` far out along `l`.
* `SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop`
  and `..._atBot`: the statement at the two ends of a finite-energy Floer half-cylinder in a closed
  manifold, under the hypotheses of
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`, with `M`
  Hausdorff, where the bound on the derivative is
  `exists_pos_forall_norm_fderiv_extChartAt_comp_le_of_floer_of_tendsto_atTop`
  and its counterpart at `atBot`.
* `eventually_mem_source_and_norm_partialDiffeomorph_comp_sub_le_of_extChartAt`: the same
  convergence through one `C¹` partial diffeomorphism `Φ` from `M` to a normed space whose source
  contains the whole loop `x`, uniformly in `t ∈ ℝ`, for `u` of period one in `t` and `x` of class
  `C¹`.
* `eventually_mem_source_and_norm_partialDiffeomorph_comp_sub_le_of_floer_of_tendsto_atTop` and
  `..._atBot`: its form at the two ends of a finite-energy Floer half-cylinder. With `ξ = Φ ∘ x`,
  their conclusions are the hypotheses `hsrc₁`, `hconv₁` and `hsrc₀`, `hconv₀` of Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`, in the
  form in which that theorem states them.

The limit `x` is continuous, as a joint limit in a regular space (Tau Ceti's
`TauCeti.continuousOn_of_tendsto_prod`), so `x t` lies in the chart source for `t` close to `t₀`.
The values then converge uniformly on a compact interval of `t`, since there the joint limit is a
local uniform limit (Tau Ceti's
`IsOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn`). The derivatives
are treated through sequences. For `sₙ` tending to the end, the translates
`(s, t) ↦ φ (u (s + sₙ, t))` on a box around `(0, t₀)` solve the Floer equation read in the chart,
have bounded derivatives, and converge pointwise to the stationary cylinder `(s, t) ↦ φ (x t)`. By
Tau Ceti's `C¹` convergence theorem for solutions of the coordinate Floer equation,
`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub`, their derivatives
converge locally uniformly to that of the limit, and convergence along every sequence gives
convergence along the filter. Nondegeneracy of `x` is not used, nor is `x` assumed to be an orbit:
the limit of the derivatives is computed from the limit itself.

To pass to `Φ`: near `x t₀`, `Φ` is the transition map `Φ ∘ φ.symm` composed with `φ`, and the
transition map is `C¹` near `φ (x t₀)`. The chain rule and the continuity of its derivative turn the
convergence in `φ` into convergence for `Φ` as `s` runs along `l` and `t → t₀`. Finitely many such
neighbourhoods of `t` cover `[0, 1]` (Mathlib's `IsCompact.mem_prod_nhdsSet_of_forall`), and the
periodicity in `t` of `u` and of `x` extends the estimate to all of `ℝ`.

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

/-- The sequence step: for a sequence of translations `σ n`, the derivatives of the translates
`z ↦ extChartAt I (x t₀) (u (z + (σ n, 0)))` on the box `ball (0, t₀) r` converge to that of the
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
  -- Uniform convergence of the derivatives on a compact ball.
  have hK : TendstoUniformlyOn (fun n ↦ fderiv ℝ (e ∘ w n)) (fderiv ℝ v) atTop
      (closedBall ((0 : ℝ), t₀) (r / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _
      (closedBall_subset_ball (half_lt_self hr)) (isCompact_closedBall _ _)
  have hΩ2 : ball ((0 : ℝ), t₀) (r / 2) ⊆ Ω := ball_subset_ball (half_le_self hr.le)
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

/-- **`C¹` convergence in a local chart along a filter.** Let `M` be regular, and `u` a smooth
solution, on a set `U`, of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` (with Tau
Ceti's sign, `ι(X_{H_t}) ω = dH_t`), and let `J_t` and `X_{H_t}`, read in the chart
`φ = extChartAt I (x t₀)`, be `C¹` on its target. Let `l` be a countably generated filter on
`ℝ`, invariant under translations, such as `atTop` or `atBot`. Suppose that `u (s, t') → x t` as
`s` tends along `l` and `t' → t`, for every `t`, and that for `s` far out along `l` the box
`(s - r, s + r) × (t₀ - r, t₀ + r)` lies in `U`, `u` maps it into the source of `φ`, and the
derivative of `φ ∘ u` is at most `B` on it. Then there is `ρ > 0` such that, for `s` far out along
`l` and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the source of `φ`, and
`‖φ (u (s, t)) - φ (x t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)‖ → 0` along `l`, uniformly in
`t ∈ [t₀ - ρ, t₀ + ρ]`. -/
theorem exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer [RegularSpace M]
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
  -- The joint limit `x` is continuous; shrink the box so that `x t` lies in the chart source.
  have hxc : Continuous x := continuousOn_univ.1
    (continuousOn_of_tendsto_prod (G := fun s t ↦ u (s, t)) fun t _ ↦ by
      simpa only [nhdsWithin_univ, Prod.mk.eta] using hlim t)
  obtain ⟨r₁, hr₁, hx₁⟩ := Metric.eventually_nhds_iff.1
    (hxc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (x t₀)))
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
      TendstoUniformlyOn (fun n t ↦ fderiv ℝ (e ∘ u) (σ n, t))
        (fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) t)) atTop
        (Icc (t₀ - r₂ / 4) (t₀ + r₂ / 4)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ.eventually hbox₂)
    -- Replace `σ n` by `σ (max n N)`, which agrees with it for `n ≥ N`.
    have hσN : Tendsto (fun n ↦ σ (max n N)) atTop l :=
      hσ.comp (tendsto_atTop_mono (fun n ↦ le_max_left n N) tendsto_id)
    have h := tendstoUniformlyOn_seq_of_floer (σ := fun n ↦ σ (max n N)) hJ hX hu hfl
      hr₂ (fun n ↦ hN _ (le_max_right n N)) hx fun z _ ↦ by
        have hz : Tendsto (fun n ↦ (σ (max n N) + z.1, z.2)) atTop (l ×ˢ 𝓝 z.2) :=
          ((hl z.1).comp hσN).prodMk tendsto_const_nhds
        refine ((hlim z.2).comp hz).congr fun n ↦ ?_
        simp only [comp_apply]
        congr 1
        ext <;> simp [add_comm]
    have hmax : ∀ᶠ n in atTop, σ (max n N) = σ n :=
      eventually_atTop.2 ⟨N, fun n hn ↦ by rw [max_eq_left hn]⟩
    exact h.congr (hmax.mono fun n hn t _ ↦ by simp only [hn]; rfl)
  have hd := tendstoUniformlyOn_of_seq_tendstoUniformlyOn
    (F := fun s t ↦ fderiv ℝ (e ∘ u) (s, t)) hseq
  have hz : ∀ t ∈ Icc (t₀ - r₂ / 4) (t₀ + r₂ / 4), ((0 : ℝ), t) ∈ ball ((0 : ℝ), t₀) r₂ :=
    fun t ht ↦ by
      simp only [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hr₂ (abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  -- The values: the joint limit, with a continuous limit, is uniform on the compact interval.
  have hv : TendstoUniformlyOn (fun s t ↦ e (u (s, t))) (e ∘ x) l
      (Icc (t₀ - r₂ / 4) (t₀ + r₂ / 4)) := by
    have hs : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source (x t₀)).preimage hxc
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
      (((hs.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        fun t ht ↦ ((continuousAt_extChartAt' ht).comp hxc.continuousAt).continuousWithinAt).2
        fun t ht ↦ (continuousAt_extChartAt' ht).tendsto.comp (hlim t)).mono
        fun t ht ↦ hx _ (hz t ht))
  refine ⟨r₂ / 4, by positivity, hbox₂.mono fun s hs t ht ↦ ?_, ?_⟩
  · simpa using (hs _ (hz t ht)).2.1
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
`t' → t`, for every `t`. Then for every `t₀`, with `φ = extChartAt I (x t₀)`, there is `ρ > 0`
such that, for `s` large and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the source of
`φ`, and `‖φ (u (s, t)) - φ (x t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)‖ → 0` as `s → ∞`,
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
`u (s, t') → x t` as `s → -∞` and `t' → t`: for every `t₀`, with `φ = extChartAt I (x t₀)`, there
is `ρ > 0` such that, for `s` small and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the
source of `φ`, and `‖φ (u (s, t)) - φ (x t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)‖ → 0` as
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

/-! ### One partial diffeomorphism around the whole limit loop -/

section PartialDiffeomorph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : WithTop ℕ∞}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n}

omit [FiniteDimensional ℝ E] in
/-- The local step: near `t₀`, the `C¹` convergence in the chart `φ = extChartAt I (x t₀)`, read
along `l ×ˢ 𝓝 t₀`, carries over to a partial diffeomorphism `Φ` whose source contains `x t₀`,
since `Φ = (Φ ∘ φ.symm) ∘ φ` near `x t₀` and `Φ ∘ φ.symm` is `C¹` near `φ (x t₀)`. -/
private theorem tendsto_partialDiffeomorph_comp_of_extChartAt (hn : 1 ≤ n)
    (hx : ContMDiff 𝓘(ℝ) I 1 x) (hxΦ : x t₀ ∈ Φ.source) {l : Filter ℝ}
    (hu : ∀ᶠ p in l ×ˢ 𝓝 t₀, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u p)
    (hsrc : ∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ (extChartAt I (x t₀)).source)
    (hconv : Tendsto (fun p : ℝ × ℝ ↦
        ‖extChartAt I (x t₀) (u p) - extChartAt I (x t₀) (x p.2)‖ +
        ‖fderiv ℝ (extChartAt I (x t₀) ∘ u) p -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I (x t₀) ∘ x) p.2)‖)
        (l ×ˢ 𝓝 t₀) (𝓝 0)) :
    (∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ Φ.source) ∧
      Tendsto (fun p : ℝ × ℝ ↦ ‖Φ (u p) - (Φ ∘ x) p.2‖ +
        ‖fderiv ℝ (Φ ∘ u) p - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) p.2)‖)
        (l ×ˢ 𝓝 t₀) (𝓝 0) := by
  set e := extChartAt I (x t₀)
  set B : ℝ → (ℝ × ℝ →L[ℝ] E) := fun t ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) t)
  -- The transition map `g = Φ ∘ φ.symm` is `C¹` on the open set `D`.
  set g : E → V := Φ ∘ e.symm
  set D := e.target ∩ e.symm ⁻¹' Φ.source
  have hD : IsOpen D := (continuousOn_extChartAt_symm (x t₀)).isOpen_inter_preimage
    (isOpen_extChartAt_target (x t₀)) Φ.open_source
  have hg : ContDiffOn ℝ 1 g D := contMDiffOn_iff_contDiffOn.1
    ((Φ.contMDiffOn_toFun.of_le hn).comp
      (((contMDiffOn_extChartAt_symm (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (x t₀)).of_le
        (by exact_mod_cast le_top)).mono inter_subset_left)
      fun _ hp ↦ hp.2)
  have hgd {p : E} (hp : p ∈ D) : DifferentiableAt ℝ g p :=
    (hg.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hp₀ : e (x t₀) ∈ D := ⟨mem_extChartAt_target (x t₀), by
    rw [mem_preimage, extChartAt_to_inv]; exact hxΦ⟩
  have hgc : ContinuousAt g (e (x t₀)) := (hgd hp₀).continuousAt
  have hgc' : ContinuousAt (fderiv ℝ g) (e (x t₀)) :=
    (hg.continuousOn_fderiv_of_isOpen hD le_rfl).continuousAt (hD.mem_nhds hp₀)
  -- The loop `x`, read in the chart, is `C¹` near `t₀`.
  have hO : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source (x t₀)).preimage hx.continuous
  have ht₀ : t₀ ∈ x ⁻¹' e.source := mem_extChartAt_source (x t₀)
  have hex : ContDiffOn ℝ 1 (e ∘ x) (x ⁻¹' e.source) := contMDiffOn_iff_contDiffOn.1
    (((contMDiffOn_extChartAt (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (x := x t₀)).of_le
      (by exact_mod_cast le_top)).comp hx.contMDiffOn fun t ht ↦ by
      rwa [← extChartAt_source I])
  have hexc : ContinuousAt (e ∘ x) t₀ := (hex.continuousOn.continuousAt (hO.mem_nhds ht₀))
  have hBc : Tendsto B (𝓝 t₀) (𝓝 (B t₀)) := by
    have : Continuous fun v : E ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := by fun_prop
    exact this.continuousAt.tendsto.comp
      ((hex.continuousOn_deriv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds ht₀)).tendsto
  -- The values and derivatives in the chart converge to those of `x` at `t₀`.
  have hq : Tendsto (fun p : ℝ × ℝ ↦ e (x p.2)) (l ×ˢ 𝓝 t₀) (𝓝 (e (x t₀))) :=
    hexc.tendsto.comp tendsto_snd
  have hBL : Tendsto (fun p : ℝ × ℝ ↦ B p.2) (l ×ˢ 𝓝 t₀) (𝓝 (B t₀)) := hBc.comp tendsto_snd
  have h₁ : Tendsto (fun p : ℝ × ℝ ↦ e (u p) - e (x p.2)) (l ×ˢ 𝓝 t₀) (𝓝 0) :=
    squeeze_zero_norm (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) hconv
  have h₂ : Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ (e ∘ u) p - B p.2) (l ×ˢ 𝓝 t₀) (𝓝 0) :=
    squeeze_zero_norm (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) hconv
  have hP : Tendsto (fun p ↦ e (u p)) (l ×ˢ 𝓝 t₀) (𝓝 (e (x t₀))) := by
    simpa using h₁.add hq
  have hA : Tendsto (fun p ↦ fderiv ℝ (e ∘ u) p) (l ×ˢ 𝓝 t₀) (𝓝 (B t₀)) := by
    simpa using h₂.add hBL
  have hPD : ∀ᶠ p in l ×ˢ 𝓝 t₀, e (u p) ∈ D := hP (hD.mem_nhds hp₀)
  have hxD : ∀ᶠ p : ℝ × ℝ in l ×ˢ 𝓝 t₀, x p.2 ∈ e.source ∧ e (x p.2) ∈ D :=
    tendsto_snd.eventually (inter_mem (hO.mem_nhds ht₀)
      (hexc.preimage_mem_nhds (hD.mem_nhds hp₀)))
  have hsrcΦ : ∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ Φ.source := by
    filter_upwards [hsrc, hPD] with p hp hpD
    simpa only [mem_preimage, e.left_inv hp] using hpD.2
  refine ⟨hsrcΦ, ?_⟩
  -- Far out, the quantity for `Φ` is that for `φ` pushed forward by `g`, by the chain rule.
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ ‖g (e (u p)) - g (e (x p.2))‖ +
      ‖fderiv ℝ g (e (u p)) ∘L fderiv ℝ (e ∘ u) p - fderiv ℝ g (e (x p.2)) ∘L B p.2‖)
      (l ×ˢ 𝓝 t₀) (𝓝 0) := by
    have hcomp := (continuous_fst.clm_comp continuous_snd :
      Continuous fun q : (E →L[ℝ] V) × (ℝ × ℝ →L[ℝ] E) ↦ q.1 ∘L q.2).tendsto
      (fderiv ℝ g (e (x t₀)), B t₀)
    simpa using ((hgc.tendsto.comp hP).sub (hgc.tendsto.comp hq)).norm.add
      ((hcomp.comp ((hgc'.tendsto.comp hP).prodMk_nhds hA)).sub
        (hcomp.comp ((hgc'.tendsto.comp hq).prodMk_nhds hBL))).norm
  refine hlim.congr' ?_
  filter_upwards [hu, hsrc, hPD, hxD] with p hup hp hpD ⟨hxp, hxpD⟩
  have hgu : Φ ∘ u =ᶠ[𝓝 p] g ∘ (e ∘ u) := eventually_of_mem
    (hup.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (x t₀)).mem_nhds hp))
    fun z hz ↦ by simp only [g, comp_apply, e.left_inv hz]
  have hgx : Φ ∘ x =ᶠ[𝓝 p.2] g ∘ (e ∘ x) := eventually_of_mem (hO.mem_nhds hxp)
    fun t ht ↦ by simp only [g, comp_apply, e.left_inv ht]
  have hdu : DifferentiableAt ℝ (e ∘ u) p := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp p hup)
  have hdx : DifferentiableAt ℝ (e ∘ x) p.2 :=
    (hex.differentiableOn one_ne_zero _ hxp).differentiableAt (hO.mem_nhds hxp)
  have hB : (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) p.2) =
      fderiv ℝ g (e (x p.2)) ∘L B p.2 := by
    rw [hgx.deriv_eq, ((hgd hxpD).hasFDerivAt.comp_hasDerivAt _ hdx.hasDerivAt).deriv]
    ext <;> simp [B]
  rw [hB, hgu.fderiv_eq, fderiv_comp p (hgd hpD) hdu]
  simp only [g, comp_apply, e.left_inv hp, e.left_inv hxp]

omit [FiniteDimensional ℝ E] in
/-- **`C¹` convergence through one partial diffeomorphism along a filter.** Let `x` be a `C¹` loop
of period one, `Φ` a `C¹` partial diffeomorphism from `M` to a normed space whose source contains
every `x t`, and `l` a filter on `ℝ`. Suppose that, for `s` far out along `l`, `u` is
differentiable at every `(s, t)` and of period one in `t` near it, and that for every `t₀` the loops
`u (s, ·)` converge to `x` in `C¹` in the chart `φ = extChartAt I (x t₀)` near `t₀`, as
`exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer` concludes. Then, for `s` far out along
`l`, every `u (s, t)` lies in the source of `Φ`, and
`‖Φ (u (s, t)) - Φ (x t)‖ + ‖d(Φ ∘ u)(s, t) - dt ⊗ (Φ ∘ x)'(t)‖ → 0` along `l`, uniformly in
`t ∈ ℝ`. -/
theorem eventually_mem_source_and_norm_partialDiffeomorph_comp_sub_le_of_extChartAt (hn : 1 ≤ n)
    (hx : ContMDiff 𝓘(ℝ) I 1 x) (hxper : Periodic x 1) (hxΦ : ∀ t, x t ∈ Φ.source)
    {l : Filter ℝ} (hu : ∀ᶠ s in l, ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t))
    (hper : ∀ᶠ s in l, ∀ t, (fun z ↦ u (z + (0, 1))) =ᶠ[𝓝 (s, t)] u)
    (hloc : ∀ t₀, ∃ ρ > 0, (∀ᶠ s in l, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
      TendstoUniformlyOn (fun s t ↦ ‖extChartAt I (x t₀) (u (s, t)) - extChartAt I (x t₀) (x t)‖ +
        ‖fderiv ℝ (extChartAt I (x t₀) ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I (x t₀) ∘ x) t)‖)
        0 l (Icc (t₀ - ρ) (t₀ + ρ))) :
    (∀ᶠ s in l, ∀ t, u (s, t) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in l, ∀ t, ‖Φ (u (s, t)) - (Φ ∘ x) t‖ +
        ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) t)‖ ≤
          ε := by
  -- For every `ε`, the estimate holds near every `t₀`.
  have hnear {ε : ℝ} (hε : 0 < ε) (t₀ : ℝ) : ∀ᶠ p : ℝ × ℝ in l ×ˢ 𝓝 t₀, u p ∈ Φ.source ∧
      ‖Φ (u p) - (Φ ∘ x) p.2‖ + ‖fderiv ℝ (Φ ∘ u) p -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) p.2)‖ ≤ ε := by
    obtain ⟨ρ, hρ, hsrc, hconv⟩ := hloc t₀
    have hI : Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨h₁, h₂⟩ := tendsto_partialDiffeomorph_comp_of_extChartAt (Φ := Φ) hn hx (hxΦ t₀)
      ((hu.prod_inl _).mono fun p hp ↦ hp p.2) ((hsrc.prod_mk hI).mono fun p hp ↦ hp.1 p.2 hp.2)
      (Metric.tendsto_nhds.2 fun δ hδ ↦
        ((Metric.tendstoUniformlyOn_iff.1 hconv δ hδ).prod_mk hI).mono fun p hp ↦ by
          rw [dist_comm]; exact hp.1 p.2 hp.2)
    exact h₁.and (h₂.eventually (eventually_le_nhds hε))
  -- By compactness, it holds on `[0, 1]`, and by periodicity in `t`, everywhere.
  have hall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in l, ∀ t, u (s, t) ∈ Φ.source ∧
      ‖Φ (u (s, t)) - (Φ ∘ x) t‖ + ‖fderiv ℝ (Φ ∘ u) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) t)‖ ≤ ε := by
    have hK := isCompact_Icc.mem_prod_nhdsSet_of_forall (K := Icc (0 : ℝ) 1) (l := l)
      fun t _ ↦ hnear hε t
    filter_upwards [Eventually.curry hK, hper] with s hs hps t
    have hP : Periodic (fun t ↦ u (s, t) ∈ Φ.source ∧
        ‖Φ (u (s, t)) - (Φ ∘ x) t‖ + ‖fderiv ℝ (Φ ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) t)‖ ≤ ε) 1 := fun t ↦ by
      have hst : ((s, t) : ℝ × ℝ) + (0, 1) = (s, t + 1) := by ext <;> simp
      have hu₁ : u (s, t + 1) = u (s, t) := hst ▸ (hps t).eq_of_nhds
      have hfd : fderiv ℝ (Φ ∘ u) (s, t + 1) = fderiv ℝ (Φ ∘ u) (s, t) := by
        rw [← hst, ← fderiv_comp_add_right]
        exact ((hps t).fun_comp Φ).fderiv_eq
      have hx₁ : (Φ ∘ x) (t + 1) = (Φ ∘ x) t := by simp only [comp_apply, hxper t]
      have hdx : deriv (Φ ∘ x) (t + 1) = deriv (Φ ∘ x) t := by
        have h : (fun t' ↦ (Φ ∘ x) (t' + 1)) = Φ ∘ x :=
          funext fun t' ↦ by simp only [comp_apply, hxper t']
        rw [← deriv_comp_add_const, h]
      simp only [hu₁, hfd, hx₁, hdx]
    obtain ⟨y, hy, hty⟩ := hP.exists_mem_Ico₀ one_pos t
    rw [hty]
    exact hs.self_of_nhdsSet y (Ico_subset_Icc_self hy)
  exact ⟨(hall one_pos).mono fun s hs t ↦ (hs t).1,
    fun ε hε ↦ (hall hε).mono fun s hs t ↦ (hs t).2⟩

/-- **`C¹` convergence through one partial diffeomorphism at the positive end of a Floer
half-cylinder.** Under the hypotheses of
`exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop`, let the limit loop `x`
be `C¹`, and let `Φ` be a `C¹` partial diffeomorphism from `M` to a normed space whose source
contains every `x t`. Then, for `s` large, every `u (s, t)` lies in the source of `Φ`, and
`‖Φ (u (s, t)) - Φ (x t)‖ + ‖d(Φ ∘ u)(s, t) - dt ⊗ (Φ ∘ x)'(t)‖ → 0` as `s → ∞`, uniformly in
`t ∈ ℝ`. With `ξ = Φ ∘ x`, these are the hypotheses `hsrc₁` and `hconv₁` of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`. -/
theorem eventually_mem_source_and_norm_partialDiffeomorph_comp_sub_le_of_floer_of_tendsto_atTop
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
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x t))) (hx : ContMDiff 𝓘(ℝ) I 1 x)
    (hn : 1 ≤ n) (hxΦ : ∀ t, x t ∈ Φ.source) :
    (∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (s, t)) - (Φ ∘ x) t‖ +
        ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) t)‖ ≤
          ε := by
  have hO : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  -- The limit loop has period one, as a limit of loops of period one.
  have hxper : Periodic x 1 := fun t ↦ by
    have hm : Tendsto (fun p : ℝ × ℝ ↦ (p.1, p.2 + 1)) (atTop ×ˢ 𝓝 t) (atTop ×ˢ 𝓝 (t + 1)) :=
      tendsto_fst.prodMk (tendsto_snd.add_const 1)
    refine tendsto_nhds_unique (((hlim (t + 1)).comp hm).congr' ?_) (hlim t)
    filter_upwards [(eventually_gt_atTop a).prod_inl (𝓝 t)] with p hp
    exact hper p.1 hp p.2
  refine eventually_mem_source_and_norm_partialDiffeomorph_comp_sub_le_of_extChartAt hn hx hxper
    hxΦ ?_ ?_ fun t₀ ↦ exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop hω
      hH hHper hJ hX he he_inj hde hc hJc hu hper hfl hE hlim t₀
  · filter_upwards [eventually_gt_atTop a] with s hs t
    exact (hu.contMDiffAt (hO.mem_nhds ⟨mem_Ioi.2 hs, mem_univ t⟩)).mdifferentiableAt (by simp)
  · filter_upwards [eventually_gt_atTop a] with s hs t
    filter_upwards [hO.mem_nhds ⟨hs, mem_univ t⟩] with z hz
    have hz₁ : z + (0, 1) = (z.1, z.2 + 1) := by ext <;> simp
    rw [hz₁]
    exact hper z.1 hz.1 z.2

/-- **`C¹` convergence through one partial diffeomorphism at the negative end of a Floer
half-cylinder.** Under the hypotheses of
`exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atBot`, let the limit loop `x`
be `C¹`, and let `Φ` be a `C¹` partial diffeomorphism from `M` to a normed space whose source
contains every `x t`. Then, for `s` large, every `u (-s, t)` lies in the source of `Φ`, and, with
`v (s, t) = u (-s, t)`, `‖Φ (v (s, t)) - Φ (x t)‖ + ‖d(Φ ∘ v)(s, t) - dt ⊗ (Φ ∘ x)'(t)‖ → 0` as
`s → ∞`, uniformly in `t ∈ ℝ`. With `ξ = Φ ∘ x`, these are the hypotheses `hsrc₀` and `hconv₀` of
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`.
-/
theorem eventually_mem_source_and_norm_partialDiffeomorph_comp_sub_le_of_floer_of_tendsto_atBot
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
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (x t))) (hx : ContMDiff 𝓘(ℝ) I 1 x)
    (hn : 1 ≤ n) (hxΦ : ∀ t, x t ∈ Φ.source) :
    (∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (-s, t)) - (Φ ∘ x) t‖ +
        ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (-z.1, z.2))) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) t)‖ ≤ ε := by
  have hO : IsOpen (Iio a ×ˢ (univ : Set ℝ)) := isOpen_Iio.prod isOpen_univ
  -- The limit loop has period one, as a limit of loops of period one.
  have hxper : Periodic x 1 := fun t ↦ by
    have hm : Tendsto (fun p : ℝ × ℝ ↦ (p.1, p.2 + 1)) (atBot ×ˢ 𝓝 t) (atBot ×ˢ 𝓝 (t + 1)) :=
      tendsto_fst.prodMk (tendsto_snd.add_const 1)
    refine tendsto_nhds_unique (((hlim (t + 1)).comp hm).congr' ?_) (hlim t)
    filter_upwards [(eventually_lt_atBot a).prod_inl (𝓝 t)] with p hp
    exact hper p.1 hp p.2
  have hu₁ : ∀ᶠ s in atBot, ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t) := by
    filter_upwards [eventually_lt_atBot a] with s hs t
    exact (hu.contMDiffAt (hO.mem_nhds ⟨mem_Iio.2 hs, mem_univ t⟩)).mdifferentiableAt (by simp)
  have hper₁ : ∀ᶠ s in atBot, ∀ t, (fun z ↦ u (z + (0, 1))) =ᶠ[𝓝 (s, t)] u := by
    filter_upwards [eventually_lt_atBot a] with s hs t
    filter_upwards [hO.mem_nhds ⟨hs, mem_univ t⟩] with z hz
    have hz₁ : z + (0, 1) = (z.1, z.2 + 1) := by ext <;> simp
    rw [hz₁]
    exact hper z.1 hz.1 z.2
  obtain ⟨hsrc, hconv⟩ :=
    eventually_mem_source_and_norm_partialDiffeomorph_comp_sub_le_of_extChartAt hn hx hxper hxΦ
      (l := atBot) hu₁ hper₁ fun t₀ ↦
        exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atBot hω hH hHper hJ hX
          he he_inj hde hc hJc hu hper hfl hE hlim t₀
  refine ⟨tendsto_neg_atTop_atBot.eventually hsrc, fun ε hε ↦ ?_⟩
  -- Reflecting `s` composes the derivative with `(s, t) ↦ (-s, t)`, which fixes `dt`.
  set R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hR : (fun z : ℝ × ℝ ↦ Φ (u (-z.1, z.2))) = (Φ ∘ u) ∘ R := by
    ext z; simp [R]
  have hRn : ‖(R : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [R, Prod.norm_def]
  filter_upwards [tendsto_neg_atTop_atBot.eventually (hconv ε hε)] with s hs t
  set D := fderiv ℝ (Φ ∘ u) (-s, t)
  set L := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) t)
  have hDR : fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (-z.1, z.2))) (s, t) - L =
      (D - L).comp (R : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
    have hLR : L.comp (R : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L := by ext <;> simp [L, R]
    have hRst : R (s, t) = (-s, t) := by simp [R]
    rw [hR, R.comp_right_fderiv, ContinuousLinearMap.sub_comp, hLR, hRst]
  have hle : ‖(D - L).comp (R : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖ ≤ ‖D - L‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hRn)
  rw [hDR]
  linarith [hs t]

end PartialDiffeomorph

end SymplecticGeometry.Floer

end
