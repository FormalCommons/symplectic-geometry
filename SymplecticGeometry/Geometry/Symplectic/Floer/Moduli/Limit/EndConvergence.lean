/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndEnergy
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Topology.ContinuousOn.JointLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import SymplecticGeometry.Geometry.Manifold.C1TendstoInCharts
import SymplecticGeometry.Topology.Algebra.Periodic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndGradient
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# `C¹` convergence in local charts at the ends of a finite-energy Floer half-cylinder

Let `u` be a smooth solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on a
half-cylinder, with Tau Ceti's sign `ι(X_{H_t}) ω = dH_t`, whose loops `u (s, ·)` converge to a loop
`x` as `s` runs to the end, in the sense that `u (s, t') → x t` as `s` runs to the end and
`t' → t`. Fix `t₀` and the chart `φ = extChartAt I (x t₀)`. This file shows that, for `t` close to
`t₀`, the points `u (s, t)` eventually lie in the source of `φ`, and
`loopC1Dist φ u x s t = ‖φ (u (s, t)) - φ (x t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)‖ → 0`
uniformly in `t`: the loops converge to `x` in `C¹` in the chart, and the limit is the stationary
cylinder `(s, t) ↦ x t`.

* `SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer`: the statement
  along any countably generated filter `l` on `s` that is invariant under translations, such as
  `atTop` and `atBot`, given a bound on the derivative of `φ ∘ u` on the boxes
  `(s - r, s + r) × (t₀ - r, t₀ + r)` for `s` far out along `l`.
* `SymplecticGeometry.Floer.tendstoLoopC1_of_floer_of_tendsto_atTop`
  and `..._atBot`: the statement at the two ends of a finite-energy Floer half-cylinder in a closed
  manifold, under the hypotheses of
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`, with `M`
  Hausdorff, where the bound on the derivative is
  `exists_pos_forall_norm_fderiv_extChartAt_comp_le_of_floer_of_tendsto_atTop`
  and its counterpart at `atBot`.
* `SymplecticGeometry.Floer.tendstoLoopC1_of_floer_of_tendsto_orbit_atTop` and `..._atBot`: the
  same at the ends of a Floer half-cylinder for a smooth `1`-periodic Hamiltonian and a fixed smooth
  almost complex structure tamed by a symplectic form, whose loops converge to a contractible
  periodic orbit. The energy of the end is finite by
  `SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc` (and its counterpart at
  `-∞`); the map `e` is a Whitney embedding of `M` (Mathlib's
  `exists_embedding_euclidean_of_compact`), with the uniform tameness constant of Tau Ceti's
  `IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt`;
  the structure and the Hamiltonian vector field are smooth in charts by Tau Ceti's
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_const` and
  `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_snd`.
* `eventually_mem_source_and_loopC1Dist_le_of_extChartAt`: the same
  convergence through one `C¹` partial diffeomorphism `Φ` from `M` to a normed space whose source
  contains the whole loop `x`, uniformly in `t ∈ ℝ`, for `u` of period one in `t` and `x` of class
  `C¹`.
* `eventually_mem_source_and_loopC1Dist_le_of_floer_of_tendsto_atTop` and
  `..._atBot`: its form at the two ends of a finite-energy Floer half-cylinder. With `ξ = Φ ∘ x`,
  their conclusions, with `loopC1Dist` unfolded by `loopC1Dist_def`, are the hypotheses `hsrc₁`,
  `hconv₁` and `hsrc₀`, `hconv₀` of Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`.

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

To pass to `Φ`, the convergence in `φ` along `l` and `t → t₀` carries over to `Φ` through the
transition map `Φ ∘ φ.symm`, by `PartialDiffeomorph.eventually_mem_source_and_tendsto_of_extChartAt`
applied to `u` and the stationary cylinder `(s, t) ↦ x t`. Finitely many such neighbourhoods of `t`
cover `[0, 1]` (Mathlib's `IsCompact.mem_prod_nhdsSet_of_forall`), and the periodicity in `t` of
`u` and of `x` extends the estimate to all of `ℝ`. At the two ends, the periodicity of `x` follows
from that of `u` by `Function.Periodic.of_tendsto_prod`, and the reflection `s ↦ -s` at the
negative end is Tau Ceti's `TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`.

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
      TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 l (Icc (t₀ - ρ) (t₀ + ρ)) := by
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
  exact tendstoUniformlyOn_loopC1Dist_iff.2 ⟨hv, hd⟩

/-- **`C¹` convergence in a local chart at the positive end of a Floer half-cylinder.** Under the
hypotheses of `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`,
with `M` Hausdorff, let `u` be a smooth finite-energy solution of the Floer equation
`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` (with Tau Ceti's sign, `ι(X_{H_t}) ω = dH_t`) on the
half-cylinder `(a, ∞) × ℝ`, of period one in `t`, and let `u (s, t') → x t` as `s → ∞` and
`t' → t`, for every `t`. Then for every `t₀`, with `φ = extChartAt I (x t₀)`, there is `ρ > 0`
such that, for `s` large and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the source of
`φ`, and `‖φ (u (s, t)) - φ (x t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)‖ → 0` as `s → ∞`,
uniformly in `t ∈ [t₀ - ρ, t₀ + ρ]`: the loops of `u` converge to `x` in `C¹` in the charts at
the points of `x` (`TendstoLoopC1`). -/
theorem tendstoLoopC1_of_floer_of_tendsto_atTop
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
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x t))) :
    TendstoLoopC1 I u x atTop := by
  refine tendstoLoopC1_iff.2 fun t₀ ↦ ?_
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
statement of `tendstoLoopC1_of_floer_of_tendsto_atTop` for a smooth finite-energy Floer
half-cylinder `u` on `(-∞, a) × ℝ`, of period one in `t`, with
`u (s, t') → x t` as `s → -∞` and `t' → t`: for every `t₀`, with `φ = extChartAt I (x t₀)`, there
is `ρ > 0` such that, for `s` small and `t ∈ [t₀ - ρ, t₀ + ρ]`, the point `u (s, t)` lies in the
source of `φ`, and `‖φ (u (s, t)) - φ (x t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)‖ → 0` as
`s → -∞`, uniformly in `t ∈ [t₀ - ρ, t₀ + ρ]`. Here `H` has Tau Ceti's sign,
`ι(X_{H_t}) ω = dH_t`. -/
theorem tendstoLoopC1_of_floer_of_tendsto_atBot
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
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (x t))) :
    TendstoLoopC1 I u x atBot := by
  refine tendstoLoopC1_iff.2 fun t₀ ↦ ?_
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

/-- **`C¹` convergence at the positive end of a Floer half-cylinder for a fixed structure.** Let
`ω` be a symplectic form on a closed manifold `M`, `H` a smooth Hamiltonian of period one in time
(with Tau Ceti's sign, `ι(X_{H_t}) ω = dH_t`), and `J₀` a smooth almost complex structure tamed by
`ω`. Let `u` be a smooth map of period one in `t` that solves the Floer equation
`∂_s u + J₀(u) (∂_t u - X_{H_t}(u)) = 0` for `s` large, whose loops converge to the loop of a
contractible `1`-periodic orbit `γ` of `X_H` as `s → ∞`, and with `u (s, t') → γ t` as `s → ∞`
and `t' → t`. Then the loops of `u` converge to `γ` in `C¹` in the charts at the points of `γ`.

This is `tendstoLoopC1_of_floer_of_tendsto_atTop` with its hypotheses supplied: the energy is
finite by `integrableOn_floerEnergyDensity_Ici_prod_Icc`, and the embedding `e` is a Whitney
embedding of `M`. -/
theorem tendstoLoopC1_of_floer_of_tendsto_orbit_atTop [CompactSpace M] [T2Space M]
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hloop : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 (orbitLoop γ).toContinuousMap))
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (γ.val t))) :
    TendstoLoopC1 I u γ.val atTop := by
  have hn := hω.isNondegenerate
  have hXt : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun r : ℝ × M ↦
      (⟨r.2, ω.hamiltonianVectorField (H r.1) r.2⟩ : TangentBundle I M)) :=
    hn.contMDiff_hamiltonianVectorField_uncurry (by simp) (hH.of_le (by simp))
  have hT (y : M) := hn.tames_iff.1 hJ₀ y
  -- A Whitney embedding `e`, and the constant of tameness of `J₀` with respect to it.
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨c, hc, hJc⟩ := hn.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt
    J₀ isCompact_univ (fun y _ ↦ hT y) (he.of_le (by simp))
  -- Floer's equation holds beyond `a`, and the energy there is finite.
  obtain ⟨a, ha⟩ := eventually_atTop.1 hfl
  have hE := integrableOn_floerEnergyDensity_Ici_prod_Icc hω hHper
    (fun _ ↦ hH.curry_right.of_le (by simp))
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hXt.of_le one_le_two))
    hXt (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const J₀ α
      (n := 0)).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ y ↦ hT y) (hu.of_le (by simp)) hu1 (s₀ := a) (fun s hs t _ ↦ ha s hs t) γ hloop
  exact tendstoLoopC1_of_floer_of_tendsto_atTop (a := a) hn (hH.of_le (by simp))
    hHper (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_const _ α)
    (fun α ↦ hn.contDiffOn_hamiltonianVectorFieldInChartAt_snd (hH.of_le (by simp)) α)
    (he.of_le (by simp)) hemb.injective (fun y ↦ injective_mvfderiv_iff.2 (hde y)) hc
    (fun _ y w ↦ hJc y (mem_univ y) w) hu.contMDiffOn
    (fun s _ t ↦ hu1 (s, t)) (fun z hz ↦ ha z.1 (le_of_lt hz.1) z.2)
    ((hE.mono_set (prod_mono Ioi_subset_Ici_self subset_rfl)).lintegral_lt_top.ne) hlim

/-- **`C¹` convergence at the negative end of a Floer half-cylinder for a fixed structure.** The
statement of `tendstoLoopC1_of_floer_of_tendsto_orbit_atTop` as `s → -∞`: for `ω` symplectic on a
closed manifold, `H` smooth of period one, `J₀` smooth and tamed by `ω`, and `u` smooth of period
one in `t`, solving the Floer equation for `s` small, whose loops converge to the loop of a
contractible `1`-periodic orbit `γ` as `s → -∞`, with `u (s, t') → γ t` as `s → -∞` and
`t' → t`, the loops of `u` converge to `γ` in `C¹` in the charts at the points of `γ`. -/
theorem tendstoLoopC1_of_floer_of_tendsto_orbit_atBot [CompactSpace M] [T2Space M]
    (hω : ω.IsSymplectic) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hfl : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (γ : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hloop : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 (orbitLoop γ).toContinuousMap))
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ.val t))) :
    TendstoLoopC1 I u γ.val atBot := by
  have hn := hω.isNondegenerate
  have hXt : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun r : ℝ × M ↦
      (⟨r.2, ω.hamiltonianVectorField (H r.1) r.2⟩ : TangentBundle I M)) :=
    hn.contMDiff_hamiltonianVectorField_uncurry (by simp) (hH.of_le (by simp))
  have hT (y : M) := hn.tames_iff.1 hJ₀ y
  -- A Whitney embedding `e`, and the constant of tameness of `J₀` with respect to it.
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨c, hc, hJc⟩ := hn.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt
    J₀ isCompact_univ (fun y _ ↦ hT y) (he.of_le (by simp))
  -- Floer's equation holds below `a`, and the energy there is finite.
  obtain ⟨a, ha⟩ := eventually_atBot.1 hfl
  have hE := integrableOn_floerEnergyDensity_Iic_prod_Icc hω hHper
    (fun _ ↦ hH.curry_right.of_le (by simp))
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hXt.of_le one_le_two))
    hXt (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const J₀ α
      (n := 0)).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ y ↦ hT y) (hu.of_le (by simp)) hu1 (s₀ := a) (fun s hs t _ ↦ ha s hs t) γ hloop
  exact tendstoLoopC1_of_floer_of_tendsto_atBot (a := a) hn (hH.of_le (by simp))
    hHper (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_const _ α)
    (fun α ↦ hn.contDiffOn_hamiltonianVectorFieldInChartAt_snd (hH.of_le (by simp)) α)
    (he.of_le (by simp)) hemb.injective (fun y ↦ injective_mvfderiv_iff.2 (hde y)) hc
    (fun _ y w ↦ hJc y (mem_univ y) w) hu.contMDiffOn
    (fun s _ t ↦ hu1 (s, t)) (fun z hz ↦ ha z.1 (le_of_lt hz.1) z.2)
    ((hE.mono_set (prod_mono Iio_subset_Iic_self subset_rfl)).lintegral_lt_top.ne) hlim

/-! ### One partial diffeomorphism around the whole limit loop -/

section PartialDiffeomorph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : WithTop ℕ∞}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n}

omit [FiniteDimensional ℝ E] in
/-- **`C¹` convergence through one partial diffeomorphism along a filter.** Let `x` be a `C¹` loop
of period one, `Φ` a `C¹` partial diffeomorphism from `M` to a normed space whose source contains
every `x t`, `l` a filter on `ℝ`, and `U ∈ l` an open set. Suppose that `u` is `C¹` on `U × ℝ` and
of period one in `t` there, and that for every `t₀` the loops `u (s, ·)` converge to `x` in `C¹`
in the chart `φ = extChartAt I (x t₀)` near `t₀`, as
`exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer` concludes. Then, for `s` far out along
`l`, every `u (s, t)` lies in the source of `Φ`, and
`‖Φ (u (s, t)) - Φ (x t)‖ + ‖d(Φ ∘ u)(s, t) - dt ⊗ (Φ ∘ x)'(t)‖ → 0` along `l`, uniformly in
`t ∈ ℝ`. -/
theorem eventually_mem_source_and_loopC1Dist_le_of_extChartAt (hn : 1 ≤ n)
    (hx : ContMDiff 𝓘(ℝ) I 1 x) (hxper : Periodic x 1) (hxΦ : ∀ t, x t ∈ Φ.source)
    {l : Filter ℝ} {U : Set ℝ} (hU : IsOpen U) (hlU : U ∈ l)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (U ×ˢ univ))
    (hper : ∀ s ∈ U, Periodic (fun t ↦ u (s, t)) 1)
    (hloc : TendstoLoopC1 I u x l) :
    (∀ᶠ s in l, ∀ t, u (s, t) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in l, ∀ t, loopC1Dist Φ u x s t ≤ ε := by
  have hUo : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  -- The loop `x`, read in `Φ`, is `C¹`, and `x ∘ Prod.snd` is `C¹`.
  have hΦx : ContDiff ℝ 1 (Φ ∘ x) := contDiffOn_univ.1
    (Φ.contDiffOn_comp_of_contMDiffOn hn hx.contMDiffOn fun t _ ↦ hxΦ t)
  have hxs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (x ∘ Prod.snd) := hx.comp contDiff_snd.contMDiff
  -- For every `ε`, the estimate holds near every `t₀`.
  have hnear {ε : ℝ} (hε : 0 < ε) (t₀ : ℝ) : ∀ᶠ p : ℝ × ℝ in l ×ˢ 𝓝 t₀, u p ∈ Φ.source ∧
      loopC1Dist Φ u x p.1 p.2 ≤ ε := by
    obtain ⟨ρ, hρ, hsrc, hconv⟩ := tendstoLoopC1_iff.1 hloc t₀
    set e := extChartAt I (x t₀)
    have hI : Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
    -- The loop `x`, read in the chart, is `C¹` near `t₀`.
    have hO : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source (x t₀)).preimage hx.continuous
    have ht₀ : t₀ ∈ x ⁻¹' e.source := mem_extChartAt_source (x t₀)
    have hex : ContDiffOn ℝ 1 (e ∘ x) (x ⁻¹' e.source) := contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_extChartAt (n := 1) (x := x t₀)).comp hx.contMDiffOn fun t ht ↦ by
        rwa [← extChartAt_source I])
    -- The derivative of `(s, t) ↦ φ (x t)` is `dt ⊗ (φ ∘ x)'(t)`, near `t₀`.
    have hdex : ∀ᶠ p : ℝ × ℝ in l ×ˢ 𝓝 t₀, fderiv ℝ (e ∘ (x ∘ Prod.snd)) p =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) p.2) := by
      filter_upwards [tendsto_snd.eventually (hO.mem_nhds ht₀)] with p hp
      rw [← Function.comp_assoc]
      exact ((hex.differentiableOn one_ne_zero _ hp).differentiableAt
        (hO.mem_nhds hp)).hasDerivAt.hasFDerivAt_comp_snd.fderiv
    have hBc : Tendsto (fun p : ℝ × ℝ ↦
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) p.2)) (l ×ˢ 𝓝 t₀)
        (𝓝 ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) t₀))) := by
      have : Continuous fun v : E ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := by fun_prop
      exact this.continuousAt.tendsto.comp
        (((hex.continuousOn_deriv_of_isOpen hO le_rfl).continuousAt
          (hO.mem_nhds ht₀)).tendsto.comp tendsto_snd)
    obtain ⟨h₁, h₂⟩ := Φ.eventually_mem_source_and_tendsto_of_extChartAt hn (hxΦ t₀)
      (v := x ∘ Prod.snd)
      ((Eventually.prod_inl hlU (𝓝 t₀)).mono fun p hp ↦
        (hu.contMDiffAt (hUo.mem_nhds ⟨hp, mem_univ _⟩)).mdifferentiableAt one_ne_zero)
      (Eventually.of_forall fun p ↦ (hxs p).mdifferentiableAt one_ne_zero)
      ((hsrc.prod_mk hI).mono fun p hp ↦ hp.1 p.2 hp.2)
      ((hx.continuous.tendsto t₀).comp tendsto_snd) (hBc.congr' (hdex.mono fun _ h ↦ h.symm))
      ((Metric.tendsto_nhds.2 fun δ hδ ↦
        ((Metric.tendstoUniformlyOn_iff.1 hconv δ hδ).prod_mk hI).mono fun p hp ↦ by
          rw [dist_comm]; exact hp.1 p.2 hp.2).congr' (hdex.mono fun p h ↦ by
            rw [loopC1Dist_def, Prod.mk.eta, ← h]; rfl))
    refine h₁.and ((h₂.eventually (eventually_le_nhds hε)).mono fun p hp ↦ ?_)
    have hdΦ : fderiv ℝ ((Φ ∘ x) ∘ Prod.snd) p =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (Φ ∘ x) p.2) :=
      (hΦx.differentiable one_ne_zero p.2).hasDerivAt.hasFDerivAt_comp_snd.fderiv
    rw [loopC1Dist_def, Prod.mk.eta]
    rwa [← Function.comp_assoc, hdΦ] at hp
  -- By compactness, it holds on `[0, 1]`, and by periodicity in `t`, everywhere.
  have hall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in l, ∀ t, u (s, t) ∈ Φ.source ∧
      loopC1Dist Φ u x s t ≤ ε := by
    have hK := isCompact_Icc.mem_prod_nhdsSet_of_forall (K := Icc (0 : ℝ) 1) (l := l)
      fun t _ ↦ hnear hε t
    filter_upwards [Eventually.curry hK, hlU] with s hs hsU t
    have hP : Periodic (fun t ↦ u (s, t) ∈ Φ.source ∧
        loopC1Dist Φ u x s t ≤ ε) 1 := fun t ↦ by
      have hst : ((s, t) : ℝ × ℝ) + (0, 1) = (s, t + 1) := by ext <;> simp
      -- Near `(s, t)`, `u` has period one in its second variable.
      have hps : (fun z ↦ u (z + (0, 1))) =ᶠ[𝓝 (s, t)] u := by
        filter_upwards [hUo.mem_nhds ⟨hsU, mem_univ t⟩] with z hz
        have hz₁ : z + (0, 1) = (z.1, z.2 + 1) := by ext <;> simp
        rw [hz₁]
        exact hper z.1 hz.1 z.2
      have hu₁ : u (s, t + 1) = u (s, t) := hst ▸ hps.eq_of_nhds
      have hfd : fderiv ℝ (Φ ∘ u) (s, t + 1) = fderiv ℝ (Φ ∘ u) (s, t) := by
        rw [← hst, ← fderiv_comp_add_right]
        exact (hps.fun_comp Φ).fderiv_eq
      simp only [loopC1Dist_def, hu₁, hfd, hxper t, (hxper.comp Φ).deriv t]
    obtain ⟨y, hy, hty⟩ := hP.exists_mem_Ico₀ one_pos t
    rw [hty]
    exact hs.self_of_nhdsSet y (Ico_subset_Icc_self hy)
  exact ⟨(hall one_pos).mono fun s hs t ↦ (hs t).1,
    fun ε hε ↦ (hall hε).mono fun s hs t ↦ (hs t).2⟩

/-- **`C¹` convergence through one partial diffeomorphism at the positive end of a Floer
half-cylinder.** Under the hypotheses of
`tendstoLoopC1_of_floer_of_tendsto_atTop`, let the limit loop `x`
be `C¹`, and let `Φ` be a `C¹` partial diffeomorphism from `M` to a normed space whose source
contains every `x t`. Then, for `s` large, every `u (s, t)` lies in the source of `Φ`, and
`‖Φ (u (s, t)) - Φ (x t)‖ + ‖d(Φ ∘ u)(s, t) - dt ⊗ (Φ ∘ x)'(t)‖ → 0` as `s → ∞`, uniformly in
`t ∈ ℝ`. With `ξ = Φ ∘ x`, and `loopC1Dist` unfolded by `loopC1Dist_def`, these are the hypotheses
`hsrc₁` and `hconv₁` of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`. -/
theorem eventually_mem_source_and_loopC1Dist_le_of_floer_of_tendsto_atTop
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
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, loopC1Dist Φ u x s t ≤ ε :=
  eventually_mem_source_and_loopC1Dist_le_of_extChartAt hn hx
    (.of_tendsto_prod ((eventually_gt_atTop a).mono hper) hlim) hxΦ isOpen_Ioi (Ioi_mem_atTop a)
    (hu.of_le (by simp)) hper
      (tendstoLoopC1_of_floer_of_tendsto_atTop hω hH hHper hJ hX he he_inj hde hc hJc hu hper hfl hE
        hlim)

/-- **`C¹` convergence through one partial diffeomorphism at the negative end of a Floer
half-cylinder.** Under the hypotheses of
`tendstoLoopC1_of_floer_of_tendsto_atBot`, let the limit loop `x`
be `C¹`, and let `Φ` be a `C¹` partial diffeomorphism from `M` to a normed space whose source
contains every `x t`. Then, for `s` large, every `u (-s, t)` lies in the source of `Φ`, and, with
`v (s, t) = u (-s, t)`, `‖Φ (v (s, t)) - Φ (x t)‖ + ‖d(Φ ∘ v)(s, t) - dt ⊗ (Φ ∘ x)'(t)‖ → 0` as
`s → ∞`, uniformly in `t ∈ ℝ`. With `ξ = Φ ∘ x`, and `loopC1Dist` unfolded by `loopC1Dist_def`,
these are the hypotheses `hsrc₀` and `hconv₀` of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`.
-/
theorem eventually_mem_source_and_loopC1Dist_le_of_floer_of_tendsto_atBot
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
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
        loopC1Dist Φ (fun z : ℝ × ℝ ↦ u (-z.1, z.2)) x s t ≤ ε := by
  obtain ⟨hsrc, hconv⟩ :=
    eventually_mem_source_and_loopC1Dist_le_of_extChartAt hn hx
      (.of_tendsto_prod ((eventually_lt_atBot a).mono hper) hlim) hxΦ isOpen_Iio
      (Iio_mem_atBot a) (hu.of_le (by simp)) hper
        (tendstoLoopC1_of_floer_of_tendsto_atBot hω hH hHper hJ hX he he_inj hde hc hJc hu hper hfl
          hE hlim)
  refine ⟨tendsto_neg_atTop_atBot.eventually hsrc, fun ε hε ↦ ?_⟩
  -- Reflecting `s` composes the derivative with `(s, t) ↦ (-s, t)`, which fixes `dt`.
  filter_upwards [tendsto_neg_atTop_atBot.eventually (hconv ε hε)] with s hs t
  have h := hs t
  rw [loopC1Dist_def] at h ⊢
  exact (add_le_add le_rfl (norm_fderiv_comp_neg_fst_sub_snd_smulRight (u := Φ ∘ u) (z := (s, t))
    _).le).trans h

end PartialDiffeomorph

end SymplecticGeometry.Floer

end
