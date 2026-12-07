/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import SymplecticGeometry.Geometry.Manifold.IsManifold.ChartBall

/-!
# Forms scaled by a flow vanish along its stable sets

Let `φ` be a flow of `ℝ` on a boundaryless manifold `M` by differentiable time maps, and `σ` a
continuous `k`-form with `φ_t^* σ = e^t σ` for every time `t`. Let `γ : N → M` be differentiable
at `y`, with `γ y` in the stable set of a point `p`. If, for each tangent vector `v` at `y`, the
derivative at `y` of `z ↦ e (φ_t (γ z))` on `v` is bounded for all large `t`, where `e` is the
extended chart at `p`, then `γ^* σ` vanishes at `y`
(`Flow.mpullback_eq_zero_of_mpullback_eq_exp_smul`).
This is the case `γ_t = φ_t ∘ γ` of a statement about any family of maps `γ_t : N → M`: if
`γ_t y` tends to `p`, the derivatives of `e ∘ γ_t` at `y` are bounded on each tangent vector for
all large `t`, and `γ_t^* σ = e^t γ₀^* σ` at `y`, then `γ₀^* σ` vanishes at `y`
(`TauCeti.RoughForm.mpullback_eq_zero_of_tendsto_of_mpullback_eq_exp_smul`). The family need not
come from a flow on `M`, nor `σ` be scaled on all of `M`; this serves for forms defined only near
a stable disc, which their Liouville flow scales only along the disc.

The value of `γ₀^* σ` at `y` on vectors `v i` is `e^{-t}` times the value of `σ` read in the
chart at `γ_t y` on the vectors `d(e ∘ γ_t) (v i)`. For large `t` that point is near `p`, where
the form read in the chart is bounded, and those vectors are bounded by hypothesis, so the value
is zero.

Weinstein structures use this, with the scaling of `ω` and `ι_X ω` by their Liouville flow, for
the isotropy of the stable sets of their critical points, as in Proposition 11.9 (b) and
Lemma 11.13 (a) of Cieliebak and Eliashberg.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Filter Metric Set TauCeti
open scoped Manifold Topology

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

namespace TauCeti.RoughForm

/-- **A form scaled by `e^t` along a family of maps with bounded derivatives vanishes.** Let `σ`
be a continuous `k`-form, and `γ₀ : N → M` and `γ t : N → M`, for `t : ℝ`, maps such that for all
large `t` the map `γ t` is differentiable at `y` and `(γ t)^* σ = e^t γ₀^* σ` at `y`, and such that
`γ t y` tends to `p` as `t → ∞`. Suppose that for each tangent vector `v` at `y` the derivative of
`e ∘ γ t` at `y` on `v`, for `e` the extended chart at `p`, is bounded for all large `t`. Then the
pullback of `σ` by `γ₀` vanishes at `y`. -/
theorem mpullback_eq_zero_of_tendsto_of_mpullback_eq_exp_smul {k : ℕ} {σ : RoughForm I M ℝ k}
    (hσ : IsSmoothForm I 0 σ) {p : M} {γ₀ : N → M} {γ : ℝ → N → M} {y : N}
    (hγ : ∀ᶠ t in atTop, MDifferentiableAt I' I (γ t) y)
    (hp : Tendsto (fun t ↦ γ t y) atTop (𝓝 p))
    (hσt : ∀ᶠ t in atTop, mpullback I' I (γ t) σ y = Real.exp t • mpullback I' I γ₀ σ y)
    (hb : ∀ v : TangentSpace I' y, ∃ C, ∀ᶠ t in atTop,
      ‖mvfderiv I' (fun z ↦ extChartAt I p (γ t z)) y v‖ ≤ C) :
    mpullback I' I γ₀ σ y = 0 := by
  set e := extChartAt I p with he
  ext v
  rw [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  set c := mpullback I' I γ₀ σ y v
  choose C hC using fun i ↦ hb (v i)
  obtain ⟨r, hr, B, -, -, hσB⟩ := hσ.exists_ball_norm_inChartAt_le p
  -- For large `t`, the point `γ t y` is in the chart, near `p`.
  have hev : ∀ᶠ t in atTop, γ t y ∈ e.source ∧ e (γ t y) ∈ ball (e p) r :=
    (hp.eventually (SymplecticGeometry.chartBall_mem_nhds I p hr)).mono
      fun _ h ↦ (SymplecticGeometry.mem_chartBall_iff I).1 h
  -- There, `e^t c` is the value of the form read in the chart on bounded vectors.
  have hle : ∀ᶠ t in atTop, Real.exp t * |c| ≤ B * ∏ i, C i := by
    filter_upwards [hev, hγ, hσt, eventually_all.2 hC] with t ⟨hs, hball⟩ hγt hσt' hCt
    have hes : MDifferentiableAt I 𝓘(ℝ, E) e (γ t y) :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])
    have heq : Real.exp t * c = σ.inChartAt p (e (γ t y))
        fun i ↦ mvfderiv I' (fun z ↦ e (γ t z)) y (v i) := by
      have h := congrArg (fun α ↦ α v) hσt'
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
      rw [← h, mpullback_apply, RoughForm.apply_eq_inChartAt_mvfderiv σ hs]
      congr 1
      funext i
      -- `mvfderiv_comp` is stated for `e ∘ γ t`; `← Function.comp_def` fails here, since its
      -- motive is not type correct.
      rw [show (fun z ↦ e (γ t z)) = e ∘ γ t from rfl, mvfderiv_comp y hes hγt,
        ContinuousLinearMap.comp_apply, he]
    calc Real.exp t * |c| = ‖Real.exp t * c‖ := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos t)]
      _ ≤ ‖σ.inChartAt p (e (γ t y))‖ * ∏ i, C i := by
          rw [heq]
          exact ContinuousAlternatingMap.le_opNorm_mul_prod_of_le _ hCt
      _ ≤ B * ∏ i, C i :=
          mul_le_mul_of_nonneg_right (hσB _ hball)
            (Finset.prod_nonneg fun i _ ↦ (norm_nonneg _).trans (hCt i))
  -- So `e^t |c|` is bounded as `t → ∞`, which forces `c = 0`.
  by_contra hc
  have htop : Tendsto (fun t ↦ Real.exp t * |c|) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_mul_const (abs_pos.2 hc)
  obtain ⟨t, ht, ht'⟩ := ((htop.eventually_gt_atTop (B * ∏ i, C i)).and hle).exists
  exact (ht.trans_le ht').false

end TauCeti.RoughForm

namespace Flow

/-- **A forward derivative bound kills a form that a flow scales by `e^t`.** Let `φ` be a flow
by differentiable time maps, and `σ` a continuous `k`-form with `φ_t^* σ = e^t σ` for every time
`t`. Let `γ : N → M` be differentiable at `y`, with `γ y` in the stable set of `p`, and suppose
that for each tangent vector `v` at `y` the derivative of `z ↦ e (φ_t (γ z))` at `y` on `v`, for
`e` the extended chart at `p`, is bounded for all large `t`. Then the pullback of `σ` by `γ`
vanishes at `y`. -/
theorem mpullback_eq_zero_of_mpullback_eq_exp_smul (φ : Flow ℝ M)
    (hφ : ∀ t, MDifferentiable I I (φ t)) {k : ℕ} {σ : RoughForm I M ℝ k}
    (hσ : IsSmoothForm I 0 σ) (hσt : ∀ t, mpullback I I (φ t) σ = Real.exp t • σ)
    {p : M} {γ : N → M} {y : N} (hγ : MDifferentiableAt I' I γ y) (hy : γ y ∈ φ.stableSet p)
    (hb : ∀ v : TangentSpace I' y, ∃ C, ∀ᶠ t in atTop,
      ‖mvfderiv I' (fun z ↦ extChartAt I p (φ t (γ z))) y v‖ ≤ C) :
    mpullback I' I γ σ y = 0 :=
  RoughForm.mpullback_eq_zero_of_tendsto_of_mpullback_eq_exp_smul (γ := fun t z ↦ φ t (γ z)) hσ
    (Eventually.of_forall fun t ↦ (hφ t _).comp y hγ) (Flow.mem_stableSet.1 hy)
    (Eventually.of_forall fun t ↦ by
      -- `mpullback_comp_at` is stated for `φ t ∘ γ`; `← Function.comp_def` fails here, since
      -- its motive is not type correct.
      rw [show (fun z ↦ φ t (γ z)) = φ t ∘ γ from rfl, mpullback_comp_at hγ (hφ t _), hσt t,
        mpullback_smul, Pi.smul_apply])
    hb

end Flow

end
