/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Tendsto
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Covariant derivatives along the coordinate lines under `C¹` convergence of loops

Let `z ↦ (u z, ξ z)` be a `C¹` cylinder in the tangent bundle `TM` whose loops converge in `C¹`
to a `C¹` loop `t ↦ (γ t, η t)` in `TM`, in the sense of `Floer.TendstoLoopC1 I.tangent`, as `s`
runs along a filter `l`. For a continuous connection on `TM`, this file shows that the covariant
derivatives of `ξ` along the coordinate lines of `u` converge to those of the stationary
cylinder `(s, t) ↦ (γ t, η t)`, jointly as `s` runs along `l` and `t → t₀`, in the tangent
bundle: along the lines `t ↦ u (s, t)` to the covariant derivative of `η` along `γ` at `t₀`, and
along the lines `s ↦ u (s, t)` to `0`.

Both follow from `CovariantDerivative.tendsto_alongCurve_of_tendsto_deriv`, which reads the
covariant derivatives in the one chart of `TM` at `(γ t₀, η t₀)`: there they are given by the
derivatives of the cylinder read in that chart, whose convergence in each direction is what the
`C¹` distance `loopC1Dist` controls (`tendsto_fderiv_apply_of_tendstoUniformlyOn_loopC1Dist`).
The limit along the first coordinate lines is the covariant derivative at `t₀` along the constant
curve `s ↦ γ t₀` of the constant field `s ↦ η t₀`, which is `0` by Tau Ceti's
`CovariantDerivative.alongCurve_const_const`.

## Main results

* `Floer.TendstoLoopC1.tendsto_alongCurve_snd`: the covariant derivatives along the second
  coordinate lines converge to the covariant derivative of `η` along `γ`.
* `Floer.TendstoLoopC1.tendsto_alongCurve_fst`: the covariant derivatives along the first
  coordinate lines converge to `0`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Bundle CovariantDerivative Filter TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 0] {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)}
  {γ : ℝ → M} {η : ∀ t, TangentSpace I (γ t)} {l : Filter ℝ}

/-- The derivative of a `C¹` curve read in the extended chart at one of its points `x t₀` is
continuous at `t₀`. -/
private theorem continuousAt_deriv_extChartAt_comp {N E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {x : ℝ → N} (hx : ContMDiff 𝓘(ℝ) J 1 x) (t₀ : ℝ) :
    ContinuousAt (deriv (extChartAt J (x t₀) ∘ x)) t₀ := by
  have hO : IsOpen (x ⁻¹' (extChartAt J (x t₀)).source) :=
    (isOpen_extChartAt_source _).preimage hx.continuous
  exact ((hx.contDiffOn_extChartAt_comp _).continuousOn_deriv_of_isOpen hO le_rfl).continuousAt
    (hO.mem_nhds (mem_extChartAt_source _))

/-- **Covariant derivatives along the second coordinate lines pass to `C¹` limits of loops.**
Let `cov` be a continuous connection on `TM`, `z ↦ (u z, ξ z)` a `C¹` cylinder in `TM` and
`t ↦ (γ t, η t)` a `C¹` loop in `TM`, such that the loops of the cylinder converge to that loop
in `C¹` in the charts of `TM`, as `s` runs along `l`. Then for every `t₀` the covariant
derivative at `t` of `ξ (s, ·)` along `u (s, ·)` tends to that of `η` along `γ` at `t₀`, in the
tangent bundle, as `s` runs along `l` and `t → t₀`. -/
theorem TendstoLoopC1.tendsto_alongCurve_snd
    (h : TendstoLoopC1 I.tangent (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, η t⟩) l)
    (hU : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M)))
    (hX : ContMDiff 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, η t⟩ : TangentBundle I M))) (t₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ (⟨u p,
        cov.alongCurve (fun t ↦ u (p.1, t)) (fun t ↦ ξ (p.1, t)) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨γ t₀, cov.alongCurve γ η t₀⟩) := by
  set U : ℝ × ℝ → TangentBundle I M := fun z ↦ ⟨u z, ξ z⟩
  set X : ℝ → TangentBundle I M := fun t ↦ ⟨γ t, η t⟩
  set φ := extChartAt I.tangent (X t₀)
  obtain ⟨ρ, hρ, hsrc, hconv⟩ := tendstoLoopC1_iff.1 h t₀
  have hIcc : Set.Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hsrc' : ∀ᶠ p in l ×ˢ 𝓝 t₀, U p ∈ φ.source := mem_prod_iff_right.2 ⟨_, hIcc, hsrc⟩
  have hd := tendsto_fderiv_apply_of_tendstoUniformlyOn_loopC1Dist hIcc hconv
    (continuousAt_deriv_extChartAt_comp hX t₀) (0, 1)
  rw [one_smul] at hd
  refine cov.tendsto_alongCurve_of_tendsto_deriv (c := fun p t ↦ U (p.1, t)) (τ := Prod.snd)
    (c₀ := X) (Eventually.of_forall fun p ↦ (hU.mdifferentiable one_ne_zero _).comp p.2
      (hasDerivAt_prodMk_right p.1 p.2).differentiableAt.mdifferentiableAt)
    (hX.mdifferentiable one_ne_zero t₀) (h.tendsto hX.continuous.continuousAt) (hd.congr' ?_)
  filter_upwards [hsrc'] with ⟨s, t⟩ hp
  have hdiff : DifferentiableAt ℝ (φ ∘ U) (s, t) :=
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_extChartAt
      (by simpa [φ] using hp)).comp _ (hU.mdifferentiable one_ne_zero _))
  exact (hasDerivAt_slice_right hdiff).deriv.symm

/-- **Covariant derivatives along the first coordinate lines pass to `C¹` limits of loops.**
Let `cov` be a continuous connection on `TM`, `z ↦ (u z, ξ z)` a `C¹` cylinder in `TM` and
`t ↦ (γ t, η t)` a `C¹` loop in `TM`, such that the loops of the cylinder converge to that loop
in `C¹` in the charts of `TM`, as `s` runs along `l`. Then for every `t₀` the covariant
derivative at `s` of `ξ (·, t)` along `u (·, t)` tends to `0 ∈ T_{γ t₀} M`, in the tangent
bundle, as `s` runs along `l` and `t → t₀`. This limit is the covariant derivative along the
first coordinate lines of the stationary cylinder `(s, t) ↦ (γ t, η t)` at `(s, t₀)` (Tau Ceti's
`CovariantDerivative.alongCurve_const_const`). -/
theorem TendstoLoopC1.tendsto_alongCurve_fst
    (h : TendstoLoopC1 I.tangent (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, η t⟩) l)
    (hU : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M)))
    (hX : ContMDiff 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, η t⟩ : TangentBundle I M))) (t₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ (⟨u p,
        cov.alongCurve (fun s ↦ u (s, p.2)) (fun s ↦ ξ (s, p.2)) p.1⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨γ t₀, 0⟩) := by
  set U : ℝ × ℝ → TangentBundle I M := fun z ↦ ⟨u z, ξ z⟩
  set X : ℝ → TangentBundle I M := fun t ↦ ⟨γ t, η t⟩
  set φ := extChartAt I.tangent (X t₀)
  obtain ⟨ρ, hρ, hsrc, hconv⟩ := tendstoLoopC1_iff.1 h t₀
  have hIcc : Set.Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hsrc' : ∀ᶠ p in l ×ˢ 𝓝 t₀, U p ∈ φ.source := mem_prod_iff_right.2 ⟨_, hIcc, hsrc⟩
  have hd := tendsto_fderiv_apply_of_tendstoUniformlyOn_loopC1Dist hIcc hconv
    (continuousAt_deriv_extChartAt_comp hX t₀) (1, 0)
  rw [zero_smul, ← deriv_const (0 : ℝ) (φ (X t₀))] at hd
  have hlim := cov.tendsto_alongCurve_of_tendsto_deriv (c := fun p s ↦ U (s, p.2)) (τ := Prod.fst)
    (c₀ := fun _ ↦ X t₀) (τ₀ := 0) (Eventually.of_forall fun p ↦
      (hU.mdifferentiable one_ne_zero _).comp p.1
        (hasDerivAt_prodMk_left p.1 p.2).differentiableAt.mdifferentiableAt)
    mdifferentiableAt_const (h.tendsto hX.continuous.continuousAt) (hd.congr' ?_)
  · simpa only [alongCurve_const_const] using hlim
  filter_upwards [hsrc'] with ⟨s, t⟩ hp
  have hdiff : DifferentiableAt ℝ (φ ∘ U) (s, t) :=
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_extChartAt
      (by simpa [φ] using hp)).comp _ (hU.mdifferentiable one_ne_zero _))
  exact (hasDerivAt_slice_left hdiff).deriv.symm

end SymplecticGeometry.Floer

end
