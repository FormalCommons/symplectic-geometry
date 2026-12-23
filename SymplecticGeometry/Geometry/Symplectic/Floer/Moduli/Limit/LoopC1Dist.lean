/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Line

/-!
# The `C¹` distance, read through a map, between a cylinder and a loop

For a cylinder `u : ℝ × ℝ → M`, a loop `x : ℝ → M` and a map `φ : M → V` to a normed space, such
as a chart `extChartAt I p` or a partial diffeomorphism, `loopC1Dist φ u x s t` is
`‖φ (u (s, t)) - φ (x t)‖ + ‖d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)‖`. Where `φ ∘ x` is differentiable
at `t`, the second linear map is the derivative at `(s, t)` of the stationary cylinder
`(s, t) ↦ φ (x t)`, so this is the `C¹` distance at `(s, t)` between `u` and that cylinder, read
through `φ`. The loops `u (s, ·)` converge to `x` in `C¹` through `φ` on a set `S` of times, as `s`
runs along a filter `l`, when `loopC1Dist φ u x` tends to `0` along `l`, uniformly on `S`; this is
the form in which the convergence at the ends of a Floer trajectory is stated.

## Main results

* `loopC1Dist_nonneg`, `norm_sub_le_loopC1Dist`, `norm_fderiv_sub_le_loopC1Dist`: the distance is
  nonnegative, and bounds the distance of the values and that of the derivatives.
* `norm_fderiv_apply_sub_deriv_le_loopC1Dist`: it bounds the distance between the derivatives
  along `t`, `∂_t (φ ∘ u) (s, t)` and `(φ ∘ x)'(t)`.
* `eventually_norm_sub_le_and_norm_fderiv_apply_sub_le`: uniform convergence of the distance to `0`
  makes both of these distances eventually small, uniformly in `t`.
* `tendstoUniformlyOn_loopC1Dist_iff`: the distance tends to `0` uniformly on `S` if and only if
  the values `φ (u (s, t))` and the derivatives `d(φ ∘ u)(s, t)` converge uniformly on `S`;
  `tendsto_loopC1Dist_prod_nhds`: if `S` is a neighbourhood of `t₀`, the distance then tends to
  `0` jointly as `s` runs along the filter and `t → t₀`.
* `loopC1Dist_add_one`: for a cylinder and a loop of period one in `t`, the distance has period
  one in `t`, and `tendstoUniformlyOn_loopC1Dist_Icc_add_one` carries its uniform convergence
  to `0` from `[a, b]` over to `[a + 1, b + 1]`.
* `loopC1Dist_comp_neg_fst`: reflecting the cylinder in `s` reflects the distance.
* `TendstoLoopC1`: the loops `u (s, ·)` converge to `x` in `C¹` in the extended charts at the
  points of `x`, as `s` runs along a filter; `tendstoLoopC1_iff` unfolds it, and
  `TendstoLoopC1.comp_neg_fst` turns convergence as `s → +∞` into that of the reflected cylinder
  as `s → -∞`.
* `tendsto_of_tendstoUniformlyOn_loopC1Dist`, `TendstoLoopC1.tendsto`: this convergence, in one
  chart or in the charts at all the points of `x`, makes `u (s, t)` tend to `x t₀` as `t → t₀`.
* `tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist`, `TendstoLoopC1.tendsto_tangentBundle`:
  for a `C¹` cylinder and a `C¹` loop, it also makes the velocity of `u (s, ·)` at `t` tend to
  that of `x` at `t₀`, in the tangent bundle. The velocity of a curve is read in the chart at
  `x t₀` as the derivative of the curve read in that chart (Tau Ceti's
  `TauCeti.tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp`).

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Filter

namespace SymplecticGeometry.Floer

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `C¹` distance at `(s, t)`, read through `φ : M → V`, between a cylinder `u : ℝ × ℝ → M`
and a loop `x : ℝ → M`: the norm of `φ (u (s, t)) - φ (x t)` plus the operator norm of
`d(φ ∘ u)(s, t) - dt ⊗ (φ ∘ x)'(t)`. Where `φ ∘ x` is differentiable at `t`, the linear map
`dt ⊗ (φ ∘ x)'(t)` is the derivative at `(s, t)` of the stationary cylinder `(s, t) ↦ φ (x t)`. -/
noncomputable def loopC1Dist (φ : M → V) (u : ℝ × ℝ → M) (x : ℝ → M) (s t : ℝ) : ℝ :=
  ‖φ (u (s, t)) - φ (x t)‖ +
    ‖fderiv ℝ (φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (φ ∘ x) t)‖

variable {φ : M → V} {u : ℝ × ℝ → M} {x : ℝ → M}

theorem loopC1Dist_def (s t : ℝ) :
    loopC1Dist φ u x s t = ‖φ (u (s, t)) - φ (x t)‖ +
      ‖fderiv ℝ (φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (φ ∘ x) t)‖ :=
  (rfl)

theorem loopC1Dist_nonneg (s t : ℝ) : 0 ≤ loopC1Dist φ u x s t := by
  rw [loopC1Dist_def]
  positivity

/-- The `C¹` distance bounds the distance of the values. -/
theorem norm_sub_le_loopC1Dist (s t : ℝ) : ‖φ (u (s, t)) - φ (x t)‖ ≤ loopC1Dist φ u x s t := by
  rw [loopC1Dist_def]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The `C¹` distance bounds the distance of the derivatives. -/
theorem norm_fderiv_sub_le_loopC1Dist (s t : ℝ) :
    ‖fderiv ℝ (φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (φ ∘ x) t)‖ ≤
      loopC1Dist φ u x s t := by
  rw [loopC1Dist_def]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- The `C¹` distance bounds the distance between the derivative of `φ ∘ u` along `t` at
`(s, t)` and the derivative of `φ ∘ x` at `t`. -/
theorem norm_fderiv_apply_sub_deriv_le_loopC1Dist (s t : ℝ) :
    ‖fderiv ℝ (φ ∘ u) (s, t) (0, 1) - deriv (φ ∘ x) t‖ ≤ loopC1Dist φ u x s t := by
  rw [← TauCeti.stdComplexLineImag_eq]
  exact ((fderiv ℝ (φ ∘ u) (s, t)).norm_apply_stdComplexLineImag_sub_le _).trans
    (norm_fderiv_sub_le_loopC1Dist s t)

/-- If the `C¹` distance through `φ` between `u (s, ·)` and `x` tends to `0` along `l`, uniformly
on `S`, then for every `ε > 0`, for `s` far out along `l`, the distances
`‖φ (u (s, t)) - φ (x t)‖` and `‖∂_t (φ ∘ u) (s, t) - (φ ∘ x)'(t)‖` are at most `ε` for all
`t ∈ S`. -/
theorem eventually_norm_sub_le_and_norm_fderiv_apply_sub_le {l : Filter ℝ} {S : Set ℝ}
    (h : TendstoUniformlyOn (loopC1Dist φ u x) 0 l S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ S, ‖φ (u (s, t)) - φ (x t)‖ ≤ ε ∧
      ‖fderiv ℝ (φ ∘ u) (s, t) (0, 1) - deriv (φ ∘ x) t‖ ≤ ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with s hs t ht
  have h := hs t ht
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (loopC1Dist_nonneg s t)] at h
  exact ⟨(norm_sub_le_loopC1Dist s t).trans h.le,
    (norm_fderiv_apply_sub_deriv_le_loopC1Dist s t).trans h.le⟩

/-- The `C¹` distance through `φ` between `u (s, ·)` and `x` tends to `0` along `l`, uniformly on
`S`, if and only if, along `l` and uniformly on `S`, the values `φ (u (s, t))` converge to
`φ (x t)` and the derivatives `d(φ ∘ u)(s, t)` converge to `dt ⊗ (φ ∘ x)'(t)`. -/
theorem tendstoUniformlyOn_loopC1Dist_iff {l : Filter ℝ} {S : Set ℝ} :
    TendstoUniformlyOn (loopC1Dist φ u x) 0 l S ↔
      TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) (φ ∘ x) l S ∧
        TendstoUniformlyOn (fun s t ↦ fderiv ℝ (φ ∘ u) (s, t))
          (fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (φ ∘ x) t)) l S := by
  simp only [Metric.tendstoUniformlyOn_iff, Pi.zero_apply, dist_zero_left,
    Real.norm_of_nonneg (loopC1Dist_nonneg _ _)]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, fun ⟨h₁, h₂⟩ ε hε ↦ ?_⟩
  · filter_upwards [h ε hε] with s hs t ht
    rw [dist_comm, dist_eq_norm, Function.comp_apply]
    exact (norm_sub_le_loopC1Dist s t).trans_lt (hs t ht)
  · filter_upwards [h ε hε] with s hs t ht
    rw [dist_comm, dist_eq_norm]
    exact (norm_fderiv_sub_le_loopC1Dist s t).trans_lt (hs t ht)
  · filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with s hs₁ hs₂ t ht
    have hv := hs₁ t ht
    have hd := hs₂ t ht
    rw [dist_comm, dist_eq_norm, Function.comp_apply] at hv
    rw [dist_comm, dist_eq_norm] at hd
    rw [loopC1Dist_def]
    linarith

open scoped Topology in
/-- If the `C¹` distance through `φ` between `u (s, ·)` and `x` tends to `0` along `l`, uniformly
on a neighbourhood `S` of `t₀`, then `loopC1Dist φ u x s t` tends to `0` as `s` runs along `l` and
`t → t₀`. -/
theorem tendsto_loopC1Dist_prod_nhds {l : Filter ℝ} {S : Set ℝ} {t₀ : ℝ} (hS : S ∈ 𝓝 t₀)
    (h : TendstoUniformlyOn (loopC1Dist φ u x) 0 l S) :
    Tendsto (fun p : ℝ × ℝ ↦ loopC1Dist φ u x p.1 p.2) (l ×ˢ 𝓝 t₀) (𝓝 0) :=
  (tendsto_prod_principal_iff.2 h).mono_left (prod_mono le_rfl (le_principal_iff.2 hS))

/-- If the cylinder `u` and the loop `x` have period one in `t`, then so has the `C¹` distance
between them, read through any `φ`. -/
theorem loopC1Dist_add_one (hu : ∀ s t, u (s, t + 1) = u (s, t)) (hx : ∀ t, x (t + 1) = x t)
    (s t : ℝ) : loopC1Dist φ u x s (t + 1) = loopC1Dist φ u x s t := by
  have hu' : (fun z : ℝ × ℝ ↦ (φ ∘ u) (z + (0, 1))) = φ ∘ u := by
    funext ⟨r, t⟩
    simp [Prod.mk_add_mk, hu]
  have hx' : (fun t ↦ (φ ∘ x) (t + 1)) = φ ∘ x := by
    funext t
    simp [hx]
  have hd : fderiv ℝ (φ ∘ u) ((s, t) + (0, 1)) = fderiv ℝ (φ ∘ u) (s, t) := by
    rw [← fderiv_comp_add_right, hu']
  have hd' : deriv (φ ∘ x) (t + 1) = deriv (φ ∘ x) t := by
    rw [← deriv_comp_add_const, hx']
  rw [loopC1Dist_def, loopC1Dist_def, hu, hx, hd', ← hd]
  simp

/-- If the cylinder `u` and the loop `x` have period one in `t`, then the `C¹` distance between
them tends to `0` uniformly on `[a + 1, b + 1]` as soon as it does on `[a, b]`. -/
theorem tendstoUniformlyOn_loopC1Dist_Icc_add_one (hu : ∀ s t, u (s, t + 1) = u (s, t))
    (hx : ∀ t, x (t + 1) = x t) {l : Filter ℝ} {a b : ℝ}
    (h : TendstoUniformlyOn (loopC1Dist φ u x) 0 l (Set.Icc a b)) :
    TendstoUniformlyOn (loopC1Dist φ u x) 0 l (Set.Icc (a + 1) (b + 1)) := by
  have hF : (fun s ↦ loopC1Dist φ u x s ∘ (· - 1)) = loopC1Dist φ u x := by
    funext s t
    simpa using (loopC1Dist_add_one (φ := φ) hu hx s (t - 1)).symm
  have := h.comp (· - 1)
  rwa [hF, Pi.zero_comp, Set.preimage_sub_const_Icc] at this

/-- Reflecting the cylinder in `s` reflects the `C¹` distance: the distance between the cylinder
`(s, t) ↦ u (-s, t)` and `x` at `(s, t)` is that between `u` and `x` at `(-s, t)`. -/
theorem loopC1Dist_comp_neg_fst (s t : ℝ) :
    loopC1Dist φ (fun z : ℝ × ℝ ↦ u (-z.1, z.2)) x s t = loopC1Dist φ u x (-s) t := by
  rw [loopC1Dist_def, loopC1Dist_def]
  exact congrArg _ (TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight (u := φ ∘ u) (z := (s, t)) _)

/-! ### Convergence in `C¹` in the charts at the points of the limit loop -/

section TendstoLoopC1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- The loops `u (s, ·)` of a cylinder `u : ℝ × ℝ → M` converge to the loop `x : ℝ → M` in `C¹`,
as `s` runs along the filter `l`, in the extended charts at the points of `x`: for every `t₀`
there is `ρ > 0` such that, with `φ = extChartAt I (x t₀)`, for `s` far out along `l` every
`u (s, t)` with `t ∈ [t₀ - ρ, t₀ + ρ]` lies in the source of `φ`, and `loopC1Dist φ u x` tends
to `0` along `l`, uniformly on `[t₀ - ρ, t₀ + ρ]`. With `l = atBot` or `atTop`, this is the
form of the convergence at the ends of a Floer trajectory. -/
def TendstoLoopC1 (I : ModelWithCorners ℝ E H) (u : ℝ × ℝ → M) (x : ℝ → M) (l : Filter ℝ) :
    Prop :=
  ∀ t₀, ∃ ρ > 0, (∀ᶠ s in l, ∀ t ∈ Set.Icc (t₀ - ρ) (t₀ + ρ),
      u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
    TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 l (Set.Icc (t₀ - ρ) (t₀ + ρ))

theorem tendstoLoopC1_iff {I : ModelWithCorners ℝ E H} {l : Filter ℝ} :
    TendstoLoopC1 I u x l ↔ ∀ t₀, ∃ ρ > 0, (∀ᶠ s in l, ∀ t ∈ Set.Icc (t₀ - ρ) (t₀ + ρ),
        u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
      TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 l
        (Set.Icc (t₀ - ρ) (t₀ + ρ)) :=
  Iff.rfl

/-- **Convergence in `C¹` of the reflected cylinder.** If the loops of `u` converge to `x` in `C¹`
in local charts along `l`, then those of the cylinder `(s, t) ↦ u (-s, t)` converge to `x` along
every filter `l'` that `s ↦ -s` sends to `l`; so convergence as `s → +∞` becomes convergence as
`s → -∞`. -/
theorem TendstoLoopC1.comp_neg_fst {I : ModelWithCorners ℝ E H} {l l' : Filter ℝ}
    (h : TendstoLoopC1 I u x l) (hl : Tendsto Neg.neg l' l) :
    TendstoLoopC1 I (fun z : ℝ × ℝ ↦ u (-z.1, z.2)) x l' := by
  intro t₀
  obtain ⟨ρ, hρ, hsrc, hc⟩ := h t₀
  refine ⟨ρ, hρ, hl.eventually hsrc, fun U hU ↦ ?_⟩
  filter_upwards [hl.eventually (hc U hU)] with s hs t ht
  rw [loopC1Dist_comp_neg_fst]
  exact hs t ht

open scoped Topology in
/-- **`C¹` convergence of loops in a chart gives convergence of their points.** Suppose that, as
`s` runs along a filter `l`, the points `u (s, t)` eventually lie in the source of the extended
chart `e` at `x t₀` for `t ∈ [t₀ - ρ, t₀ + ρ]`, and the `C¹` distance `loopC1Dist e u x` tends to
`0` uniformly there. If `x` is continuous at `t₀`, then `u (s, t)` tends to `x t₀` as `s` runs
along `l` and `t → t₀`. -/
theorem tendsto_of_tendstoUniformlyOn_loopC1Dist {I : ModelWithCorners ℝ E H} {l : Filter ℝ}
    {t₀ ρ : ℝ} (hρ : 0 < ρ) (hx : ContinuousAt x t₀)
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Set.Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x t₀)).source)
    (hconv : TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 l
      (Set.Icc (t₀ - ρ) (t₀ + ρ))) :
    Tendsto u (l ×ˢ 𝓝 t₀) (𝓝 (x t₀)) := by
  set e := extChartAt I (x t₀)
  have hIcc : Set.Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hsrc' : ∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ e.source := by
    filter_upwards [hsrc.prod_mk hIcc] with p hp
    exact hp.1 p.2 hp.2
  -- The points read in the chart converge, jointly in `s` and `t → t₀`.
  have hd : Tendsto (fun p : ℝ × ℝ ↦ e (u p) - e (x p.2)) (l ×ˢ 𝓝 t₀) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun p ↦ norm_sub_le_loopC1Dist p.1 p.2) (tendsto_loopC1Dist_prod_nhds hIcc hconv))
  have hxv : Tendsto (fun p : ℝ × ℝ ↦ e (x p.2)) (l ×ˢ 𝓝 t₀) (𝓝 (e (x t₀))) :=
    ((continuousAt_extChartAt (x t₀)).comp hx).tendsto.comp tendsto_snd
  have hval : Tendsto (fun p ↦ e (u p)) (l ×ˢ 𝓝 t₀) (𝓝 (e (x t₀))) := by
    simpa using hd.add hxv
  exact ((chartAt H (x t₀)).tendsto_extend_comp_iff (I := I)
    (by simpa [e, extChartAt_source] using hsrc') (mem_chart_source H (x t₀))).1 hval

open scoped Topology in
/-- If the loops `u (s, ·)` converge to a loop `x` in `C¹` in the charts at the points of `x`, as
`s` runs along `l`, and `x` is continuous at `t₀`, then `u (s, t)` tends to `x t₀` as `s` runs
along `l` and `t → t₀`. -/
theorem TendstoLoopC1.tendsto {I : ModelWithCorners ℝ E H} {l : Filter ℝ}
    (h : TendstoLoopC1 I u x l) {t₀ : ℝ} (hx : ContinuousAt x t₀) :
    Tendsto u (l ×ˢ 𝓝 t₀) (𝓝 (x t₀)) := by
  obtain ⟨ρ, hρ, hsrc, hconv⟩ := tendstoLoopC1_iff.1 h t₀
  exact tendsto_of_tendstoUniformlyOn_loopC1Dist hρ hx hsrc hconv

open scoped Manifold Topology
open TauCeti TauCeti.Manifold

/-- **`C¹` convergence of loops in a chart gives convergence of their velocities in the tangent
bundle.** Let `u` be a `C¹` cylinder and `x` a `C¹` loop, and suppose that, as `s` runs along a
filter `l`, the points `u (s, t)` eventually lie in the source of the extended chart `e` at
`x t₀` for `t ∈ [t₀ - ρ, t₀ + ρ]`, and the `C¹` distance `loopC1Dist e u x` tends to `0` uniformly
there. Then the points `u (s, t)` with their velocities along `t` tend to `x t₀` with its velocity,
in the tangent bundle, as `s` runs along `l` and `t → t₀`. -/
theorem tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] {l : Filter ℝ} {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hx : ContMDiff 𝓘(ℝ) I 1 x)
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Set.Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x t₀)).source)
    (hconv : TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 l
      (Set.Icc (t₀ - ρ) (t₀ + ρ))) :
    Tendsto (fun p : ℝ × ℝ ↦
      (⟨u p, curveVelocity I (fun t ↦ u (p.1, t)) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨x t₀, curveVelocity I x t₀⟩) := by
  -- The points converge.
  have hbase : Tendsto u (l ×ˢ 𝓝 t₀) (𝓝 (x t₀)) :=
    tendsto_of_tendstoUniformlyOn_loopC1Dist hρ hx.continuous.continuousAt hsrc hconv
  set e := extChartAt I (x t₀)
  have hIcc : Set.Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  -- The distance tends to `0` jointly in `s` and `t → t₀`.
  have hd : Tendsto (fun p : ℝ × ℝ ↦ loopC1Dist e u x p.1 p.2) (l ×ˢ 𝓝 t₀) (𝓝 0) :=
    tendsto_loopC1Dist_prod_nhds hIcc hconv
  have hsrc' : ∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ e.source := by
    filter_upwards [hsrc.prod_mk hIcc] with p hp
    exact hp.1 p.2 hp.2
  -- The loop read in the chart is `C¹` near `t₀`.
  have hO : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source _).preimage hx.continuous
  have ht₀ : x ⁻¹' e.source ∈ 𝓝 t₀ := hO.mem_nhds (mem_extChartAt_source _)
  have hex : ContDiffOn ℝ 1 (e ∘ x) (x ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp hx.contMDiffOn
      fun _ h ↦ by simpa [e] using h)
  have hsnd : Tendsto (fun p : ℝ × ℝ ↦ p.2) (l ×ˢ 𝓝 t₀) (𝓝 t₀) := tendsto_snd
  have hxd := ((hex.continuousOn_deriv_of_isOpen hO le_rfl).continuousAt ht₀).tendsto.comp hsnd
  simp only [curveVelocity_apply]
  refine tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp
    (Q := fun (p : ℝ × ℝ) t ↦ u (p.1, t)) (z := Prod.snd) hx.continuous.continuousAt
    (mem_extChartAt_source _) (Eventually.of_forall fun p : ℝ × ℝ ↦
      (hu.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous fun t : ℝ ↦ (p.1, t))).continuousAt) hbase 1 ?_
  simp only [fderiv_apply_one_eq_deriv]
  -- The derivatives along `t` converge.
  have hder : Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ (e ∘ u) p (0, 1)) (l ×ˢ 𝓝 t₀)
      (𝓝 (deriv (e ∘ x) t₀)) := by
    have h0 : Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ (e ∘ u) p (0, 1) - deriv (e ∘ x) p.2)
        (l ×ˢ 𝓝 t₀) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun p ↦ norm_fderiv_apply_sub_deriv_le_loopC1Dist p.1 p.2) hd)
    simpa using h0.add hxd
  refine hder.congr' ?_
  filter_upwards [hsrc'] with ⟨s, t⟩ hp
  have hdiff : DifferentiableAt ℝ (e ∘ u) (s, t) :=
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_extChartAt
      (by simpa [e] using hp)).comp _ (hu.mdifferentiable one_ne_zero _))
  exact (hasDerivAt_slice_right hdiff).deriv.symm

/-- **`C¹` convergence of loops in charts gives convergence of their velocities in the tangent
bundle.** If the loops `u (s, ·)` of a `C¹` cylinder converge to a `C¹` loop `x` in `C¹` in the
charts at the points of `x`, as `s` runs along `l`, then for every `t₀` the points `u (s, t)` with
their velocities along `t` tend to `x t₀` with its velocity, in the tangent bundle, as `s` runs
along `l` and `t → t₀`. -/
theorem TendstoLoopC1.tendsto_tangentBundle {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {l : Filter ℝ} (h : TendstoLoopC1 I u x l) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hx : ContMDiff 𝓘(ℝ) I 1 x) (t₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
      (⟨u p, curveVelocity I (fun t ↦ u (p.1, t)) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨x t₀, curveVelocity I x t₀⟩) := by
  obtain ⟨ρ, hρ, hsrc, hconv⟩ := tendstoLoopC1_iff.1 h t₀
  exact tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist hρ hu hx hsrc hconv

end TendstoLoopC1

end SymplecticGeometry.Floer

end
