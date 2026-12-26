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
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas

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
* `tendstoUniformlyOn_loopC1Dist_iff`: the distance tends to `0` uniformly on `S` if and only if
  the values `φ (u (s, t))` and the derivatives `d(φ ∘ u)(s, t)` converge uniformly on `S`;
  `tendsto_loopC1Dist_prod_nhds`: if `S` is a neighbourhood of `t₀`, the distance then tends to
  `0` jointly as `s` runs along the filter and `t → t₀`, and then so do the derivatives of the
  cylinder in each direction, to those of the stationary cylinder: their difference tends to `0`
  (`tendsto_fderiv_apply_sub_of_tendstoUniformlyOn_loopC1Dist`), and where `(φ ∘ x)'` is
  continuous at `t₀` they converge (`tendsto_fderiv_apply_of_tendstoUniformlyOn_loopC1Dist`).
* `loopC1Dist_comp_neg_fst`: reflecting the cylinder in `s` reflects the distance;
  `loopC1Dist_comp_neg`: so does reflecting the cylinder in `(s, t)` and the loop in `t`.
* `loopC1Dist_eq_of_comp_eq`, `loopC1Dist_comp_le`: the distance depends only on `φ ∘ u` and
  `φ ∘ x`, and following `φ` by a continuous linear map `L` multiplies it by at most `‖L‖`;
  `loopC1Dist_congr_of_eventuallyEq`: at `(s, t)` it depends only on the germ of `u` there.
* `TendstoLoopC1`: the loops `u (s, ·)` converge to `x` in `C¹` in the extended charts at the
  points of `x`, as `s` runs along a filter; `tendstoLoopC1_iff` unfolds it, and
  `TendstoLoopC1.comp_neg_fst` turns convergence as `s → +∞` into that of the reflected cylinder
  as `s → -∞`, and `TendstoLoopC1.congr` carries it to a cylinder with the same germs far out.
* `tendsto_of_tendstoUniformlyOn_loopC1Dist`, `TendstoLoopC1.tendsto`: this convergence, in one
  chart or in the charts at all the points of `x`, makes `u (s, t)` tend to `x t₀` as `t → t₀`;
  so in a Hausdorff space the continuous limit loop is unique (`TendstoLoopC1.unique`).
* `tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist`, `TendstoLoopC1.tendsto_tangentBundle`:
  for a `C¹` cylinder and a `C¹` loop, it also makes the velocity of `u (s, ·)` at `t` tend to
  that of `x` at `t₀`, in the tangent bundle. The velocity of a curve is read in the chart at
  `x t₀` as the derivative of the curve read in that chart (Tau Ceti's
  `TauCeti.tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp`).
  `tendsto_deriv_slice_right_of_tendstoUniformlyOn_loopC1Dist` gives that limit in the chart:
  for a differentiable cylinder, the derivative of `t ↦ φ (u (s, t))` tends to `(φ ∘ x)'(t₀)`,
  and `tendsto_deriv_slice_left_of_tendstoUniformlyOn_loopC1Dist` makes the derivative of
  `s ↦ φ (u (s, t))` tend to `0`. Both use `eventually_differentiableAt_extChartAt_comp`: the
  cylinder read in the chart is differentiable at `(s, t)` for `s` far out and `t` near `t₀`.
* `TendstoLoopC1.of_tangentBundle`: if a differentiable cylinder in the tangent bundle converges
  in `C¹` to a differentiable loop there, its base cylinder converges to the base loop, since the
  chart of the tangent bundle reads the base point through the chart of `M` in its first
  coordinate.
* `TendstoLoopC1.eventually_mem_extChartAt_source`, `TendstoLoopC1.tendsto_fderiv_extChartAt_comp`:
  this convergence puts `u (s, t)` in the source of the chart `φ` at `x t₀` for `s` far out and
  `t` near `t₀`, and makes the derivatives of `φ ∘ u` converge to those of the stationary cylinder
  `(s, t) ↦ φ (x t)`; so the derivatives along the coordinate lines of `φ ∘ u` tend to
  `(φ ∘ x)'(t₀)` along `t` and to `0` along `s`
  (`TendstoLoopC1.tendsto_deriv_extChartAt_comp_slice_right`, `_slice_left`).

The citation of Lecture 1 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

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

open scoped Topology in
/-- If the `C¹` distance through `φ` between `u (s, ·)` and `x` tends to `0` along `l`, uniformly
on a neighbourhood `S` of `t₀`, then for each direction `v` the difference
`d(φ ∘ u)(s, t) v - v.2 • (φ ∘ x)'(t)` tends to `0` as `s` runs along `l` and `t → t₀`. -/
theorem tendsto_fderiv_apply_sub_of_tendstoUniformlyOn_loopC1Dist {l : Filter ℝ} {S : Set ℝ}
    {t₀ : ℝ} (hS : S ∈ 𝓝 t₀) (h : TendstoUniformlyOn (loopC1Dist φ u x) 0 l S) (v : ℝ × ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ (φ ∘ u) p v - v.2 • deriv (φ ∘ x) p.2)
      (l ×ˢ 𝓝 t₀) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun p ↦ ?_) (by simpa using (tendsto_loopC1Dist_prod_nhds hS h).mul_const ‖v‖))
  have hv : fderiv ℝ (φ ∘ u) p v - v.2 • deriv (φ ∘ x) p.2 = (fderiv ℝ (φ ∘ u) p -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (φ ∘ x) p.2)) v := by simp
  rw [hv]
  exact ((fderiv ℝ (φ ∘ u) p - _).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_sub_le_loopC1Dist p.1 p.2) (norm_nonneg v))

open scoped Topology in
/-- If the `C¹` distance through `φ` between `u (s, ·)` and `x` tends to `0` along `l`, uniformly
on a neighbourhood `S` of `t₀`, and the derivative of `φ ∘ x` is continuous at `t₀`, then for each
direction `v` the derivative `d(φ ∘ u)(s, t) v` tends to `v.2 • (φ ∘ x)'(t₀)` as `s` runs along `l`
and `t → t₀`; this limit is the derivative in the direction `v` of the stationary cylinder
`(s, t) ↦ φ (x t)` at `(s, t₀)`. -/
theorem tendsto_fderiv_apply_of_tendstoUniformlyOn_loopC1Dist {l : Filter ℝ} {S : Set ℝ}
    {t₀ : ℝ} (hS : S ∈ 𝓝 t₀) (h : TendstoUniformlyOn (loopC1Dist φ u x) 0 l S)
    (hx : ContinuousAt (deriv (φ ∘ x)) t₀) (v : ℝ × ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ (φ ∘ u) p v) (l ×ˢ 𝓝 t₀)
      (𝓝 (v.2 • deriv (φ ∘ x) t₀)) := by
  simpa using (tendsto_fderiv_apply_sub_of_tendstoUniformlyOn_loopC1Dist hS h v).add
    ((hx.tendsto.comp tendsto_snd).const_smul v.2)

/-- Reflecting the cylinder in `s` reflects the `C¹` distance: the distance between the cylinder
`(s, t) ↦ u (-s, t)` and `x` at `(s, t)` is that between `u` and `x` at `(-s, t)`. -/
theorem loopC1Dist_comp_neg_fst (s t : ℝ) :
    loopC1Dist φ (fun z : ℝ × ℝ ↦ u (-z.1, z.2)) x s t = loopC1Dist φ u x (-s) t := by
  rw [loopC1Dist_def, loopC1Dist_def]
  exact congrArg _ (TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight (u := φ ∘ u) (z := (s, t)) _)

/-- Reflecting both the cylinder and the loop, `(s, t) ↦ (-s, -t)` and `t ↦ -t`, reflects the `C¹`
distance: the distance between `(s, t) ↦ u (-s, -t)` and `t ↦ x (-t)` at `(s, t)` is that between
`u` and `x` at `(-s, -t)`. -/
theorem loopC1Dist_comp_neg (s t : ℝ) :
    loopC1Dist φ (fun z ↦ u (-z)) (fun t ↦ x (-t)) s t = loopC1Dist φ u x (-s) (-t) := by
  rw [loopC1Dist_def, loopC1Dist_def]
  have hu : φ ∘ (fun z ↦ u (-z)) = fun z ↦ (φ ∘ u) (-z) := rfl
  have hx : φ ∘ (fun t ↦ x (-t)) = fun t ↦ (φ ∘ x) (-t) := rfl
  -- both derivatives change sign, so their difference does
  rw [hu, hx, TauCeti.fderiv_comp_neg, deriv_comp_neg, Prod.neg_mk, ← norm_neg (-_ - _)]
  congr 2
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [neg_add_eq_sub]

/-- The `C¹` distance depends on `φ`, `u` and `x` only through `φ ∘ u` and `φ ∘ x`. -/
theorem loopC1Dist_eq_of_comp_eq {N : Type*} {ψ : N → V} {v : ℝ × ℝ → N} {y : ℝ → N}
    (hu : φ ∘ u = ψ ∘ v) (hx : φ ∘ x = ψ ∘ y) :
    loopC1Dist φ u x = loopC1Dist ψ v y := by
  funext s t
  have h₁ := congrFun hu (s, t)
  have h₂ := congrFun hx t
  simp only [Function.comp_apply] at h₁ h₂
  rw [loopC1Dist_def, loopC1Dist_def, hu, hx, h₁, h₂]

open scoped Topology in
/-- The `C¹` distance at `(s, t)` depends on the cylinder only through its germ at `(s, t)`. -/
theorem loopC1Dist_congr_of_eventuallyEq {v : ℝ × ℝ → M} {s t : ℝ} (h : u =ᶠ[𝓝 (s, t)] v) :
    loopC1Dist φ u x s t = loopC1Dist φ v x s t := by
  rw [loopC1Dist_def, loopC1Dist_def, h.eq_of_nhds, (h.fun_comp φ).fderiv_eq]

/-- Composing `φ` with a continuous linear map `L` multiplies the `C¹` distance at `(s, t)` by at
most `‖L‖`, where `φ ∘ u` is differentiable at `(s, t)` and `φ ∘ x` at `t`. -/
theorem loopC1Dist_comp_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    {s t : ℝ} (hu : DifferentiableAt ℝ (φ ∘ u) (s, t)) (hx : DifferentiableAt ℝ (φ ∘ x) t) :
    loopC1Dist (L ∘ φ) u x s t ≤ ‖L‖ * loopC1Dist φ u x s t := by
  have hdu : fderiv ℝ (L ∘ φ ∘ u) (s, t) = L.comp (fderiv ℝ (φ ∘ u) (s, t)) :=
    (L.hasFDerivAt.comp _ hu.hasFDerivAt).fderiv
  have hdx : deriv (L ∘ φ ∘ x) t = L (deriv (φ ∘ x) t) :=
    (L.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt).deriv
  have hsr : (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (L (deriv (φ ∘ x) t)) =
      L.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (φ ∘ x) t)) := by
    ext <;> simp
  rw [loopC1Dist_def, loopC1Dist_def, mul_add, Function.comp_assoc, Function.comp_assoc, hdu, hdx,
    hsr, ← ContinuousLinearMap.comp_sub]
  refine add_le_add ?_ (L.opNorm_comp_le _)
  simpa only [Function.comp_apply, map_sub] using L.le_opNorm (φ (u (s, t)) - φ (x t))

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
/-- **`C¹` convergence depends only on the germs of the cylinder far out.** If the loops of `u`
converge to `x` in `C¹` along `l`, and `v` agrees with `u` near every point `(s, t)` for `s` far
out along `l`, then the loops of `v` converge to `x` in `C¹` along `l`. -/
theorem TendstoLoopC1.congr {I : ModelWithCorners ℝ E H} {l : Filter ℝ} {v : ℝ × ℝ → M}
    (h : TendstoLoopC1 I u x l) (huv : ∀ᶠ s in l, ∀ t, u =ᶠ[𝓝 (s, t)] v) :
    TendstoLoopC1 I v x l := by
  intro t₀
  obtain ⟨ρ, hρ, hsrc, hc⟩ := h t₀
  refine ⟨ρ, hρ, ?_, fun U hU ↦ ?_⟩
  · filter_upwards [hsrc, huv] with s hs hs' t ht
    rw [← (hs' t).eq_of_nhds]
    exact hs t ht
  · filter_upwards [hc U hU, huv] with s hs hs' t ht
    rw [← loopC1Dist_congr_of_eventuallyEq (hs' t)]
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
  have hsrc' : ∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ e.source := mem_prod_iff_right.2 ⟨_, hIcc, hsrc⟩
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

/-- **The `C¹` limit of the loops of a cylinder is unique**: if the loops `u (s, ·)` converge to
two continuous loops `x` and `y` in `C¹` in local charts, along a nontrivial filter, in a Hausdorff
space, then `x = y`. -/
theorem TendstoLoopC1.unique [T2Space M] {I : ModelWithCorners ℝ E H} {l : Filter ℝ} [l.NeBot]
    {y : ℝ → M} (hx : TendstoLoopC1 I u x l) (hy : TendstoLoopC1 I u y l) (hxc : Continuous x)
    (hyc : Continuous y) : x = y :=
  funext fun _ ↦ tendsto_nhds_unique (hx.tendsto hxc.continuousAt) (hy.tendsto hyc.continuousAt)

open scoped Manifold Topology
open TauCeti TauCeti.Manifold

/-- If the points `u (s, t)` of a differentiable cylinder eventually lie in the source of the
extended chart `φ` at `y` for `t` in a neighbourhood `S` of `t₀`, as `s` runs along a filter `l`,
then `φ ∘ u` is differentiable at `(s, t)` for `s` far along `l` and `t` near `t₀`. -/
theorem eventually_differentiableAt_extChartAt_comp {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] {l : Filter ℝ} {S : Set ℝ} {t₀ : ℝ} {y : M} (hS : S ∈ 𝓝 t₀)
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u)
    (hsrc : ∀ᶠ s in l, ∀ t ∈ S, u (s, t) ∈ (extChartAt I y).source) :
    ∀ᶠ p in l ×ˢ 𝓝 t₀, DifferentiableAt ℝ (extChartAt I y ∘ u) p := by
  have hsrc' : ∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ (extChartAt I y).source :=
    mem_prod_iff_right.2 ⟨_, hS, hsrc⟩
  exact hsrc'.mono fun p hp ↦ (hu p).differentiableAt_extChartAt_comp hp

/-- **`C¹` convergence of loops in a chart makes the derivatives along `t` converge.** Let `u` be
a differentiable cylinder and `x` a `C¹` loop, and suppose that, as `s` runs along a filter `l`,
the points `u (s, t)` eventually lie in the source of the extended chart `φ` at `x t₀` for
`t ∈ [t₀ - ρ, t₀ + ρ]`, and the `C¹` distance `loopC1Dist φ u x` tends to `0` uniformly there.
Then the derivative at `t` of `t ↦ φ (u (s, t))` tends to `(φ ∘ x)'(t₀)` as `s` runs along `l`
and `t → t₀`. -/
theorem tendsto_deriv_slice_right_of_tendstoUniformlyOn_loopC1Dist {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] {l : Filter ℝ} {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) (hx : ContMDiff 𝓘(ℝ) I 1 x)
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Set.Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x t₀)).source)
    (hconv : TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 l
      (Set.Icc (t₀ - ρ) (t₀ + ρ))) :
    Tendsto (fun p : ℝ × ℝ ↦ deriv (extChartAt I (x t₀) ∘ fun t ↦ u (p.1, t)) p.2) (l ×ˢ 𝓝 t₀)
      (𝓝 (deriv (extChartAt I (x t₀) ∘ x) t₀)) := by
  have hIcc : Set.Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  -- The derivatives along `t` converge, since `(φ ∘ x)'` is continuous at `t₀`.
  have hder := tendsto_fderiv_apply_of_tendstoUniformlyOn_loopC1Dist hIcc hconv
    (((hx t₀).contDiffAt_extChartAt_comp (mem_extChartAt_source _)).continuousAt_deriv
      one_ne_zero) (0, 1)
  rw [one_smul] at hder
  refine hder.congr' ?_
  filter_upwards [eventually_differentiableAt_extChartAt_comp hIcc hu hsrc] with ⟨s, t⟩ hdiff
  exact (hasDerivAt_slice_right hdiff).deriv.symm

/-- **`C¹` convergence of loops in a chart makes the derivatives along `s` tend to `0`.** Let `u`
be a differentiable cylinder and `x` a loop, and suppose that, as `s` runs along a filter `l`,
the points `u (s, t)` eventually lie in the source of the extended chart `φ` at `x t₀` for
`t ∈ [t₀ - ρ, t₀ + ρ]`, and the `C¹` distance `loopC1Dist φ u x` tends to `0` uniformly there.
Then the derivative at `s` of `s ↦ φ (u (s, t))` tends to `0` as `s` runs along `l` and
`t → t₀`. -/
theorem tendsto_deriv_slice_left_of_tendstoUniformlyOn_loopC1Dist {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] {l : Filter ℝ} {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u)
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Set.Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x t₀)).source)
    (hconv : TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 l
      (Set.Icc (t₀ - ρ) (t₀ + ρ))) :
    Tendsto (fun p : ℝ × ℝ ↦ deriv (extChartAt I (x t₀) ∘ fun s ↦ u (s, p.2)) p.1) (l ×ˢ 𝓝 t₀)
      (𝓝 0) := by
  have hIcc : Set.Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  -- The derivatives along `s` tend to `0`: the term of `(φ ∘ x)'` in `loopC1Dist` vanishes in
  -- the direction `(1, 0)`.
  have hder := tendsto_fderiv_apply_sub_of_tendstoUniformlyOn_loopC1Dist hIcc hconv (1, 0)
  simp only [zero_smul, sub_zero] at hder
  refine hder.congr' ?_
  filter_upwards [eventually_differentiableAt_extChartAt_comp hIcc hu hsrc] with p hdiff
  exact fderiv_apply_mk_one_zero hdiff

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
  simp only [curveVelocity_apply]
  refine tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp
    (Q := fun (p : ℝ × ℝ) t ↦ u (p.1, t)) (z := Prod.snd) hx.continuous.continuousAt
    (mem_extChartAt_source _) (Eventually.of_forall fun p : ℝ × ℝ ↦
      (hu.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous fun t : ℝ ↦ (p.1, t))).continuousAt) hbase 1 ?_
  simp only [fderiv_apply_one_eq_deriv]
  exact tendsto_deriv_slice_right_of_tendstoUniformlyOn_loopC1Dist hρ
    (hu.mdifferentiable one_ne_zero) hx hsrc hconv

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

/-- If the loops `u (s, ·)` converge to a continuous loop `x` in `C¹` in the charts at the points
of `x`, as `s` runs along `l`, then `u (s, t)` eventually lies in the source of the extended chart
at `x t₀`, as `s` runs along `l` and `t → t₀`. -/
theorem TendstoLoopC1.eventually_mem_extChartAt_source {I : ModelWithCorners ℝ E H}
    {l : Filter ℝ} (h : TendstoLoopC1 I u x l) {t₀ : ℝ} (hx : ContinuousAt x t₀) :
    ∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ (extChartAt I (x t₀)).source :=
  h.tendsto hx ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))

/-- **`C¹` convergence of loops makes the derivatives of the cylinder converge in a chart.** If
the loops `u (s, ·)` converge to a `C¹` loop `x` in `C¹` in the charts at the points of `x`, as
`s` runs along `l`, then for each direction `v` the derivative `d(φ ∘ u)(s, t) v`, with `φ` the
extended chart at `x t₀`, tends to `v.2 • (φ ∘ x)'(t₀)` as `s` runs along `l` and `t → t₀`: the
derivative in the direction `v` of the stationary cylinder `(s, t) ↦ φ (x t)` at `(s, t₀)`. -/
theorem TendstoLoopC1.tendsto_fderiv_extChartAt_comp {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] {l : Filter ℝ} (h : TendstoLoopC1 I u x l) (hx : ContMDiff 𝓘(ℝ) I 1 x)
    (t₀ : ℝ) (v : ℝ × ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ (extChartAt I (x t₀) ∘ u) p v) (l ×ˢ 𝓝 t₀)
      (𝓝 (v.2 • deriv (extChartAt I (x t₀) ∘ x) t₀)) := by
  obtain ⟨ρ, hρ, -, hconv⟩ := tendstoLoopC1_iff.1 h t₀
  exact tendsto_fderiv_apply_of_tendstoUniformlyOn_loopC1Dist
    (Icc_mem_nhds (by linarith) (by linarith)) hconv
    (((hx t₀).contDiffAt_extChartAt_comp (mem_extChartAt_source _)).continuousAt_deriv
      one_ne_zero) v

/-- **`C¹` convergence of loops makes the derivatives along `t` converge in a chart.** If the loops
`u (s, ·)` of a differentiable cylinder converge to a `C¹` loop `x` in `C¹` in the charts at the
points of `x`, as `s` runs along `l`, then the derivative at `t` of `t ↦ φ (u (s, t))`, with `φ`
the extended chart at `x t₀`, tends to `(φ ∘ x)'(t₀)` as `s` runs along `l` and `t → t₀`. -/
theorem TendstoLoopC1.tendsto_deriv_extChartAt_comp_slice_right {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] {l : Filter ℝ} (h : TendstoLoopC1 I u x l)
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) (hx : ContMDiff 𝓘(ℝ) I 1 x) (t₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ deriv (extChartAt I (x t₀) ∘ fun t ↦ u (p.1, t)) p.2) (l ×ˢ 𝓝 t₀)
      (𝓝 (deriv (extChartAt I (x t₀) ∘ x) t₀)) := by
  obtain ⟨ρ, hρ, hsrc, hconv⟩ := tendstoLoopC1_iff.1 h t₀
  exact tendsto_deriv_slice_right_of_tendstoUniformlyOn_loopC1Dist hρ hu hx hsrc hconv

/-- **`C¹` convergence of loops makes the derivatives along `s` tend to `0` in a chart.** If the
loops `u (s, ·)` of a differentiable cylinder converge to a loop `x` in `C¹` in the charts at
the points of `x`, as `s` runs along `l`, then the derivative at `s` of `s ↦ φ (u (s, t))`, with
`φ` the extended chart at `x t₀`, tends to `0` as `s` runs along `l` and `t → t₀`. -/
theorem TendstoLoopC1.tendsto_deriv_extChartAt_comp_slice_left {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] {l : Filter ℝ} (h : TendstoLoopC1 I u x l)
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) (t₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ deriv (extChartAt I (x t₀) ∘ fun s ↦ u (s, p.2)) p.1) (l ×ˢ 𝓝 t₀)
      (𝓝 0) := by
  obtain ⟨ρ, hρ, hsrc, hconv⟩ := tendstoLoopC1_iff.1 h t₀
  exact tendsto_deriv_slice_left_of_tendstoUniformlyOn_loopC1Dist hρ hu hsrc hconv

/-- **`C¹` convergence of loops in the tangent bundle gives that of the base loops.** If the loops
of a cylinder `z ↦ (u z, ξ z)` in the tangent bundle converge in `C¹` to a loop
`t ↦ (x t, η t)`, in the charts of the tangent bundle at the points of the loop, as `s` runs along
`l`, and both maps are differentiable, then the loops `u (s, ·)` converge to `x` in `C¹` in the
charts of `M`. -/
theorem TendstoLoopC1.of_tangentBundle {I : ModelWithCorners ℝ E H} [IsManifold I 2 M]
    {l : Filter ℝ} {ξ : ∀ z, TangentSpace I (u z)} {η : ∀ t, TangentSpace I (x t)}
    (h : TendstoLoopC1 I.tangent (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M))
      (fun t ↦ ⟨x t, η t⟩) l)
    (hU : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I.tangent (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M)))
    (hX : MDifferentiable 𝓘(ℝ) I.tangent (fun t ↦ (⟨x t, η t⟩ : TangentBundle I M))) :
    TendstoLoopC1 I u x l := by
  intro t₀
  obtain ⟨ρ, hρ, hsrc, hconv⟩ := h t₀
  set U : ℝ × ℝ → TangentBundle I M := fun z ↦ ⟨u z, ξ z⟩
  set X : ℝ → TangentBundle I M := fun t ↦ ⟨x t, η t⟩
  set eT := extChartAt I.tangent (X t₀)
  set e := extChartAt I (x t₀)
  -- The chart of the tangent bundle reads the base point, in its first coordinate, through the
  -- chart of `M`, and has the preimage of its source as source.
  have hsrcT (p : TangentBundle I M) : p ∈ eT.source ↔ p.proj ∈ e.source := by
    simp [eT, e, X]
  have hfst (p : TangentBundle I M) : ContinuousLinearMap.fst ℝ E E (eT p) = e p.proj := by
    simp [eT, e, X]
  have hd : loopC1Dist e u x = loopC1Dist (ContinuousLinearMap.fst ℝ E E ∘ eT) U X :=
    loopC1Dist_eq_of_comp_eq (funext fun z ↦ (hfst (U z)).symm)
      (funext fun t ↦ (hfst (X t)).symm)
  -- Shrink the interval so that the limit loop stays in the source of the chart.
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (((isOpen_extChartAt_source (I := I.tangent) (X t₀)).preimage hX.continuous).mem_nhds
      (mem_extChartAt_source (X t₀)))
  have hr := min_le_left ρ (δ / 2)
  have hr' := min_le_right ρ (δ / 2)
  have hsub : Set.Icc (t₀ - min ρ (δ / 2)) (t₀ + min ρ (δ / 2)) ⊆ Set.Icc (t₀ - ρ) (t₀ + ρ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hX₀ {t : ℝ} (ht : t ∈ Set.Icc (t₀ - min ρ (δ / 2)) (t₀ + min ρ (δ / 2))) :
      X t ∈ eT.source := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨min ρ (δ / 2), lt_min hρ (half_pos hδ), ?_, ?_⟩
  · filter_upwards [hsrc] with s hs t ht
    exact (hsrcT _).1 (hs t (hsub ht))
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  filter_upwards [hconv ε hε, hsrc] with s hs hs' t ht
  simp only [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (loopC1Dist_nonneg _ _)] at hs ⊢
  have hdU : DifferentiableAt ℝ (eT ∘ U) (s, t) :=
    (hU _).differentiableAt_extChartAt_comp (hs' t (hsub ht))
  have hdX : DifferentiableAt ℝ (eT ∘ X) t := (hX _).differentiableAt_extChartAt_comp (hX₀ ht)
  rw [hd]
  calc loopC1Dist (ContinuousLinearMap.fst ℝ E E ∘ eT) U X s t
      ≤ ‖ContinuousLinearMap.fst ℝ E E‖ * loopC1Dist eT U X s t := loopC1Dist_comp_le _ hdU hdX
    _ ≤ 1 * loopC1Dist eT U X s t :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ..) (loopC1Dist_nonneg _ _)
    _ < ε := by rw [one_mul]; exact hs t (hsub ht)

end TendstoLoopC1

end SymplecticGeometry.Floer

end
