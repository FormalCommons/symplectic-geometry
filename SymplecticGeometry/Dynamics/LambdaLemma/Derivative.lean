/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.GraphTransform
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SymplecticGeometry.Analysis.Normed.Operator.ConeGraph
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound
import TauCeti.Analysis.Calculus.FDeriv.Submodule

/-!
# The box estimates for derivatives

Let `F` be a map of `Eₛ × Eᵤ` with the box estimates `SymplecticGeometry.BoxEstimates F r k ε B`
of the λ-lemma. This file shows that at a point of the open box where `F` is differentiable, its
derivative `D` satisfies the same Lipschitz estimates as linear bounds. So, under the conditions
`m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S` of `SymplecticGeometry.FlowBoxEstimates`, `D` keeps
the cone of vectors `v` with `‖v.1‖ ≤ S ‖v.2‖`. When `Eᵤ` is finite-dimensional, `D` therefore
maps the graph `{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` onto the graph of
another such linear map. Without the second condition, and when `0 < m`, `D` still maps such a
graph onto the graph of a linear map of norm at most `(k S + ε) / m`: this is the slope recursion.
This is the step of the λ-lemma that follows the tangent spaces of a disc.

## Main results

* `SymplecticGeometry.BoxEstimates.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt`:
  the derivative at a point of the open box satisfies `‖(D v).1‖ ≤ k ‖v.1‖ + ε ‖v.2‖` and
  `‖(D v).2 - B v.2‖ ≤ ε (‖v.1‖ + ‖v.2‖)`.
* `SymplecticGeometry.BoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt`: under the
  conditions `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S'`, the derivative maps the cone
  `‖v.1‖ ≤ S ‖v.2‖` into the cone of slope `S'` and multiplies the norm of the unstable part of
  its vectors by at least `m`.
* `SymplecticGeometry.BoxEstimates.exists_map_range_prod_eq_of_hasFDerivAt`: the slope recursion.
  When `Eᵤ` is finite-dimensional, `0 < m` and `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹`, the derivative at a
  point of the open box maps the graph of a linear map of norm at most `S` onto the graph of one
  of norm at most `(k S + ε) / m`. It applies
  `ContinuousLinearMap.exists_map_range_prod_eq_of_mapsTo_cone`, with the two slopes `S` and
  `(k S + ε) / m`, so no condition `k S + ε ≤ m S` is needed.
  `SymplecticGeometry.BoxEstimates.exists_map_range_prod_eq_of_hasFDerivAt_of_snd_eq_zero` is the
  same on the stable axis `y = 0`, for every slope, as soon as `m + ε ≤ ‖B⁻¹‖⁻¹`.
* `SymplecticGeometry.BoxEstimates.mapsConeGraphs_of_hasFDerivAt`: when `Eᵤ` is
  finite-dimensional and `0 < m`, the derivative of `F` at a point of the open box maps the graph
  of each linear map of norm at most `S` onto the graph of another
  (`ContinuousLinearMap.MapsConeGraphs`). It applies
  `ContinuousLinearMap.mapsConeGraphs_of_mapsTo_cone`, which gives this for every linear
  map of `Eₛ × Eᵤ` that keeps that cone and sends no vector `v` of it with `v.2 ≠ 0` to one with
  `(D v).2 = 0`. Here it follows from the slope recursion, since `k S + ε ≤ m S` gives
  `(k S + ε) / m ≤ S`.
* `SymplecticGeometry.BoxEstimates.mapsConeGraphs_of_hasFDerivAt_of_snd_eq_zero`: at a point of
  the open box on the stable axis `y = 0`, which `F` keeps, the derivative keeps graphs of every
  slope `R` with `k R + ε ≤ m R`, as soon as `0 < m` and `m + ε ≤ ‖B⁻¹‖⁻¹`. There
  `m ‖v.2‖ ≤ ‖(D v).2‖` holds for every vector `v`
  (`SymplecticGeometry.BoxEstimates.mul_norm_snd_le_norm_snd_apply_of_hasFDerivAt`), not only for
  those of the cone, so no condition ties `ε` to the slope.

## Implementation notes

The estimates on the derivative follow from those of `F` along the line `t ↦ p + t v`, by Mathlib's
`HasFDerivAt.hasLineDerivAt` and `HasDerivAt.le_of_lipschitzOn`. The cone step for vectors
`SymplecticGeometry.mul_norm_snd_le_and_norm_fst_le` then gives the cone estimate. Tau Ceti's
cone step `TauCeti.hadamardPerron_cone_step` (`TauCeti/Dynamics/HadamardPerron/Cone.lean`) bounds
the error of both components by the same multiple of `‖v.1‖ + ‖v.2‖` and asks for another
smallness condition, so it does not give the conditions of `SymplecticGeometry.FlowBoxEstimates`.

The proof of `SymplecticGeometry.BoxEstimates.snd_apply_mk_zero_of_hasFDerivAt` applies Tau Ceti's
`HasFDerivAt.apply_eq_zero_of_eventually_eq_zero` to the kernel of `Prod.snd`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ]
  [NormedSpace ℝ Eᵤ] {F : Eₛ × Eᵤ → Eₛ × Eᵤ} {B : Eᵤ ≃L[ℝ] Eᵤ} {r : ℝ} {k ε : ℝ≥0}
  {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {p : Eₛ × Eᵤ}

/-- At a point `p` of the open box where `F` has derivative `D`, the box estimates of `F` give
`‖(D v).1‖ ≤ k ‖v.1‖ + ε ‖v.2‖` and `‖(D v).2 - B v.2‖ ≤ ε (‖v.1‖ + ‖v.2‖)` for every vector
`v`. -/
theorem BoxEstimates.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt
    (hF : BoxEstimates F r k ε B) (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r)
    (hD : HasFDerivAt F D p) (v : Eₛ × Eᵤ) :
    ‖(D v).1‖ ≤ k * ‖v.1‖ + ε * ‖v.2‖ ∧ ‖(D v).2 - B v.2‖ ≤ ε * (‖v.1‖ + ‖v.2‖) := by
  -- The times at which the line `t ↦ p + t v` lies in the box form a neighbourhood of `0`.
  have hs : {t : ℝ | p + t • v ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r} ∈ 𝓝 0 :=
    (Continuous.tendsto' (by fun_prop) 0 p (by simp)).eventually
      (prod_mem_nhds (closedBall_mem_nhds_of_mem hp.1) (closedBall_mem_nhds_of_mem hp.2))
  -- `HasLineDerivAt` is by definition the derivative of `t ↦ F (p + t v)` at `0`.
  have hl : HasDerivAt (fun t : ℝ ↦ F (p + t • v)) (D v) 0 := hD.hasLineDerivAt v
  constructor
  · have hd : HasDerivAt (fun t : ℝ ↦ (F (p + t • v)).1) (D v).1 0 :=
      (ContinuousLinearMap.fst ℝ Eₛ Eᵤ).hasFDerivAt.comp_hasDerivAt _ hl
    have hlip : LipschitzOnWith (k * ‖v.1‖₊ + ε * ‖v.2‖₊) (fun t : ℝ ↦ (F (p + t • v)).1)
        {t : ℝ | p + t • v ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r} := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      have h := hF.norm_fst_sub_le _ ha _ hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs] at h
      simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
      linarith
    simpa using hd.le_of_lipschitzOn hs hlip
  · have hd : HasDerivAt (fun t : ℝ ↦ (F (p + t • v)).2 - t • B v.2) ((D v).2 - B v.2) 0 := by
      refine HasDerivAt.sub ?_ (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (B v.2))
      exact (ContinuousLinearMap.snd ℝ Eₛ Eᵤ).hasFDerivAt.comp_hasDerivAt _ hl
    have hlip : LipschitzOnWith (ε * (‖v.1‖₊ + ‖v.2‖₊))
        (fun t : ℝ ↦ (F (p + t • v)).2 - t • B v.2)
        {t : ℝ | p + t • v ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r} := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      have h := hF.norm_snd_sub_sub_le _ ha _ hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, map_smul] at h
      have he : (F (p + a • v)).2 - a • B v.2 - ((F (p + b • v)).2 - b • B v.2) =
          (F (p + a • v)).2 - (F (p + b • v)).2 - (a - b) • B v.2 := by
        rw [sub_smul]; abel
      rw [dist_eq_norm, he]
      simp only [NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, Real.dist_eq]
      linarith
    simpa using hd.le_of_lipschitzOn hs hlip

/-- **The cone step for derivatives.** Let `F` satisfy the box estimates with
`m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S'`, and let `D` be its derivative at a point of the
open box. Then `D` maps every vector `v` of the unstable cone `‖v.1‖ ≤ S ‖v.2‖` to a vector of the
cone `‖w.1‖ ≤ S' ‖w.2‖`, and `m ‖v.2‖ ≤ ‖(D v).2‖`. -/
theorem BoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt (hF : BoxEstimates F r k ε B)
    (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (hD : HasFDerivAt F D p) {m S S' : ℝ≥0}
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S')
    {v : Eₛ × Eᵤ} (hv : ‖v.1‖ ≤ S * ‖v.2‖) :
    m * ‖v.2‖ ≤ ‖(D v).2‖ ∧ ‖(D v).1‖ ≤ S' * ‖(D v).2‖ :=
  have h := hF.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt hp hD v
  mul_norm_snd_le_and_norm_fst_le hmS hS h.1 h.2 hv

/-- **The slope recursion for derivatives.** Let `Eᵤ` be finite-dimensional, let `F` satisfy the
box estimates with `0 < m` and `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹`, and let `D` be its derivative at a point
of the open box. Then `D` maps the graph `{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with
`‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ (k S + ε) / m`. -/
theorem BoxEstimates.exists_map_range_prod_eq_of_hasFDerivAt [FiniteDimensional ℝ Eᵤ]
    (hF : BoxEstimates F r k ε B) (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r)
    (hD : HasFDerivAt F D p) {m S : ℝ≥0} (hm : 0 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) {τ : Eᵤ →L[ℝ] Eₛ} (hτ : ‖τ‖₊ ≤ S) :
    ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ (k * S + ε) / m ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
  have hS : k * S + ε ≤ m * ((k * S + ε) / m) := (mul_div_cancel₀ _ hm.ne').ge
  refine D.exists_map_range_prod_eq_of_mapsTo_cone
    (fun v hv ↦ (hF.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt hp hD hmS hS hv).2)
    (fun v hv h0 ↦ ?_) hτ
  have h := (hF.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt hp hD hmS hS hv).1
  rw [h0, norm_zero] at h
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h (by exact_mod_cast hm))
    (norm_nonneg _))

/-- **The derivative keeps graphs of slope at most `S`.** Let `Eᵤ` be finite-dimensional, let `F`
satisfy the box estimates with `0 < m`, `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S`, and let `D`
be its derivative at a point of the open box. Then `D` maps the graph `{(τ u, u)}` of each linear
map `τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S`. -/
theorem BoxEstimates.mapsConeGraphs_of_hasFDerivAt [FiniteDimensional ℝ Eᵤ]
    (hF : BoxEstimates F r k ε B) (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r)
    (hD : HasFDerivAt F D p) {m S : ℝ≥0} (hm : 0 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S) :
    D.MapsConeGraphs S :=
  ContinuousLinearMap.mapsConeGraphs_def.2 fun _ hτ ↦
    (hF.exists_map_range_prod_eq_of_hasFDerivAt hp hD hm hmS hτ).imp fun _ h ↦
      ⟨h.1.trans ((div_le_iff₀' hm).2 hS), h.2⟩

/-- At a point `p` of the open box on the stable axis, `p.2 = 0`, where `F` has derivative `D`,
the derivative keeps the stable axis: `(D (x, 0)).2 = 0` for every `x`. This is because `F` keeps
the stable axis of the box (`SymplecticGeometry.BoxEstimates.snd_apply_zero_right`). -/
theorem BoxEstimates.snd_apply_mk_zero_of_hasFDerivAt (hF : BoxEstimates F r k ε B)
    (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (hp₂ : p.2 = 0) (hD : HasFDerivAt F D p)
    (x : Eₛ) : (D (x, 0)).2 = 0 := by
  -- The unstable component of `F` vanishes on the stable axis near `p`, which is the kernel of
  -- `Prod.snd` through `p`.
  have := ((ContinuousLinearMap.snd ℝ Eₛ Eᵤ).hasFDerivAt.comp p hD)
    |>.apply_eq_zero_of_eventually_eq_zero (S := LinearMap.ker (LinearMap.snd ℝ Eₛ Eᵤ))
      (by simpa using hp₂) ?_ (v := (x, 0)) (by simp)
  · simpa using this
  · have : ∀ᶠ y in 𝓝 p, y.1 ∈ closedBall (0 : Eₛ) r :=
      continuous_fst.continuousAt.eventually (closedBall_mem_nhds_of_mem hp.1)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with ⟨y1, y2⟩ hy hyS
    obtain rfl : y2 = 0 := by simpa using hyS
    exact hF.snd_apply_zero_right y1 hy

/-- At a point `p` of the open box on the stable axis, `p.2 = 0`, where `F` has derivative `D`, if
`m + ε ≤ ‖B⁻¹‖⁻¹`, then `D` multiplies the norm of the unstable part of **every** vector by at least
`m`: `m ‖v.2‖ ≤ ‖(D v).2‖`. -/
theorem BoxEstimates.mul_norm_snd_le_norm_snd_apply_of_hasFDerivAt (hF : BoxEstimates F r k ε B)
    (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (hp₂ : p.2 = 0) (hD : HasFDerivAt F D p)
    {m : ℝ≥0} (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (v : Eₛ × Eᵤ) :
    m * ‖v.2‖ ≤ ‖(D v).2‖ := by
  -- The unstable part of `D v` is that of `D (0, v.2)`, since `D` keeps the stable axis.
  have hv : (D v).2 = (D (0, v.2)).2 := by
    conv_lhs => rw [show v = (v.1, 0) + (0, v.2) by simp]
    rw [map_add, Prod.snd_add, hF.snd_apply_mk_zero_of_hasFDerivAt hp hp₂ hD, zero_add]
  have h := (hF.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt hp hD (0, v.2)).2
  rw [hv]
  exact B.mul_norm_le_norm_of_norm_sub_apply_le hmε (by simpa using h)

/-- **The cone step for derivatives on the stable axis.** Let `F` satisfy the box estimates, let
`D` be its derivative at a point `p` of the open box with `p.2 = 0`, and let `m + ε ≤ ‖B⁻¹‖⁻¹` and
`k R + ε ≤ m R'`. Then `D` maps every vector `v` of the cone `‖v.1‖ ≤ R ‖v.2‖` to a vector of the
cone `‖w.1‖ ≤ R' ‖w.2‖`, and `m ‖v.2‖ ≤ ‖(D v).2‖`.

Off the stable axis,
`SymplecticGeometry.BoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt` asks for
`m + ε (1 + R) ≤ ‖B⁻¹‖⁻¹`, which fails for large `R` when `0 < ε`. When `k ≤ m`, its conditions
`m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S` give those here, with `R' = R`, for every
`R ≥ S`. -/
theorem BoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt_of_snd_eq_zero
    (hF : BoxEstimates F r k ε B) (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (hp₂ : p.2 = 0)
    (hD : HasFDerivAt F D p) {m R R' : ℝ≥0} (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹)
    (hR : k * R + ε ≤ m * R') {v : Eₛ × Eᵤ} (hv : ‖v.1‖ ≤ R * ‖v.2‖) :
    m * ‖v.2‖ ≤ ‖(D v).2‖ ∧ ‖(D v).1‖ ≤ R' * ‖(D v).2‖ :=
  have hy := hF.mul_norm_snd_le_norm_snd_apply_of_hasFDerivAt hp hp₂ hD hmε v
  ⟨hy, norm_fst_le_of_mul_norm_snd_le hR
    (hF.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt hp hD v).1 hy hv⟩

/-- **The slope recursion for derivatives on the stable axis.** Let `Eᵤ` be finite-dimensional,
let `F` satisfy the box estimates with `0 < m` and `m + ε ≤ ‖B⁻¹‖⁻¹`, and let `D` be its
derivative at a point `p` of the open box with `p.2 = 0`. Then, for every `R`, `D` maps the graph
`{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ R` onto the graph of a linear map `τ'`
with `‖τ'‖₊ ≤ (k R + ε) / m`. -/
theorem BoxEstimates.exists_map_range_prod_eq_of_hasFDerivAt_of_snd_eq_zero
    [FiniteDimensional ℝ Eᵤ] (hF : BoxEstimates F r k ε B)
    (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (hp₂ : p.2 = 0) (hD : HasFDerivAt F D p)
    {m R : ℝ≥0} (hm : 0 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) {τ : Eᵤ →L[ℝ] Eₛ}
    (hτ : ‖τ‖₊ ≤ R) :
    ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ (k * R + ε) / m ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
  have hR : k * R + ε ≤ m * ((k * R + ε) / m) := (mul_div_cancel₀ _ hm.ne').ge
  refine D.exists_map_range_prod_eq_of_mapsTo_cone
    (fun v hv ↦
      (hF.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt_of_snd_eq_zero hp hp₂ hD hmε hR hv).2)
    (fun v _ h0 ↦ ?_) hτ
  have h := hF.mul_norm_snd_le_norm_snd_apply_of_hasFDerivAt hp hp₂ hD hmε v
  rw [h0, norm_zero] at h
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h (by exact_mod_cast hm))
    (norm_nonneg _))

/-- **On the stable axis, the derivative keeps graphs of every slope `R` with `k R + ε ≤ m R`.**
Let `Eᵤ` be finite-dimensional, let `F` satisfy the box estimates with `0 < m`,
`m + ε ≤ ‖B⁻¹‖⁻¹` and `k R + ε ≤ m R`, and let `D` be its derivative at a point `p` of the open box
with `p.2 = 0`. Then `D` maps the graph `{(τ u, u)}` of each linear map `τ : Eᵤ →L[ℝ] Eₛ` with
`‖τ‖₊ ≤ R` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ R`. -/
theorem BoxEstimates.mapsConeGraphs_of_hasFDerivAt_of_snd_eq_zero [FiniteDimensional ℝ Eᵤ]
    (hF : BoxEstimates F r k ε B) (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (hp₂ : p.2 = 0)
    (hD : HasFDerivAt F D p) {m R : ℝ≥0} (hm : 0 < m)
    (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hR : k * R + ε ≤ m * R) :
    D.MapsConeGraphs R :=
  ContinuousLinearMap.mapsConeGraphs_def.2 fun _ hτ ↦
    (hF.exists_map_range_prod_eq_of_hasFDerivAt_of_snd_eq_zero hp hp₂ hD hm hmε hτ).imp
      fun _ h ↦ ⟨h.1.trans ((div_le_iff₀' hm).2 hR), h.2⟩

end SymplecticGeometry

end
