/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Second-order expansions and the sign of a function near a point

Two estimates on a real function near `0` in a normed space, at second order.

The first, `ContDiffAt.isLittleO_comp_sub_sub_fderiv_fderiv`, expands a `C²` function `φ` with a
critical point `w₀` along a map `ψ` tangent to the identity with `ψ 0 = w₀`:
`φ (ψ z) - φ w₀ - D²φ(w₀) z z / 2 = o(‖z‖²)`. It is Tau Ceti's Taylor expansion
`ContDiffAt.isLittleO_sub_taylor_two` composed with `ψ`, the error from replacing `ψ z - w₀` by
`z` in the quadratic term being bounded by Mathlib's `IsBoundedBilinearMap.isBigO_comp`.

The second, `Asymptotics.IsLittleO.exists_pos_forall_pos_of_mul_norm_sq_le`, gives the sign of a
function `Φ` with `Φ z - B z z = o(‖z‖²)` for a bilinear form `B` positive definite on the range
of a linear map `P`: `Φ` is positive at the points `z` near `0` whose component `P z` dominates
the component `(1 - P) z` by a fixed factor.
-/

public section

open Asymptotics Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Second-order expansion through a map tangent to the identity.** Let `φ` be `C²` at `w₀`
with vanishing derivative there, and let `ψ` send `0` to `w₀` with derivative the identity at
`0`. Then `φ (ψ z) - φ w₀ - D²φ(w₀) z z / 2 = o(‖z‖²)` at `0`. -/
theorem ContDiffAt.isLittleO_comp_sub_sub_fderiv_fderiv {φ : E → ℝ} {w₀ : E}
    (hφ : ContDiffAt ℝ 2 φ w₀)
    (hφ' : fderiv ℝ φ w₀ = 0) {ψ : E → E}
    (hψ : HasFDerivAt ψ (ContinuousLinearMap.id ℝ E) 0) (hψ0 : ψ 0 = w₀) :
    (fun z ↦ φ (ψ z) - φ w₀ - (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ φ) w₀ z z) =o[𝓝 0]
      fun z ↦ ‖z‖ ^ 2 := by
  set H := fderiv ℝ (fderiv ℝ φ) w₀
  have hT : Tendsto ψ (𝓝 0) (𝓝 w₀) := hψ0 ▸ hψ.continuousAt.tendsto
  have hO : (fun z ↦ ψ z - w₀) =O[𝓝 0] fun z ↦ z := by
    simpa [hψ0] using hψ.isBigO_sub
  have hd : (fun z ↦ ψ z - w₀ - z) =o[𝓝 0] fun z ↦ z := by
    simpa [hψ0] using hψ.isLittleO
  -- The Taylor remainder of `φ` at `w₀`, along `ψ`.
  have h1 : (fun z ↦ φ (ψ z) - φ w₀ - fderiv ℝ φ w₀ (ψ z - w₀) -
      (2⁻¹ : ℝ) • H (ψ z - w₀) (ψ z - w₀)) =o[𝓝 0] fun z ↦ ‖z‖ ^ 2 :=
    (hφ.isLittleO_sub_taylor_two.comp_tendsto hT).trans_isBigO (hO.norm_norm.pow 2)
  -- The change of the quadratic term from `ψ z - w₀` to `z`.
  have hbil (T : E →L[ℝ] E →L[ℝ] ℝ) {d y : E → E} (hd : d =o[𝓝 0] fun z ↦ z)
      (hy : y =O[𝓝 0] fun z ↦ z) : (fun z ↦ T (d z) (y z)) =o[𝓝 0] fun z ↦ ‖z‖ ^ 2 :=
    T.isBoundedBilinearMap.isBigO_comp.trans_isLittleO
      ((hd.norm_norm.mul_isBigO hy.norm_norm).congr_right fun _ ↦ (sq _).symm)
  have h2 := hbil H hd hO
  have h3 := hbil H.flip hd (isBigO_refl _ _)
  refine ((h1.add ((h2.add h3).const_mul_left (2⁻¹ : ℝ)))).congr_left fun z ↦ ?_
  have e : H (ψ z - w₀ - z) (ψ z - w₀) + H.flip (ψ z - w₀ - z) z =
      H (ψ z - w₀) (ψ z - w₀) - H z z := by
    simp only [map_sub, sub_apply, ContinuousLinearMap.flip_apply]
    ring
  rw [hφ']
  simp only [smul_eq_mul, e]
  simp only [zero_apply, sub_zero, map_sub, sub_apply]
  ring

/-- **A positive quadratic term on a face, at second order.** Let `Φ z - B z z = o(‖z‖²)` at `0`,
for a continuous bilinear form `B` with `c * ‖P z‖ ^ 2 ≤ B (P z) (P z)` for a continuous linear
map `P` and some `c > 0`. Let `ν₁`, `ν₂` measure `P z` and `(1 - P) z` up to a constant `C`:
`ν₁ z ≤ C * ‖P z‖`, `‖P z‖ ≤ C * ν₁ z` and `‖(1 - P) z‖ ≤ C * ν₂ z`. Then there are `r₀ > 0` and
`δ > 0` with `0 < Φ z` whenever `ν₁ z = r` and `ν₂ z ≤ δ * r` for some `0 < r ≤ r₀`. -/
theorem _root_.Asymptotics.IsLittleO.exists_pos_forall_pos_of_mul_norm_sq_le {Φ : E → ℝ}
    {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hΦ : (fun z ↦ Φ z - B z z) =o[𝓝 0] fun z ↦ ‖z‖ ^ 2) {P : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hB : ∀ z, c * ‖P z‖ ^ 2 ≤ B (P z) (P z)) {ν₁ ν₂ : E → ℝ} {C : ℝ} (hC : 0 < C)
    (h₁ : ∀ z, ν₁ z ≤ C * ‖P z‖) (h₁' : ∀ z, ‖P z‖ ≤ C * ν₁ z)
    (h₂ : ∀ z, ‖(1 - P) z‖ ≤ C * ν₂ z) :
    ∃ r₀ > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ z, ν₁ z = r → ν₂ z ≤ δ * r → 0 < Φ z := by
  set b := ‖B‖ + 1
  set δ := min 1 (c / (6 * b * C ^ 4))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc : 6 * b * C ^ 4 * δ ≤ c := by
    have := min_le_right 1 (c / (6 * b * C ^ 4))
    rwa [le_div_iff₀' (by positivity)] at this
  set ε := c / (16 * C ^ 4)
  have hε : 0 < ε := by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΦ.def hε)
  refine ⟨ρ / (4 * C), by positivity, δ, hδ, fun r hr hrρ z hz1 hz2 ↦ ?_⟩
  set u := P z
  set v := (1 - P) z
  have hzuv : z = u + v := by simp [u, v]
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have hur : r ≤ C * ‖u‖ := hz1 ▸ h₁ z
  have hur' : ‖u‖ ≤ C * r := hz1 ▸ h₁' z
  have hvr : ‖v‖ ≤ C * (δ * r) := (h₂ z).trans (by gcongr)
  have hvr' : ‖v‖ ≤ C * r := hvr.trans (by gcongr; nlinarith)
  have hzr : ‖z‖ ≤ 2 * C * r := by
    rw [hzuv]
    linarith [norm_add_le u v]
  have hzρ : ‖z‖ < ρ := by
    have : 2 * C * r ≤ ρ / 2 := by
      rw [le_div_iff₀' (by positivity)] at hrρ
      linarith
    linarith
  have hrem := hball z (mem_ball_zero_iff.2 hzρ)
  simp only [Real.norm_eq_abs, abs_pow, abs_norm] at hrem
  -- The cross terms are at most `3 * b * C ^ 2 * δ * r ^ 2`.
  have hsplit : B z z = B u u + B u v + B v z := by
    have e1 : B (u + v) z = B u z + B v z := by simp
    have e2 : B u (u + v) = B u u + B u v := by simp
    rw [← hzuv] at e1 e2
    rw [e1, e2]
  have huv : |B u v| ≤ b * (C * r) * (C * (δ * r)) :=
    calc |B u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact B.le_opNorm₂ u v
      _ ≤ b * (C * r) * (C * (δ * r)) := by gcongr; linarith
  have hvz : |B v z| ≤ b * (C * (δ * r)) * (2 * C * r) :=
    calc |B v z| ≤ ‖B‖ * ‖v‖ * ‖z‖ := by
          rw [← Real.norm_eq_abs]; exact B.le_opNorm₂ v z
      _ ≤ b * (C * (δ * r)) * (2 * C * r) := by gcongr; linarith
  have hcu : c * r ^ 2 ≤ C ^ 2 * B u u := by
    have h1 : r ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hr.le hur 2
    have h2 := hB z
    nlinarith [sq_nonneg C]
  have hcross : C ^ 2 * (3 * b * C ^ 2 * δ * r ^ 2) ≤ c * r ^ 2 / 2 := by
    have : C ^ 2 * (3 * b * C ^ 2 * δ * r ^ 2) = (6 * b * C ^ 4 * δ) * r ^ 2 / 2 := by ring
    rw [this]
    gcongr
  have hremC : C ^ 2 * (ε * ‖z‖ ^ 2) ≤ c * r ^ 2 / 4 := by
    have hz2 : ‖z‖ ^ 2 ≤ 4 * C ^ 2 * r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hzr 2
      nlinarith
    have : C ^ 2 * (ε * (4 * C ^ 2 * r ^ 2)) = c * r ^ 2 / 4 := by
      simp only [ε]; field_simp; ring
    rw [← this]
    gcongr
  have hC2 : 0 < C ^ 2 := by positivity
  have key : 0 < C ^ 2 * Φ z := by
    have hΦ' : B z z - ε * ‖z‖ ^ 2 ≤ Φ z := by linarith [neg_abs_le (Φ z - B z z)]
    have hBzz : B u u - 3 * b * C ^ 2 * δ * r ^ 2 ≤ B z z := by
      rw [hsplit]
      have : b * (C * r) * (C * (δ * r)) + b * (C * (δ * r)) * (2 * C * r) =
          3 * b * C ^ 2 * δ * r ^ 2 := by ring
      linarith [neg_abs_le (B u v), neg_abs_le (B v z)]
    have hr2 : 0 < c * r ^ 2 := by positivity
    nlinarith
  exact pos_of_mul_pos_right key hC2.le

end
