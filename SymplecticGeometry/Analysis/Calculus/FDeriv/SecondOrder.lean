/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Second-order estimates: vanishing derivatives and the sign of a function

Let `D : E → F →L[ℝ] ℝ` (typically the derivative of a function, read on a space `F`) and
`Y : E → F` (typically a vector field) both vanish at `x₀` and be differentiable there, with
derivatives `B` and `A`. Both sides of an inequality `K * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2) ≤ D u (Y u)`,
for `u` near `x₀`, vanish to second order at `x₀`; dividing by `s ^ 2` along `u = x₀ + s • v`
and letting `s → 0` gives `K * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v)` for every real `K`
(`HasFDerivAt.mul_norm_sq_add_opNorm_sq_le_apply_apply_of_eventually`).

If moreover `D` and `Y` are `C²` at `x₀` and a vector `e₀` lies in the kernels of `B` and `A`, both
sides vanish to fourth order along the parabola `u = x₀ + s • e₀ + s ^ 2 • w`: there
`D u / s ^ 2` and `Y u / s ^ 2` tend to `α = B w + D²D(x₀) e₀ e₀ / 2` and
`β = A w + D²Y(x₀) e₀ e₀ / 2` (`ContDiffAt.tendsto_inv_sq_smul_add_smul_add_sq_smul`, from
Tau Ceti's Taylor expansion `ContDiffAt.isLittleO_sub_taylor_two`), so
`K * (‖β‖ ^ 2 + ‖α‖ ^ 2) ≤ α β`
(`ContDiffAt.mul_norm_sq_add_opNorm_sq_le_of_eventually_of_fderiv_apply_eq_zero`).

Both pass to the limit along a rescaled curve by one lemma,
`Filter.Tendsto.mul_norm_sq_add_norm_sq_le_apply_of_tendsto_smul`, stated with `‖L (D u)‖` for a
continuous linear map `L : (F →L[ℝ] ℝ) →L[ℝ] G`. The operator-norm forms above take `L` to be the
identity. With `L` the evaluation `ContinuousLinearMap.apply ℝ ℝ e` at a vector `e`, the lemma
compares the squares of the values `D u e` instead of the operator norms.

Conversely, if `c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`, then
`K * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2) ≤ D u (Y u)` for some `K > 0` and every `u` near `x₀`
(`HasFDerivAt.exists_pos_eventually_mul_norm_sq_add_norm_sq_le_apply`), since the error terms are
`o(‖u - x₀‖ ^ 2)`.

The direct inequalities are the step by which a gradient-like inequality at a critical point
passes to the linearizations of the function and of the field there. The second-order one is
proved along the lines `s ↦ x₀ + s • v`, whose rescaled values converge by Mathlib's
`HasFDerivAt.lim_real`, and the fourth-order one along the parabolas
`s ↦ x₀ + s • e₀ + s ^ 2 • w`, passing in both cases to the limit in the rescaled values, as Tau
Ceti's `HasFDerivAt.norm_apply_le_mul_norm_apply` does along lines for an inequality between
norms.

The second part gives the sign of a real function near `0` at second order. First,
`ContDiffAt.isLittleO_comp_sub_sub_fderiv_fderiv` expands a `C²` function `φ` with a critical
point `w₀` along a map `ψ` tangent to the identity with `ψ 0 = w₀`:
`φ (ψ z) - φ w₀ - D²φ(w₀) z z / 2 = o(‖z‖²)`. It is Tau Ceti's Taylor expansion
`ContDiffAt.isLittleO_sub_taylor_two` composed with `ψ`, the error from replacing `ψ z - w₀` by
`z` in the quadratic term being bounded by Mathlib's `IsBoundedBilinearMap.isBigO_comp`. Then
`Asymptotics.IsLittleO.exists_pos_forall_pos_of_mul_norm_sq_le` takes a function `Φ` with
`Φ z - B z z = o(‖z‖²)` for a bilinear form `B` positive definite on the range of a linear map
`P`, and shows that `Φ` is positive at the points `z` near `0` whose component `P z` dominates
the component `(1 - P) z` by a fixed factor.
-/

public section

open Asymptotics Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **An inequality passes to rescaled limits.** Let `γ` tend to `x₀` along a nontrivial
filter `l`, let `r t • D (γ t)` and `r t • Y (γ t)` tend to `α` and `β` along `l`, and let
`L : (F →L[ℝ] ℝ) →L[ℝ] G`. If `K * (‖Y u‖ ^ 2 + ‖L (D u)‖ ^ 2) ≤ D u (Y u)` for every `u` near
`x₀`, then `K * (‖β‖ ^ 2 + ‖L α‖ ^ 2) ≤ α β`. For `L` the identity, the inequality is between
operator norms; for `L` the evaluation at a vector `e`, it is between values at `e`. -/
theorem Filter.Tendsto.mul_norm_sq_add_norm_sq_le_apply_of_tendsto_smul {ι P G : Type*}
    [TopologicalSpace P] [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} [l.NeBot]
    {γ : ι → P} {x₀ : P} (hγ : Tendsto γ l (𝓝 x₀)) {r : ι → ℝ} {D : P → F →L[ℝ] ℝ} {Y : P → F}
    {α : F →L[ℝ] ℝ} {β : F} (hD : Tendsto (fun t ↦ r t • D (γ t)) l (𝓝 α))
    (hY : Tendsto (fun t ↦ r t • Y (γ t)) l (𝓝 β)) {K : ℝ} (L : (F →L[ℝ] ℝ) →L[ℝ] G)
    (h : ∀ᶠ u in 𝓝 x₀, K * (‖Y u‖ ^ 2 + ‖L (D u)‖ ^ 2) ≤ D u (Y u)) :
    K * (‖β‖ ^ 2 + ‖L α‖ ^ 2) ≤ α β := by
  have hlim₁ := ((hY.norm.pow 2).add (((L.continuous.tendsto _).comp hD).norm.pow 2)).const_mul K
  have hlim₂ := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hD.prodMk_nhds hY)
  refine le_of_tendsto_of_tendsto hlim₁ hlim₂ ?_
  filter_upwards [hγ.eventually h] with t ht
  simp only [Function.comp_apply, smul_apply, smul_eq_mul, map_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (r t))]

/-- **An inequality between vanishing derivatives, at second order, in operator norm.** Let
`D : E → F →L[ℝ] ℝ` and `Y : E → F` vanish at `x₀`, with derivatives `B` and `A` there. If
`K * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2) ≤ D u (Y u)` for every `u` near `x₀`, then
`K * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v)` for every `v`. -/
theorem HasFDerivAt.mul_norm_sq_add_opNorm_sq_le_apply_apply_of_eventually
    {D : E → F →L[ℝ] ℝ} {Y : E → F} {x₀ : E} {B : E →L[ℝ] F →L[ℝ] ℝ} {A : E →L[ℝ] F}
    (hD : HasFDerivAt D B x₀) (hD₀ : D x₀ = 0) (hY : HasFDerivAt Y A x₀) (hY₀ : Y x₀ = 0)
    {K : ℝ} (h : ∀ᶠ u in 𝓝 x₀, K * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2) ≤ D u (Y u)) (v : E) :
    K * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v) := by
  have hDv := hD.lim_real v
  have hYv := hY.lim_real v
  simp only [hD₀, hY₀, sub_zero] at hDv hYv
  have hγ : Tendsto (fun c : ℝ ↦ x₀ + c⁻¹ • v) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v)
  simpa using hγ.mul_norm_sq_add_norm_sq_le_apply_of_tendsto_smul hDv hYv (.id ℝ _)
    (by simpa using h)

/-! ### Fourth order, along a kernel direction -/

/-- **The quadratic rate along a parabola tangent to a kernel direction.** Let `G` be `C²` at `x`,
vanish there, and let `DG(x) e = 0`. Then along `t ↦ x + t • e + t ^ 2 • w`,
`G (x + t • e + t ^ 2 • w) / t ^ 2` tends to `DG(x) w + D²G(x) e e / 2` as `t → 0`. -/
theorem ContDiffAt.tendsto_inv_sq_smul_add_smul_add_sq_smul {G : E → F} {x e : E}
    (hG : ContDiffAt ℝ 2 G x) (hG₀ : G x = 0) (he : fderiv ℝ G x e = 0) (w : E) :
    Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • G (x + t • e + t ^ 2 • w)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ G x w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ G) x e e)) := by
  set L := fderiv ℝ G x
  set Q := fderiv ℝ (fderiv ℝ G) x
  set R : E → F := fun x' ↦ G x' - G x - L (x' - x) - (2⁻¹ : ℝ) • Q (x' - x) (x' - x)
  have hR : R =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := hG.isLittleO_sub_taylor_two
  set z : ℝ → E := fun t ↦ e + t • w
  have hz : Continuous z := by fun_prop
  have hγ : Tendsto (fun t : ℝ ↦ x + t • e + t ^ 2 • w) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ ↦ x + t • e + t ^ 2 • w := by fun_prop
    simpa using this.tendsto 0
  have hγx (t : ℝ) : x + t • e + t ^ 2 • w - x = t • z t := by
    simp only [z, smul_add, smul_smul]; abel_nf; simp [sq]
  -- The remainder is `o(‖t • z t‖ ^ 2)`, hence `o(t ^ 2)`, since `z` is bounded near `0`.
  have hRt : (fun t : ℝ ↦ R (x + t • e + t ^ 2 • w)) =o[𝓝 0] fun t ↦ t ^ 2 := by
    refine (hR.comp_tendsto hγ).trans_isBigO ?_
    have hb : (fun t ↦ ‖z t‖ ^ 2) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      ((hz.norm.pow 2).continuousAt (x := 0)).isBigO_one ℝ
    refine (IsBigO.mul (isBigO_refl (fun t : ℝ ↦ t ^ 2) _) hb).congr' ?_ (by simp)
    filter_upwards with t
    simp [hγx, norm_smul, mul_pow]
  have hmain : ∀ t : ℝ, t ≠ 0 → (t ^ 2)⁻¹ • G (x + t • e + t ^ 2 • w) =
      L w + (2⁻¹ : ℝ) • Q (z t) (z t) + (t ^ 2)⁻¹ • R (x + t • e + t ^ 2 • w) := by
    intro t ht
    have hL : L (t • z t) = t ^ 2 • L w := by
      simp [z, he, smul_smul, sq]
    simp only [R, hγx, hG₀, sub_zero, hL, map_smul, smul_apply, smul_sub,
      smul_smul]
    field_simp
    module
  have hlim : Tendsto (fun t : ℝ ↦ L w + (2⁻¹ : ℝ) • Q (z t) (z t) +
      (t ^ 2)⁻¹ • R (x + t • e + t ^ 2 • w)) (𝓝[≠] 0)
      (𝓝 (L w + (2⁻¹ : ℝ) • Q e e + 0)) := by
    refine Tendsto.add (Tendsto.const_add _ (Tendsto.const_smul ?_ _))
      ((hRt.mono nhdsWithin_le_nhds).tendsto_inv_smul_nhds_zero)
    have : Continuous fun t ↦ Q (z t) (z t) := by fun_prop
    simpa [z] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hmain t ht).symm)

/-- **An inequality between vanishing derivatives, at fourth order, in operator norm.** Let
`D : E → F →L[ℝ] ℝ` and `Y : E → F` be `C²` at `x₀` and vanish there, and let `e` lie in the
kernels of their derivatives there. If `K * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2) ≤ D u (Y u)` for every `u`
near `x₀`, then for every `w`, with `α = DD(x₀) w + D²D(x₀) e e / 2` and
`β = DY(x₀) w + D²Y(x₀) e e / 2`, `K * (‖β‖ ^ 2 + ‖α‖ ^ 2) ≤ α β`. -/
theorem ContDiffAt.mul_norm_sq_add_opNorm_sq_le_of_eventually_of_fderiv_apply_eq_zero
    {D : E → F →L[ℝ] ℝ} {Y : E → F} {x₀ e : E} (hD : ContDiffAt ℝ 2 D x₀) (hD₀ : D x₀ = 0)
    (hDe : fderiv ℝ D x₀ e = 0) (hY : ContDiffAt ℝ 2 Y x₀) (hY₀ : Y x₀ = 0)
    (hYe : fderiv ℝ Y x₀ e = 0) {K : ℝ}
    (h : ∀ᶠ u in 𝓝 x₀, K * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2) ≤ D u (Y u)) (w : E) :
    K * (‖fderiv ℝ Y x₀ w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ Y) x₀ e e‖ ^ 2 +
      ‖fderiv ℝ D x₀ w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ D) x₀ e e‖ ^ 2) ≤
      (fderiv ℝ D x₀ w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ D) x₀ e e)
        (fderiv ℝ Y x₀ w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ Y) x₀ e e) := by
  have hγ : Tendsto (fun t : ℝ ↦ x₀ + t • e + t ^ 2 • w) (𝓝[≠] 0) (𝓝 x₀) := by
    have : Continuous fun t : ℝ ↦ x₀ + t • e + t ^ 2 • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hγ.mul_norm_sq_add_norm_sq_le_apply_of_tendsto_smul
    (hD.tendsto_inv_sq_smul_add_smul_add_sq_smul hD₀ hDe w)
    (hY.tendsto_inv_sq_smul_add_smul_add_sq_smul hY₀ hYe w) (.id ℝ _) (by simpa using h)

/-- **A Lyapunov inequality at second order gives the inequality near the point.** Let
`D : E → F →L[ℝ] ℝ` and `Y : E → F` vanish at `x₀`, with derivatives `B` and `A` there, and let
`c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`. Then for some `K > 0`,
`K * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2) ≤ D u (Y u)` for every `u` near `x₀`. This is a converse of
`HasFDerivAt.mul_norm_sq_add_opNorm_sq_le_apply_apply_of_eventually`. -/
theorem HasFDerivAt.exists_pos_eventually_mul_norm_sq_add_norm_sq_le_apply {D : E → F →L[ℝ] ℝ}
    {Y : E → F} {x₀ : E} {B : E →L[ℝ] F →L[ℝ] ℝ} {A : E →L[ℝ] F} (hD : HasFDerivAt D B x₀)
    (hD₀ : D x₀ = 0) (hY : HasFDerivAt Y A x₀) (hY₀ : Y x₀ = 0) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    ∃ K > 0, ∀ᶠ u in 𝓝 x₀, K * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2) ≤ D u (Y u) := by
  set a := ‖A‖ + 1
  set b := ‖B‖ + 1
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set ε := min 1 (c / (2 * (a + b)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεc : ε * (a + b) ≤ c / 2 :=
    calc ε * (a + b) ≤ c / (2 * (a + b)) * (a + b) := by gcongr; exact min_le_right _ _
      _ = c / 2 := by field_simp
  refine ⟨c / (2 * (a ^ 2 + b ^ 2)), by positivity, ?_⟩
  filter_upwards [hD.isLittleO.def hε, hY.isLittleO.def hε] with u hDu hYu
  rw [hD₀, sub_zero] at hDu
  rw [hY₀, sub_zero] at hYu
  set w := u - x₀
  have hw := norm_nonneg w
  have hε₁ : ε * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left hw (min_le_left _ _)
  -- `D u` and `Y u` are within `ε * ‖w‖` of `B w` and `A w`, so of size `O(‖w‖)`.
  have hYn : ‖Y u‖ ≤ a * ‖w‖ :=
    calc ‖Y u‖ = ‖A w + (Y u - A w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A‖ * ‖w‖ + ε * ‖w‖ := (norm_add_le _ _).trans (add_le_add (A.le_opNorm w) hYu)
      _ ≤ a * ‖w‖ := by simp only [a]; linarith
  have hDn : ‖D u‖ ≤ b * ‖w‖ :=
    calc ‖D u‖ = ‖B w + (D u - B w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖B‖ * ‖w‖ + ε * ‖w‖ := (norm_add_le _ _).trans (add_le_add (B.le_opNorm w) hDu)
      _ ≤ b * ‖w‖ := by simp only [b]; linarith
  -- The two error terms of `D u (Y u) - B w (A w)`.
  have hsplit : D u (Y u) = B w (A w) + B w (Y u - A w) + (D u - B w) (Y u) := by
    simp only [map_sub, sub_apply]
    ring
  have he₁ : |B w (Y u - A w)| ≤ b * ‖w‖ * (ε * ‖w‖) := by
    rw [← Real.norm_eq_abs]
    exact (B w).le_of_opNorm_le_of_le (B.le_of_opNorm_le (lt_add_one _).le w) hYu
  have he₂ : |(D u - B w) (Y u)| ≤ ε * ‖w‖ * (a * ‖w‖) := by
    rw [← Real.norm_eq_abs]
    exact (D u - B w).le_of_opNorm_le_of_le hDu hYn
  have hlow : c / 2 * ‖w‖ ^ 2 ≤ D u (Y u) := by
    rw [hsplit]
    have := hcB w
    have := neg_abs_le (B w (Y u - A w))
    have := neg_abs_le ((D u - B w) (Y u))
    nlinarith [mul_le_mul_of_nonneg_right hεc (sq_nonneg ‖w‖)]
  calc c / (2 * (a ^ 2 + b ^ 2)) * (‖Y u‖ ^ 2 + ‖D u‖ ^ 2)
      ≤ c / (2 * (a ^ 2 + b ^ 2)) * ((a ^ 2 + b ^ 2) * ‖w‖ ^ 2) := by
        gcongr
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hYn 2, pow_le_pow_left₀ (norm_nonneg _) hDn 2]
    _ = c / 2 * ‖w‖ ^ 2 := by field_simp
    _ ≤ D u (Y u) := hlow


section Taylor

open Metric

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
theorem Asymptotics.IsLittleO.exists_pos_forall_pos_of_mul_norm_sq_le {Φ : E → ℝ}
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
  obtain ⟨ρ, hρ, hball⟩ := eventually_nhds_iff_ball.1 (hΦ.def hε)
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

end Taylor

end
