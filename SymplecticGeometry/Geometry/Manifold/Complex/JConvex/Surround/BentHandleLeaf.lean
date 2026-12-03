/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.StruweLineJoin

/-!
# The bent leaf of the model handle

For `γ ∈ (0, 1 / 100]` write `b = lineSqrtLeafQuadSlope γ = 63 γ / 16`,
`D = lineSqrtLeafSlope γ = b + 65 b³ / 16`, `η = sqrtJoinScale γ = D b³ / 200`,
`d = lineSqrtJoinSlope γ = D / 2`, `K = exp (4 / d²)` and `ℓ₁ = lineSqrtJoinCenter γ = 1 / (1 - η)`.
This file fixes one point of the parameters of `SymplecticGeometry.struweLineJoin`: the label
`ℓ₁`, and the width `δ = SymplecticGeometry.bentHandleScale γ = η ℓ₁ / (1000 K)`. The leaf

* `SymplecticGeometry.bentHandleLeaf γ = struweLineJoin δ γ ℓ₁`, a radius over the height `R`,

is the cylinder `r = κ₀ δ` (`κ₀ = SymplecticGeometry.axisTurnRadius`) around the core, then the
turn, the Struwe piece and the line of `SymplecticGeometry.bendLeaf δ ℓ₁ d`, then
`SymplecticGeometry.lineSqrtJoin γ ℓ₁`, which ends on the standard leaf `√(R² - 1) / 8`, the level
`64 t - s = -1` of the model handle, as `ℓ₁ (1 - η) = 1`.

At this point the hypothesis `82 K δ ≤ ℓ₁ d³` of `SymplecticGeometry.exists_struweLineJoin_bounds`
holds (`SymplecticGeometry.mul_exp_mul_bentHandleScale_le`), as `82 η / 1000 ≤ d³`, and `ℓ₁` lies
in the range of labels of that statement. Its API, for `γ ∈ (0, 1 / 100]`:

* `SymplecticGeometry.contDiff_bentHandleLeaf`: it is smooth on all of `ℝ`, by
  `SymplecticGeometry.contDiffOn_struweLineJoin` on `(0, ∞)` and as the smooth bent leaf below
  `1` (`SymplecticGeometry.struweLineJoin_eventuallyEq_of_lt`,
  `SymplecticGeometry.contDiff_bendLeaf`);
* `SymplecticGeometry.bentHandleLeaf_of_le_one`: it is the cylinder `κ₀ δ` for `R ≤ 1`, since
  `1 ≤ H - 2 δ / 9` for the height `H = ℓ₁ + δ * struweLineOffset d` at which the Struwe piece of
  the bent leaf starts (`SymplecticGeometry.one_le_lineSqrtJoinCenter_add_mul_struweLineOffset_sub`,
  `SymplecticGeometry.bendLeaf_eqOn_Iic`);
* `SymplecticGeometry.bentHandleLeaf_eq_sqrt`: it is `√(R² - 1) / 8` for `R ≥ √(1 + 16 γ²)`, by
  `SymplecticGeometry.lineSqrtJoin_eq_sqrt`;
* `SymplecticGeometry.deriv_bentHandleLeaf_mem_Icc`: its slope lies in `[0, 2 / γ]`: in `[0, 3 / d]`
  on the bent leaf (`SymplecticGeometry.deriv_bendLeaf_mem_Icc`), with `3 / d ≤ 2 / γ`, and beyond
  in `[1 / 8, 2 / γ]` (`SymplecticGeometry.deriv_struweLineJoin_mem_Icc`). So it is monotone
  (`SymplecticGeometry.monotone_bentHandleLeaf`) and at least `κ₀ δ`
  (`SymplecticGeometry.axisTurnRadius_mul_le_bentHandleLeaf`);
* `SymplecticGeometry.exists_abs_bentHandleLeaf_mul_iteratedDeriv_two_le`: an absolute `C₀` with
  `|σ R σ''(R)| ≤ C₀ / γ²`, `σ = bentHandleLeaf γ`. Beyond the bent leaf this is
  `SymplecticGeometry.exists_struweLineJoin_mul_abs_iteratedDeriv_two_le`; on its Struwe piece,
  join and line it is `SymplecticGeometry.exists_bendLeaf_mul_abs_iteratedDeriv_two_le` with
  `d ≥ γ`; on the cylinder and the turn, `σ σ''` is `A A''` at `(R - H) / δ` for
  `A = SymplecticGeometry.axisStruweLeaf`, bounded by
  `SymplecticGeometry.exists_abs_iteratedDeriv_two_axisStruweLeaf_le` and `A ≤ 2`.

The margin of the leaf and its level function are not part of this file.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7: Lemma 4.31 for the Struwe piece, Lemma 4.32 for the pieces that end on the standard leaf,
  Proposition 4.33 for putting them together, and Theorem 4.2 for the hypersurface around the
  cylinder.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {γ : ℝ}

/-! ### The width and the leaf -/

/-- **The width of the bent leaf of the model handle**: `δ = η ℓ₁ / (1000 K)`, with
`η = sqrtJoinScale γ`, `ℓ₁ = lineSqrtJoinCenter γ`, `d = lineSqrtJoinSlope γ` and
`K = exp (4 / d²)`. -/
def bentHandleScale (γ : ℝ) : ℝ :=
  sqrtJoinScale γ * lineSqrtJoinCenter γ / (1000 * exp (4 / lineSqrtJoinSlope γ ^ 2))

theorem bentHandleScale_def (γ : ℝ) :
    bentHandleScale γ =
      sqrtJoinScale γ * lineSqrtJoinCenter γ / (1000 * exp (4 / lineSqrtJoinSlope γ ^ 2)) :=
  (rfl)

/-- **The bent leaf of the model handle**, a radius over the height `R`: the profile
`struweLineJoin δ γ ℓ₁` at `δ = bentHandleScale γ` and `ℓ₁ = lineSqrtJoinCenter γ`. It is a
cylinder around the core, then the bent leaf `bendLeaf δ ℓ₁ d`, `d = lineSqrtJoinSlope γ`, and
then `lineSqrtJoin γ ℓ₁`, which ends on the standard leaf `√(R² - 1) / 8`. -/
def bentHandleLeaf (γ R : ℝ) : ℝ :=
  struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) R

theorem bentHandleLeaf_def (γ R : ℝ) :
    bentHandleLeaf γ R = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) R :=
  (rfl)

theorem bentHandleScale_pos (hγ : γ ∈ Ioc 0 (1 / 100)) : 0 < bentHandleScale γ := by
  have := sqrtJoinScale_pos hγ.1
  have := one_le_lineSqrtJoinCenter hγ
  rw [bentHandleScale_def]
  positivity

/-- **The hypothesis on the width.** For `γ ∈ (0, 1 / 100]`, `82 K δ ≤ ℓ₁ d³`, with
`δ = bentHandleScale γ`, `d = lineSqrtJoinSlope γ`, `K = exp (4 / d²)` and
`ℓ₁ = lineSqrtJoinCenter γ`: the left side is `82 η ℓ₁ / 1000`, `η = sqrtJoinScale γ`, and
`η ≤ D⁴ / 200` with `D = 2 d ≤ 2 / 25`. -/
theorem mul_exp_mul_bentHandleScale_le (hγ : γ ∈ Ioc 0 (1 / 100)) :
    82 * exp (4 / lineSqrtJoinSlope γ ^ 2) * bentHandleScale γ ≤
      lineSqrtJoinCenter γ * lineSqrtJoinSlope γ ^ 3 := by
  have hℓ := one_le_lineSqrtJoinCenter hγ
  have hη := sqrtJoinScale_le_lineSqrtLeafSlope_pow_four hγ
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₁ := lineSqrtJoinSlope_le hγ
  have hK := exp_pos (4 / lineSqrtJoinSlope γ ^ 2)
  have e : 82 * exp (4 / lineSqrtJoinSlope γ ^ 2) *
      (sqrtJoinScale γ * lineSqrtJoinCenter γ / (1000 * exp (4 / lineSqrtJoinSlope γ ^ 2))) =
      82 * sqrtJoinScale γ / 1000 * lineSqrtJoinCenter γ := by
    field_simp
  have h₁ : 82 * sqrtJoinScale γ / 1000 ≤ lineSqrtJoinSlope γ ^ 3 := by
    rw [lineSqrtJoinSlope_def] at hd hd₁ ⊢
    nlinarith [pow_pos hd 3]
  rw [bentHandleScale_def, e, mul_comm (lineSqrtJoinCenter γ)]
  exact mul_le_mul_of_nonneg_right h₁ (by linarith)

/-- **The cylinder covers the core.** For `γ ∈ (0, 1 / 100]`, `1 ≤ H - 2 δ / 9`, with
`δ = bentHandleScale γ` and `H = ℓ₁ + δ * struweLineOffset d` the height at which the Struwe
piece of the bent leaf starts, `d = lineSqrtJoinSlope γ`, `ℓ₁ = lineSqrtJoinCenter γ`: the offset is
at least `d K / 4 ≥ 1 / d ≥ 25`, `K = exp (4 / d²)`. -/
theorem one_le_lineSqrtJoinCenter_add_mul_struweLineOffset_sub (hγ : γ ∈ Ioc 0 (1 / 100)) :
    1 ≤ lineSqrtJoinCenter γ + bentHandleScale γ * struweLineOffset (lineSqrtJoinSlope γ) -
      2 * bentHandleScale γ / 9 := by
  have hℓ := one_le_lineSqrtJoinCenter hγ
  have hδ := bentHandleScale_pos hγ
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₁ := lineSqrtJoinSlope_le hγ
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := hd₁.trans (by norm_num)
  have hΨ := mul_exp_div_four_le_struweLineOffset hd hd₂
  set d := lineSqrtJoinSlope γ
  have hK : 4 / d ^ 2 ≤ exp (4 / d ^ 2) := by linarith [add_one_le_exp (4 / d ^ 2)]
  have hdK : 4 / d ≤ d * exp (4 / d ^ 2) := by
    calc 4 / d = d * (4 / d ^ 2) := by field_simp
      _ ≤ d * exp (4 / d ^ 2) := mul_le_mul_of_nonneg_left hK hd.le
  have h4 : 100 ≤ 4 / d := by rw [le_div_iff₀ hd]; linarith
  nlinarith

/-! ### The cylinder, the standard part and smoothness -/

/-- **The cylinder.** For `γ ∈ (0, 1 / 100]` and `R ≤ 1`, `bentHandleLeaf γ R = κ₀ δ`, with
`κ₀ = axisTurnRadius` and `δ = bentHandleScale γ`. -/
theorem bentHandleLeaf_of_le_one (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ} (hR : R ≤ 1) :
    bentHandleLeaf γ R = axisTurnRadius * bentHandleScale γ := by
  rw [bentHandleLeaf_def, struweLineJoin_of_le _ _ _
    (hR.trans (one_lt_lineSqrtJoinCenter_mul hγ).le)]
  exact bendLeaf_eqOn_Iic (bentHandleScale_pos hγ) _ _
    (mem_Iic.2 (hR.trans (one_le_lineSqrtJoinCenter_add_mul_struweLineOffset_sub hγ)))

/-- **The standard part.** For `γ ∈ (0, 1 / 100]` and `R ≥ √(1 + 16 γ²)`,
`bentHandleLeaf γ R = √(R² - 1) / 8`, the leaf of the level `64 t - s = -1`. -/
theorem bentHandleLeaf_eq_sqrt (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ} (hR : √(1 + 16 * γ ^ 2) ≤ R) :
    bentHandleLeaf γ R = √(R ^ 2 - 1) / 8 := by
  rw [bentHandleLeaf_def, (struweLineJoin_eventuallyEq_lineSqrtJoin hγ
    (lineSqrtJoinCenter_mem_Icc hγ).2 (bentHandleScale_pos hγ) (mul_exp_mul_bentHandleScale_le hγ)
    ((lineSqrtJoinCenter_mul_le_sqrt hγ).trans hR)).eq_of_nhds]
  refine lineSqrtJoin_eq_sqrt hγ _ ((sqrt_le_sqrt ?_).trans hR)
  nlinarith [sq_nonneg γ]

/-- **The bent leaf of the model handle is smooth** on all of `ℝ`, for `γ ∈ (0, 1 / 100]`: on
`(0, ∞)` by `SymplecticGeometry.contDiffOn_struweLineJoin`, and below `1` it is the smooth bent
leaf `bendLeaf δ ℓ₁ d`. -/
theorem contDiff_bentHandleLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) : ContDiff ℝ ∞ (bentHandleLeaf γ) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hδ := bentHandleScale_pos hγ
  rw [show bentHandleLeaf γ = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) from
    funext (bentHandleLeaf_def γ)]
  refine contDiff_iff_contDiffAt.2 fun R ↦ ?_
  rcases lt_or_ge R 1 with h | h
  · exact (contDiff_bendLeaf hδ hd hd₂ _).contDiffAt.congr_of_eventuallyEq
      (struweLineJoin_eventuallyEq_of_lt (h.trans (one_lt_lineSqrtJoinCenter_mul hγ)))
  · exact (contDiffOn_struweLineJoin hγ (lineSqrtJoinCenter_mem_Icc hγ) hδ).contDiffAt
      (Ioi_mem_nhds (by linarith))

/-! ### The slope and the lower bound -/

/-- **The slope.** For `γ ∈ (0, 1 / 100]` and every `R`, the slope of `bentHandleLeaf γ` at `R`
lies in `[0, 2 / γ]`: on the bent leaf it is in `[0, 3 / d]`, `d = lineSqrtJoinSlope γ ≥ 63 γ / 32`,
and beyond in `[1 / 8, 2 / γ]`. -/
theorem deriv_bentHandleLeaf_mem_Icc (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    deriv (bentHandleLeaf γ) R ∈ Icc 0 (2 / γ) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hdγ := mul_le_lineSqrtJoinSlope hγ
  have hδ := bentHandleScale_pos hγ
  have hδ' := mul_exp_mul_bentHandleScale_le hγ
  have hℓ := lineSqrtJoinCenter_mem_Icc hγ
  rw [show bentHandleLeaf γ = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) from
    funext (bentHandleLeaf_def γ)]
  rcases lt_or_ge R (lineSqrtJoinCenter γ * (1 + sqrtJoinScale γ / 2)) with hB | hB
  · rw [(struweLineJoin_eventuallyEq_of_lt hB).deriv_eq]
    obtain ⟨h₀, h₁⟩ := deriv_bendLeaf_mem_Icc hδ hd hd₂ (lineSqrtJoinCenter γ) R
    refine ⟨h₀, h₁.trans ?_⟩
    rw [div_le_div_iff₀ hd hγ.1]
    linarith
  · have hy := (sub_le_self _ (by positivity : 0 ≤ bentHandleScale γ / 4)).trans
      ((struweLineJoinThirdHeight_lt hγ hℓ.2 hδ hδ').le.trans hB)
    obtain ⟨h₀, h₁⟩ := deriv_struweLineJoin_mem_Icc hγ hℓ hδ hδ' hy
    exact ⟨by linarith, h₁⟩

/-- **The bent leaf of the model handle is monotone** for `γ ∈ (0, 1 / 100]`, as its slope is
nonnegative. -/
theorem monotone_bentHandleLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) : Monotone (bentHandleLeaf γ) :=
  monotone_of_deriv_nonneg ((contDiff_bentHandleLeaf hγ).differentiable (by simp))
    fun R ↦ (deriv_bentHandleLeaf_mem_Icc hγ R).1

/-- **The leaf stays outside its cylinder.** For `γ ∈ (0, 1 / 100]` and every `R`,
`κ₀ δ ≤ bentHandleLeaf γ R`, with `κ₀ = axisTurnRadius` and `δ = bentHandleScale γ`: it is that
cylinder for `R ≤ 1`, and monotone. -/
theorem axisTurnRadius_mul_le_bentHandleLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    axisTurnRadius * bentHandleScale γ ≤ bentHandleLeaf γ R := by
  rcases le_total R 1 with h | h
  · exact (bentHandleLeaf_of_le_one hγ h).ge
  · exact (bentHandleLeaf_of_le_one hγ le_rfl).symm.le.trans (monotone_bentHandleLeaf hγ h)

/-! ### The second derivative -/

/-- **The second derivative of the bent leaf of the model handle.** There is an absolute `C₀` such
that for `γ ∈ (0, 1 / 100]` and every `R`, `|σ R σ''(R)| ≤ C₀ / γ²`, `σ = bentHandleLeaf γ`. -/
theorem exists_abs_bentHandleLeaf_mul_iteratedDeriv_two_le :
    ∃ C₀, ∀ γ ∈ Ioc (0 : ℝ) (1 / 100), ∀ R,
      |bentHandleLeaf γ R * iteratedDeriv 2 (bentHandleLeaf γ) R| ≤ C₀ / γ ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := exists_struweLineJoin_mul_abs_iteratedDeriv_two_le
  obtain ⟨C₂, hC₂⟩ := exists_bendLeaf_mul_abs_iteratedDeriv_two_le
  obtain ⟨C₃, hC₃⟩ := exists_abs_mul_axisStruweLeaf_mul_iteratedDeriv_two_le
  have hC₃₀ : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 1 one_pos 0 0 (by norm_num))
  have hM : 0 ≤ max (max C₁ C₂) C₃ := hC₃₀.trans (le_max_right _ _)
  refine ⟨max (max C₁ C₂) C₃, fun γ hγ R ↦ ?_⟩
  have hγ₂ : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hdγ := mul_le_lineSqrtJoinSlope hγ
  have hδ := bentHandleScale_pos hγ
  have hδ' := mul_exp_mul_bentHandleScale_le hγ
  have hℓ := lineSqrtJoinCenter_mem_Icc hγ
  rw [show bentHandleLeaf γ = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) from
    funext (bentHandleLeaf_def γ)]
  set δ := bentHandleScale γ
  set ℓ₁ := lineSqrtJoinCenter γ
  set d := lineSqrtJoinSlope γ
  rcases lt_or_ge R (ℓ₁ * (1 + sqrtJoinScale γ / 2)) with hB | hB
  · have he := struweLineJoin_eventuallyEq_of_lt (δ' := δ) (ℓ' := ℓ₁) hB
    rw [he.iteratedDeriv_eq, he.eq_of_nhds]
    set H := ℓ₁ + δ * struweLineOffset d
    rcases lt_or_ge (1 / 10) ((R - ℓ₁) / δ - struweLineOffset d) with hv | hv
    · -- Past the turn: the Struwe piece, the join and the line of the bent leaf.
      rw [abs_mul, abs_of_pos (bendLeaf_pos hδ hd hd₂ ℓ₁ R)]
      refine (hC₂ δ hδ d ⟨hd, hd₂⟩ ℓ₁ R hv).trans ?_
      have hγd : γ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hγ.1.le (by linarith [hγ.1]) 2
      calc C₂ / d ^ 2 ≤ max (max C₁ C₂) C₃ / d ^ 2 :=
            div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
              (by positivity)
        _ ≤ max (max C₁ C₂) C₃ / γ ^ 2 := div_le_div_of_nonneg_left hM hγ₂ hγd
    · -- On the cylinder and the turn, the bent leaf is the profile `δ A ((R - H) / δ)`.
      have hvH : (R - H) / δ ≤ 1 / 10 := by
        rw [show (R - H) / δ = (R - ℓ₁) / δ - struweLineOffset d by
          simp only [H]; field_simp; ring]
        exact hv
      have hRH : R < H + δ := by
        have := (div_le_iff₀ hδ).1 hvH
        linarith
      have he' : bendLeaf δ ℓ₁ d =ᶠ[𝓝 R] fun R ↦ δ * axisStruweLeaf ((R - H) / δ) :=
        Filter.mem_of_superset (Iio_mem_nhds hRH) fun R' h' ↦
          bendLeaf_eqOn_axisStruweLeaf hδ hd hd₂ ℓ₁ (le_of_lt h')
      rw [he'.iteratedDeriv_eq, he'.eq_of_nhds]
      have hγ₁ : γ ^ 2 ≤ 1 := by nlinarith [hγ.1, hγ.2]
      refine (hC₃ δ hδ H R (by linarith)).trans ?_
      rw [le_div_iff₀ hγ₂]
      nlinarith [le_max_right (max C₁ C₂) C₃]
  · have hy := (sub_le_self _ (by positivity : 0 ≤ δ / 4)).trans
      ((struweLineJoinThirdHeight_lt hγ hℓ.2 hδ hδ').le.trans hB)
    rw [abs_mul, abs_of_pos (struweLineJoin_pos hγ hℓ hδ hδ' hy)]
    exact (hC₁ γ hγ ℓ₁ hℓ δ hδ hδ' R hy).trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hγ₂.le)

end SymplecticGeometry

end
