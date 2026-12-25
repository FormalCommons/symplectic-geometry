/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential decay from an integral inequality with exponential kernels

Let `f ≥ 0` be bounded on `[s₀, ∞)` and satisfy, for `s ≥ s₀`,

`f s ≤ K * exp (-γ₁ * (s - s₀)) + ∫ σ in s₀..s, exp (-γ₁ * (s - σ)) * h σ`
`  + ∫ σ in Ioi s, exp (-γ₂ * (σ - s)) * h σ`,

where `h σ ≤ ε σ * f σ + C * exp (-ν * σ)`, the coefficient `ε` is bounded above and tends to
`0` at `+∞`, `μ < γ₁`, `0 < γ₂` and `μ < ν`. Then `f s ≤ C' * exp (-μ * s)` for some `C'`.
This is the inequality that variation of constants gives for the norm of a solution of
`ζ' = -A ζ + g`, with a forward kernel for the part of the spectrum of `A` above `μ`, a backward
kernel for its negative part, and `‖g‖ ≤ ε ‖ζ‖ + C e^{-ν s}`. Floer theory meets it when
proving that solutions decay exponentially at a nondegenerate end.

The proof absorbs the small coefficient in a weighted supremum. Past a point `s₁` the
coefficient `ε` is at most `η`, and before it `ε * f` is bounded by a multiple of `e^{-ν σ}`.
For each cutoff `R`, the supremum `M` of `e^{μ min(s, R)} f(s)` over `s ≥ s₀` is finite because
`f` is bounded, and the integral inequality bounds it by `A + M / 2`, with `A` independent of
`R`; taking `R = s` gives the decay. No integrability of `h` is assumed: an integral of a
function that is not integrable is `0` in Lean, and the bounds below use only integrable
majorants.

## Main results

* `MeasureTheory.setIntegral_le_of_forall_le_of_nonneg`: an integral is at most that of a
  nonnegative integrable function above it, without integrability of the smaller function.
* `SymplecticGeometry.exists_le_mul_exp_neg_of_le_integral_exp_kernel`: the decay estimate.
-/

public section

open Set Filter Topology MeasureTheory Real

namespace MeasureTheory

/-- An integral over `s` is at most that of a function `v`, nonnegative and integrable on `s`,
that lies above the integrand on `s`. The smaller function need not be integrable: if it is not,
its integral is `0`. -/
theorem setIntegral_le_of_forall_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {u v : α → ℝ} (hv : IntegrableOn v s μ)
    (hv0 : ∀ x ∈ s, 0 ≤ v x) (huv : ∀ x ∈ s, u x ≤ v x) :
    ∫ x in s, u x ∂μ ≤ ∫ x in s, v x ∂μ := by
  by_cases hu : IntegrableOn u s μ
  · exact setIntegral_mono_on hu hv hs huv
  · rw [integral_undef hu]
    exact setIntegral_nonneg hs hv0

end MeasureTheory

namespace SymplecticGeometry

/-- **Exponential decay from an integral inequality with exponential kernels.** Let `f` be
nonnegative and bounded on `[s₀, ∞)`, let `ε` be bounded above on `[s₀, ∞)` with `ε → 0` at
`+∞`, and let `h σ ≤ ε σ * f σ + C * exp (-ν * σ)` for `σ ≥ s₀`. If `μ < γ₁`, `0 < γ₂`, `μ < ν`
and, for every `s ≥ s₀`,
`f s ≤ K * exp (-γ₁ * (s - s₀)) + ∫ σ in s₀..s, exp (-γ₁ * (s - σ)) * h σ`
`  + ∫ σ in Ioi s, exp (-γ₂ * (σ - s)) * h σ`,
then `f s ≤ C' * exp (-μ * s)` for some `C'` and every `s ≥ s₀`. -/
theorem exists_le_mul_exp_neg_of_le_integral_exp_kernel {f ε h : ℝ → ℝ}
    {s₀ μ γ₁ γ₂ ν K C : ℝ} (hγ₁ : μ < γ₁) (hγ₂ : 0 < γ₂) (hν : μ < ν)
    (hf0 : ∀ s ≥ s₀, 0 ≤ f s) (hfB : BddAbove (f '' Ici s₀))
    (hεB : BddAbove (ε '' Ici s₀)) (hε : Tendsto ε atTop (𝓝 0))
    (hh : ∀ σ ≥ s₀, h σ ≤ ε σ * f σ + C * exp (-ν * σ))
    (hf : ∀ s ≥ s₀, f s ≤ K * exp (-γ₁ * (s - s₀)) +
      (∫ σ in s₀..s, exp (-γ₁ * (s - σ)) * h σ) + ∫ σ in Ioi s, exp (-γ₂ * (σ - s)) * h σ) :
    ∃ C', ∀ s ≥ s₀, f s ≤ C' * exp (-μ * s) := by
  obtain ⟨B, hB⟩ := hfB
  obtain ⟨E, hE⟩ := hεB
  have hB' : ∀ s ≥ s₀, f s ≤ max B 0 := fun s hs ↦ (hB ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  rcases lt_or_ge μ 0 with hμ | hμ
  · -- For a negative rate the bound is the boundedness of `f`.
    refine ⟨max B 0 * exp (μ * s₀), fun s hs ↦ ?_⟩
    calc f s ≤ max B 0 * exp (μ * s₀) * exp (-μ * s₀) := by
          rw [mul_assoc, ← exp_add]; simpa using hB' s hs
      _ ≤ max B 0 * exp (μ * s₀) * exp (-μ * s) := by
          gcongr
          nlinarith [hs]
  have hγ₁μ : 0 < γ₁ - μ := sub_pos.2 hγ₁
  set L := 1 / (γ₁ - μ) + 1 / γ₂ with hL_def
  have hL : 0 < L := by positivity
  set η := 1 / (2 * L) with hη_def
  have hη : 0 < η := by positivity
  have hηL : η * L = 1 / 2 := by rw [hη_def]; field_simp
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hε.eventually_le_const hη)
  -- Before `s₁`, the term `ε * f` is bounded by a multiple of `exp (-ν * σ)`.
  set D := max E 0 * max B 0 * exp (ν * s₁) with hD_def
  have hεf : ∀ σ ≥ s₀, ε σ * f σ ≤ η * f σ + D * exp (-ν * σ) := by
    intro σ hσ
    have hfσ := hf0 σ hσ
    have hηf : 0 ≤ η * f σ := mul_nonneg hη.le hfσ
    have hDe : 0 ≤ D * exp (-ν * σ) := by positivity
    rcases le_or_gt s₁ σ with h1 | h1
    · have := mul_le_mul_of_nonneg_right (hs₁ σ h1) hfσ
      linarith
    · have h2 : ε σ * f σ ≤ max E 0 * max B 0 :=
        calc ε σ * f σ ≤ max E 0 * f σ :=
              mul_le_mul_of_nonneg_right ((hE ⟨σ, hσ, rfl⟩).trans (le_max_left _ _)) hfσ
          _ ≤ max E 0 * max B 0 := mul_le_mul_of_nonneg_left (hB' σ hσ) (le_max_right _ _)
      have h3 : max E 0 * max B 0 ≤ D * exp (-ν * σ) := by
        calc max E 0 * max B 0 = max E 0 * max B 0 * exp 0 := by simp
          _ ≤ max E 0 * max B 0 * exp (ν * s₁ + -ν * σ) := by
              gcongr
              nlinarith
          _ = D * exp (-ν * σ) := by rw [exp_add, hD_def]; ring
      linarith
  set A := max K 0 * exp (μ * s₀) + (max C 0 + D) * exp (-(ν - μ) * s₀) * L with hA_def
  -- For every cutoff `R`, the weighted supremum is at most `2 * A`.
  have key : ∀ R, ∀ s ≥ s₀, exp (μ * min s R) * f s ≤ 2 * A := by
    intro R
    set S := (fun s ↦ exp (μ * min s R) * f s) '' Ici s₀
    have hSne : S.Nonempty := ⟨_, s₀, mem_Ici.2 le_rfl, rfl⟩
    have hSbdd : BddAbove S := by
      refine ⟨exp (μ * R) * max B 0, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact mul_le_mul (exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ))
        (hB' s hs) (hf0 s hs) (exp_pos _).le
    set M := sSup S
    have hmem : ∀ σ ≥ s₀, exp (μ * min σ R) * f σ ≤ M := fun σ hσ ↦ le_csSup hSbdd ⟨σ, hσ, rfl⟩
    have hM0 : 0 ≤ M := (mul_nonneg (exp_pos _).le (hf0 s₀ le_rfl)).trans (hmem s₀ le_rfl)
    have hM : ∀ σ ≥ s₀, f σ ≤ M * exp (-μ * min σ R) := by
      intro σ hσ
      calc f σ = exp (μ * min σ R) * f σ * exp (-μ * min σ R) := by
            rw [mul_comm (exp _), mul_assoc, ← exp_add]; simp
        _ ≤ M * exp (-μ * min σ R) := mul_le_mul_of_nonneg_right (hmem σ hσ) (exp_pos _).le
    set Q := η * M + (max C 0 + D) * exp (-(ν - μ) * s₀) with hQ_def
    have hhQ : ∀ σ ≥ s₀, h σ ≤ Q * exp (-μ * min σ R) := by
      intro σ hσ
      have e1 : exp (-ν * σ) ≤ exp (-(ν - μ) * s₀) * exp (-μ * min σ R) := by
        rw [← exp_add]
        exact exp_le_exp.2 (by nlinarith [min_le_left σ R, hσ])
      have hC : C * exp (-ν * σ) ≤ max C 0 * exp (-ν * σ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
      have h1 : η * f σ ≤ η * (M * exp (-μ * min σ R)) := mul_le_mul_of_nonneg_left (hM σ hσ) hη.le
      have h2 : (max C 0 + D) * exp (-ν * σ) ≤
          (max C 0 + D) * (exp (-(ν - μ) * s₀) * exp (-μ * min σ R)) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
      rw [hQ_def]
      linear_combination hh σ hσ + hεf σ hσ + hC + h1 + h2
    -- The forward integral.
    have hfwd : ∀ s ≥ s₀,
        ∫ σ in s₀..s, exp (-γ₁ * (s - σ)) * h σ ≤ Q * exp (-μ * min s R) / (γ₁ - μ) := by
      intro s hs
      set c := Q * exp (-μ * min s R) * exp (-(γ₁ - μ) * s) with hc_def
      have hint : ∀ σ ∈ Icc s₀ s, exp (-γ₁ * (s - σ)) * h σ ≤ c * exp ((γ₁ - μ) * σ) := by
        intro σ hσ
        have hm : min s R - min σ R ≤ s - σ := by
          simp only [min_def]; split_ifs <;> linarith [hσ.2]
        have e2 : exp (-μ * min σ R) ≤ exp (-μ * min s R) * exp (μ * (s - σ)) := by
          rw [← exp_add]
          exact exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hm hμ])
        have e3 : exp (-γ₁ * (s - σ)) * exp (μ * (s - σ)) =
            exp (-(γ₁ - μ) * s) * exp ((γ₁ - μ) * σ) := by
          rw [← exp_add, ← exp_add]; ring_nf
        calc exp (-γ₁ * (s - σ)) * h σ ≤ exp (-γ₁ * (s - σ)) * (Q * exp (-μ * min σ R)) :=
              mul_le_mul_of_nonneg_left (hhQ σ hσ.1) (exp_pos _).le
          _ ≤ exp (-γ₁ * (s - σ)) * (Q * (exp (-μ * min s R) * exp (μ * (s - σ)))) := by
              gcongr
          _ = Q * exp (-μ * min s R) * (exp (-γ₁ * (s - σ)) * exp (μ * (s - σ))) := by ring
          _ = c * exp ((γ₁ - μ) * σ) := by rw [e3, hc_def]; ring
      have hiic : IntegrableOn (fun σ ↦ c * exp ((γ₁ - μ) * σ)) (Iic s) :=
        (integrableOn_exp_mul_Iic hγ₁μ s).const_mul c
      have hexp : exp (-(γ₁ - μ) * s) * exp ((γ₁ - μ) * s) = 1 := by
        rw [← exp_add, ← exp_zero]; congr 1; ring
      rw [intervalIntegral.integral_of_le hs]
      calc ∫ σ in Ioc s₀ s, exp (-γ₁ * (s - σ)) * h σ
          ≤ ∫ σ in Ioc s₀ s, c * exp ((γ₁ - μ) * σ) :=
            setIntegral_le_of_forall_le_of_nonneg measurableSet_Ioc
              (hiic.mono_set Ioc_subset_Iic_self) (fun σ _ ↦ by positivity)
              (fun σ hσ ↦ hint σ (Ioc_subset_Icc_self hσ))
        _ ≤ ∫ σ in Iic s, c * exp ((γ₁ - μ) * σ) :=
            setIntegral_mono_set hiic (Eventually.of_forall fun σ ↦ by positivity)
              (Eventually.of_forall fun _ hx ↦ Ioc_subset_Iic_self hx)
        _ = c * (exp ((γ₁ - μ) * s) / (γ₁ - μ)) := by
            rw [integral_const_mul, integral_exp_mul_Iic hγ₁μ]
        _ = Q * exp (-μ * min s R) * (exp (-(γ₁ - μ) * s) * exp ((γ₁ - μ) * s)) / (γ₁ - μ) := by
            rw [hc_def]; ring
        _ = Q * exp (-μ * min s R) / (γ₁ - μ) := by rw [hexp, mul_one]
    -- The backward integral.
    have hbwd : ∀ s ≥ s₀,
        ∫ σ in Ioi s, exp (-γ₂ * (σ - s)) * h σ ≤ Q * exp (-μ * min s R) / γ₂ := by
      intro s hs
      set c := Q * exp (-μ * min s R) * exp (γ₂ * s) with hc_def
      have hioi : IntegrableOn (fun σ ↦ c * exp (-γ₂ * σ)) (Ioi s) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hγ₂) s).const_mul c
      have hint : ∀ σ ∈ Ioi s, exp (-γ₂ * (σ - s)) * h σ ≤ c * exp (-γ₂ * σ) := by
        intro σ hσ
        have hσ' : s ≤ σ := (mem_Ioi.1 hσ).le
        have e2 : exp (-μ * min σ R) ≤ exp (-μ * min s R) :=
          exp_le_exp.2 (by nlinarith [min_le_min_right R hσ'])
        calc exp (-γ₂ * (σ - s)) * h σ ≤ exp (-γ₂ * (σ - s)) * (Q * exp (-μ * min σ R)) :=
              mul_le_mul_of_nonneg_left (hhQ σ (hs.trans hσ')) (exp_pos _).le
          _ ≤ exp (-γ₂ * (σ - s)) * (Q * exp (-μ * min s R)) := by gcongr
          _ = c * exp (-γ₂ * σ) := by
              rw [hc_def, show -γ₂ * (σ - s) = γ₂ * s + -γ₂ * σ by ring, exp_add]; ring
      have hexp : exp (γ₂ * s) * exp (-γ₂ * s) = 1 := by
        rw [← exp_add, ← exp_zero]; congr 1; ring
      calc ∫ σ in Ioi s, exp (-γ₂ * (σ - s)) * h σ
          ≤ ∫ σ in Ioi s, c * exp (-γ₂ * σ) :=
            setIntegral_le_of_forall_le_of_nonneg measurableSet_Ioi hioi
              (fun σ _ ↦ by positivity) hint
        _ = c * (-exp (-γ₂ * s) / -γ₂) := by
            rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hγ₂)]
        _ = Q * exp (-μ * min s R) * (exp (γ₂ * s) * exp (-γ₂ * s)) / γ₂ := by
            rw [hc_def, neg_div_neg_eq]; ring
        _ = Q * exp (-μ * min s R) / γ₂ := by rw [hexp, mul_one]
    -- The integral inequality bounds the weighted supremum by `A + M / 2`.
    have hbound : ∀ s ≥ s₀, exp (μ * min s R) * f s ≤ A + M / 2 := by
      intro s hs
      have hK : K * exp (-γ₁ * (s - s₀)) ≤ max K 0 * exp (μ * s₀) * exp (-μ * min s R) := by
        calc K * exp (-γ₁ * (s - s₀)) ≤ max K 0 * exp (-γ₁ * (s - s₀)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
          _ ≤ max K 0 * exp (μ * s₀ + -μ * min s R) := by
              gcongr
              nlinarith [min_le_left s R, hs]
          _ = max K 0 * exp (μ * s₀) * exp (-μ * min s R) := by rw [exp_add]; ring
      have hfs : f s ≤ (max K 0 * exp (μ * s₀) + Q * L) * exp (-μ * min s R) := by
        calc f s ≤ _ := hf s hs
          _ ≤ max K 0 * exp (μ * s₀) * exp (-μ * min s R) + Q * exp (-μ * min s R) / (γ₁ - μ) +
              Q * exp (-μ * min s R) / γ₂ := add_le_add (add_le_add hK (hfwd s hs)) (hbwd s hs)
          _ = (max K 0 * exp (μ * s₀) + Q * L) * exp (-μ * min s R) := by rw [hL_def]; ring
      calc exp (μ * min s R) * f s
          ≤ exp (μ * min s R) * ((max K 0 * exp (μ * s₀) + Q * L) * exp (-μ * min s R)) :=
            mul_le_mul_of_nonneg_left hfs (exp_pos _).le
        _ = (max K 0 * exp (μ * s₀) + Q * L) * (exp (μ * min s R) * exp (-μ * min s R)) := by
            ring
        _ = A + η * L * M := by rw [← exp_add, hA_def, hQ_def]; simp; ring
        _ = A + M / 2 := by rw [hηL]; ring
    have hMle : M ≤ A + M / 2 := csSup_le hSne (by rintro _ ⟨s, hs, rfl⟩; exact hbound s hs)
    intro s hs
    linarith [hmem s hs]
  refine ⟨2 * A, fun s hs ↦ ?_⟩
  have hs' := key s s hs
  rw [min_self] at hs'
  calc f s = exp (μ * s) * f s * exp (-μ * s) := by
        rw [mul_comm (exp _), mul_assoc, ← exp_add]; simp
    _ ≤ 2 * A * exp (-μ * s) := mul_le_mul_of_nonneg_right hs' (exp_pos _).le

end SymplecticGeometry

end
