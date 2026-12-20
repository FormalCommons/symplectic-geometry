/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.ODE.Gronwall.Power

/-!
# A function bounded by a constant plus a multiple of the square root of its derivative

Let `f : ℝ → ℝ` be continuous on `[a, ∞)`, differentiable on `(a, ∞)`, and suppose that
`f x ≤ A + K * √(f' x)` for every `x > a`. Then `f ≤ A` on `[a, ∞)`
(`le_of_le_add_mul_sqrt_deriv`).

Indeed, where `g = f - A` is positive, the inequality gives `g ^ 2 ≤ K ^ 2 * g'`, a Riccati
inequality whose solutions blow up in finite time. If `g x₁ = c > 0`, Tau Ceti's level-crossing
lemma `TauCeti.lt_image_of_deriv_pos_boundary`, at the level `c / 2`, shows that `g ≥ c / 2` on
`[x₁, ∞)`, since `g' > 0` wherever `g` is positive. Then Tau Ceti's Riccati inequality
`TauCeti.mul_sub_lt_of_sq_le_mul_hasDerivAt`, applied to `g` on `[x₁, x₁ + K ^ 2 / c]`, gives
`K ^ 2 < K ^ 2`.

No sign of `f'` or of `K` is assumed: where `f' x < 0` the square root vanishes, and for `K ≤ 0`
the hypothesis already says `f ≤ A`. Continuity of `f` at `a` cannot be dropped: the function
equal to `A + 1` at `a` and to `A` on `(a, ∞)` satisfies the other hypotheses with `f' = 0`.

Such an inequality, with `f` an energy and `A + K √f'` the bound that an isoperimetric
inequality gives for it, is the analytic step that shows that a holomorphic half-cylinder whose
loops converge to a point has finite energy.
-/

public section

open Set

namespace SymplecticGeometry

/-- If `f` is continuous on `[a, ∞)`, has the derivative `f' x` at every `x > a`, and satisfies
`f x ≤ A + K * √(f' x)` for every `x > a`, then `f x ≤ A` for every `x ≥ a`. -/
theorem le_of_le_add_mul_sqrt_deriv {f f' : ℝ → ℝ} {a A K : ℝ} (hf : ContinuousOn f (Ici a))
    (hf' : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Ioi a, f x ≤ A + K * √(f' x)) : ∀ x ∈ Ici a, f x ≤ A := by
  -- Where `f x > A`, the hypothesis gives `0 < f' x` and `(f x - A) ^ 2 ≤ K ^ 2 * f' x`.
  have hsq : ∀ x ∈ Ioi a, 0 < f x - A → 0 < f' x ∧ (f x - A) ^ 2 ≤ K ^ 2 * f' x := by
    intro x hx hpos
    have h := hle x hx
    have hfpos : 0 < f' x := by
      by_contra! h0
      rw [Real.sqrt_eq_zero'.2 h0, mul_zero] at h
      linarith
    refine ⟨hfpos, ?_⟩
    calc (f x - A) ^ 2 ≤ (K * √(f' x)) ^ 2 := pow_le_pow_left₀ hpos.le (by linarith) 2
      _ = K ^ 2 * f' x := by rw [mul_pow, Real.sq_sqrt hfpos.le]
  have main : ∀ x ∈ Ioi a, f x ≤ A := by
    intro x₁ hx₁
    by_contra! hlt
    set c := f x₁ - A
    have hc : 0 < c := sub_pos.2 hlt
    -- `K` is nonzero, since otherwise the hypothesis at `x₁` already gives `f x₁ ≤ A`.
    have hK : 0 < K ^ 2 := by
      obtain ⟨h1, h2⟩ := hsq x₁ hx₁ hc
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h h1.le]
    -- `f` stays above `A + c / 2` on `[x₁, ∞)`.
    have habove : ∀ y ∈ Ici x₁, A + c / 2 ≤ f y := by
      intro y hy
      rcases (mem_Ici.1 hy).eq_or_lt with rfl | hy
      · linarith
      refine (TauCeti.lt_image_of_deriv_pos_boundary
        (hf.mono (Icc_subset_Ici_iff hy.le |>.2 hx₁.le))
        (fun x hx heq => ⟨hf' x (hx₁.trans_le hx.1), (hsq x (hx₁.trans_le hx.1) (by linarith)).1⟩)
        (by linarith) ⟨hy, le_rfl⟩).le
    -- Tau Ceti's Riccati inequality for `f - A` on `[x₁, x₁ + K ^ 2 / c]` gives `K ^ 2 < K ^ 2`.
    have hb : x₁ ≤ x₁ + K ^ 2 / c := le_add_of_nonneg_right (by positivity)
    have := TauCeti.mul_sub_lt_of_sq_le_mul_hasDerivAt (φ := fun x => f x - A) (φ' := f') hb hK
      ((hf.mono (Icc_subset_Ici_iff hb |>.2 (hx₁.le))).sub continuousOn_const)
      (fun s hs => (hf' s (hx₁.trans hs.1)).sub_const A)
      (fun s hs => (hsq s (hx₁.trans hs.1)
        (by linarith [habove s hs.1.le])).2)
    simp only [add_sub_cancel_left] at this
    rw [mul_div_cancel₀ _ hc.ne'] at this
    exact lt_irrefl _ this
  -- At `a` itself, by continuity.
  intro x hx
  rcases (mem_Ici.1 hx).lt_or_eq with hx | rfl
  · exact main x hx
  · exact le_of_tendsto ((hf a self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall main)

end SymplecticGeometry

end
