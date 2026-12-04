/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module

/-!
# Differentials that cannot be opposite near the attaching sphere

When a Stein germ `φ̂` is glued to a surrounding `f` of an attaching sphere by a smoothed maximum,
a critical point of the maximum where the two functions are close is a point where `df` is a
nonpositive multiple of `dφ̂`. Near the attaching sphere `f` is an interpolation, with small
errors, between functions whose differentials are close to `dφ̂`. This file shows that such a
`df` is never a nonpositive multiple of `dφ̂`, and that the closeness holds on an open set around
a set on which the differentials agree.

The first statement is linear algebra in a normed space. Let `a`, `b`, `e` lie within `κ * ‖v‖`
of `v`, with `κ, η ≤ 1 / 8`. If `d` lies within `η * ‖a‖` of a point of the segment `[a, b]`,
and `d'` within `η * ‖d‖` of a point of the segment `[d, e]`, then `d` and `d'` both lie at
distance less than `‖v‖` from `v` (in fact within `17 / 64 * ‖v‖` and `217 / 512 * ‖v‖`), while
every `-μ • v` with `0 ≤ μ` lies at distance `(1 + μ) * ‖v‖` from `v`.

## Main results

* `SymplecticGeometry.ne_neg_smul_of_norm_sub_lt`: a vector at distance less than `‖v‖` from `v`
  is not a nonpositive multiple of `v`.
* `SymplecticGeometry.norm_sub_lt_of_near_segments`: the two estimates above.
* `SymplecticGeometry.ne_neg_smul_of_near_segments`: neither `d` nor `d'` is a nonpositive
  multiple of `v`.
* `SymplecticGeometry.exists_isOpen_norm_fderiv_sub_lt`: for `C¹` maps whose differentials agree
  and do not vanish on a set `K`, the differentials are relatively close on an open set
  around `K`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Theorem 8.5.
-/

public section

namespace SymplecticGeometry

open Metric Set

section Linear

variable {E : Type*}

/-- A vector at distance less than `‖v‖` from `v` is not a nonpositive multiple of `v`. -/
theorem ne_neg_smul_of_norm_sub_lt [SeminormedAddCommGroup E] [NormedSpace ℝ E] {v w : E}
    (h : ‖w - v‖ < ‖v‖) {μ : ℝ} (hμ : 0 ≤ μ) : w ≠ -μ • v := by
  rintro rfl
  have : ‖-μ • v - v‖ = (1 + μ) * ‖v‖ := by
    rw [show -μ • v - v = -(1 + μ) • v by module, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg v]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `a`, `b`, `e` lie within `κ * ‖v‖` of `v ≠ 0`, with `κ, η ≤ 1 / 8`. If `d` lies within
`η * ‖a‖` of the point `(1 - t₀) • a + t₀ • b` of the segment `[a, b]`, and `d'` within
`η * ‖d‖` of the point `(1 - t₁) • d + t₁ • e` of the segment `[d, e]`, then both `d` and `d'`
lie at distance less than `‖v‖` from `v`. -/
theorem norm_sub_lt_of_near_segments {v a b e d d' : E} {κ η t₀ t₁ : ℝ} (hv : v ≠ 0)
    (hκ : κ ≤ 1 / 8) (hη : η ≤ 1 / 8) (ha : ‖a - v‖ ≤ κ * ‖v‖) (hb : ‖b - v‖ ≤ κ * ‖v‖)
    (he : ‖e - v‖ ≤ κ * ‖v‖) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (hd : ‖d - ((1 - t₀) • a + t₀ • b)‖ ≤ η * ‖a‖)
    (hd' : ‖d' - ((1 - t₁) • d + t₁ • e)‖ ≤ η * ‖d‖) :
    ‖d - v‖ < ‖v‖ ∧ ‖d' - v‖ < ‖v‖ := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hκv : κ * ‖v‖ ≤ 1 / 8 * ‖v‖ := mul_le_mul_of_nonneg_right hκ hv0.le
  -- a point of a segment whose ends lie in `closedBall v r` lies in it too
  have hseg : ∀ {x y : E} {r t : ℝ}, ‖x - v‖ ≤ r → ‖y - v‖ ≤ r → t ∈ Icc (0 : ℝ) 1 →
      ‖(1 - t) • x + t • y - v‖ ≤ r := fun {x y r t} hx hy ht => by
    simpa [mem_closedBall, dist_eq_norm] using
      convex_closedBall v r (x := x) (y := y) (by simpa [dist_eq_norm] using hx)
        (by simpa [dist_eq_norm] using hy) (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hc₀ : ‖(1 - t₀) • a + t₀ • b - v‖ ≤ 1 / 8 * ‖v‖ := hseg (ha.trans hκv) (hb.trans hκv) ht₀
  have hna : ‖a‖ ≤ 9 / 8 * ‖v‖ := by
    have := norm_le_norm_add_norm_sub' a v
    linarith [norm_sub_rev a v]
  have hda : ‖d - ((1 - t₀) • a + t₀ • b)‖ ≤ 1 / 8 * ‖a‖ :=
    hd.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg a))
  have hdv : ‖d - v‖ ≤ 17 / 64 * ‖v‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub d ((1 - t₀) • a + t₀ • b) v
    linarith
  have hnd : ‖d‖ ≤ 81 / 64 * ‖v‖ := by
    have := norm_le_norm_add_norm_sub' d v
    linarith [norm_sub_rev d v]
  have hc₁ : ‖(1 - t₁) • d + t₁ • e - v‖ ≤ 17 / 64 * ‖v‖ :=
    hseg hdv (he.trans (by linarith)) ht₁
  have hdd : ‖d' - ((1 - t₁) • d + t₁ • e)‖ ≤ 1 / 8 * ‖d‖ :=
    hd'.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg d))
  have := norm_sub_le_norm_sub_add_norm_sub d' ((1 - t₁) • d + t₁ • e) v
  constructor <;> linarith

/-- Under the hypotheses of `SymplecticGeometry.norm_sub_lt_of_near_segments`, neither `d` nor
`d'` is a nonpositive multiple `-μ • v` of `v`. -/
theorem ne_neg_smul_of_near_segments {v a b e d d' : E} {κ η t₀ t₁ : ℝ} (hv : v ≠ 0)
    (hκ : κ ≤ 1 / 8) (hη : η ≤ 1 / 8) (ha : ‖a - v‖ ≤ κ * ‖v‖) (hb : ‖b - v‖ ≤ κ * ‖v‖)
    (he : ‖e - v‖ ≤ κ * ‖v‖) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (hd : ‖d - ((1 - t₀) • a + t₀ • b)‖ ≤ η * ‖a‖)
    (hd' : ‖d' - ((1 - t₁) • d + t₁ • e)‖ ≤ η * ‖d‖) {μ : ℝ} (hμ : 0 ≤ μ) :
    d ≠ -μ • v ∧ d' ≠ -μ • v := by
  obtain ⟨h₁, h₂⟩ := norm_sub_lt_of_near_segments hv hκ hη ha hb he ht₀ ht₁ hd hd'
  exact ⟨ne_neg_smul_of_norm_sub_lt h₁ hμ, ne_neg_smul_of_norm_sub_lt h₂ hμ⟩

end Linear

section Differential

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Let `f` and `g` be `C¹` on an open set `O`, and let their differentials agree and be nonzero
at every point of `K ⊆ O`. Then for every `κ > 0` there is an open `U` with `K ⊆ U ⊆ O` on which
the differential of `f` lies within `κ * ‖fderiv 𝕜 g x‖` of that of `g`, strictly; in
particular the differential of `g` does not vanish on `U`. -/
theorem exists_isOpen_norm_fderiv_sub_lt {f g : E → F} {O K : Set E} (hO : IsOpen O)
    (hf : ContDiffOn 𝕜 1 f O) (hg : ContDiffOn 𝕜 1 g O) (hKO : K ⊆ O)
    (hfg : ∀ x ∈ K, fderiv 𝕜 f x = fderiv 𝕜 g x) (hg0 : ∀ x ∈ K, fderiv 𝕜 g x ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧
      ∀ x ∈ U, ‖fderiv 𝕜 f x - fderiv 𝕜 g x‖ < κ * ‖fderiv 𝕜 g x‖ := by
  have hc : ContinuousOn (fun x => (fderiv 𝕜 f x, fderiv 𝕜 g x)) O :=
    (hf.continuousOn_fderiv_of_isOpen hO le_rfl).prodMk
      (hg.continuousOn_fderiv_of_isOpen hO le_rfl)
  have ht : IsOpen {p : (E →L[𝕜] F) × (E →L[𝕜] F) | ‖p.1 - p.2‖ < κ * ‖p.2‖} :=
    isOpen_lt (continuous_fst.sub continuous_snd).norm (continuous_const.mul continuous_snd.norm)
  refine ⟨_, hc.isOpen_inter_preimage hO ht, fun x hx => ⟨hKO hx, ?_⟩, inter_subset_left,
    fun x hx => hx.2⟩
  simp only [mem_preimage, mem_ofPred_eq, hfg x hx, sub_self, norm_zero]
  exact mul_pos hκ (norm_pos_iff.2 (hg0 x hx))

end Differential

end SymplecticGeometry

end
