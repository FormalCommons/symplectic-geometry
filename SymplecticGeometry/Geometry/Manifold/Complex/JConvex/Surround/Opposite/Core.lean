/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Opposite differentials near the core of the model disc

On `V = ℂᵏ × ℂᵐ` write `X p = ι₀ (π₀ p)` for the real part of a point `p`, with `ι₀` the model
disc and `π₀` its projection, and `Y p = p - X p` for the rest. Let `g : V → ℝ` be `C²` near the
core `ι₀ '' closedBall 0 1`, with a critical point at `0` whose second derivative is negative
definite on the image `ℝᵏ × 0` of `ι₀`, positive definite on the kernel of `π₀`, and zero between
the two, and whose radial derivative `dg (ι₀ x) (ι₀ x)` is negative along the core away from `0`.
This file shows that, on a neighbourhood of the core, `dΨ p` is never a negative multiple of
`dg p` away from `0`, for every `Ψ` with `dΨ p (X p) ≤ 0` everywhere and `dΨ p (Y p) > 0` where
`s ≤ 1` and `t > 0`, with `(s, t)` the shape coordinates.

## Main results

* `SymplecticGeometry.eventually_abs_fderiv_apply_sub_fderiv_modelDisc_add_le`: near `0`, `dg p`
  is `Q p = Q (X p) + Q (Y p)` up to `ε (‖π₀ p‖ + ‖Y p‖)`, with `Q` the second derivative of `g`
  at `0`, from the little-o bound of `HasFDerivAt.isLittleO`.
* `SymplecticGeometry.eventually_fderiv_apply_modelDisc_modelDiscProj_neg` and
  `SymplecticGeometry.eventually_fderiv_apply_sub_modelDisc_modelDiscProj_pos`: near `0`,
  Taylor's bound from the block form of the second derivative gives `dg p (X p) < 0` where
  `t ≤ s`, and `dg p (Y p) > 0` where `s ≤ t`, at `p ≠ 0`. The constants of definiteness come
  from Tau Ceti's `ContinuousLinearMap.exists_pos_forall_le_neg_mul_sq`.
* `SymplecticGeometry.exists_isOpen_fderiv_ne_neg_smul`: an open neighbourhood `G` of the core on
  which `dΨ p ≠ -μ • dg p` for `p ≠ 0` and `μ > 0`. Near `0` it uses the bounds above, against
  the sign of `dΨ` on `X p` or on `Y p`; elsewhere it uses `dg p (X p) < 0`, an open condition
  that holds on the core.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 8.5 and the proof of Proposition 13.12
-/

public section

namespace SymplecticGeometry

open Metric Set Filter Topology ContinuousLinearMap

variable {k m : ℕ}

/-- **Taylor's bound at the centre, split along the model disc.** Let `g` be `C²` at `0` with
`dg 0 = 0`, and let `Q` be its second derivative at `0`. For every `ε > 0`, near `0`,
`|dg p w - (Q (ι₀ (π₀ p)) w + Q (p - ι₀ (π₀ p)) w)| ≤ ε (‖π₀ p‖ + ‖p - ι₀ (π₀ p)‖) ‖w‖` for
every `w`. -/
theorem eventually_abs_fderiv_apply_sub_fderiv_modelDisc_add_le
    {g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hg₀ : fderiv ℝ g 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 0, ∀ w, |fderiv ℝ g p w -
      (fderiv ℝ (fderiv ℝ g) 0 (modelDisc k m (modelDiscProj k m p)) w +
        fderiv ℝ (fderiv ℝ g) 0 (p - modelDisc k m (modelDiscProj k m p)) w)| ≤
      ε * (‖modelDiscProj k m p‖ + ‖p - modelDisc k m (modelDiscProj k m p)‖) * ‖w‖ := by
  have hQ : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  filter_upwards [hQ.isLittleO.def hε] with p hp w
  rw [hg₀, sub_zero, sub_zero] at hp
  have hpn : ‖p‖ ≤ ‖modelDiscProj k m p‖ + ‖p - modelDisc k m (modelDiscProj k m p)‖ := by
    simpa using norm_add_le (modelDisc k m (modelDiscProj k m p))
      (p - modelDisc k m (modelDiscProj k m p))
  rw [← add_apply, ← map_add, add_sub_cancel, ← sub_apply]
  exact ((fderiv ℝ g p - _).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    (hp.trans (mul_le_mul_of_nonneg_left hpn hε.le)) (norm_nonneg w))

/-- **Taylor's bound at the centre, on the real part.** Let `g` be `C²` at `0` with `dg 0 = 0`,
and let its second derivative `Q` at `0` be negative definite on the image of the model disc `ι₀`,
with `Q (ι₀ x) y = 0` for `y` in the kernel of `π₀`. Then near `0`, at every `p ≠ 0` with
`t ≤ s`, `dg p (ι₀ (π₀ p)) < 0`, where `(s, t)` are the shape coordinates of `p`. -/
theorem eventually_fderiv_apply_modelDisc_modelDiscProj_neg
    {g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hg₀ : fderiv ℝ g 0 = 0)
    (hneg : ∀ x, x ≠ 0 → fderiv ℝ (fderiv ℝ g) 0 (modelDisc k m x) (modelDisc k m x) < 0)
    (hzero : ∀ x y, modelDiscProj k m y = 0 → fderiv ℝ (fderiv ℝ g) 0 (modelDisc k m x) y = 0) :
    ∀ᶠ p in 𝓝 0, p ≠ 0 → (shape p).2 ≤ (shape p).1 →
      fderiv ℝ g p (modelDisc k m (modelDiscProj k m p)) < 0 := by
  set Q := fderiv ℝ (fderiv ℝ g) 0
  obtain ⟨c, hc, hQ⟩ := Q.exists_pos_forall_le_neg_mul_sq
    (LinearMap.range (modelDisc k m).toLinearMap)
    (by rintro _ ⟨x, rfl⟩ hx; exact hneg x (by rintro rfl; simp at hx))
  have hsymm : IsSymmSndFDerivAt ℝ g 0 := hg.isSymmSndFDerivAt (by simp)
  filter_upwards
    [eventually_abs_fderiv_apply_sub_fderiv_modelDisc_add_le hg hg₀ (ε := c / 4) (by positivity)]
    with p hR hp0 hts
  set x := modelDiscProj k m p
  set Y := p - modelDisc k m x
  have hY : modelDiscProj k m Y = 0 := by
    simp only [Y, map_sub, x, leftInverse_modelDiscProj (modelDiscProj k m p), sub_self]
  have hpXY : p = modelDisc k m x + Y := by simp [Y]
  have hxn := norm_nonneg x
  have hYn := norm_nonneg Y
  have hYx : ‖Y‖ ≤ ‖x‖ := (pow_le_pow_iff_left₀ hYn hxn two_ne_zero).1
    ((norm_sub_modelDisc_modelDiscProj_sq_le p).trans (hts.trans (norm_modelDiscProj_sq p).ge))
  have hx0 : 0 < ‖x‖ := by
    refine lt_of_le_of_ne hxn fun h ↦ hp0 ?_
    have hY0 : Y = 0 := norm_eq_zero.1 (le_antisymm (h ▸ hYx) hYn)
    rw [hpXY, hY0, norm_eq_zero.1 h.symm, map_zero, add_zero]
  have h₁ := (abs_le.1 (hR (modelDisc k m x))).2
  have hYX : Q Y (modelDisc k m x) = 0 := by rw [← hsymm, hzero x Y hY]
  rw [norm_modelDisc, hYX, add_zero] at h₁
  have h₂ := hQ (modelDisc k m x) ⟨x, rfl⟩
  rw [norm_modelDisc] at h₂
  have h₃ : c / 4 * (‖x‖ + ‖Y‖) * ‖x‖ ≤ c / 4 * (2 * ‖x‖) * ‖x‖ := by gcongr; linarith
  have h₄ : 0 < c * ‖x‖ ^ 2 := by positivity
  linarith

/-- **Taylor's bound at the centre, off the real part.** Let `g` be `C²` at `0` with `dg 0 = 0`,
and let its second derivative `Q` at `0` be positive definite on the kernel of `π₀`, with
`Q (ι₀ x) y = 0` for `y` in that kernel. Then near `0`, at every `p ≠ 0` with `s ≤ t`,
`dg p (p - ι₀ (π₀ p)) > 0`, where `(s, t)` are the shape coordinates of `p`. -/
theorem eventually_fderiv_apply_sub_modelDisc_modelDiscProj_pos
    {g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hg₀ : fderiv ℝ g 0 = 0)
    (hpos : ∀ y, modelDiscProj k m y = 0 → y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 y y)
    (hzero : ∀ x y, modelDiscProj k m y = 0 → fderiv ℝ (fderiv ℝ g) 0 (modelDisc k m x) y = 0) :
    ∀ᶠ p in 𝓝 0, p ≠ 0 → (shape p).1 ≤ (shape p).2 →
      0 < fderiv ℝ g p (p - modelDisc k m (modelDiscProj k m p)) := by
  set Q := fderiv ℝ (fderiv ℝ g) 0
  obtain ⟨c, hc, hQ⟩ := (-Q).exists_pos_forall_le_neg_mul_sq
    (LinearMap.ker (modelDiscProj k m).toLinearMap)
    (fun y hy hy0 ↦ by simpa using hpos y hy hy0)
  filter_upwards
    [eventually_abs_fderiv_apply_sub_fderiv_modelDisc_add_le hg hg₀ (ε := c / 6) (by positivity)]
    with p hR hp0 hst
  set x := modelDiscProj k m p
  set Y := p - modelDisc k m x
  have hY : modelDiscProj k m Y = 0 := by
    simp only [Y, map_sub, x, leftInverse_modelDiscProj (modelDiscProj k m p), sub_self]
  have hpXY : p = modelDisc k m x + Y := by simp [Y]
  have hxn := norm_nonneg x
  have hYn := norm_nonneg Y
  have hs : ‖x‖ ^ 2 = (shape p).1 := norm_modelDiscProj_sq p
  have ht : (shape p).2 ≤ 2 * ‖Y‖ ^ 2 := shape_snd_le_two_mul_norm_sub_modelDisc_modelDiscProj_sq p
  have hxY : ‖x‖ ≤ 2 * ‖Y‖ :=
    (pow_le_pow_iff_left₀ hxn (by positivity) two_ne_zero).1 (by nlinarith)
  have hY0 : 0 < ‖Y‖ := by
    refine lt_of_le_of_ne hYn fun h ↦ hp0 ?_
    have hx0 : x = 0 := norm_eq_zero.1 (le_antisymm (by linarith) hxn)
    rw [hpXY, norm_eq_zero.1 h.symm, hx0, map_zero, add_zero]
  have h₁ := (abs_le.1 (hR Y)).1
  rw [hzero x Y hY, zero_add] at h₁
  have h₂ : c * ‖Y‖ ^ 2 ≤ Q Y Y := by simpa using hQ Y hY
  have h₃ : c / 6 * (‖x‖ + ‖Y‖) * ‖Y‖ ≤ c / 6 * (3 * ‖Y‖) * ‖Y‖ := by gcongr; linarith
  have h₄ : 0 < c * ‖Y‖ ^ 2 := by positivity
  linarith

/-- **Opposite differentials near the core of the model disc.** Let `g` be `C²` on an open set
`O` around the core `ι₀ '' closedBall 0 1`, with `dg 0 = 0`, its second derivative `Q` at `0`
negative definite on the image of `ι₀`, positive definite on the kernel of `π₀`, and
`Q (ι₀ x) y = 0` for `y` in that kernel, and with radial derivative `dg (ι₀ x) (ι₀ x) < 0` for
`x ∈ closedBall 0 1 \ {0}`. Then there is an open `G` around the core such that, for every
`Ψ : V → ℝ` with `dΨ p (ι₀ (π₀ p)) ≤ 0` for all `p` and `dΨ p (p - ι₀ (π₀ p)) > 0` at the `p` whose
shape coordinates `(s, t)` have `s ≤ 1` and `0 < t`, the differential `dΨ p` is not
`-μ • dg p` for any `p ∈ G \ {0}` and `μ > 0`. -/
theorem exists_isOpen_fderiv_ne_neg_smul
    {g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ}
    {O : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))} (hO : IsOpen O)
    (hDO : modelDisc k m '' closedBall 0 1 ⊆ O) (hg : ContDiffOn ℝ 2 g O)
    (hg₀ : fderiv ℝ g 0 = 0)
    (hneg : ∀ x, x ≠ 0 → fderiv ℝ (fderiv ℝ g) 0 (modelDisc k m x) (modelDisc k m x) < 0)
    (hpos : ∀ y, modelDiscProj k m y = 0 → y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 y y)
    (hzero : ∀ x y, modelDiscProj k m y = 0 → fderiv ℝ (fderiv ℝ g) 0 (modelDisc k m x) y = 0)
    (hrad : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, x ≠ 0 →
      fderiv ℝ g (modelDisc k m x) (modelDisc k m x) < 0) :
    ∃ G, IsOpen G ∧ modelDisc k m '' closedBall 0 1 ⊆ G ∧
      ∀ Ψ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ,
        (∀ p, fderiv ℝ Ψ p (modelDisc k m (modelDiscProj k m p)) ≤ 0) →
        (∀ p, (shape p).1 ≤ 1 → 0 < (shape p).2 →
          0 < fderiv ℝ Ψ p (p - modelDisc k m (modelDiscProj k m p))) →
        ∀ p ∈ G, p ≠ 0 → ∀ μ : ℝ, 0 < μ → fderiv ℝ Ψ p ≠ -μ • fderiv ℝ g p := by
  have h0O : (0 : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ∈ O :=
    hDO ⟨0, mem_closedBall_self zero_le_one, map_zero _⟩
  have hs : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
      (shape p).1 < 1 := by
    have : Continuous fun p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ↦
        (shape p).1 := continuous_fst.comp continuous_shape
    exact this.continuousAt.eventually_lt continuousAt_const (by simp [shape_fst])
  have hg0 := hg.contDiffAt (hO.mem_nhds h0O)
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.1
    (hs.and ((eventually_fderiv_apply_modelDisc_modelDiscProj_neg hg0 hg₀ hneg hzero).and
      (eventually_fderiv_apply_sub_modelDisc_modelDiscProj_pos hg0 hg₀ hpos hzero)))
  -- Away from the centre, the radial sign of `dg` is an open condition.
  have hW : IsOpen (O ∩ (fun p ↦ fderiv ℝ g p (modelDisc k m (modelDiscProj k m p))) ⁻¹' Iio 0) :=
    ((hg.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply
      (by fun_prop : Continuous fun p ↦ modelDisc k m (modelDiscProj k m p)).continuousOn
      ).isOpen_inter_preimage hO isOpen_Iio
  refine ⟨U ∪ (O ∩ (fun p ↦ fderiv ℝ g p (modelDisc k m (modelDiscProj k m p))) ⁻¹' Iio 0),
    hUo.union hW, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl (by simpa using hU0)
    · refine Or.inr ⟨hDO ⟨x, hx, rfl⟩, ?_⟩
      simpa [mem_preimage, leftInverse_modelDiscProj x] using hrad x hx hx0
  · intro Ψ hΨX hΨY p hp hp0 μ hμ hΨ
    have happ (w) : fderiv ℝ Ψ p w = -μ * fderiv ℝ g p w := by simp [hΨ]
    -- Where `dg p (X p) < 0`, the sign of `dΨ p (X p)` is wrong.
    have hX (h : fderiv ℝ g p (modelDisc k m (modelDiscProj k m p)) < 0) : False := by
      have := hΨX p
      rw [happ] at this
      nlinarith
    rcases hp with hp | ⟨-, hp⟩
    · obtain ⟨hs1, hpX, hpY⟩ := hU p hp
      rcases le_total (shape p).2 (shape p).1 with hts | hst
      · exact hX (hpX hp0 hts)
      · have hY := hpY hp0 hst
        have ht : 0 < (shape p).2 := by
          refine lt_of_lt_of_le ?_ (norm_sub_modelDisc_modelDiscProj_sq_le p)
          refine pow_pos (norm_pos_iff.2 fun h ↦ ?_) 2
          rw [h, map_zero] at hY
          exact lt_irrefl _ hY
        have := hΨY p hs1.le ht
        rw [happ] at this
        nlinarith
    · exact hX hp

end SymplecticGeometry

end
