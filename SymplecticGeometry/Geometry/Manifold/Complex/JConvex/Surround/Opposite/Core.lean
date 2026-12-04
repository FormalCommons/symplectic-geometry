/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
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

* `SymplecticGeometry.eventually_fderiv_apply_modelDisc_modelDiscProj_neg_and_sub_pos`: near `0`,
  Taylor's bound from the block form of the second derivative gives `dg p (X p) < 0` where
  `t ≤ s`, and `dg p (Y p) > 0` where `s ≤ t`, at `p ≠ 0`. The constants of definiteness come
  from Tau Ceti's `IsCompact.exists_pos_forall_mul_norm_sq_le`.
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

/-- **Taylor's bound at the centre.** Let `g` be `C²` at `0` with `dg 0 = 0`, and let its second
derivative `Q` at `0` be negative definite on the image of the model disc `ι₀`, positive definite
on the kernel of `π₀`, and `Q (ι₀ x) y = 0` for `y` in that kernel. Then near `0`, at every
`p ≠ 0`, `dg p (ι₀ (π₀ p)) < 0` if `t ≤ s`, and `dg p (p - ι₀ (π₀ p)) > 0` if `s ≤ t`, where
`(s, t)` are the shape coordinates of `p`. -/
theorem eventually_fderiv_apply_modelDisc_modelDiscProj_neg_and_sub_pos
    {g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hg₀ : fderiv ℝ g 0 = 0)
    (hneg : ∀ x, x ≠ 0 → fderiv ℝ (fderiv ℝ g) 0 (modelDisc k m x) (modelDisc k m x) < 0)
    (hpos : ∀ y, modelDiscProj k m y = 0 → y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 y y)
    (hzero : ∀ x y, modelDiscProj k m y = 0 → fderiv ℝ (fderiv ℝ g) 0 (modelDisc k m x) y = 0) :
    ∀ᶠ p in 𝓝 0, p ≠ 0 →
      ((shape p).2 ≤ (shape p).1 →
        fderiv ℝ g p (modelDisc k m (modelDiscProj k m p)) < 0) ∧
      ((shape p).1 ≤ (shape p).2 →
        0 < fderiv ℝ g p (p - modelDisc k m (modelDiscProj k m p))) := by
  set Q := fderiv ℝ (fderiv ℝ g) 0
  set K := LinearMap.ker (modelDiscProj k m).toLinearMap
  -- The constants of definiteness on the two blocks.
  obtain ⟨c₁, hc₁, hc₁Q⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ -Q.bilinearComp (modelDisc k m) (modelDisc k m)) continuousOn_const
    (fun _ _ x hx ↦ by simpa using hneg x hx)
  obtain ⟨c₂, hc₂, hc₂Q⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ Q.bilinearComp K.subtypeL K.subtypeL) continuousOn_const
    (fun _ _ y hy ↦ by simpa using hpos y y.property (by simpa using hy))
  have hQX (x : EuclideanSpace ℝ (Fin k)) : c₁ * ‖x‖ ^ 2 ≤ -Q (modelDisc k m x) (modelDisc k m x) :=
    by simpa using hc₁Q () rfl x
  have hQY (y) (hy : modelDiscProj k m y = 0) : c₂ * ‖y‖ ^ 2 ≤ Q y y := by
    simpa using hc₂Q () rfl ⟨y, hy⟩
  have hsymm : IsSymmSndFDerivAt ℝ g 0 := hg.isSymmSndFDerivAt (by simp)
  have hQ : HasFDerivAt (fderiv ℝ g) Q 0 :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  set ε := min (c₁ / 4) (c₂ / 6)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  filter_upwards [hQ.isLittleO.def hε] with p hp hp0
  rw [hg₀, sub_zero, sub_zero] at hp
  -- `dg p` is `Q p` up to `ε ‖p‖`.
  have hR (w) : |fderiv ℝ g p w - Q p w| ≤ ε * ‖p‖ * ‖w‖ := by
    rw [← sub_apply]
    exact ((fderiv ℝ g p - Q p).le_opNorm w).trans (by gcongr)
  set x := modelDiscProj k m p
  set Y := p - modelDisc k m x
  have hY : modelDiscProj k m Y = 0 := by
    simp only [Y, map_sub, x, leftInverse_modelDiscProj (modelDiscProj k m p), sub_self]
  have hpXY : p = modelDisc k m x + Y := by simp [Y]
  have hQp : Q p = Q (modelDisc k m x) + Q Y := by rw [← map_add, ← hpXY]
  have hYX : Q Y (modelDisc k m x) = 0 := by rw [← hsymm, hzero x Y hY]
  have hs : ‖x‖ ^ 2 = (shape p).1 := norm_modelDiscProj_sq p
  have ht₁ : ‖Y‖ ^ 2 ≤ (shape p).2 := norm_sub_modelDisc_modelDiscProj_sq_le p
  have ht₂ : (shape p).2 ≤ 2 * ‖Y‖ ^ 2 := shape_snd_le_two_mul_norm_sub_modelDisc_modelDiscProj_sq p
  have hpn : ‖p‖ ≤ ‖x‖ + ‖Y‖ := by
    calc ‖p‖ = ‖modelDisc k m x + Y‖ := by rw [← hpXY]
      _ ≤ ‖x‖ + ‖Y‖ := by simpa using norm_add_le (modelDisc k m x) Y
  have hεc₁ : ε ≤ c₁ / 4 := min_le_left _ _
  have hεc₂ : ε ≤ c₂ / 6 := min_le_right _ _
  have hxn := norm_nonneg x
  have hYn := norm_nonneg Y
  constructor
  · intro hts
    have hYx : ‖Y‖ ≤ ‖x‖ := (pow_le_pow_iff_left₀ hYn hxn two_ne_zero).1 (by linarith)
    have hx0 : 0 < ‖x‖ := by
      refine lt_of_le_of_ne hxn fun h ↦ hp0 ?_
      have hY0 : Y = 0 := norm_eq_zero.1 (le_antisymm (h ▸ hYx) hYn)
      rw [hpXY, hY0, norm_eq_zero.1 h.symm, map_zero, add_zero]
    have h₁ := (abs_le.1 (hR (modelDisc k m x))).2
    rw [norm_modelDisc, hQp, add_apply, hYX, add_zero] at h₁
    have h₂ := hQX x
    have h₃ : ε * ‖p‖ * ‖x‖ ≤ ε * (2 * ‖x‖) * ‖x‖ := by gcongr; linarith
    have h₄ : ε * ‖x‖ ^ 2 ≤ c₁ / 4 * ‖x‖ ^ 2 := by gcongr
    have h₅ : 0 < c₁ * ‖x‖ ^ 2 := by positivity
    linarith
  · intro hst
    have hxY : ‖x‖ ≤ 2 * ‖Y‖ :=
      (pow_le_pow_iff_left₀ hxn (by positivity) two_ne_zero).1 (by nlinarith)
    have hY0 : 0 < ‖Y‖ := by
      refine lt_of_le_of_ne hYn fun h ↦ hp0 ?_
      have hx0 : x = 0 := norm_eq_zero.1 (le_antisymm (by linarith) hxn)
      rw [hpXY, norm_eq_zero.1 h.symm, hx0, map_zero, add_zero]
    have h₁ := (abs_le.1 (hR Y)).1
    rw [hQp, add_apply, hzero x Y hY, zero_add] at h₁
    have h₂ := hQY Y hY
    have h₃ : ε * ‖p‖ * ‖Y‖ ≤ ε * (3 * ‖Y‖) * ‖Y‖ := by gcongr; linarith
    have h₄ : ε * ‖Y‖ ^ 2 ≤ c₂ / 6 * ‖Y‖ ^ 2 := by gcongr
    have h₅ : 0 < c₂ * ‖Y‖ ^ 2 := by positivity
    linarith


/-- **Opposite differentials near the core of the model disc.** Let `g` be `C²` on an open set
`O` around the core `ι₀ '' closedBall 0 1`, with `dg 0 = 0`, its second derivative `Q` at `0`
negative definite on the image of `ι₀`, positive definite on the kernel of `π₀`, and
`Q (ι₀ x) y = 0` for `y` in that kernel, and with radial derivative `dg (ι₀ x) (ι₀ x) < 0` for
`x ∈ closedBall 0 1 \ {0}`. Then there is an open `G` around the core such that, for every
`Ψ : V → ℝ` with `dΨ p (ι₀ (π₀ p)) ≤ 0` for all `p` and `dΨ p (p - ι₀ (π₀ p)) > 0` where `s ≤ 1`
and `0 < t`, the differential `dΨ p` is not `-μ • dg p` for any `p ∈ G \ {0}` and `μ > 0`. -/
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
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.1
    (hs.and (eventually_fderiv_apply_modelDisc_modelDiscProj_neg_and_sub_pos
      (hg.contDiffAt (hO.mem_nhds h0O)) hg₀ hneg hpos hzero))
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
    · obtain ⟨hs1, hpU⟩ := hU p hp
      rcases le_total (shape p).2 (shape p).1 with hts | hst
      · exact hX ((hpU hp0).1 hts)
      · have hY := (hpU hp0).2 hst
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
