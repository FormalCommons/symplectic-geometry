/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Algebra.Order.Field
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleLevelEnergy

/-!
# No energy is lost on the necks of a bubble level

Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of a bubble tree (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`), found in the rescaling `(s, ε)`, with composed scales
`κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ`. Suppose that a mass `m` concentrates at
`w₀` in that rescaling, and that the necks between the rescaling and the level, the annuli
`R κₙ ≤ |w - cₙ| ≤ r εₙ` of `ℂ`, carry vanishing energy for large `R` and then small `r > 0`.
This file shows that `m` is then the area of the map `v` of the level plus the masses `m' z` of
its bubbling points `z ∈ Z`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.eq_integral_add_sum_of_tendsto`: that identity.

## Proof

For large `R`, the energy of `uₙ` over the square `ball cₙ (κₙ R)` of `ℝ × ℝ` is eventually close
to the area of `v` plus the masses of `Z`
(`IsBubbleLevel.eventually_abs_setIntegral_ball_mul_sub_lt`
in `SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleLevelEnergy.lean`). For small
`r > 0`, the energy of `uₙ` over the concentration square `ball (sₙ + εₙ w₀) (εₙ r)` tends to
`m` up to a small error. Since `s'ₙ → w₀` and `ε'ₙ → 0`, the square of the level eventually lies
in the concentration square, which bounds `m` from below. The rest of the concentration square
lies in the neck `R κₙ ≤ |w - cₙ| ≤ 3 r εₙ`
(`Complex.ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le`), which
lies in turn in the concentration square of radius `4 r`
(`Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset`), where the energy density
is integrable and nonnegative; this bounds `m` from above.

This way of fitting an annulus of `ℂ` between squares of `ℝ × ℝ` follows the proof of
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`), itself
adapted from Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_setIntegral_ball_sdiff_ball_lt`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where no energy is lost on the necks.
-/

public section

open Filter MeasureTheory Metric Set Topology

open Complex (equivRealProdCLM
  ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le
  preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset
  setIntegral_preimage_equivRealProdCLM_symm)

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- For `r > 0` and any `R`, eventually the composed centres `sₙ + εₙ s'ₙ` lie within `εₙ r / 2`
of `sₙ + εₙ w₀`, and `κₙ R < εₙ r / 2`. -/
private theorem IsBubbleLevel.eventually_norm_sub_lt_and_mul_lt
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop,
      ‖s n + ε n • s' n - (s n + ε n • w₀)‖ < ε n * r / 2 ∧ ε n * ε' n * R < ε n * r / 2 := by
  have hε'R : Tendsto (fun n ↦ ε' n * R) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale).mul_const R
  filter_upwards [hε, h.tendsto_center (ball_mem_nhds w₀ (half_pos hr)),
    hε'R.eventually (gt_mem_nhds (half_pos hr))]
    with n hεn (hs'n : dist _ _ < _) (hRn : ε' n * R < r / 2)
  refine ⟨?_, ?_⟩
  · rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hεn.le,
      ← dist_eq_norm, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hs'n hεn
  · rw [mul_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hRn hεn

/-- **No energy is lost on the necks of a level.** Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a`
be a level, found in the rescaling `(s, ε)` with eventually positive scales `εₙ`, and write
`κₙ = εₙ ε'ₙ` and `cₙ = sₙ + εₙ s'ₙ` for its composed scales and centres. Suppose that:

* a mass `m` concentrates at `w₀`: for small `r > 0`, the energies of the `uₙ` over the squares
  `ball (sₙ + εₙ w₀) (εₙ r)` of `ℝ × ℝ` converge to `m + g r`, where `g r → 0` as `r → 0⁺`, and
  on these squares the energy densities are eventually integrable and almost everywhere
  nonnegative;
* the necks carry vanishing energy: for every `η > 0`, for large `R` and then small `r > 0`, the
  energy of `uₙ` over the annulus `R κₙ ≤ |w - cₙ| ≤ r εₙ` of `ℂ` is eventually less than `η`;
* off the bubbling points `Z`, the energy densities of the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for
  the rescaled data `κₙ K(cₙ + κₙ w)`, converge locally uniformly to the area density of `v`.

Then `m` is the area of `v` plus the masses `∑ z ∈ Z, m' z`.

For a child level at a bubbling point `z` of a parent level, the concentration is the field
`tendsto_setIntegral_ball` of the parent, with `g r` the area of the parent's map over the
punctured ball about `z` (`IsBubbleLevel.tendsto_setIntegral_ball_sdiff`). The statement takes
none of the soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested` directly:
it takes the vanishing of the neck energy in the form that
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`
derives from them. -/
theorem IsBubbleLevel.eq_integral_add_sum_of_tendsto
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hε : ∀ᶠ n in atTop, 0 < ε n)
    {m : ℝ} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hconc : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + g r)))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (s n + ε n • w₀) (ε n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • w₀) (ε n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck : ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ r * ε n},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η)
    (hdens : TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    m = (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z := by
  set L := (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z
  set f := fun n ↦ ω.floerEnergyDensity (Ks n) (Kt n) (u n)
  have hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n := by
    filter_upwards [hε, h.tendsto_scale self_mem_nhdsWithin] with n h₁ h₂ using mul_pos h₁ h₂
  -- The squares of the level eventually lie in a concentration square, where the energy
  -- densities are integrable.
  obtain ⟨r₀, hr₀loc, hr₀ : 0 < r₀⟩ := (hloc.and self_mem_nhdsWithin).exists
  have hlocR : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      IntegrableOn (f n) (ball (s n + ε n • s' n) (ε n * ε' n * R)) :=
    Eventually.of_forall fun R ↦ by
      filter_upwards [hr₀loc, h.eventually_norm_sub_lt_and_mul_lt hε R hr₀]
        with n hn ⟨hc, hR⟩
      exact hn.1.mono_set (ball_subset_ball' (by rw [dist_eq_norm]; linarith))
  have hlevel := h.eventually_abs_setIntegral_ball_mul_sub_lt hκ hlocR hdens
  have h3 := tendsto_const_mul_nhdsGT_zero (three_pos : (0 : ℝ) < 3)
  have h4 := tendsto_const_mul_nhdsGT_zero (four_pos : (0 : ℝ) < 4)
  -- The main estimate: `m` lies within a few `η` of `L`.
  have key (η : ℝ) (hη : 0 < η) : L - 3 * η < m ∧ m < L + 4 * η := by
    obtain ⟨R, hRlev, hRneck⟩ := (hlevel η hη |>.and (hneck η hη)).exists
    obtain ⟨r, (hr : 0 < r), hrconc, hrloc, hrneck, (hgr : |g r - 0| < η)⟩ :=
      (eventually_mem_nhdsWithin.and <| hconc.and <| (h4.eventually hloc).and <|
        (h3.eventually hRneck).and (hg.eventually (Metric.ball_mem_nhds 0 hη))).exists
    rw [sub_zero, abs_lt] at hgr
    obtain ⟨n, hnconc, hnlev, hnloc, hnneck, hεn, hc, hR⟩ :=
      ((hrconc.eventually (Metric.ball_mem_nhds _ hη)).and <| hRlev.and <| hrloc.and <|
        hrneck.and <| hε.and (h.eventually_norm_sub_lt_and_mul_lt hε R hr)).exists
    simp only [Real.dist_eq, abs_lt] at hnconc hnlev
    obtain ⟨hint, hnn⟩ := hnloc
    -- Abbreviations for the squares and the neck.
    set c := s n + ε n • s' n
    set C := ball (s n + ε n • w₀) (ε n * r)
    set D := ball c (ε n * ε' n * R)
    set N := equivRealProdCLM.symm ⁻¹' {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm c‖ ∧
      ‖w - equivRealProdCLM.symm c‖ ≤ (3 * r) * ε n}
    have hC4 : C ⊆ ball (s n + ε n • w₀) (ε n * (4 * r)) :=
      ball_subset_ball (by nlinarith)
    have hDC : D ⊆ C := ball_subset_ball' (by rw [dist_eq_norm]; nlinarith)
    have hNC : N ⊆ ball (s n + ε n • w₀) (ε n * (4 * r)) :=
      (preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset hc).trans
        (sdiff_subset.trans (ball_subset_ball (by nlinarith)))
    have hCDN : C \ D ⊆ N := fun y hy ↦ by
      obtain ⟨h₁, h₂⟩ := ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le
        hc.le hy
      exact ⟨by linarith, by nlinarith⟩
    have hintC := hint.mono_set hC4
    have hnnC := ae_restrict_of_ae_restrict_of_subset hC4 hnn
    -- The energy over the square of the level is at most that over the concentration square.
    have hDle : ∫ y in D, f n y ≤ ∫ y in C, f n y :=
      setIntegral_mono_set hintC hnnC (Eventually.of_forall hDC)
    -- The rest of the concentration square lies in the neck.
    have hCD : ∫ y in C \ D, f n y ≤ ∫ y in N, f n y :=
      setIntegral_mono_set (hint.mono_set hNC) (ae_restrict_of_ae_restrict_of_subset hNC hnn)
        (Eventually.of_forall hCDN)
    rw [setIntegral_sdiff measurableSet_ball hintC hDC] at hCD
    have hNlt : ∫ y in N, f n y < η := by
      rw [setIntegral_preimage_equivRealProdCLM_symm]
      exact hnneck
    constructor <;> linarith [hnconc.1, hnconc.2, hnlev.1, hnlev.2]
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη ↦ ?_)
    (le_of_forall_pos_lt_add fun η hη ↦ ?_)
  · linarith [(key (η / 4) (by positivity)).2]
  · linarith [(key (η / 3) (by positivity)).1]

end TauCeti.SmoothTwoForm

end
