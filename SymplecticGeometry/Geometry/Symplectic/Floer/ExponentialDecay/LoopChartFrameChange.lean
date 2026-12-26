/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChartStructure
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChartComplexLinearPart
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChartFrame

/-!
# Changing a complex frame near an end into a function of the chart point

Let `u : ℝ × ℝ → M` be read near `s = +∞` in a periodic family of charts `κ : ℝ × F → M`, as
`u (s, t) = κ (t, v (s, t))` with `v → 0` uniformly in `t`, and let `Φ` be a complex frame along
`u`: invertible maps `F → T_{u z} M`, smooth into the tangent bundle on each vector, of period one
in `t`, carrying multiplication by `Complex.I` to structures `J s` that equal `J₀` for large `s`.
This file changes `Φ` for large `s` into a frame that is there a smooth function `G` of `t` and of
the chart point `v (s, t)`.

With `D_t (y) = d κ_t (y)` and `B (s, t) = D_t (v (s, t))⁻¹ ∘ Φ (s, t)`, the changed frame at
`(s, t)` is `D_t (v (s, t)) ∘ C`, where `C` is the complex-linear part of `B (r s, t)` from
`Complex.I` to the structure `J₀` pulled back along `κ t` at `v (s, t)`. Here
`r s = s - (s - S - 1) θ (s - S - 1)`, with `θ` Mathlib's `Real.smoothTransition`, so that `r s = s`
for `s ≤ S + 1` and `r s = S + 1` for `s ≥ S + 2`. For `S < s ≤ S + 1` the map `B (s, t)` is
already complex linear, so the change is `Φ` there.

## Main results

* `SymplecticGeometry.Floer.exists_frame_eq_mfderiv_comp_loopChart_atTop`: the changed frame and
  the map `G`, with their properties.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (trivializations along
  Floer cylinders).
-/

public section

open Set Function Filter Topology TauCeti Bundle Metric
open scoped Manifold ContDiff

namespace SymplecticGeometry.Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **A complex frame changed near `+∞` into a smooth function of `t` and the chart point.** Let
`Φ` be a complex frame along `u : ℝ × ℝ → M`: invertible, smooth into the tangent bundle on each
vector, of period one in `t`, and carrying multiplication by `Complex.I` to the structure `J s` at
`u (s, t)`, where `J s = J₀` for `s ≥ b`. Let `κ : ℝ × F → M` be smooth on `univ ×ˢ ball 0 ρ`, of
period one in `t`, with invertible `d κ_t` on the ball, and let `v`, smooth on `Ioi a ×ˢ univ` and
of period one in `t`, satisfy `‖v (s, t)‖ < ρ` and `u (s, t) = κ (t, v (s, t))` for `s > a`, and
tend to `0` uniformly in `t`.

Then there are `S ≥ 0`, `ρ' ∈ (0, ρ]`, a map `G : ℝ × F → (F →L[ℝ] E)` and a frame `Φ'` along `u`
with the same four properties as `Φ`, equal to `Φ` for `s ≤ S`, such that `G` is invertible, smooth
into the tangent bundle over `κ` on each vector, and complex linear from `Complex.I` to `J₀` at
`κ (t, y)`, on `univ ×ˢ ball 0 ρ'`, has period one in `t`, and `‖v (s, t)‖ < ρ'` and
`Φ' (s, t) = G (t, v (s, t))` for `s ≥ S + 2`. -/
theorem exists_frame_eq_mfderiv_comp_loopChart_atTop
    {J : ℝ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    {u : ℝ × ℝ → M} {Φ : ℝ × ℝ → F →L[ℝ] E}
    (hΦinv : ∀ z, (Φ z).IsInvertible)
    (hΦ : ∀ w, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
      fun z ↦ (⟨u z, Φ z w⟩ : TangentBundle I M))
    (hΦper : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    (hΦJ : ∀ z w, Φ z (Complex.I • w) = J z.1 (u z) (Φ z w))
    {b : ℝ} (hJ : ∀ s ≥ b, J s = J₀)
    {κ : ℝ × F → M} {ρ : ℝ} (hρ : 0 < ρ)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ ball 0 ρ))
    (hκper : ∀ t y, κ (t + 1, y) = κ (t, y))
    (hinv : ∀ t, ∀ y ∈ ball (0 : F) ρ, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    {a : ℝ} {v : ℝ × ℝ → F} (hv : ContDiffOn ℝ ∞ v (Ioi a ×ˢ univ))
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvu : ∀ s > a, ∀ t, ‖v (s, t)‖ < ρ ∧ u (s, t) = κ (t, v (s, t)))
    (hvlim : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖v (s, t)‖ < ε) :
    ∃ S, 0 ≤ S ∧ ∃ ρ', 0 < ρ' ∧ ρ' ≤ ρ ∧ ∃ G : ℝ × F → F →L[ℝ] E, ∃ Φ' : ℝ × ℝ → F →L[ℝ] E,
      (∀ z, (Φ' z).IsInvertible) ∧
      (∀ w, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        fun z ↦ (⟨u z, Φ' z w⟩ : TangentBundle I M)) ∧
      (∀ s t, Φ' (s, t + 1) = Φ' (s, t)) ∧
      (∀ z w, Φ' z (Complex.I • w) = J z.1 (u z) (Φ' z w)) ∧
      (∀ s ≤ S, ∀ t, Φ' (s, t) = Φ (s, t)) ∧
      (∀ p ∈ univ ×ˢ ball (0 : F) ρ', (G p).IsInvertible) ∧
      (∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent ∞
        (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ ball 0 ρ')) ∧
      (∀ t y, G (t + 1, y) = G (t, y)) ∧
      (∀ p ∈ univ ×ˢ ball (0 : F) ρ', ∀ w, G p (Complex.I • w) = J₀ (κ p) (G p w)) ∧
      ∀ s ≥ S + 2, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ' (s, t) = G (t, v (s, t)) := by
  classical
  set D : ℝ → F → F →L[ℝ] E := fun t y ↦ mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y
  set C : ℝ → F → (F →L[ℝ] F) → F →L[ℝ] F := fun t y B ↦
    complexLinearPartContinuousLinearMap (Complex.smulIEquiv F : F →L[ℝ] F)
      (loopChartAlmostComplexStructure I J₀ κ t y).toLinearMap.toContinuousLinearMap B
  set B : ℝ × ℝ → F →L[ℝ] F := fun z ↦ (D z.2 (v z)).inverse ∘L Φ z
  obtain ⟨ρ', hρ', hρ'ρ, hrad⟩ :=
    exists_forall_isInvertible_complexLinearPartContinuousLinearMap_loopChartAlmostComplexStructure
      J₀ hρ one_ne_zero hκ hinv hκper (Complex.smulIEquiv F : F →L[ℝ] F)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hvlim ρ' hρ')
  set S := max (max a b) (max s₀ 0)
  have haS : a ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hbS : b ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hs₀S : s₀ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have h0S : 0 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  -- the cut-off of `s`
  set r : ℝ → ℝ := fun s ↦ s - (s - S - 1) * Real.smoothTransition (s - S - 1)
  have hr_of_le (s : ℝ) (hs : s ≤ S + 1) : r s = s := by
    simp [r, Real.smoothTransition.zero_of_nonpos (by linarith : s - S - 1 ≤ 0)]
  have hr_of_ge (s : ℝ) (hs : S + 2 ≤ s) : r s = S + 1 := by
    simp only [r, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - S - 1)]
    ring
  have hr_gt (s : ℝ) (hs : S < s) : S < r s := by
    rcases le_or_gt s (S + 1) with h | h
    · rw [hr_of_le s h]
      exact hs
    · have h1 := Real.smoothTransition.le_one (s - S - 1)
      have h2 : (s - S - 1) * Real.smoothTransition (s - S - 1) ≤ s - S - 1 := by
        nlinarith
      simp only [r]
      linarith
  have hr_smooth : ContDiff ℝ ∞ r :=
    contDiff_id.sub (((contDiff_id.sub contDiff_const).sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)))
  -- facts beyond `S`
  have haS' (s : ℝ) (hs : S < s) : a < s := haS.trans_lt hs
  have hvball (s : ℝ) (hs : S < s) (t : ℝ) : v (s, t) ∈ ball (0 : F) ρ' :=
    mem_ball_zero_iff.2 (hs₀ s (hs₀S.trans hs.le) t)
  have hvballρ (s : ℝ) (hs : S < s) (t : ℝ) : v (s, t) ∈ ball (0 : F) ρ :=
    ball_subset_ball hρ'ρ (hvball s hs t)
  have huS (s : ℝ) (hs : S < s) (t : ℝ) : u (s, t) = κ (t, v (s, t)) :=
    (hvu s (haS' s hs) t).2
  have hJS (s : ℝ) (hs : S < s) : J s = J₀ := hJ s (hbS.trans hs.le)
  have hBinv (s : ℝ) (hs : S < s) (t : ℝ) : (B (s, t)).IsInvertible :=
    (hinv t _ (hvballρ s hs t)).inverse.comp (hΦinv _)
  have hBlin (s : ℝ) (hs : S < s) (t : ℝ) :
      IsComplexLinear ((Complex.smulIEquiv F : F →L[ℝ] F) : F →ₗ[ℝ] F)
        (loopChartAlmostComplexStructure I J₀ κ t (v (s, t))).toLinearMap
        (B (s, t) : F →ₗ[ℝ] F) :=
    isComplexLinear_of_apply fun w ↦ by
      have hΦ₀ (w : F) : Φ (s, t) (Complex.I • w) = J₀ (κ (t, v (s, t))) (Φ (s, t) w) := by
        rw [hΦJ, hJS s hs, huS s hs t]
      have h := inverse_mfderiv_comp_apply_I_smul J₀ rfl (hinv t _ (hvballρ s hs t)) hΦ₀ w
      simp only [B, D, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
        Complex.smulIEquiv_apply, ContinuousLinearMap.comp_apply]
      exact h
  have hCinv (s : ℝ) (hs : S < s) (t : ℝ) (y : F) (hy : y ∈ ball (0 : F) ρ') :
      (C t y (B (s, t))).IsInvertible :=
    hrad t y hy _ (hvball s hs t) _ (hBinv s hs t) (hBlin s hs t)
  have hCeq (s : ℝ) (hs : S < s) (t : ℝ) : C t (v (s, t)) (B (s, t)) = B (s, t) := by
    refine IsComplexLinear.complexLinearPartContinuousLinearMap_eq ?_
      (AlmostComplexStructure.toContinuousLinearMap_mul_self _)
    rw [LinearMap.coe_toContinuousLinearMap]
    exact hBlin s hs t
  have hDB (s : ℝ) (hs : S < s) (t : ℝ) : D t (v (s, t)) ∘L B (s, t) = Φ (s, t) := by
    ext w
    exact (hinv t _ (hvballρ s hs t)).self_apply_inverse _
  have hDper (t : ℝ) (y : F) : D (t + 1) y = D t y := by
    have h : (fun y ↦ κ (t + 1, y)) = fun y ↦ κ (t, y) := funext (hκper t)
    simp only [D]
    rw [h]
  have hCper (t : ℝ) (y : F) (B' : F →L[ℝ] F) : C (t + 1) y B' = C t y B' := by
    simp only [C, periodic_loopChartAlmostComplexStructure J₀ hκper t]
  have hBper (s t : ℝ) : B (s, t + 1) = B (s, t) := by
    simp only [B, hDper, hvper, hΦper]
  -- the changed frame and the map `G`
  set Φ' : ℝ × ℝ → F →L[ℝ] E := fun z ↦
    if z.1 ≤ S then Φ z else D z.2 (v z) ∘L C z.2 (v z) (B (r z.1, z.2))
  set G : ℝ × F → F →L[ℝ] E := fun p ↦ D p.1 p.2 ∘L C p.1 p.2 (B (S + 1, p.1))
  have hΦ'_hi (z : ℝ × ℝ) (hz : S < z.1) :
      Φ' z = D z.2 (v z) ∘L C z.2 (v z) (B (r z.1, z.2)) :=
    ite_eq_right (not_le.2 hz)
  have hΦ'_lo (s t : ℝ) (hs : s ≤ S + 1) : Φ' (s, t) = Φ (s, t) := by
    by_cases h : s ≤ S
    · exact ite_eq_left h
    · rw [hΦ'_hi (s, t) (not_le.1 h)]
      simp only [hr_of_le s hs]
      rw [hCeq s (not_le.1 h) t, hDB s (not_le.1 h) t]
  have hmk {x y : M} (e : E) (h : x = y) :
      (⟨x, e⟩ : TangentBundle I M) = ⟨y, e⟩ := by
    subst h
    rfl
  -- smoothness beyond `S`
  have hW : IsOpen (Ioi S ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hBsm : ContDiffOn ℝ ∞ B (Ioi S ×ˢ univ) :=
    contDiffOn_inverse_mfderiv_comp isOpen_ball hκ hinv hW
      (hv.mono (prod_mono (Ioi_subset_Ioi haS) subset_rfl))
      (fun z hz ↦ hvballρ z.1 hz.1 z.2) (fun z hz ↦ huS z.1 hz.1 z.2)
      (fun w ↦ (hΦ w).contMDiffOn)
  have hBr : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ B (r z.1, z.2)) (Ioi S ×ˢ univ) :=
    hBsm.comp ((hr_smooth.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun z hz ↦ ⟨hr_gt z.1 hz.1, mem_univ _⟩
  have hp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × F) ∞ (fun z : ℝ × ℝ ↦ (z.2, v z))
      (Ioi S ×ˢ univ) :=
    (contDiffOn_snd.prodMk (hv.mono (prod_mono (Ioi_subset_Ioi haS) subset_rfl))).contMDiffOn
  have hΦ'sm (w : F) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
      fun z ↦ (⟨u z, Φ' z w⟩ : TangentBundle I M) := by
    intro z₀
    rcases le_or_gt z₀.1 S with hz₀ | hz₀
    · refine (hΦ w z₀).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
        (show z₀.1 < S + 1 by linarith)] with z hz
      rw [← Prod.mk.eta (p := z), hΦ'_lo z.1 z.2 (le_of_lt hz)]
    · have h := contMDiffOn_mfderiv_comp_complexLinearPartContinuousLinearMap J₀ isOpen_ball hκ
        hinv hW hp (fun z hz ↦ ⟨mem_univ _, hvballρ z.1 hz.1 z.2⟩) hBr.contMDiffOn w
      refine (h.contMDiffAt (hW.mem_nhds ⟨hz₀, mem_univ _⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hz₀] with z hz
      rw [hΦ'_hi z hz]
      exact hmk _ (huS z.1 hz z.2)
  refine ⟨S, h0S, ρ', hρ', hρ'ρ, G, Φ', fun z ↦ ?_, hΦ'sm, fun s t ↦ ?_, fun z w ↦ ?_,
    fun s hs t ↦ ite_eq_left hs, fun p hp ↦ ?_, fun w ↦ ?_, fun t y ↦ ?_, fun p hp w ↦ ?_,
    fun s hs t ↦ ⟨hs₀ s (by linarith) t, ?_⟩⟩
  · -- invertible
    rcases le_or_gt z.1 S with hz | hz
    · rw [show Φ' z = Φ z from ite_eq_left hz]
      exact hΦinv z
    · rw [hΦ'_hi z hz]
      exact (hinv z.2 _ (hvballρ z.1 hz z.2)).comp
        (hCinv (r z.1) (hr_gt z.1 hz) z.2 _ (hvball z.1 hz z.2))
  · -- periodic
    rcases le_or_gt s S with hs | hs
    · rw [show Φ' (s, t + 1) = Φ (s, t + 1) from ite_eq_left hs,
        show Φ' (s, t) = Φ (s, t) from ite_eq_left hs, hΦper]
    · rw [hΦ'_hi (s, t + 1) hs, hΦ'_hi (s, t) hs]
      simp only [hDper, hCper, hBper, hvper]
  · -- complex linear
    rcases le_or_gt z.1 S with hz | hz
    · rw [show Φ' z = Φ z from ite_eq_left hz]
      exact hΦJ z w
    · rw [hΦ'_hi z hz, hJS z.1 hz, ← Prod.mk.eta (p := z), huS z.1 hz z.2]
      exact mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart_apply_I_smul J₀
        (hinv z.2 _ (hvballρ z.1 hz z.2)) _ w
  · -- `G` invertible
    exact (hinv p.1 _ (ball_subset_ball hρ'ρ hp.2)).comp
      (hCinv (S + 1) (by linarith) p.1 p.2 hp.2)
  · -- `G` smooth
    have hBc : ContMDiffOn 𝓘(ℝ, ℝ × F) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun p : ℝ × F ↦ B (S + 1, p.1))
        (univ ×ˢ ball 0 ρ') :=
      (hBsm.comp (contDiff_const.prodMk contDiff_fst).contDiffOn
        fun _ _ ↦ ⟨by simp, mem_univ _⟩).contMDiffOn
    exact contMDiffOn_mfderiv_comp_complexLinearPartContinuousLinearMap J₀ isOpen_ball hκ hinv
      (isOpen_univ.prod isOpen_ball) contMDiffOn_id
      (fun p hp ↦ ⟨mem_univ _, ball_subset_ball hρ'ρ hp.2⟩) hBc w
  · -- `G` periodic
    simp only [G, hDper, hCper, hBper]
  · -- `G` complex linear
    exact mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart_apply_I_smul J₀
      (hinv p.1 _ (ball_subset_ball hρ'ρ hp.2)) _ w
  · -- `Φ' = G (t, v)` beyond `S + 2`
    rw [hΦ'_hi (s, t) (by simp only; linarith)]
    simp only [G, hr_of_ge s hs]

end SymplecticGeometry.Floer

end
