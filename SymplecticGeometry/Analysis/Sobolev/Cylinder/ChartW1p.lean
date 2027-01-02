/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnchoredNorm
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
import SymplecticGeometry.Analysis.Sobolev.Cylinder.ChartLp
import SymplecticGeometry.Analysis.Sobolev.Cylinder.ContinuousValue
import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEnd
import SymplecticGeometry.Analysis.Sobolev.Leibniz
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Submersion
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# `W^{1,r}` of the cylinder read through a chart on a compact set

For `2 < r < ∞`, an element `x` of Tau Ceti's Sobolev space `W^{1,r}(ℝ × S¹, V)` of the cylinder
has a continuous representative `TauCeti.CylinderSobolev.continuousValue r x : ℝ × ℝ → V`, of
period one in `t`, with a weak derivative on the plane that is locally `Lʳ`, of period one in `t`,
and whose partial derivatives are the components of the jet of `x` on the strip
(`TauCeti.CylinderSobolev.exists_hasWeakFDerivOn_continuousValue`). Read it through a map
`φ : ℂ → ℝ × ℝ`, such as the cylinder coordinates `(s, t)` of a point of the cylinder as a
function of a complex coordinate near that point: `u w = continuousValue r x (φ w)`. This file
shows that on a compact set `K ⊆ ℂ`, on a neighbourhood of which `φ` is `C¹`, and on which `φ` is
injective with invertible derivative, `u` is a `W^{1,r}` function controlled by `x`: on the
interior of `K` it has the weak derivative `w ↦ D (φ w) ∘ Dφ w`, which lies in `Lʳ(K)`, and whose
`Lʳ` norm on `K` is at most a constant, independent of `x`, times `‖x‖`. The same field is a weak
derivative on every smaller open set (`TauCeti.HasWeakFDerivOn.mono`). On a closed disc `u` is
moreover continuous, and bounded pointwise by a constant times `‖x‖`. Finally, on a closed disc
about `0`, let `m` be the product of `u` with a `C¹` field `T` of linear maps between
finite-dimensional spaces. Then `m` is continuous, has a weak derivative on the open disc whose
`Lʳ` norm is at most a constant times `‖x‖`, its value `m 0` is bounded by a constant times
`‖x‖`, and so is its anchored end norm in the neck coordinates `Complex.neckExp ρ₀`.

The weak derivative is given by the chain rule along a `C¹` map with surjective derivative
(`TauCeti.HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv`). By periodicity `D (φ w)` is
`D` read through the periodic chart `w ↦ ((φ w).1, Int.fract (φ w).2)`, so its `Lʳ` norm on
`K` is bounded by that of `D` on the strip (`SymplecticGeometry.exists_eLpNorm_comp_fract_le`),
which is at most `2 ‖x‖` (`TauCeti.CylinderSobolev.eLpNorm_le_two_mul_enorm_of_ae_apply_eq`); the
factor `Dφ w` is bounded on the compact set `K`.

## Main results

* `TauCeti.CylinderSobolev.eLpNorm_le_two_mul_enorm_of_ae_apply_eq`: a field of linear maps on the
  plane whose values on `(1, 0)` and `(0, 1)` are the derivative components of the jet of `x` on
  the strip has `Lʳ` norm on the strip at most `2 ‖x‖`.
* `SymplecticGeometry.exists_hasWeakFDerivOn_continuousValue_comp_eLpNorm_le`: on a compact set
  `K`, the reading of the continuous representative through `φ` has a weak derivative on the
  interior of `K`, in `Lʳ` on `K`, whose `Lʳ` norm on `K` is at most `C ‖x‖`, with `C` independent
  of `x`.
* `SymplecticGeometry.exists_continuousValue_comp_closedBall`: on a closed disc, the reading is
  continuous, bounded pointwise by `C ‖x‖`, and has a weak derivative on the open disc, in `Lʳ`,
  whose `Lʳ` norm on the closed disc is at most `C ‖x‖`, with `C` independent of `x`.
* `SymplecticGeometry.exists_clm_apply_continuousValue_comp_anchoredEndENorm_le`: for a `C¹`
  field `T` of linear maps, the product `m w = T w (continuousValue r x (φ w))` on a closed
  disc about `0` is continuous, has a weak derivative on the open disc, in `Lʳ`, with `Lʳ` norm
  at most `C ‖x‖` (`SymplecticGeometry.exists_hasWeakFDerivOn_clm_apply_eLpNorm_le`), satisfies
  `‖m 0‖ ≤ C ‖x‖`, and its anchored end norm in the neck coordinates is at most `C ‖x‖`, by
  `SymplecticGeometry.anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public section

open MeasureTheory Set Metric Complex TopologicalSpace
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **The `Lʳ` norm on the strip of a derivative field of an element of `W^{1,r}`.** Let
`x = (ξ, ξ_s, ξ_t)` be in `W^{1,r}(ℝ × S¹, V)`, and `D` a field of linear maps `ℝ × ℝ → V`,
almost everywhere strongly measurable on the strip, with `D z (1, 0) = ξ_s z` and
`D z (0, 1) = ξ_t z` for almost every `z` of the strip. Then the `Lʳ` norm of `D` on the strip
is at most `2 ‖x‖`. -/
theorem eLpNorm_le_two_mul_enorm_of_ae_apply_eq (x : W1p V r) {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V}
    (hD : AEStronglyMeasurable D stripMeasure)
    (hDx : ∀ᵐ z ∂stripMeasure, D z (1, 0) = ((x : Lp (V × V × V) r stripMeasure) z).2.1 ∧
      D z (0, 1) = ((x : Lp (V × V × V) r stripMeasure) z).2.2) :
    eLpNorm D r stripMeasure ≤ 2 * ‖x‖ₑ := by
  have h : ∀ᵐ z ∂stripMeasure, ‖D z‖ ≤ 2 * ‖(x : Lp (V × V × V) r stripMeasure) z‖ := by
    filter_upwards [hDx] with z hz
    calc ‖D z‖ ≤ ‖D z (1, 0)‖ + ‖D z (0, 1)‖ :=
          (D z).opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one
      _ ≤ _ := by
          rw [hz.1, hz.2, two_mul]
          exact add_le_add ((norm_fst_le _).trans (norm_snd_le _))
            ((norm_snd_le _).trans (norm_snd_le _))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hD h r).trans_eq ?_
  rw [ENNReal.ofReal_ofNat, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, Submodule.norm_coe]

end TauCeti.CylinderSobolev

namespace SymplecticGeometry

open TauCeti TauCeti.CylinderSobolev TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {r : ℝ≥0∞} [Fact (1 ≤ r)] {K U : Set ℂ} {φ : ℂ → ℝ × ℝ}

/-- **`W^{1,r}` of the cylinder read through a chart on a compact set.** Let `2 < r < ∞`, let
`K ⊆ ℂ` be compact, and let `φ : ℂ → ℝ × ℝ` be `C¹` on an open set `U ⊇ K`, injective on `K`, with
invertible derivative at each point of `K`. Then there is a finite constant `C` such that for every
`x ∈ W^{1,r}(ℝ × S¹, V)`, the reading `w ↦ continuousValue r x (φ w)` of its continuous
representative has on the interior of `K` a weak derivative `D` in `Lʳ(K)` with
`‖D‖_{Lʳ(K)} ≤ C ‖x‖`. By `TauCeti.HasWeakFDerivOn.mono`, `D` is also a weak derivative on every
open `Ω ⊆ K`. -/
theorem exists_hasWeakFDerivOn_continuousValue_comp_eLpNorm_le (hr : 2 < r) (hrt : r ≠ ∞)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (fderiv ℝ φ w).IsInvertible) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : W1p V r, ∃ D : ℂ → ℂ →L[ℝ] V,
      HasWeakFDerivOn volume ⟨interior K, isOpen_interior⟩ (fun w ↦ continuousValue r x (φ w)) D ∧
      MemLp D r (volume.restrict K) ∧ eLpNorm D r (volume.restrict K) ≤ C * ‖x‖ₑ := by
  have hφd : ∀ w ∈ U, HasFDerivAt φ (fderiv ℝ φ w) w := fun w hw ↦
    ((hφ.differentiableOn one_ne_zero w hw).differentiableAt (hU.mem_nhds hw)).hasFDerivAt
  have hφ' : ∀ w ∈ K, HasFDerivWithinAt φ (fderiv ℝ φ w) K w := fun w hw ↦
    (hφd w (hKU hw)).hasFDerivWithinAt
  have hcont : ContinuousOn (fderiv ℝ φ) K :=
    (hφ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  obtain ⟨C₁, hC₁, hle⟩ :=
    exists_eLpNorm_comp_fract_le (F := ℝ × ℝ →L[ℝ] V) hK hφ' hcont hinj hinv r
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨ENNReal.ofReal M * C₁ * 2, by finiteness, fun x ↦ ?_⟩
  obtain ⟨D₀, hD₀, hD₀loc, hD₀per, hD₀x⟩ := exists_hasWeakFDerivOn_continuousValue hr hrt x
  -- `D₀` has period one in `t`, so it only sees the fractional part of `t`.
  have hper : ∀ s t, D₀ (s, Int.fract t) = D₀ (s, t) := fun s t ↦
    Function.Periodic.apply_fract (f := fun t ↦ D₀ (s, t)) (hD₀per s) t
  set D : ℂ → ℂ →L[ℝ] V := fun w ↦ (D₀ ((φ w).1, Int.fract (φ w).2)).comp (fderiv ℝ φ w)
  have hwd : HasWeakFDerivOn volume ⟨interior K, isOpen_interior⟩
      (fun w ↦ continuousValue r x (φ w)) D := by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hsurj : ∀ w ∈ ((⟨interior K, isOpen_interior⟩ : Opens ℂ) : Set ℂ),
        Function.Surjective (fderiv ℝ φ w) := fun w hw ↦ by
      obtain ⟨L, hL⟩ := hinv w (interior_subset hw)
      rw [← hL]
      exact L.surjective
    convert hD₀.comp_contDiffOn_of_surjective_fderiv (μ₀ := volume)
      (hφ.mono (interior_subset.trans hKU)) hsurj
      (mapsTo_univ _ _) using 2 with w
    simp [D, hper]
  -- The `Lʳ` bound.
  have hD₀strip : AEStronglyMeasurable D₀ stripMeasure := by
    have h := hD₀loc.aestronglyMeasurable_restrict isOpen_univ.isLocallyClosed
    rw [Measure.restrict_univ] at h
    exact h.restrict
  have hDsm : AEStronglyMeasurable D (volume.restrict K) :=
    (ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V).aestronglyMeasurable_comp₂
      (aestronglyMeasurable_comp_fract hK hφ' hcont hinj hinv hD₀strip)
      (hcont.aestronglyMeasurable hK.measurableSet)
  have hbound : eLpNorm D r (volume.restrict K) ≤ ENNReal.ofReal M * C₁ * 2 * ‖x‖ₑ := by
    have hpt : ∀ᵐ w ∂volume.restrict K,
        ‖D w‖ ≤ M * ‖D₀ ((φ w).1, Int.fract (φ w).2)‖ := by
      refine ae_restrict_of_forall_mem hK.measurableSet fun w hw ↦ ?_
      calc ‖D w‖ ≤ ‖D₀ ((φ w).1, Int.fract (φ w).2)‖ * ‖fderiv ℝ φ w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖D₀ ((φ w).1, Int.fract (φ w).2)‖ * M :=
            mul_le_mul_of_nonneg_left (hM w hw) (norm_nonneg _)
        _ = _ := mul_comm _ _
    calc eLpNorm D r (volume.restrict K)
        ≤ ENNReal.ofReal M * eLpNorm (fun w ↦ D₀ ((φ w).1, Int.fract (φ w).2)) r
            (volume.restrict K) := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hDsm hpt r
      _ ≤ ENNReal.ofReal M * (C₁ * (2 * ‖x‖ₑ)) := by
          gcongr
          exact (hle D₀).trans (by
            gcongr
            exact eLpNorm_le_two_mul_enorm_of_ae_apply_eq x hD₀strip hD₀x)
      _ = _ := by ring
  have hmem : MemLp D r (volume.restrict K) :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_two.trans hr)).2 (hbound.trans_lt (by finiteness))
  exact ⟨D, hwd, hmem, hbound⟩

/-- **`W^{1,r}` of the cylinder read through a chart on a closed disc.** Let `2 < r < ∞`, and let
`φ : ℂ → ℝ × ℝ` be `C¹` on an open set `U` containing the closed disc `closedBall c ρ`, injective on
it, with invertible derivative at each of its points. Then there is a finite constant `C` such that
for every `x ∈ W^{1,r}(ℝ × S¹, V)` the reading `u w = continuousValue r x (φ w)` of its continuous
representative is continuous on the closed disc, satisfies `‖u w‖ ≤ C ‖x‖` at every point, and has
on the open disc a weak derivative `D` in `Lʳ` with `‖D‖_{Lʳ(closedBall c ρ)} ≤ C ‖x‖`. -/
theorem exists_continuousValue_comp_closedBall (hr : 2 < r) (hrt : r ≠ ∞) {c : ℂ} {ρ : ℝ}
    (hU : IsOpen U) (hsub : closedBall c ρ ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hinj : InjOn φ (closedBall c ρ)) (hinv : ∀ w ∈ closedBall c ρ, (fderiv ℝ φ w).IsInvertible) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : W1p V r,
      ContinuousOn (fun w ↦ continuousValue r x (φ w)) (closedBall c ρ) ∧
      (∀ w, ‖continuousValue r x (φ w)‖ₑ ≤ C * ‖x‖ₑ) ∧
      ∃ D : ℂ → ℂ →L[ℝ] V,
        HasWeakFDerivOn volume ⟨ball c ρ, isOpen_ball⟩ (fun w ↦ continuousValue r x (φ w)) D ∧
        MemLp D r (volume.restrict (ball c ρ)) ∧
        eLpNorm D r (volume.restrict (closedBall c ρ)) ≤ C * ‖x‖ₑ := by
  obtain ⟨C, hC, h⟩ := exists_hasWeakFDerivOn_continuousValue_comp_eLpNorm_le (V := V) hr hrt
    (isCompact_closedBall c ρ) hU hsub hφ hinj hinv
  refine ⟨max C ‖continuousValue r (V := V)‖ₑ, by finiteness, fun x ↦ ⟨?_, fun w ↦ ?_, ?_⟩⟩
  · exact (continuousValue r x).continuous.comp_continuousOn
      (hφ.continuousOn.mono hsub)
  · calc ‖continuousValue r x (φ w)‖ₑ ≤ ‖continuousValue r (V := V)‖ₑ * ‖x‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_continuousValue_apply_le x (φ w))
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  · obtain ⟨D, hD, hDp, hDle⟩ := h x
    exact ⟨D, hD.mono ball_subset_interior_closedBall,
      hDp.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl),
      hDle.trans (mul_le_mul_left (le_max_left _ _) _)⟩

/-- **A `C¹` operator-valued factor times the chart reading, and its anchored end bound.** Let
`2 < r < ∞`, `ρ₀ > 0`, and `φ : ℂ → ℝ × ℝ` be `C¹` on an open set `U` containing the closed disc
`closedBall 0 ρ₀`, injective on it, with invertible derivative at each of its points. Let `V` and
`G` be finite-dimensional and `T : ℂ → (V →L[ℝ] G)` be `C¹` on an open set `U'` containing the
closed disc. Then there is a finite constant `C` such that for every `x ∈ W^{1,r}(ℝ × S¹, V)` the
map `m w = T w (continuousValue r x (φ w))`
* is continuous on the closed disc;
* has on the open disc a weak derivative `D` in `Lʳ` with `‖D‖_{Lʳ(closedBall 0 ρ₀)} ≤ C ‖x‖`;
* satisfies `‖m 0‖ ≤ C ‖x‖`;
* satisfies, for `δ = 1 - 2 / r`, that the anchored end norm of `m ∘ neckExp ρ₀` with anchor value
  `m 0` is at most `C ‖x‖`. -/
theorem exists_clm_apply_continuousValue_comp_anchoredEndENorm_le [FiniteDimensional ℝ V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] (hr : 2 < r)
    (hrt : r ≠ ∞) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (hinj : InjOn φ (closedBall 0 ρ₀))
    (hinv : ∀ w ∈ closedBall 0 ρ₀, (fderiv ℝ φ w).IsInvertible) {U' : Set ℂ} (hU' : IsOpen U')
    (hsub' : closedBall 0 ρ₀ ⊆ U') {T : ℂ → V →L[ℝ] G} (hT : ContDiffOn ℝ 1 T U') :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : W1p V r,
      ContinuousOn (fun w ↦ T w (continuousValue r x (φ w))) (closedBall 0 ρ₀) ∧
      (∃ D : ℂ → ℂ →L[ℝ] G,
        HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩
          (fun w ↦ T w (continuousValue r x (φ w))) D ∧
        MemLp D r (volume.restrict (ball 0 ρ₀)) ∧
        eLpNorm D r (volume.restrict (closedBall 0 ρ₀)) ≤ C * ‖x‖ₑ) ∧
      ‖T 0 (continuousValue r x (φ 0))‖ₑ ≤ C * ‖x‖ₑ ∧
      anchoredEndENorm r (1 - 2 / r.toReal) (T 0 (continuousValue r x (φ 0)))
        ((fun w ↦ T w (continuousValue r x (φ w))) ∘ Complex.neckExp ρ₀) ≤ C * ‖x‖ₑ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_continuousValue_comp_closedBall (V := V) hr hrt hU hsub hφ hinj
    hinv
  obtain ⟨A, B, h₂⟩ := exists_hasWeakFDerivOn_clm_apply_eLpNorm_le (μ := volume)
    (Ω := ⟨ball 0 ρ₀, isOpen_ball⟩) (one_le_two.trans hr.le) (isCompact_closedBall 0 ρ₀) hU'
    hsub' ball_subset_closedBall hT
  set K₀ : ℝ≥0∞ := ENNReal.ofReal (((1 - 2 / r.toReal)⁻¹ + 1 + 2 * Real.pi) * ρ₀ /
    (2 * Real.pi * ρ₀ ^ 2) ^ r.toReal⁻¹)
  refine ⟨(1 + K₀) * ((A + B) * C₁), by finiteness, fun x ↦ ?_⟩
  obtain ⟨hc, hpt, D, hD, hDp, hDle⟩ := h₁ x
  obtain ⟨hc', hD', hD'p, hbd, hptT⟩ := h₂ _ D hc hD hDp
  have hball : volume.restrict (ball (0 : ℂ) ρ₀) = volume.restrict (closedBall 0 ρ₀) :=
    (Measure.restrict_closedBall_eq_restrict_ball volume 0 ρ₀).symm
  -- Both the derivative and the anchor value are at most `X = (A + B) C₁ ‖x‖`.
  have hderiv : eLpNorm (fun w ↦ (T w).comp (D w) +
      (fderiv ℝ T w).flip (continuousValue r x (φ w))) r (volume.restrict (closedBall 0 ρ₀)) ≤
      (A + B) * C₁ * ‖x‖ₑ := by
    have h := hbd _ fun w _ ↦ hpt w
    rw [Opens.coe_mk, hball] at h
    calc _ ≤ _ := h
      _ ≤ A * (C₁ * ‖x‖ₑ) + B * (C₁ * ‖x‖ₑ) := by gcongr
      _ = _ := by ring
  have hval : ‖T 0 (continuousValue r x (φ 0))‖ₑ ≤ (A + B) * C₁ * ‖x‖ₑ :=
    (hptT 0 (mem_closedBall_self hρ₀.le)).trans <| by
      rw [mul_assoc]
      gcongr
      · exact le_self_add
      · exact hpt 0
  have hX : (1 + K₀) * ((A + B) * C₁) * ‖x‖ₑ = (A + B) * C₁ * ‖x‖ₑ + K₀ * ((A + B) * C₁ * ‖x‖ₑ) :=
    by ring
  refine ⟨hc', ⟨_, hD', hD'p, hderiv.trans ?_⟩, hval.trans ?_, ?_⟩
  · rw [hX]
    exact le_self_add
  · rw [hX]
    exact le_self_add
  · refine (anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn hρ₀ hr hrt hc' hD' hD'p).trans ?_
    rw [hX]
    exact add_le_add hval (by gcongr)

end SymplecticGeometry

end
