/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Sobolev.Strip.SliceAverage
public import SymplecticGeometry.Analysis.Calculus.FDeriv.Submodule
public import SymplecticGeometry.Analysis.Normed.Module.Seminorm.OfENNReal
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SymplecticGeometry.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Anchored seminorms on a neck and on an end of the cylinder

Sections of the trivial bundle with fibre `E` over the cylinder `ℝ × S¹` are maps
`ξ : ℝ × ℝ → E`, read on the fundamental domain `t ∈ [0, 1]`; `∂s ξ` and `∂t ξ` are the values of
`fderiv ℝ ξ` on `(1, 0)` and `(0, 1)`, as in Tau Ceti's `TauCeti.StripSobolev.jet`. This file
defines the weighted, anchored seminorms carried by a long neck `[0, L] × S¹` and by an end
`[0, ∞) × S¹`, for an exponent `r` and a weight rate `δ` (in the applications `2 < r < ∞` and
`δ = 1 - 2 / r`):

* `SymplecticGeometry.weightedJetENorm r μ w m ξ`: the sum of the `Lʳ(μ)` norms of
  `w(s) (ξ - m)`, `w(s) ∂s ξ` and `w(s) ∂t ξ`, for a weight `w : ℝ → ℝ` of the first variable and
  an anchor value `m : E`.
* `SymplecticGeometry.anchoredNeckENorm r δ L ξ`: on the neck, with the weight
  `SymplecticGeometry.neckWeight δ L s = e^{δ min (s, L - s)}`, the norm `‖m‖` of the mean
  `m = SymplecticGeometry.neckMean L ξ` of `ξ` over the middle circle `s = L / 2` (Tau Ceti's
  slice average `TauCeti.StripSobolev.sliceAverage` there), plus `weightedJetENorm` anchored at
  `m`.
* `SymplecticGeometry.anchoredEndENorm r δ ξ₀ ξ`: on the end, with the weight `e^{δ s}`, the norm
  of the anchor value `ξ₀` plus `weightedJetENorm` anchored at `ξ₀`.
* `SymplecticGeometry.anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂`: at a node, two ends that share the anchor
  `ξ₀`, which is counted once.
* `SymplecticGeometry.weightedFormENorm r μ w η`: for a one-form `η`, the `Lʳ(μ)` norm of
  `w(s) η (∂s)`.
* `SymplecticGeometry.neckFormENorm r δ L η`: `weightedFormENorm` on the neck, with the weight
  `neckWeight δ L`.
* `SymplecticGeometry.endFormENorm r δ η`: `weightedFormENorm` on the end, with the weight
  `e^{δ s}`.

These are `ℝ≥0∞`-valued. Each is absolutely homogeneous
(`SymplecticGeometry.anchoredNeckENorm_smul`, and likewise for the others), and for `1 ≤ r`
subadditive on maps that are differentiable almost everywhere on the neck or the end, and whose
middle slice is integrable for the neck (`SymplecticGeometry.anchoredNeckENorm_add_le`, and
likewise). So it is a seminorm on the continuous maps that are differentiable almost everywhere
on the neck or the end (`SymplecticGeometry.continuousAEDifferentiableSubmodule`, the condition
that continuous maps of class `W^{1,r}` for `2 < r` satisfy) and where it is finite, by the
construction
`SymplecticGeometry.IsENNRealSeminormOn.seminorm`: `SymplecticGeometry.anchoredNeckSeminorm`,
`SymplecticGeometry.anchoredEndSeminorm`, `SymplecticGeometry.anchoredNodeSeminorm`,
`SymplecticGeometry.neckFormSeminorm` and `SymplecticGeometry.endFormSeminorm` (on the one-forms
where they are finite).

Membership in these spaces asks for no Sobolev regularity: a continuous map whose derivative
vanishes almost everywhere, such as `(s, t) ↦ c (s / L) • v` with `c` the Cantor function, lies
in `SymplecticGeometry.anchoredNeckSpace` without being of class `W^{1,1}` on the neck.
Later work must not infer Sobolev regularity of a section from its membership in one of these
spaces.

For continuous maps, the anchored norms depend only on the values on the neck or the end, up to
null sets: two such maps that agree almost everywhere there agree on all of it, since the neck and
the end are convex with nonempty interior, and so do their derivatives almost everywhere
(`SymplecticGeometry.anchoredNeckENorm_congr_ae` for `0 < L`,
`SymplecticGeometry.anchoredEndENorm_congr_ae`, `SymplecticGeometry.anchoredNodeENorm_congr_ae`).
So do the seminorms of the elements of their spaces
(`SymplecticGeometry.anchoredNeckSeminorm_congr_ae`,
`SymplecticGeometry.anchoredNodeSeminorm_congr_ae` and
`SymplecticGeometry.anchoredNodeSeminorm_congr_ae_swap`, the latter two for equal anchors).
The weighted norms of one-forms depend only on the classes of the one-forms up to null sets, with
no continuity needed (`SymplecticGeometry.neckFormSeminorm_congr_ae`,
`SymplecticGeometry.endFormSeminorm_congr_ae`).

The Hardy bounds for these quantities are not proved here.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C, §C.6,
  for the exponential weights on the necks of the glued domain.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The weighted jet norm -/

section WeightedJet

variable (r : ℝ≥0∞) (μ : Measure (ℝ × ℝ)) (w : ℝ → ℝ)

/-- The weighted norm of the jet of `ξ` relative to an anchor value `m`: the sum of the `Lʳ(μ)`
norms of `w(s) (ξ - m)`, `w(s) ∂s ξ` and `w(s) ∂t ξ`, where `z = (s, t)`. -/
def weightedJetENorm (m : E) (ξ : ℝ × ℝ → E) : ℝ≥0∞ :=
  eLpNorm (fun z ↦ w z.1 • (ξ z - m)) r μ + eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (1, 0)) r μ +
    eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (0, 1)) r μ

theorem weightedJetENorm_def (m : E) (ξ : ℝ × ℝ → E) :
    weightedJetENorm r μ w m ξ =
      eLpNorm (fun z ↦ w z.1 • (ξ z - m)) r μ + eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (1, 0)) r μ +
        eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (0, 1)) r μ :=
  (rfl)

variable {r μ w}

/-- The weighted `Lʳ` norm of `ξ - m` is at most the weighted jet norm. -/
theorem eLpNorm_smul_sub_le_weightedJetENorm (m : E) (ξ : ℝ × ℝ → E) :
    eLpNorm (fun z ↦ w z.1 • (ξ z - m)) r μ ≤ weightedJetENorm r μ w m ξ := by
  rw [weightedJetENorm_def, add_assoc]
  exact le_self_add

/-- The weighted `Lʳ` norm of `∂s ξ` is at most the weighted jet norm. -/
theorem eLpNorm_smul_fderiv_one_zero_le_weightedJetENorm (m : E) (ξ : ℝ × ℝ → E) :
    eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (1, 0)) r μ ≤ weightedJetENorm r μ w m ξ := by
  rw [weightedJetENorm_def]
  exact le_add_self.trans le_self_add

/-- The weighted `Lʳ` norm of `∂t ξ` is at most the weighted jet norm. -/
theorem eLpNorm_smul_fderiv_zero_one_le_weightedJetENorm (m : E) (ξ : ℝ × ℝ → E) :
    eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (0, 1)) r μ ≤ weightedJetENorm r μ w m ξ := by
  rw [weightedJetENorm_def]
  exact le_add_self

@[simp]
theorem weightedJetENorm_zero : weightedJetENorm r μ w (0 : E) 0 = 0 := by
  simp [weightedJetENorm_def]

/-- The weighted jet norm is subadditive in the pair of the anchor and the map, for maps that
are differentiable `μ`-almost everywhere and `1 ≤ r`. -/
theorem weightedJetENorm_add_le (hr : 1 ≤ r) {m m' : E} {ξ η : ℝ × ℝ → E}
    (hξ : ∀ᵐ z ∂μ, DifferentiableAt ℝ ξ z) (hη : ∀ᵐ z ∂μ, DifferentiableAt ℝ η z) :
    weightedJetENorm r μ w (m + m') (ξ + η) ≤
      weightedJetENorm r μ w m ξ + weightedJetENorm r μ w m' η := by
  have h₁ : (fun z ↦ w z.1 • ((ξ + η) z - (m + m'))) =
      (fun z ↦ w z.1 • (ξ z - m)) + fun z ↦ w z.1 • (η z - m') := by
    funext z; simp only [Pi.add_apply]; rw [← smul_add]; congr 1; abel
  have h₂ : ∀ v : ℝ × ℝ, (fun z ↦ w z.1 • fderiv ℝ (ξ + η) z v) =ᵐ[μ]
      (fun z ↦ w z.1 • fderiv ℝ ξ z v) + fun z ↦ w z.1 • fderiv ℝ η z v := by
    intro v
    filter_upwards [hξ, hη] with z hξz hηz
    simp [fderiv_add hξz hηz, smul_add]
  simp only [weightedJetENorm_def, h₁, eLpNorm_congr_ae (h₂ _)]
  calc _ ≤ (eLpNorm (fun z ↦ w z.1 • (ξ z - m)) r μ + eLpNorm (fun z ↦ w z.1 • (η z - m')) r μ) +
        (eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (1, 0)) r μ +
          eLpNorm (fun z ↦ w z.1 • fderiv ℝ η z (1, 0)) r μ) +
        (eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (0, 1)) r μ +
          eLpNorm (fun z ↦ w z.1 • fderiv ℝ η z (0, 1)) r μ) := by
        gcongr <;> exact eLpNorm_add_le hr
    _ = _ := by ring

/-- The weighted jet norm is absolutely homogeneous in the pair of the anchor and the map. -/
theorem weightedJetENorm_smul (c : ℝ) (m : E) (ξ : ℝ × ℝ → E) :
    weightedJetENorm r μ w (c • m) (c • ξ) = ‖c‖ₑ * weightedJetENorm r μ w m ξ := by
  have h₁ : (fun z ↦ w z.1 • ((c • ξ) z - c • m)) = c • fun z ↦ w z.1 • (ξ z - m) := by
    funext z; simp only [Pi.smul_apply, ← smul_sub]; rw [smul_comm]
  have h₂ : ∀ v : ℝ × ℝ, (fun z ↦ w z.1 • fderiv ℝ (c • ξ) z v) =
      c • fun z ↦ w z.1 • fderiv ℝ ξ z v := by
    intro v; funext z
    simp [fderiv_const_smul_field, smul_comm c]
  simp only [weightedJetENorm_def, h₁, h₂, eLpNorm_const_smul, mul_add]

/-- The weighted jet norm depends only on the classes of the map and of its derivative modulo
`μ`-null sets. -/
theorem weightedJetENorm_congr_ae {m : E} {ξ ξ' : ℝ × ℝ → E} (h : ξ =ᵐ[μ] ξ')
    (h' : fderiv ℝ ξ =ᵐ[μ] fderiv ℝ ξ') :
    weightedJetENorm r μ w m ξ = weightedJetENorm r μ w m ξ' := by
  have hv : ∀ v : ℝ × ℝ, (fun z ↦ w z.1 • fderiv ℝ ξ z v) =ᵐ[μ]
      fun z ↦ w z.1 • fderiv ℝ ξ' z v := fun v ↦ by
    filter_upwards [h'] with z hz
    rw [hz]
  have h₀ : (fun z ↦ w z.1 • (ξ z - m)) =ᵐ[μ] fun z ↦ w z.1 • (ξ' z - m) := by
    filter_upwards [h] with z hz
    rw [hz]
  rw [weightedJetENorm_def, weightedJetENorm_def, eLpNorm_congr_ae h₀, eLpNorm_congr_ae (hv _),
    eLpNorm_congr_ae (hv _)]

variable (r μ w) in
/-- The weighted norm of a one-form `η`: the `Lʳ(μ)` norm of `w(s) η (∂s)`, where `z = (s, t)`. -/
def weightedFormENorm (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) : ℝ≥0∞ :=
  eLpNorm (fun z ↦ w z.1 • η z (1, 0)) r μ

theorem weightedFormENorm_def (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    weightedFormENorm r μ w η = eLpNorm (fun z ↦ w z.1 • η z (1, 0)) r μ :=
  (rfl)

@[simp]
theorem weightedFormENorm_zero : weightedFormENorm r μ w (0 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) = 0 := by
  simp [weightedFormENorm_def]

/-- The weighted norm of one-forms is subadditive for `1 ≤ r`. -/
theorem weightedFormENorm_add_le (hr : 1 ≤ r) (η η' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    weightedFormENorm r μ w (η + η') ≤ weightedFormENorm r μ w η + weightedFormENorm r μ w η' := by
  have h : (fun z ↦ w z.1 • (η + η') z (1, 0)) =
      (fun z ↦ w z.1 • η z (1, 0)) + fun z ↦ w z.1 • η' z (1, 0) := by
    funext z; simp [smul_add]
  rw [weightedFormENorm_def, h]
  exact eLpNorm_add_le hr

/-- The weighted norm of one-forms is absolutely homogeneous. -/
theorem weightedFormENorm_smul (c : ℝ) (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    weightedFormENorm r μ w (c • η) = ‖c‖ₑ * weightedFormENorm r μ w η := by
  have h : (fun z ↦ w z.1 • (c • η) z (1, 0)) = c • fun z ↦ w z.1 • η z (1, 0) := by
    funext z; simp [smul_comm c]
  rw [weightedFormENorm_def, h, eLpNorm_const_smul, weightedFormENorm_def]

/-- One-forms that agree almost everywhere for `μ` have the same weighted norm. -/
theorem weightedFormENorm_congr_ae {η η' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)} (h : η =ᵐ[μ] η') :
    weightedFormENorm r μ w η = weightedFormENorm r μ w η' := by
  rw [weightedFormENorm_def, weightedFormENorm_def]
  exact eLpNorm_congr_ae (h.mono fun z hz ↦ by simp only [hz])

end WeightedJet

/-! ### The neck -/

/-- The measure of the neck `[0, L] × [0, 1]`, the fundamental domain of `[0, L] × S¹`. -/
def neckMeasure (L : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Icc 0 L ×ˢ Icc 0 1)

theorem neckMeasure_def (L : ℝ) : neckMeasure L = volume.restrict (Icc 0 L ×ˢ Icc 0 1) :=
  (rfl)

/-- The neck measure is the product of Lebesgue measure on `[0, L]` and on `[0, 1]`. -/
theorem neckMeasure_eq_prod (L : ℝ) :
    neckMeasure L = (volume.restrict (Icc 0 L)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [neckMeasure_def, Measure.volume_eq_prod, Measure.prod_restrict]

/-- The `Lʳ` norm on the neck of a function of `s` alone is its `Lʳ` norm on `[0, L]`, since the
circle has length one. -/
theorem eLpNorm_comp_fst_neckMeasure {F : Type*} [NormedAddCommGroup F] {L : ℝ} {g : ℝ → F}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 L))) (r : ℝ≥0∞) :
    eLpNorm (fun z : ℝ × ℝ ↦ g z.1) r (neckMeasure L) =
      eLpNorm g r (volume.restrict (Icc 0 L)) := by
  rw [neckMeasure_eq_prod]
  exact eLpNorm_comp_measurePreserving hg measurePreserving_fst

/-- The weight `e^{δ min (s, L - s)}` on the neck `[0, L] × S¹`, largest at the middle circle
`s = L / 2`. -/
def neckWeight (δ L s : ℝ) : ℝ :=
  Real.exp (δ * min s (L - s))

theorem neckWeight_def (δ L s : ℝ) : neckWeight δ L s = Real.exp (δ * min s (L - s)) :=
  (rfl)

theorem neckWeight_pos (δ L s : ℝ) : 0 < neckWeight δ L s :=
  Real.exp_pos _

/-- The neck weight is continuous in `s`. -/
@[continuity, fun_prop]
theorem continuous_neckWeight (δ L : ℝ) : Continuous (neckWeight δ L) := by
  simp only [funext (neckWeight_def δ L)]
  fun_prop

/-- The weight is symmetric about the middle circle. -/
theorem neckWeight_sub (δ L s : ℝ) : neckWeight δ L (L - s) = neckWeight δ L s := by
  rw [neckWeight_def, neckWeight_def, sub_sub_cancel, min_comm]

/-- The mean `∫₀¹ ξ (L / 2, t) dt` of `ξ` over the middle circle `s = L / 2` of the neck. -/
def neckMean (L : ℝ) (ξ : ℝ × ℝ → E) : E :=
  TauCeti.StripSobolev.sliceAverage ξ (L / 2, 0)

theorem neckMean_def (L : ℝ) (ξ : ℝ × ℝ → E) :
    neckMean L ξ = TauCeti.StripSobolev.sliceAverage ξ (L / 2, 0) :=
  (rfl)

theorem neckMean_eq_integral (L : ℝ) (ξ : ℝ × ℝ → E) :
    neckMean L ξ = ∫ t in (0 : ℝ)..1, ξ (L / 2, t) := by
  rw [neckMean_def, TauCeti.StripSobolev.sliceAverage_apply]

theorem neckMean_add (L : ℝ) {ξ η : ℝ × ℝ → E}
    (hξ : IntervalIntegrable (fun t ↦ ξ (L / 2, t)) volume 0 1)
    (hη : IntervalIntegrable (fun t ↦ η (L / 2, t)) volume 0 1) :
    neckMean L (ξ + η) = neckMean L ξ + neckMean L η := by
  simp only [neckMean_eq_integral, Pi.add_apply]
  exact intervalIntegral.integral_add hξ hη

theorem neckMean_smul (L c : ℝ) (ξ : ℝ × ℝ → E) : neckMean L (c • ξ) = c • neckMean L ξ := by
  rw [neckMean_def, TauCeti.StripSobolev.sliceAverage_smul, Pi.smul_apply, neckMean_def]

@[simp]
theorem neckMean_zero (L : ℝ) : neckMean L (0 : ℝ × ℝ → E) = 0 := by
  simpa using neckMean_smul L 0 (0 : ℝ × ℝ → E)

/-- The anchored norm on the neck `[0, L] × S¹` with weight rate `δ`: the norm of the mean `m`
of `ξ` over the middle circle, plus the `Lʳ` norms of `ξ - m`, `∂s ξ` and `∂t ξ` weighted by
`e^{δ min (s, L - s)}`. -/
def anchoredNeckENorm (r : ℝ≥0∞) (δ L : ℝ) (ξ : ℝ × ℝ → E) : ℝ≥0∞ :=
  ‖neckMean L ξ‖ₑ + weightedJetENorm r (neckMeasure L) (neckWeight δ L) (neckMean L ξ) ξ

theorem anchoredNeckENorm_def (r : ℝ≥0∞) (δ L : ℝ) (ξ : ℝ × ℝ → E) :
    anchoredNeckENorm r δ L ξ =
      ‖neckMean L ξ‖ₑ + weightedJetENorm r (neckMeasure L) (neckWeight δ L) (neckMean L ξ) ξ :=
  (rfl)

variable {r : ℝ≥0∞} {δ L : ℝ}

theorem enorm_neckMean_le_anchoredNeckENorm (ξ : ℝ × ℝ → E) :
    ‖neckMean L ξ‖ₑ ≤ anchoredNeckENorm r δ L ξ :=
  le_self_add

theorem weightedJetENorm_le_anchoredNeckENorm (ξ : ℝ × ℝ → E) :
    weightedJetENorm r (neckMeasure L) (neckWeight δ L) (neckMean L ξ) ξ ≤
      anchoredNeckENorm r δ L ξ :=
  le_add_self

@[simp]
theorem anchoredNeckENorm_zero : anchoredNeckENorm r δ L (0 : ℝ × ℝ → E) = 0 := by
  simp [anchoredNeckENorm_def]

/-- The anchored neck norm is subadditive, for `1 ≤ r` and maps that are differentiable almost
everywhere on the neck and integrable on its middle circle. -/
theorem anchoredNeckENorm_add_le (hr : 1 ≤ r) {ξ η : ℝ × ℝ → E}
    (hξ : ∀ᵐ z ∂neckMeasure L, DifferentiableAt ℝ ξ z)
    (hη : ∀ᵐ z ∂neckMeasure L, DifferentiableAt ℝ η z)
    (hξ' : IntervalIntegrable (fun t ↦ ξ (L / 2, t)) volume 0 1)
    (hη' : IntervalIntegrable (fun t ↦ η (L / 2, t)) volume 0 1) :
    anchoredNeckENorm r δ L (ξ + η) ≤ anchoredNeckENorm r δ L ξ + anchoredNeckENorm r δ L η := by
  rw [anchoredNeckENorm_def, neckMean_add L hξ' hη']
  calc _ ≤ (‖neckMean L ξ‖ₑ + ‖neckMean L η‖ₑ) +
        (weightedJetENorm r (neckMeasure L) (neckWeight δ L) (neckMean L ξ) ξ +
          weightedJetENorm r (neckMeasure L) (neckWeight δ L) (neckMean L η) η) :=
        add_le_add (eNorm_add_le _ _) (weightedJetENorm_add_le hr hξ hη)
    _ = _ := by rw [anchoredNeckENorm_def, anchoredNeckENorm_def]; ring

theorem anchoredNeckENorm_smul (c : ℝ) (ξ : ℝ × ℝ → E) :
    anchoredNeckENorm r δ L (c • ξ) = ‖c‖ₑ * anchoredNeckENorm r δ L ξ := by
  rw [anchoredNeckENorm_def, neckMean_smul, weightedJetENorm_smul, eNorm_smul,
    anchoredNeckENorm_def, mul_add]

variable (E δ L) in
/-- For `1 ≤ r`, the anchored neck norm is subadditive and absolutely homogeneous on the
continuous maps that are differentiable almost everywhere on the neck. -/
theorem isENNRealSeminormOn_anchoredNeckENorm (hr : 1 ≤ r) :
    IsENNRealSeminormOn (continuousAEDifferentiableSubmodule ℝ (neckMeasure L) E)
      (anchoredNeckENorm r δ L) where
  add_le ξ hξ η hη := by
    rw [mem_continuousAEDifferentiableSubmodule] at hξ hη
    exact anchoredNeckENorm_add_le hr hξ.2 hη.2
      ((hξ.1.comp (Continuous.prodMk_right _)).intervalIntegrable _ _)
      ((hη.1.comp (Continuous.prodMk_right _)).intervalIntegrable _ _)
  smul c ξ _ := anchoredNeckENorm_smul c ξ

variable (E r δ L) in
/-- The continuous maps, differentiable almost everywhere on the neck, whose anchored neck norm
is finite, a submodule for `1 ≤ r`. -/
def anchoredNeckSpace [Fact (1 ≤ r)] : Submodule ℝ (ℝ × ℝ → E) :=
  (isENNRealSeminormOn_anchoredNeckENorm E δ L (Fact.out : 1 ≤ r)).finiteSubmodule

theorem mem_anchoredNeckSpace_iff [Fact (1 ≤ r)] {ξ : ℝ × ℝ → E} :
    ξ ∈ anchoredNeckSpace E r δ L ↔ Continuous ξ ∧
      (∀ᵐ z ∂neckMeasure L, DifferentiableAt ℝ ξ z) ∧ anchoredNeckENorm r δ L ξ ≠ ∞ := by
  simp [anchoredNeckSpace, and_assoc]

variable (r δ L) in
/-- The anchored neck norm as a seminorm on the maps where it is finite. -/
def anchoredNeckSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (anchoredNeckSpace E r δ L) :=
  (isENNRealSeminormOn_anchoredNeckENorm E δ L (Fact.out : 1 ≤ r)).seminorm

theorem anchoredNeckSeminorm_apply [Fact (1 ≤ r)] (ξ : anchoredNeckSpace E r δ L) :
    anchoredNeckSeminorm r δ L ξ = (anchoredNeckENorm r δ L (ξ : ℝ × ℝ → E)).toReal :=
  IsENNRealSeminormOn.seminorm_apply _ ξ

/-- **The anchored neck norm depends only on the values on the neck**: for `0 < L`, two
continuous maps that agree almost everywhere on the neck agree on all of it, since it is convex
with nonempty interior, so on its middle circle, and their derivatives agree almost everywhere on
it (`Convex.fderiv_ae_eq_of_ae_eq_restrict`). -/
theorem anchoredNeckENorm_congr_ae (hL : 0 < L) {ξ ξ' : ℝ × ℝ → E} (hξ : Continuous ξ)
    (hξ' : Continuous ξ') (h : ξ =ᵐ[neckMeasure L] ξ') :
    anchoredNeckENorm r δ L ξ = anchoredNeckENorm r δ L ξ' := by
  have hs : Convex ℝ (Icc 0 L ×ˢ Icc (0 : ℝ) 1) := (convex_Icc 0 L).prod (convex_Icc 0 1)
  have hi : (interior (Icc 0 L ×ˢ Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨(L / 2, 1 / 2), ⟨by constructor <;> linarith, by constructor <;> norm_num⟩⟩
  have h' : ξ =ᵐ[volume.restrict (Icc 0 L ×ˢ Icc (0 : ℝ) 1)] ξ' := by rwa [neckMeasure_def] at h
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hfg := hs.eqOn_of_ae_eq_restrict volume hi h' hξ.continuousOn hξ'.continuousOn
  have hd : fderiv ℝ ξ =ᵐ[neckMeasure L] fderiv ℝ ξ' := by
    rw [neckMeasure_def]
    exact hs.fderiv_ae_eq_of_ae_eq_restrict volume hi h' hξ.continuousOn hξ'.continuousOn
  have hm : neckMean L ξ = neckMean L ξ' := by
    rw [neckMean_eq_integral, neckMean_eq_integral]
    refine intervalIntegral.integral_congr fun t ht ↦ hfg ⟨⟨by linarith, by linarith⟩, ?_⟩
    rwa [uIcc_of_le zero_le_one] at ht
  rw [anchoredNeckENorm_def, anchoredNeckENorm_def, hm, weightedJetENorm_congr_ae h hd]

/-- For `0 < L`, two elements of `SymplecticGeometry.anchoredNeckSpace E r δ L` that agree almost
everywhere on the neck have the same anchored neck seminorm. -/
theorem anchoredNeckSeminorm_congr_ae [Fact (1 ≤ r)] (hL : 0 < L)
    {ξ ξ' : anchoredNeckSpace E r δ L} (h : (ξ : ℝ × ℝ → E) =ᵐ[neckMeasure L] ξ') :
    anchoredNeckSeminorm r δ L ξ = anchoredNeckSeminorm r δ L ξ' := by
  rw [anchoredNeckSeminorm_apply, anchoredNeckSeminorm_apply,
    anchoredNeckENorm_congr_ae hL (mem_anchoredNeckSpace_iff.mp ξ.property).1
      (mem_anchoredNeckSpace_iff.mp ξ'.property).1 h]

/-! ### One-forms on the neck -/

variable (r δ L) in
/-- The weighted norm on the neck of a one-form `η`: with the weight `e^{δ min (s, L - s)}`, the
weighted form norm `SymplecticGeometry.weightedFormENorm` on the neck. -/
def neckFormENorm (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) : ℝ≥0∞ :=
  weightedFormENorm r (neckMeasure L) (neckWeight δ L) η

theorem neckFormENorm_def (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    neckFormENorm r δ L η = weightedFormENorm r (neckMeasure L) (neckWeight δ L) η :=
  (rfl)

@[simp]
theorem neckFormENorm_zero : neckFormENorm r δ L (0 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) = 0 := by
  simp [neckFormENorm_def]

theorem neckFormENorm_add_le (hr : 1 ≤ r) (η η' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    neckFormENorm r δ L (η + η') ≤ neckFormENorm r δ L η + neckFormENorm r δ L η' := by
  simp only [neckFormENorm_def]
  exact weightedFormENorm_add_le hr η η'

theorem neckFormENorm_smul (c : ℝ) (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    neckFormENorm r δ L (c • η) = ‖c‖ₑ * neckFormENorm r δ L η := by
  simp only [neckFormENorm_def]
  exact weightedFormENorm_smul c η

variable (E δ L) in
/-- For `1 ≤ r`, the weighted neck norm of one-forms is subadditive and absolutely
homogeneous. -/
theorem isENNRealSeminormOn_neckFormENorm (hr : 1 ≤ r) :
    IsENNRealSeminormOn (⊤ : Submodule ℝ (ℝ × ℝ → (ℝ × ℝ →L[ℝ] E))) (neckFormENorm r δ L) where
  add_le η _ η' _ := neckFormENorm_add_le hr η η'
  smul c η _ := neckFormENorm_smul c η

variable (E r δ L) in
/-- The one-forms whose weighted neck norm is finite, a submodule for `1 ≤ r`. -/
def neckFormSpace [Fact (1 ≤ r)] : Submodule ℝ (ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :=
  (isENNRealSeminormOn_neckFormENorm E δ L (Fact.out : 1 ≤ r)).finiteSubmodule

theorem mem_neckFormSpace_iff [Fact (1 ≤ r)] {η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)} :
    η ∈ neckFormSpace E r δ L ↔ neckFormENorm r δ L η ≠ ∞ := by
  simp [neckFormSpace]

variable (r δ L) in
/-- The weighted neck norm of one-forms as a seminorm on the one-forms where it is finite. -/
def neckFormSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (neckFormSpace E r δ L) :=
  (isENNRealSeminormOn_neckFormENorm E δ L (Fact.out : 1 ≤ r)).seminorm

theorem neckFormSeminorm_apply [Fact (1 ≤ r)] (η : neckFormSpace E r δ L) :
    neckFormSeminorm r δ L η = (neckFormENorm r δ L (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E))).toReal :=
  IsENNRealSeminormOn.seminorm_apply _ η

/-- One-forms that agree almost everywhere on the neck have the same weighted neck norm. -/
theorem neckFormENorm_congr_ae {η η' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)} (h : η =ᵐ[neckMeasure L] η') :
    neckFormENorm r δ L η = neckFormENorm r δ L η' := by
  rw [neckFormENorm_def, neckFormENorm_def, weightedFormENorm_congr_ae h]

/-- Two elements of `SymplecticGeometry.neckFormSpace E r δ L` that agree almost everywhere on the
neck have the same weighted neck seminorm. -/
theorem neckFormSeminorm_congr_ae [Fact (1 ≤ r)] {η η' : neckFormSpace E r δ L}
    (h : (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) =ᵐ[neckMeasure L] η') :
    neckFormSeminorm r δ L η = neckFormSeminorm r δ L η' := by
  rw [neckFormSeminorm_apply, neckFormSeminorm_apply, neckFormENorm_congr_ae h]

/-! ### The end and the node -/

/-- The measure of the end `[0, ∞) × [0, 1]`, the fundamental domain of `[0, ∞) × S¹`. -/
def cylinderEndMeasure : Measure (ℝ × ℝ) :=
  volume.restrict (Ici 0 ×ˢ Icc 0 1)

theorem cylinderEndMeasure_def : cylinderEndMeasure = volume.restrict (Ici 0 ×ˢ Icc 0 1) :=
  (rfl)

/-- The measure of the end is the product of Lebesgue measure on `[0, ∞)` and on `[0, 1]`. -/
theorem cylinderEndMeasure_eq_prod :
    cylinderEndMeasure =
      (volume.restrict (Ici (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [cylinderEndMeasure_def, Measure.volume_eq_prod, Measure.prod_restrict]

/-- Almost every point `(s, t)` of the end has `s > 0`: the line `s = 0` is null. -/
theorem ae_cylinderEndMeasure_pos : ∀ᵐ z ∂cylinderEndMeasure, 0 < z.1 := by
  rw [cylinderEndMeasure_def, Measure.volume_eq_prod,
    ← Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioi_ae_eq_Ici .rfl)]
  exact (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)).mono fun _ h ↦ h.1

variable (r δ) in
/-- The anchored norm on the end `[0, ∞) × S¹` with weight rate `δ` and anchor value `ξ₀`: the
norm of `ξ₀`, plus the `Lʳ` norms of `ξ - ξ₀`, `∂s ξ` and `∂t ξ` weighted by `e^{δ s}`. -/
def anchoredEndENorm (ξ₀ : E) (ξ : ℝ × ℝ → E) : ℝ≥0∞ :=
  ‖ξ₀‖ₑ + weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ

theorem anchoredEndENorm_def (ξ₀ : E) (ξ : ℝ × ℝ → E) :
    anchoredEndENorm r δ ξ₀ ξ =
      ‖ξ₀‖ₑ + weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ :=
  (rfl)

theorem enorm_le_anchoredEndENorm (ξ₀ : E) (ξ : ℝ × ℝ → E) :
    ‖ξ₀‖ₑ ≤ anchoredEndENorm r δ ξ₀ ξ :=
  le_self_add

theorem weightedJetENorm_le_anchoredEndENorm (ξ₀ : E) (ξ : ℝ × ℝ → E) :
    weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ ≤
      anchoredEndENorm r δ ξ₀ ξ :=
  le_add_self

@[simp]
theorem anchoredEndENorm_zero : anchoredEndENorm r δ (0 : E) 0 = 0 := by
  simp [anchoredEndENorm_def]

/-- The anchored end norm is subadditive, for `1 ≤ r` and maps that are differentiable almost
everywhere on the end. -/
theorem anchoredEndENorm_add_le (hr : 1 ≤ r) (ξ₀ η₀ : E) {ξ η : ℝ × ℝ → E}
    (hξ : ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ ξ z)
    (hη : ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ η z) :
    anchoredEndENorm r δ (ξ₀ + η₀) (ξ + η) ≤
      anchoredEndENorm r δ ξ₀ ξ + anchoredEndENorm r δ η₀ η := by
  calc _ ≤ (‖ξ₀‖ₑ + ‖η₀‖ₑ) +
        (weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ +
          weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) η₀ η) :=
        add_le_add (eNorm_add_le _ _) (weightedJetENorm_add_le hr hξ hη)
    _ = _ := by rw [anchoredEndENorm_def, anchoredEndENorm_def]; ring

theorem anchoredEndENorm_smul (c : ℝ) (ξ₀ : E) (ξ : ℝ × ℝ → E) :
    anchoredEndENorm r δ (c • ξ₀) (c • ξ) = ‖c‖ₑ * anchoredEndENorm r δ ξ₀ ξ := by
  rw [anchoredEndENorm_def, weightedJetENorm_smul, eNorm_smul, anchoredEndENorm_def, mul_add]

variable (E δ) in
/-- For `1 ≤ r`, the anchored end norm is subadditive and absolutely homogeneous on the pairs
of an anchor value and a continuous map that is differentiable almost everywhere on the end. -/
theorem isENNRealSeminormOn_anchoredEndENorm (hr : 1 ≤ r) :
    IsENNRealSeminormOn
      ((⊤ : Submodule ℝ E).prod (continuousAEDifferentiableSubmodule ℝ cylinderEndMeasure E))
      (fun x ↦ anchoredEndENorm r δ x.1 x.2) where
  add_le x hx y hy := by
    simp only [Submodule.mem_prod, mem_continuousAEDifferentiableSubmodule] at hx hy
    exact anchoredEndENorm_add_le hr _ _ hx.2.2 hy.2.2
  smul c x _ := anchoredEndENorm_smul c x.1 x.2

variable (E r δ) in
/-- The pairs `(ξ₀, ξ)` of an anchor value and a continuous map, differentiable almost
everywhere on the end, whose anchored end norm is finite, a submodule for `1 ≤ r`. -/
def anchoredEndSpace [Fact (1 ≤ r)] : Submodule ℝ (E × (ℝ × ℝ → E)) :=
  (isENNRealSeminormOn_anchoredEndENorm E δ (Fact.out : 1 ≤ r)).finiteSubmodule

theorem mem_anchoredEndSpace_iff [Fact (1 ≤ r)] {x : E × (ℝ × ℝ → E)} :
    x ∈ anchoredEndSpace E r δ ↔ Continuous x.2 ∧
      (∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ x.2 z) ∧
        anchoredEndENorm r δ x.1 x.2 ≠ ∞ := by
  simp [anchoredEndSpace, and_assoc]

variable (r δ) in
/-- The anchored end norm as a seminorm on the pairs of an anchor value and a map where it is
finite. -/
def anchoredEndSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (anchoredEndSpace E r δ) :=
  (isENNRealSeminormOn_anchoredEndENorm E δ (Fact.out : 1 ≤ r)).seminorm

theorem anchoredEndSeminorm_apply [Fact (1 ≤ r)] (x : anchoredEndSpace E r δ) :
    anchoredEndSeminorm r δ x =
      (anchoredEndENorm r δ (x : E × (ℝ × ℝ → E)).1 (x : E × (ℝ × ℝ → E)).2).toReal :=
  IsENNRealSeminormOn.seminorm_apply _ x

variable (r δ) in
/-- The anchored norm at a node, two ends `ξ₁` and `ξ₂` with the weight `e^{δ s}` that share the
anchor value `ξ₀`, counted once. -/
def anchoredNodeENorm (ξ₀ : E) (ξ₁ ξ₂ : ℝ × ℝ → E) : ℝ≥0∞ :=
  ‖ξ₀‖ₑ + weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ₁ +
    weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ₂

theorem anchoredNodeENorm_def (ξ₀ : E) (ξ₁ ξ₂ : ℝ × ℝ → E) :
    anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ =
      ‖ξ₀‖ₑ + weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ₁ +
        weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ₂ :=
  (rfl)

/-- The node norm is the end norm of the first branch plus the weighted jet norm of the second:
the shared anchor is counted once. -/
theorem anchoredNodeENorm_eq_anchoredEndENorm_add (ξ₀ : E) (ξ₁ ξ₂ : ℝ × ℝ → E) :
    anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ = anchoredEndENorm r δ ξ₀ ξ₁ +
      weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ₂ :=
  (rfl)

theorem anchoredEndENorm_le_anchoredNodeENorm_left (ξ₀ : E) (ξ₁ ξ₂ : ℝ × ℝ → E) :
    anchoredEndENorm r δ ξ₀ ξ₁ ≤ anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ :=
  le_self_add

theorem anchoredEndENorm_le_anchoredNodeENorm_right (ξ₀ : E) (ξ₁ ξ₂ : ℝ × ℝ → E) :
    anchoredEndENorm r δ ξ₀ ξ₂ ≤ anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ := by
  rw [anchoredNodeENorm_def, anchoredEndENorm_def, add_right_comm]
  exact le_self_add

@[simp]
theorem anchoredNodeENorm_zero : anchoredNodeENorm r δ (0 : E) 0 0 = 0 := by
  simp [anchoredNodeENorm_def]

/-- The anchored node norm is subadditive, for `1 ≤ r` and maps that are differentiable almost
everywhere on the end. -/
theorem anchoredNodeENorm_add_le (hr : 1 ≤ r) (ξ₀ η₀ : E) {ξ₁ ξ₂ η₁ η₂ : ℝ × ℝ → E}
    (hξ₁ : ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ ξ₁ z)
    (hξ₂ : ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ ξ₂ z)
    (hη₁ : ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ η₁ z)
    (hη₂ : ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ η₂ z) :
    anchoredNodeENorm r δ (ξ₀ + η₀) (ξ₁ + η₁) (ξ₂ + η₂) ≤
      anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ + anchoredNodeENorm r δ η₀ η₁ η₂ := by
  rw [anchoredNodeENorm_eq_anchoredEndENorm_add]
  calc _ ≤ (anchoredEndENorm r δ ξ₀ ξ₁ + anchoredEndENorm r δ η₀ η₁) +
        (weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ₂ +
          weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) η₀ η₂) :=
        add_le_add (anchoredEndENorm_add_le hr _ _ hξ₁ hη₁) (weightedJetENorm_add_le hr hξ₂ hη₂)
    _ = _ := by
      rw [anchoredNodeENorm_eq_anchoredEndENorm_add, anchoredNodeENorm_eq_anchoredEndENorm_add]
      ring

theorem anchoredNodeENorm_smul (c : ℝ) (ξ₀ : E) (ξ₁ ξ₂ : ℝ × ℝ → E) :
    anchoredNodeENorm r δ (c • ξ₀) (c • ξ₁) (c • ξ₂) = ‖c‖ₑ * anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ := by
  rw [anchoredNodeENorm_eq_anchoredEndENorm_add, anchoredEndENorm_smul,
    weightedJetENorm_smul, anchoredNodeENorm_eq_anchoredEndENorm_add, mul_add]

variable (E δ) in
/-- For `1 ≤ r`, the anchored node norm is subadditive and absolutely homogeneous on the triples
of a shared anchor value and two continuous maps that are differentiable almost everywhere on the
end. -/
theorem isENNRealSeminormOn_anchoredNodeENorm (hr : 1 ≤ r) :
    IsENNRealSeminormOn ((⊤ : Submodule ℝ E).prod
      ((continuousAEDifferentiableSubmodule ℝ cylinderEndMeasure E).prod
        (continuousAEDifferentiableSubmodule ℝ cylinderEndMeasure E)))
      (fun x ↦ anchoredNodeENorm r δ x.1 x.2.1 x.2.2) where
  add_le x hx y hy := by
    simp only [Submodule.mem_prod, mem_continuousAEDifferentiableSubmodule] at hx hy
    exact anchoredNodeENorm_add_le hr _ _ hx.2.1.2 hx.2.2.2 hy.2.1.2 hy.2.2.2
  smul c x _ := anchoredNodeENorm_smul c x.1 x.2.1 x.2.2

variable (E r δ) in
/-- The triples `(ξ₀, ξ₁, ξ₂)` of a shared anchor value and two continuous maps, differentiable
almost everywhere on the end, whose anchored node norm is finite, a submodule for `1 ≤ r`. -/
def anchoredNodeSpace [Fact (1 ≤ r)] : Submodule ℝ (E × (ℝ × ℝ → E) × (ℝ × ℝ → E)) :=
  (isENNRealSeminormOn_anchoredNodeENorm E δ (Fact.out : 1 ≤ r)).finiteSubmodule

theorem mem_anchoredNodeSpace_iff [Fact (1 ≤ r)] {x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)} :
    x ∈ anchoredNodeSpace E r δ ↔
      (Continuous x.2.1 ∧ ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ x.2.1 z) ∧
        (Continuous x.2.2 ∧ ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ x.2.2 z) ∧
          anchoredNodeENorm r δ x.1 x.2.1 x.2.2 ≠ ∞ := by
  simp [anchoredNodeSpace, and_assoc]

variable (r δ) in
/-- The anchored node norm as a seminorm on the triples where it is finite. -/
def anchoredNodeSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (anchoredNodeSpace E r δ) :=
  (isENNRealSeminormOn_anchoredNodeENorm E δ (Fact.out : 1 ≤ r)).seminorm

theorem anchoredNodeSeminorm_apply [Fact (1 ≤ r)] (x : anchoredNodeSpace E r δ) :
    anchoredNodeSeminorm r δ x = (anchoredNodeENorm r δ (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).1
      (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.1 (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.2).toReal :=
  IsENNRealSeminormOn.seminorm_apply _ x

/-- Two continuous maps that agree almost everywhere on the end have derivatives that agree
almost everywhere on it, since it is convex with nonempty interior
(`Convex.fderiv_ae_eq_of_ae_eq_restrict`). -/
theorem fderiv_ae_eq_cylinderEndMeasure_of_ae_eq {ξ ξ' : ℝ × ℝ → E} (hξ : Continuous ξ)
    (hξ' : Continuous ξ') (h : ξ =ᵐ[cylinderEndMeasure] ξ') :
    fderiv ℝ ξ =ᵐ[cylinderEndMeasure] fderiv ℝ ξ' := by
  have hs : Convex ℝ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := (convex_Ici 0).prod (convex_Icc 0 1)
  have hi : (interior (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_prod_eq, interior_Ici, interior_Icc]
    exact ⟨(1, 1 / 2), ⟨by norm_num, by constructor <;> norm_num⟩⟩
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [cylinderEndMeasure_def] at h ⊢
  exact hs.fderiv_ae_eq_of_ae_eq_restrict volume hi h hξ.continuousOn hξ'.continuousOn

/-- **The anchored end norm depends only on the values on the end**: two continuous maps that
agree almost everywhere on the end have the same anchored end norm, for every anchor value. -/
theorem anchoredEndENorm_congr_ae (ξ₀ : E) {ξ ξ' : ℝ × ℝ → E} (hξ : Continuous ξ)
    (hξ' : Continuous ξ') (h : ξ =ᵐ[cylinderEndMeasure] ξ') :
    anchoredEndENorm r δ ξ₀ ξ = anchoredEndENorm r δ ξ₀ ξ' := by
  rw [anchoredEndENorm_def, anchoredEndENorm_def,
    weightedJetENorm_congr_ae h (fderiv_ae_eq_cylinderEndMeasure_of_ae_eq hξ hξ' h)]

/-- **The anchored end norm depends only on the values for `s > 0`**: two maps that agree at every
point `(s, t)` with `s > 0` have the same anchored end norm, for every anchor value. Unlike
`SymplecticGeometry.anchoredEndENorm_congr_ae`, this asks for no continuity: the maps agree on the
open half-plane `s > 0`, so their derivatives agree there, and the line `s = 0` is null. -/
theorem anchoredEndENorm_congr_of_eqOn (ξ₀ : E) {ξ ξ' : ℝ × ℝ → E}
    (h : EqOn ξ ξ' {z | 0 < z.1}) :
    anchoredEndENorm r δ ξ₀ ξ = anchoredEndENorm r δ ξ₀ ξ' := by
  rw [anchoredEndENorm_def, anchoredEndENorm_def, weightedJetENorm_congr_ae
    (ae_cylinderEndMeasure_pos.mono fun _ hz ↦ h hz)
    (ae_cylinderEndMeasure_pos.mono fun _ hz ↦ Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz)
        fun _ hy ↦ h hy))]

/-- Two maps that agree at every point `(s, t)` with `s > 0` are differentiable at almost every
point of the end together: the open half-plane `s > 0` is a neighbourhood of each of its points,
and the line `s = 0` is null. -/
theorem ae_cylinderEndMeasure_differentiableAt_congr_of_eqOn {ξ ξ' : ℝ × ℝ → E}
    (h : EqOn ξ ξ' {z | 0 < z.1}) :
    (∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ ξ z) ↔
      ∀ᵐ z ∂cylinderEndMeasure, DifferentiableAt ℝ ξ' z := by
  refine Filter.eventually_congr (ae_cylinderEndMeasure_pos.mono fun z hz ↦ ?_)
  exact Filter.EventuallyEq.differentiableAt_iff (Filter.eventually_of_mem
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hz) fun _ hy ↦ h hy)

/-- **The anchored node norm depends only on the values on the two ends**: if `ξ₁, ξ₁'` and
`ξ₂, ξ₂'` are pairs of continuous maps that agree almost everywhere on the end, then the anchored
node norms of `(ξ₀, ξ₁, ξ₂)` and `(ξ₀, ξ₁', ξ₂')` agree. -/
theorem anchoredNodeENorm_congr_ae (ξ₀ : E) {ξ₁ ξ₁' ξ₂ ξ₂' : ℝ × ℝ → E} (hξ₁ : Continuous ξ₁)
    (hξ₁' : Continuous ξ₁') (hξ₂ : Continuous ξ₂) (hξ₂' : Continuous ξ₂')
    (h₁ : ξ₁ =ᵐ[cylinderEndMeasure] ξ₁') (h₂ : ξ₂ =ᵐ[cylinderEndMeasure] ξ₂') :
    anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ = anchoredNodeENorm r δ ξ₀ ξ₁' ξ₂' := by
  rw [anchoredNodeENorm_def, anchoredNodeENorm_def,
    weightedJetENorm_congr_ae h₁ (fderiv_ae_eq_cylinderEndMeasure_of_ae_eq hξ₁ hξ₁' h₁),
    weightedJetENorm_congr_ae h₂ (fderiv_ae_eq_cylinderEndMeasure_of_ae_eq hξ₂ hξ₂' h₂)]

/-- The anchored node norm is symmetric in its two ends. -/
theorem anchoredNodeENorm_comm (ξ₀ : E) (ξ₁ ξ₂ : ℝ × ℝ → E) :
    anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ = anchoredNodeENorm r δ ξ₀ ξ₂ ξ₁ := by
  rw [anchoredNodeENorm_def, anchoredNodeENorm_def, add_right_comm]

/-- Two triples of `SymplecticGeometry.anchoredNodeSpace E r δ` with the same anchor value, whose
first maps and whose second maps agree almost everywhere on the end, have the same anchored node
seminorm. -/
theorem anchoredNodeSeminorm_congr_ae [Fact (1 ≤ r)] {x x' : anchoredNodeSpace E r δ}
    (h₀ : (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).1 = (x' : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).1)
    (h₁ : (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.1 =ᵐ[cylinderEndMeasure]
      (x' : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.1)
    (h₂ : (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.2 =ᵐ[cylinderEndMeasure]
      (x' : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.2) :
    anchoredNodeSeminorm r δ x = anchoredNodeSeminorm r δ x' := by
  have hx := mem_anchoredNodeSpace_iff.mp x.property
  have hx' := mem_anchoredNodeSpace_iff.mp x'.property
  rw [anchoredNodeSeminorm_apply, anchoredNodeSeminorm_apply, h₀,
    anchoredNodeENorm_congr_ae _ hx.1.1 hx'.1.1 hx.2.1.1 hx'.2.1.1 h₁ h₂]

/-- Two triples of `SymplecticGeometry.anchoredNodeSpace E r δ` with the same anchor value, such
that the first map of each agrees almost everywhere on the end with the second map of the other,
have the same anchored node seminorm, since the node norm is symmetric in its two ends. -/
theorem anchoredNodeSeminorm_congr_ae_swap [Fact (1 ≤ r)] {x x' : anchoredNodeSpace E r δ}
    (h₀ : (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).1 = (x' : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).1)
    (h₁ : (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.1 =ᵐ[cylinderEndMeasure]
      (x' : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.2)
    (h₂ : (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.2 =ᵐ[cylinderEndMeasure]
      (x' : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.1) :
    anchoredNodeSeminorm r δ x = anchoredNodeSeminorm r δ x' := by
  have hx := mem_anchoredNodeSpace_iff.mp x.property
  have hx' := mem_anchoredNodeSpace_iff.mp x'.property
  rw [anchoredNodeSeminorm_apply, anchoredNodeSeminorm_apply, h₀,
    anchoredNodeENorm_comm _ (x' : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.1,
    anchoredNodeENorm_congr_ae _ hx.1.1 hx'.2.1.1 hx.2.1.1 hx'.1.1 h₁ h₂]

/-! ### One-forms on the end -/

variable (r δ) in
/-- The weighted norm on the end of a one-form `η`: the `Lʳ` norm of `η (∂s)` weighted by
`e^{δ s}`, the weighted form norm `SymplecticGeometry.weightedFormENorm` on the end. -/
def endFormENorm (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) : ℝ≥0∞ :=
  weightedFormENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) η

theorem endFormENorm_def (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    endFormENorm r δ η = weightedFormENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) η :=
  (rfl)

@[simp]
theorem endFormENorm_zero : endFormENorm r δ (0 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) = 0 := by
  simp [endFormENorm_def]

theorem endFormENorm_add_le (hr : 1 ≤ r) (η η' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    endFormENorm r δ (η + η') ≤ endFormENorm r δ η + endFormENorm r δ η' := by
  simp only [endFormENorm_def]
  exact weightedFormENorm_add_le hr η η'

theorem endFormENorm_smul (c : ℝ) (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    endFormENorm r δ (c • η) = ‖c‖ₑ * endFormENorm r δ η := by
  simp only [endFormENorm_def]
  exact weightedFormENorm_smul c η

variable (E δ) in
/-- For `1 ≤ r`, the weighted end norm of one-forms is subadditive and absolutely
homogeneous. -/
theorem isENNRealSeminormOn_endFormENorm (hr : 1 ≤ r) :
    IsENNRealSeminormOn (⊤ : Submodule ℝ (ℝ × ℝ → (ℝ × ℝ →L[ℝ] E))) (endFormENorm r δ) where
  add_le η _ η' _ := endFormENorm_add_le hr η η'
  smul c η _ := endFormENorm_smul c η

variable (E r δ) in
/-- The one-forms whose weighted end norm is finite, a submodule for `1 ≤ r`. -/
def endFormSpace [Fact (1 ≤ r)] : Submodule ℝ (ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :=
  (isENNRealSeminormOn_endFormENorm E δ (Fact.out : 1 ≤ r)).finiteSubmodule

theorem mem_endFormSpace_iff [Fact (1 ≤ r)] {η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)} :
    η ∈ endFormSpace E r δ ↔ endFormENorm r δ η ≠ ∞ := by
  simp [endFormSpace]

variable (r δ) in
/-- The weighted end norm of one-forms as a seminorm on the one-forms where it is finite. -/
def endFormSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (endFormSpace E r δ) :=
  (isENNRealSeminormOn_endFormENorm E δ (Fact.out : 1 ≤ r)).seminorm

theorem endFormSeminorm_apply [Fact (1 ≤ r)] (η : endFormSpace E r δ) :
    endFormSeminorm r δ η = (endFormENorm r δ (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E))).toReal :=
  IsENNRealSeminormOn.seminorm_apply _ η

/-- One-forms that agree almost everywhere on the end have the same weighted end norm. -/
theorem endFormENorm_congr_ae {η η' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)}
    (h : η =ᵐ[cylinderEndMeasure] η') :
    endFormENorm r δ η = endFormENorm r δ η' := by
  rw [endFormENorm_def, endFormENorm_def, weightedFormENorm_congr_ae h]

/-- Two elements of `SymplecticGeometry.endFormSpace E r δ` that agree almost everywhere on the
end have the same weighted end seminorm. -/
theorem endFormSeminorm_congr_ae [Fact (1 ≤ r)] {η η' : endFormSpace E r δ}
    (h : (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) =ᵐ[cylinderEndMeasure] η') :
    endFormSeminorm r δ η = endFormSeminorm r δ η' := by
  rw [endFormSeminorm_apply, endFormSeminorm_apply, endFormENorm_congr_ae h]

end SymplecticGeometry

end
