/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Sobolev.Strip.SliceAverage
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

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
* `SymplecticGeometry.neckFormENorm r δ L η`: for a one-form `η`, the weighted `Lʳ` norm on the
  neck of `η (∂s)`.
* `SymplecticGeometry.anchoredEndENorm r δ ξ₀ ξ`: on the end, with the weight `e^{δ s}`, the norm
  of the anchor value `ξ₀` plus `weightedJetENorm` anchored at `ξ₀`.
* `SymplecticGeometry.anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂`: at a node, two ends that share the anchor
  `ξ₀`, which is counted once.

These are `ℝ≥0∞`-valued. For `1 ≤ r` each is subadditive and absolutely homogeneous on
differentiable maps (`SymplecticGeometry.anchoredNeckENorm_add_le`,
`SymplecticGeometry.anchoredNeckENorm_smul`, and likewise for the others), so on the submodule
where it is finite it is a seminorm: `SymplecticGeometry.anchoredNeckSeminorm`,
`SymplecticGeometry.anchoredEndSeminorm`, `SymplecticGeometry.anchoredNodeSeminorm` and
`SymplecticGeometry.neckFormSeminorm`.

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

/-- The weighted jet norm is subadditive in the pair of the anchor and the map, for
differentiable maps and `1 ≤ r`. -/
theorem weightedJetENorm_add_le (hr : 1 ≤ r) {m m' : E} {ξ η : ℝ × ℝ → E}
    (hξ : Differentiable ℝ ξ) (hη : Differentiable ℝ η) :
    weightedJetENorm r μ w (m + m') (ξ + η) ≤
      weightedJetENorm r μ w m ξ + weightedJetENorm r μ w m' η := by
  have h₁ : (fun z ↦ w z.1 • ((ξ + η) z - (m + m'))) =
      (fun z ↦ w z.1 • (ξ z - m)) + fun z ↦ w z.1 • (η z - m') := by
    funext z; simp only [Pi.add_apply]; rw [← smul_add]; congr 1; abel
  have h₂ : ∀ v : ℝ × ℝ, (fun z ↦ w z.1 • fderiv ℝ (ξ + η) z v) =
      (fun z ↦ w z.1 • fderiv ℝ ξ z v) + fun z ↦ w z.1 • fderiv ℝ η z v := by
    intro v; funext z
    simp [fderiv_add (hξ z) (hη z), smul_add]
  simp only [weightedJetENorm_def, h₁, h₂]
  calc _ ≤ (eLpNorm (fun z ↦ w z.1 • (ξ z - m)) r μ + eLpNorm (fun z ↦ w z.1 • (η z - m')) r μ) +
        (eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (1, 0)) r μ +
          eLpNorm (fun z ↦ w z.1 • fderiv ℝ η z (1, 0)) r μ) +
        (eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (0, 1)) r μ +
          eLpNorm (fun z ↦ w z.1 • fderiv ℝ η z (0, 1)) r μ) := by
        gcongr <;> exact eLpNorm_add_le hr
    _ = _ := by ring

/-- The weighted jet norm is absolutely homogeneous in the pair of the anchor and the map, for
differentiable maps. -/
theorem weightedJetENorm_smul (c : ℝ) {m : E} {ξ : ℝ × ℝ → E} (hξ : Differentiable ℝ ξ) :
    weightedJetENorm r μ w (c • m) (c • ξ) = ‖c‖ₑ * weightedJetENorm r μ w m ξ := by
  have h₁ : (fun z ↦ w z.1 • ((c • ξ) z - c • m)) = c • fun z ↦ w z.1 • (ξ z - m) := by
    funext z; simp only [Pi.smul_apply, ← smul_sub]; rw [smul_comm]
  have h₂ : ∀ v : ℝ × ℝ, (fun z ↦ w z.1 • fderiv ℝ (c • ξ) z v) =
      c • fun z ↦ w z.1 • fderiv ℝ ξ z v := by
    intro v; funext z
    simp [fderiv_const_smul (hξ z), smul_comm c]
  simp only [weightedJetENorm_def, h₁, h₂, eLpNorm_const_smul, mul_add]

end WeightedJet

/-! ### The neck -/

/-- The measure of the neck `[0, L] × [0, 1]`, the fundamental domain of `[0, L] × S¹`. -/
def neckMeasure (L : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Icc 0 L ×ˢ Icc 0 1)

theorem neckMeasure_def (L : ℝ) : neckMeasure L = volume.restrict (Icc 0 L ×ˢ Icc 0 1) :=
  (rfl)

/-- The weight `e^{δ min (s, L - s)}` on the neck `[0, L] × S¹`, largest at the middle circle
`s = L / 2`. -/
def neckWeight (δ L s : ℝ) : ℝ :=
  Real.exp (δ * min s (L - s))

theorem neckWeight_def (δ L s : ℝ) : neckWeight δ L s = Real.exp (δ * min s (L - s)) :=
  (rfl)

theorem neckWeight_pos (δ L s : ℝ) : 0 < neckWeight δ L s :=
  Real.exp_pos _

/-- The weight is symmetric about the middle circle. -/
theorem neckWeight_sub (δ L s : ℝ) : neckWeight δ L (L - s) = neckWeight δ L s := by
  rw [neckWeight_def, neckWeight_def, sub_sub_cancel, min_comm]

/-- The mean `∫₀¹ ξ (L / 2, t) dt` of `ξ` over the middle circle `s = L / 2` of the neck. -/
def neckMean (L : ℝ) (ξ : ℝ × ℝ → E) : E :=
  TauCeti.StripSobolev.sliceAverage ξ (L / 2, 0)

theorem neckMean_def (L : ℝ) (ξ : ℝ × ℝ → E) :
    neckMean L ξ = ∫ t in (0 : ℝ)..1, ξ (L / 2, t) :=
  TauCeti.StripSobolev.sliceAverage_apply ξ _

theorem neckMean_add (L : ℝ) {ξ η : ℝ × ℝ → E} (hξ : Continuous ξ) (hη : Continuous η) :
    neckMean L (ξ + η) = neckMean L ξ + neckMean L η := by
  simp only [neckMean_def, Pi.add_apply]
  exact intervalIntegral.integral_add
    ((hξ.comp (Continuous.prodMk_right _)).intervalIntegrable _ _)
    ((hη.comp (Continuous.prodMk_right _)).intervalIntegrable _ _)

theorem neckMean_smul (L c : ℝ) (ξ : ℝ × ℝ → E) : neckMean L (c • ξ) = c • neckMean L ξ := by
  rw [neckMean, TauCeti.StripSobolev.sliceAverage_smul, Pi.smul_apply, neckMean]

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

theorem anchoredNeckENorm_add_le (hr : 1 ≤ r) {ξ η : ℝ × ℝ → E} (hξ : Differentiable ℝ ξ)
    (hη : Differentiable ℝ η) :
    anchoredNeckENorm r δ L (ξ + η) ≤ anchoredNeckENorm r δ L ξ + anchoredNeckENorm r δ L η := by
  rw [anchoredNeckENorm_def, neckMean_add L hξ.continuous hη.continuous]
  calc _ ≤ (‖neckMean L ξ‖ₑ + ‖neckMean L η‖ₑ) +
        (weightedJetENorm r (neckMeasure L) (neckWeight δ L) (neckMean L ξ) ξ +
          weightedJetENorm r (neckMeasure L) (neckWeight δ L) (neckMean L η) η) :=
        add_le_add (eNorm_add_le _ _) (weightedJetENorm_add_le hr hξ hη)
    _ = _ := by rw [anchoredNeckENorm_def, anchoredNeckENorm_def]; ring

theorem anchoredNeckENorm_smul (c : ℝ) {ξ : ℝ × ℝ → E} (hξ : Differentiable ℝ ξ) :
    anchoredNeckENorm r δ L (c • ξ) = ‖c‖ₑ * anchoredNeckENorm r δ L ξ := by
  rw [anchoredNeckENorm_def, neckMean_smul, weightedJetENorm_smul c hξ, eNorm_smul,
    anchoredNeckENorm_def, mul_add]

variable (E r δ L) in
/-- The differentiable maps whose anchored neck norm is finite, a submodule for `1 ≤ r`. -/
def anchoredNeckSpace [Fact (1 ≤ r)] : Submodule ℝ (ℝ × ℝ → E) where
  carrier := {ξ | Differentiable ℝ ξ ∧ anchoredNeckENorm r δ L ξ ≠ ∞}
  add_mem' {ξ η} hξ hη := ⟨hξ.1.add hη.1, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hξ.2, hη.2⟩)
    (anchoredNeckENorm_add_le Fact.out hξ.1 hη.1)⟩
  zero_mem' := ⟨differentiable_const 0, by simp⟩
  smul_mem' c ξ hξ := ⟨hξ.1.const_smul c, by
    rw [anchoredNeckENorm_smul c hξ.1]; exact ENNReal.mul_ne_top eNorm_ne_top hξ.2⟩

theorem mem_anchoredNeckSpace_iff [Fact (1 ≤ r)] {ξ : ℝ × ℝ → E} :
    ξ ∈ anchoredNeckSpace E r δ L ↔ Differentiable ℝ ξ ∧ anchoredNeckENorm r δ L ξ ≠ ∞ :=
  Iff.rfl

variable (r δ L) in
/-- The anchored neck norm as a seminorm on the maps where it is finite. -/
def anchoredNeckSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (anchoredNeckSpace E r δ L) :=
  Seminorm.of (fun ξ ↦ (anchoredNeckENorm r δ L (ξ : ℝ × ℝ → E)).toReal)
    (fun ξ η ↦ by
      rw [Submodule.coe_add, ← ENNReal.toReal_add ξ.property.2 η.property.2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ξ.property.2, η.property.2⟩)
        (anchoredNeckENorm_add_le Fact.out ξ.property.1 η.property.1))
    (fun c ξ ↦ by
      rw [Submodule.coe_smul, anchoredNeckENorm_smul c ξ.property.1, ENNReal.toReal_mul,
        toReal_eNorm])

theorem anchoredNeckSeminorm_apply [Fact (1 ≤ r)] (ξ : anchoredNeckSpace E r δ L) :
    anchoredNeckSeminorm r δ L ξ = (anchoredNeckENorm r δ L (ξ : ℝ × ℝ → E)).toReal :=
  (rfl)

/-! ### One-forms on the neck -/

variable (r δ L) in
/-- The weighted norm on the neck of a one-form `η`: the `Lʳ` norm of `η (∂s)` weighted by
`e^{δ min (s, L - s)}`. -/
def neckFormENorm (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) : ℝ≥0∞ :=
  eLpNorm (fun z ↦ neckWeight δ L z.1 • η z (1, 0)) r (neckMeasure L)

theorem neckFormENorm_def (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    neckFormENorm r δ L η = eLpNorm (fun z ↦ neckWeight δ L z.1 • η z (1, 0)) r (neckMeasure L) :=
  (rfl)

@[simp]
theorem neckFormENorm_zero : neckFormENorm r δ L (0 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) = 0 := by
  simp [neckFormENorm_def]

theorem neckFormENorm_add_le (hr : 1 ≤ r) (η η' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    neckFormENorm r δ L (η + η') ≤ neckFormENorm r δ L η + neckFormENorm r δ L η' := by
  have h : (fun z ↦ neckWeight δ L z.1 • (η + η') z (1, 0)) =
      (fun z ↦ neckWeight δ L z.1 • η z (1, 0)) + fun z ↦ neckWeight δ L z.1 • η' z (1, 0) := by
    funext z; simp [smul_add]
  rw [neckFormENorm_def, h]
  exact eLpNorm_add_le hr

theorem neckFormENorm_smul (c : ℝ) (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) :
    neckFormENorm r δ L (c • η) = ‖c‖ₑ * neckFormENorm r δ L η := by
  have h : (fun z ↦ neckWeight δ L z.1 • (c • η) z (1, 0)) =
      c • fun z ↦ neckWeight δ L z.1 • η z (1, 0) := by
    funext z; simp [smul_comm c]
  rw [neckFormENorm_def, h, eLpNorm_const_smul, neckFormENorm_def]

variable (E r δ L) in
/-- The one-forms whose weighted neck norm is finite, a submodule for `1 ≤ r`. -/
def neckFormSpace [Fact (1 ≤ r)] : Submodule ℝ (ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) where
  carrier := {η | neckFormENorm r δ L η ≠ ∞}
  add_mem' {η η'} hη hη' := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hη, hη'⟩)
    (neckFormENorm_add_le Fact.out η η')
  zero_mem' := by simp
  smul_mem' c η hη := by
    simp only [Set.mem_ofPred_eq, neckFormENorm_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top hη

theorem mem_neckFormSpace_iff [Fact (1 ≤ r)] {η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)} :
    η ∈ neckFormSpace E r δ L ↔ neckFormENorm r δ L η ≠ ∞ :=
  Iff.rfl

variable (r δ L) in
/-- The weighted neck norm of one-forms as a seminorm on the one-forms where it is finite. -/
def neckFormSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (neckFormSpace E r δ L) :=
  Seminorm.of (fun η ↦ (neckFormENorm r δ L (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E))).toReal)
    (fun η η' ↦ by
      rw [Submodule.coe_add, ← ENNReal.toReal_add η.property η'.property]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨η.property, η'.property⟩)
        (neckFormENorm_add_le Fact.out _ _))
    (fun c η ↦ by
      rw [Submodule.coe_smul, neckFormENorm_smul, ENNReal.toReal_mul, toReal_eNorm])

theorem neckFormSeminorm_apply [Fact (1 ≤ r)] (η : neckFormSpace E r δ L) :
    neckFormSeminorm r δ L η = (neckFormENorm r δ L (η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E))).toReal :=
  (rfl)

/-! ### The end and the node -/

/-- The measure of the end `[0, ∞) × [0, 1]`, the fundamental domain of `[0, ∞) × S¹`. -/
def cylinderEndMeasure : Measure (ℝ × ℝ) :=
  volume.restrict (Ici 0 ×ˢ Icc 0 1)

theorem cylinderEndMeasure_def : cylinderEndMeasure = volume.restrict (Ici 0 ×ˢ Icc 0 1) :=
  (rfl)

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

theorem anchoredEndENorm_add_le (hr : 1 ≤ r) (ξ₀ η₀ : E) {ξ η : ℝ × ℝ → E}
    (hξ : Differentiable ℝ ξ) (hη : Differentiable ℝ η) :
    anchoredEndENorm r δ (ξ₀ + η₀) (ξ + η) ≤
      anchoredEndENorm r δ ξ₀ ξ + anchoredEndENorm r δ η₀ η := by
  calc _ ≤ (‖ξ₀‖ₑ + ‖η₀‖ₑ) +
        (weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) ξ₀ ξ +
          weightedJetENorm r cylinderEndMeasure (fun s ↦ Real.exp (δ * s)) η₀ η) :=
        add_le_add (eNorm_add_le _ _) (weightedJetENorm_add_le hr hξ hη)
    _ = _ := by rw [anchoredEndENorm_def, anchoredEndENorm_def]; ring

theorem anchoredEndENorm_smul (c : ℝ) (ξ₀ : E) {ξ : ℝ × ℝ → E} (hξ : Differentiable ℝ ξ) :
    anchoredEndENorm r δ (c • ξ₀) (c • ξ) = ‖c‖ₑ * anchoredEndENorm r δ ξ₀ ξ := by
  rw [anchoredEndENorm_def, weightedJetENorm_smul c hξ, eNorm_smul, anchoredEndENorm_def, mul_add]

variable (E r δ) in
/-- The pairs `(ξ₀, ξ)` of an anchor value and a differentiable map whose anchored end norm is
finite, a submodule for `1 ≤ r`. -/
def anchoredEndSpace [Fact (1 ≤ r)] : Submodule ℝ (E × (ℝ × ℝ → E)) where
  carrier := {x | Differentiable ℝ x.2 ∧ anchoredEndENorm r δ x.1 x.2 ≠ ∞}
  add_mem' {x y} hx hy := ⟨hx.1.add hy.1, ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hx.2, hy.2⟩) (anchoredEndENorm_add_le Fact.out _ _ hx.1 hy.1)⟩
  zero_mem' := ⟨differentiable_const 0, by simp⟩
  smul_mem' c x hx := ⟨hx.1.const_smul c, by
    simp only [Prod.smul_fst, Prod.smul_snd]
    rw [anchoredEndENorm_smul c _ hx.1]; exact ENNReal.mul_ne_top eNorm_ne_top hx.2⟩

theorem mem_anchoredEndSpace_iff [Fact (1 ≤ r)] {x : E × (ℝ × ℝ → E)} :
    x ∈ anchoredEndSpace E r δ ↔ Differentiable ℝ x.2 ∧ anchoredEndENorm r δ x.1 x.2 ≠ ∞ :=
  Iff.rfl

variable (r δ) in
/-- The anchored end norm as a seminorm on the pairs of an anchor value and a map where it is
finite. -/
def anchoredEndSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (anchoredEndSpace E r δ) :=
  Seminorm.of
    (fun x ↦ (anchoredEndENorm r δ (x : E × (ℝ × ℝ → E)).1 (x : E × (ℝ × ℝ → E)).2).toReal)
    (fun x y ↦ by
      rw [Submodule.coe_add, Prod.fst_add, Prod.snd_add,
        ← ENNReal.toReal_add x.property.2 y.property.2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨x.property.2, y.property.2⟩)
        (anchoredEndENorm_add_le Fact.out _ _ x.property.1 y.property.1))
    (fun c x ↦ by
      rw [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, anchoredEndENorm_smul c _ x.property.1,
        ENNReal.toReal_mul, toReal_eNorm])

theorem anchoredEndSeminorm_apply [Fact (1 ≤ r)] (x : anchoredEndSpace E r δ) :
    anchoredEndSeminorm r δ x =
      (anchoredEndENorm r δ (x : E × (ℝ × ℝ → E)).1 (x : E × (ℝ × ℝ → E)).2).toReal :=
  (rfl)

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

theorem anchoredNodeENorm_add_le (hr : 1 ≤ r) (ξ₀ η₀ : E) {ξ₁ ξ₂ η₁ η₂ : ℝ × ℝ → E}
    (hξ₁ : Differentiable ℝ ξ₁) (hξ₂ : Differentiable ℝ ξ₂) (hη₁ : Differentiable ℝ η₁)
    (hη₂ : Differentiable ℝ η₂) :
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

theorem anchoredNodeENorm_smul (c : ℝ) (ξ₀ : E) {ξ₁ ξ₂ : ℝ × ℝ → E} (hξ₁ : Differentiable ℝ ξ₁)
    (hξ₂ : Differentiable ℝ ξ₂) :
    anchoredNodeENorm r δ (c • ξ₀) (c • ξ₁) (c • ξ₂) = ‖c‖ₑ * anchoredNodeENorm r δ ξ₀ ξ₁ ξ₂ := by
  rw [anchoredNodeENorm_eq_anchoredEndENorm_add, anchoredEndENorm_smul c _ hξ₁,
    weightedJetENorm_smul c hξ₂, anchoredNodeENorm_eq_anchoredEndENorm_add, mul_add]

variable (E r δ) in
/-- The triples `(ξ₀, ξ₁, ξ₂)` of a shared anchor value and two differentiable maps whose
anchored node norm is finite, a submodule for `1 ≤ r`. -/
def anchoredNodeSpace [Fact (1 ≤ r)] : Submodule ℝ (E × (ℝ × ℝ → E) × (ℝ × ℝ → E)) where
  carrier := {x | Differentiable ℝ x.2.1 ∧ Differentiable ℝ x.2.2 ∧
    anchoredNodeENorm r δ x.1 x.2.1 x.2.2 ≠ ∞}
  add_mem' {x y} hx hy := ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hx.2.2, hy.2.2⟩)
    (anchoredNodeENorm_add_le Fact.out _ _ hx.1 hx.2.1 hy.1 hy.2.1)⟩
  zero_mem' := ⟨differentiable_const 0, differentiable_const 0, by simp⟩
  smul_mem' c x hx := ⟨hx.1.const_smul c, hx.2.1.const_smul c, by
    simp only [Prod.smul_fst, Prod.smul_snd]
    rw [anchoredNodeENorm_smul c _ hx.1 hx.2.1]; exact ENNReal.mul_ne_top eNorm_ne_top hx.2.2⟩

theorem mem_anchoredNodeSpace_iff [Fact (1 ≤ r)] {x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)} :
    x ∈ anchoredNodeSpace E r δ ↔ Differentiable ℝ x.2.1 ∧ Differentiable ℝ x.2.2 ∧
      anchoredNodeENorm r δ x.1 x.2.1 x.2.2 ≠ ∞ :=
  Iff.rfl

variable (r δ) in
/-- The anchored node norm as a seminorm on the triples where it is finite. -/
def anchoredNodeSeminorm [Fact (1 ≤ r)] : Seminorm ℝ (anchoredNodeSpace E r δ) :=
  Seminorm.of (fun x ↦ (anchoredNodeENorm r δ (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).1
      (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.1 (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.2).toReal)
    (fun x y ↦ by
      rw [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add,
        ← ENNReal.toReal_add x.property.2.2 y.property.2.2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨x.property.2.2, y.property.2.2⟩)
        (anchoredNodeENorm_add_le Fact.out _ _ x.property.1 x.property.2.1 y.property.1
          y.property.2.1))
    (fun c x ↦ by
      rw [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd,
        anchoredNodeENorm_smul c _ x.property.1 x.property.2.1, ENNReal.toReal_mul, toReal_eNorm])

theorem anchoredNodeSeminorm_apply [Fact (1 ≤ r)] (x : anchoredNodeSpace E r δ) :
    anchoredNodeSeminorm r δ x = (anchoredNodeENorm r δ (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).1
      (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.1 (x : E × (ℝ × ℝ → E) × (ℝ × ℝ → E)).2.2).toReal :=
  (rfl)

end SymplecticGeometry

end
