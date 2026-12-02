/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
import SymplecticGeometry.Analysis.Normed.Group.Prod

/-!
# The corrections of a pair at a base point or a critical point

In Donaldson's construction of Lefschetz pencils, a pair `s` of sections of `PowerBundle P k` is
changed by a sum `∑ i ∈ S, t i` of pairs `t i`, each centred at a point `x i`, with radius `r`.
Each summand is of one of three kinds:

* at a zero `x` of `s`, both components get their base-point corrections at `x`;
* at a point `x` of `pencilCriticalSet J k s` with `‖s x‖ ≤ 2 * ‖(s x).1‖`, the second component
  loses its critical-point correction with shift `c`;
* at a point `x` of that set with `2 * ‖(s x).1‖ < ‖s x‖`, the first component loses the
  critical-point correction of the swapped pair with shift `c`.

This file names that condition, so that the results on the summed pair state it once. It also
names the correction at a critical point that the case split `‖s x‖ ≤ 2 * ‖(s x).1‖` picks, the
affine chart of `ℂℙ¹` that the same split picks, and the affine coordinate there of the value of
the pencil map of `s`, so that the shifted critical values can be written down.

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts.criticalPointPairCorrection`: the correction at a
  critical point, of the second component or of the first one according to the case split.
* `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection`: `t` is a correction of `s` at `x`
  of one of the three kinds above, with radius `r` and shift `c`.
* `SymplecticGeometry.pencilChartIndex`: the index `0` or `1` of the affine chart that the case
  split picks at `x`.
* `SymplecticGeometry.RescaledUnitaryCharts.pencilChartValue`: the value at the centre of the
  reading at `x` of the pencil quotient of `s`, or of its swap, according to the same case
  split.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.pencilMap_eq_affineParam_pencilChartValue`: where `s`
  does not vanish, its pencil map is the point of affine coordinate `D.pencilChartValue k s a` in
  the affine chart `pencilChartIndex s a`.
* `SymplecticGeometry.RescaledUnitaryCharts.isPairCorrection_def`: the two cases of the
  definition, at a zero and at a critical point.
* `SymplecticGeometry.RescaledUnitaryCharts.isPairCorrection_iff`: the three cases, with the
  critical case split by the norm.
* `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection.basePoint` and
  `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection.criticalPointPairCorrection`: the
  corrections of each kind.
* `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection.eq_basePoint`,
  `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection.eq_criticalPointPairCorrection`,
  `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection.eq_criticalPoint` and
  `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection.eq_criticalPoint_swap`: the
  correction at a point whose kind is known.
* `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection.eq_zero_or_mem_pencilCriticalSet`:
  the centre of a correction is a zero of the pair or one of its critical points.
* `SymplecticGeometry.RescaledUnitaryCharts.IsPairCorrection.apply_eq_zero`: for `r > 0`, such a
  correction vanishes off the image under `(D.chart k x).symm` of the open ball of radius `r`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff

namespace SymplecticGeometry

section ChartIndex

variable {X : Type*} {F : X → Type*} [∀ y, Norm (F y)]

/-- The index of the affine chart of `ℂℙ¹` in which the corrections of Donaldson's construction
read a pair `s` at `a`: `0` where the first component carries at least half of the norm,
`‖s a‖ ≤ 2 * ‖(s a).1‖`, and `1` otherwise. -/
noncomputable def pencilChartIndex (s : Π y, F y × F y) (a : X) : Fin 2 :=
  if ‖s a‖ ≤ 2 * ‖(s a).1‖ then 0 else 1

theorem pencilChartIndex_def (s : Π y, F y × F y) (a : X) :
    pencilChartIndex s a = if ‖s a‖ ≤ 2 * ‖(s a).1‖ then 0 else 1 :=
  (rfl)

theorem pencilChartIndex_of_le {s : Π y, F y × F y} {a : X} (h : ‖s a‖ ≤ 2 * ‖(s a).1‖) :
    pencilChartIndex s a = 0 := by
  rw [pencilChartIndex_def, ite_eq_left h]

theorem pencilChartIndex_of_lt {s : Π y, F y × F y} {a : X} (h : 2 * ‖(s a).1‖ < ‖s a‖) :
    pencilChartIndex s a = 1 := by
  rw [pencilChartIndex_def, ite_eq_right (not_le.2 h)]

end ChartIndex

namespace RescaledUnitaryCharts

section ChartValue

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- The value at the centre of the reading at `a` of the pencil quotient of the pair `s`, taken
in the affine chart `pencilChartIndex s a`: the reading of the pencil quotient of `s` where
`‖s a‖ ≤ 2 * ‖(s a).1‖`, and that of its swap `fun y ↦ (s y).swap` otherwise. In Donaldson's
construction, a critical centre `a` with shift `c` gets the value
`ProjectiveLine.affineParam (pencilChartIndex s a) (D.pencilChartValue k s a + c)`. -/
noncomputable def pencilChartValue (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (a : M) : ℂ :=
  if ‖s a‖ ≤ 2 * ‖(s a).1‖ then D.quotientReading k a s 0
  else D.quotientReading k a (fun y ↦ (s y).swap) 0

theorem pencilChartValue_def (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (a : M) :
    D.pencilChartValue k s a = if ‖s a‖ ≤ 2 * ‖(s a).1‖ then D.quotientReading k a s 0
      else D.quotientReading k a (fun y ↦ (s y).swap) 0 :=
  (rfl)

theorem pencilChartValue_of_le {k : ℕ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {a : M}
    (h : ‖s a‖ ≤ 2 * ‖(s a).1‖) : D.pencilChartValue k s a = D.quotientReading k a s 0 := by
  rw [pencilChartValue_def, ite_eq_left h]

theorem pencilChartValue_of_lt {k : ℕ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {a : M}
    (h : 2 * ‖(s a).1‖ < ‖s a‖) :
    D.pencilChartValue k s a = D.quotientReading k a (fun y ↦ (s y).swap) 0 := by
  rw [pencilChartValue_def, ite_eq_right (not_le.2 h)]

/-- At a point `a` where the pair `s` does not vanish, the pencil map of `s` is the point of
affine coordinate `D.pencilChartValue k s a` in the affine chart `pencilChartIndex s a` of
`ℂℙ¹`. -/
theorem pencilMap_eq_affineParam_pencilChartValue {k : ℕ} (hk : k₀ ≤ k)
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {a : M} (hs : s a ≠ 0) :
    pencilMap k s a =
      ProjectiveLine.affineParam (pencilChartIndex s a) (D.pencilChartValue k s a) := by
  rcases le_or_gt ‖s a‖ (2 * ‖(s a).1‖) with h | h
  · have h₁ : (s a).1 ≠ 0 := Prod.fst_ne_zero_of_norm_le_mul_norm_fst hs h
    rw [pencilChartIndex_of_le h, D.pencilChartValue_of_le h, quotientReading_eq_pencilQuotient,
      D.chart_symm_zero hk, ← congrFun (affineChart_pencilMap h₁) 0,
      ProjectiveLine.affineParam_affineChart (pencilMap_mem_affineOpen h₁)]
  · have h₂ : (s a).2 ≠ 0 :=
      Prod.snd_ne_zero_of_norm_fst_lt (by linarith [norm_nonneg (s a).1])
    rw [pencilChartIndex_of_lt h, D.pencilChartValue_of_lt h, quotientReading_eq_pencilQuotient,
      D.chart_symm_zero hk, ← congrFun (affineChart_one_pencilMap h₂) 0,
      ProjectiveLine.affineParam_affineChart (pencilMap_mem_affineOpen_one h₂)]

end ChartValue

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- The **correction of the pair `s` at a critical point `x`**, with radius `r` and shift `c`:
`(0, -c₂)` where `‖s x‖ ≤ 2 * ‖(s x).1‖`, for `c₂` the critical-point correction of `s` at `x`
with shift `c`, and `(-c₁, 0)` otherwise, for `c₁` the critical-point correction of the swapped
pair at `x` with shift `c`. -/
noncomputable def criticalPointPairCorrection (k : ℕ) (x : M) (r : ℝ) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    Π y, PowerBundle P k y × PowerBundle P k y :=
  if ‖s x‖ ≤ 2 * ‖(s x).1‖ then fun y ↦ (0, -D.criticalPointCorrection k x r c s y)
  else fun y ↦ (-D.criticalPointCorrection k x r c (fun y ↦ (s y).swap) y, 0)

theorem criticalPointPairCorrection_def (k : ℕ) (x : M) (r : ℝ) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    D.criticalPointPairCorrection k x r c s =
      if ‖s x‖ ≤ 2 * ‖(s x).1‖ then fun y ↦ (0, -D.criticalPointCorrection k x r c s y)
      else fun y ↦ (-D.criticalPointCorrection k x r c (fun y ↦ (s y).swap) y, 0) :=
  (rfl)

theorem criticalPointPairCorrection_of_le {k : ℕ} {x : M} {r : ℝ} {c : ℂ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} (h : ‖s x‖ ≤ 2 * ‖(s x).1‖) :
    D.criticalPointPairCorrection k x r c s =
      fun y ↦ (0, -D.criticalPointCorrection k x r c s y) := by
  rw [criticalPointPairCorrection_def, ite_eq_left h]

theorem criticalPointPairCorrection_of_lt {k : ℕ} {x : M} {r : ℝ} {c : ℂ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} (h : 2 * ‖(s x).1‖ < ‖s x‖) :
    D.criticalPointPairCorrection k x r c s =
      fun y ↦ (-D.criticalPointCorrection k x r c (fun y ↦ (s y).swap) y, 0) := by
  rw [criticalPointPairCorrection_def, ite_eq_right (not_le.2 h)]

/-- The pair `t` is a **correction of the pair `s` at `x`**, with radius `r` and shift `c`:
either `x` is a zero of `s` and `t` is the pair of base-point corrections of the two components
of `s` at `x`, or `x` is a point of `pencilCriticalSet J k s` and `t` is
`D.criticalPointPairCorrection k x r c s`. -/
def IsPairCorrection (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (r : ℝ) (x : M)
    (c : ℂ) (t : Π y, PowerBundle P k y × PowerBundle P k y) : Prop :=
  (s x = 0 ∧ t = fun y ↦
    (D.basePointCorrection k x r (fun y ↦ (s y).1) y,
      D.basePointCorrection k x r (fun y ↦ (s y).2) y)) ∨
  (x ∈ pencilCriticalSet J k s ∧ t = D.criticalPointPairCorrection k x r c s)

variable {D} {k : ℕ} {s t : Π y, PowerBundle P k y × PowerBundle P k y} {r : ℝ} {x : M} {c : ℂ}

/-- The two cases of `IsPairCorrection`: at a zero, and at a point of `pencilCriticalSet J k s`. -/
theorem isPairCorrection_def :
    D.IsPairCorrection k s r x c t ↔
      (s x = 0 ∧ t = fun y ↦
        (D.basePointCorrection k x r (fun y ↦ (s y).1) y,
          D.basePointCorrection k x r (fun y ↦ (s y).2) y)) ∨
      (x ∈ pencilCriticalSet J k s ∧ t = D.criticalPointPairCorrection k x r c s) :=
  (Iff.rfl)

/-- The three kinds of corrections of a pair: at a zero, and at a critical point on either side
of the case split of `criticalPointPairCorrection`. -/
theorem isPairCorrection_iff :
    D.IsPairCorrection k s r x c t ↔
      (s x = 0 ∧ t = fun y ↦
        (D.basePointCorrection k x r (fun y ↦ (s y).1) y,
          D.basePointCorrection k x r (fun y ↦ (s y).2) y)) ∨
      (x ∈ pencilCriticalSet J k s ∧ ‖s x‖ ≤ 2 * ‖(s x).1‖ ∧
        t = fun y ↦ (0, -D.criticalPointCorrection k x r c s y)) ∨
      (x ∈ pencilCriticalSet J k s ∧ 2 * ‖(s x).1‖ < ‖s x‖ ∧
        t = fun y ↦ (-D.criticalPointCorrection k x r c (fun y ↦ (s y).swap) y, 0)) := by
  refine isPairCorrection_def.trans (or_congr_right ⟨fun ⟨hx, ht⟩ ↦ ?_, ?_⟩)
  · rcases le_or_gt ‖s x‖ (2 * ‖(s x).1‖) with h | h
    · exact .inl ⟨hx, h, ht.trans (D.criticalPointPairCorrection_of_le h)⟩
    · exact .inr ⟨hx, h, ht.trans (D.criticalPointPairCorrection_of_lt h)⟩
  · rintro (⟨hx, h, rfl⟩ | ⟨hx, h, rfl⟩)
    exacts [⟨hx, (D.criticalPointPairCorrection_of_le h).symm⟩,
      ⟨hx, (D.criticalPointPairCorrection_of_lt h).symm⟩]

/-- At a zero `x` of `s`, the pair of base-point corrections of the two components of `s` at
`x` is a correction of `s` at `x`. -/
theorem IsPairCorrection.basePoint (h : s x = 0) :
    D.IsPairCorrection k s r x c fun y ↦
      (D.basePointCorrection k x r (fun y ↦ (s y).1) y,
        D.basePointCorrection k x r (fun y ↦ (s y).2) y) :=
  isPairCorrection_def.2 (.inl ⟨h, rfl⟩)

/-- At a point `x` of `pencilCriticalSet J k s`, the correction
`D.criticalPointPairCorrection k x r c s` is a correction of `s` at `x`. -/
theorem IsPairCorrection.criticalPointPairCorrection (hx : x ∈ pencilCriticalSet J k s) :
    D.IsPairCorrection k s r x c (D.criticalPointPairCorrection k x r c s) :=
  isPairCorrection_def.2 (.inr ⟨hx, rfl⟩)

/-- A correction of a pair at a zero `x` of the pair is the pair of base-point corrections of
the two components of the pair at `x`. -/
theorem IsPairCorrection.eq_basePoint (h : D.IsPairCorrection k s r x c t) (h0 : s x = 0) :
    t = fun y ↦
      (D.basePointCorrection k x r (fun y ↦ (s y).1) y,
        D.basePointCorrection k x r (fun y ↦ (s y).2) y) := by
  rcases isPairCorrection_def.1 h with ⟨-, ht⟩ | ⟨hx, -⟩
  exacts [ht, (ne_zero_of_mem_pencilCriticalSet hx h0).elim]

/-- A correction of a pair at a point `x` where the pair does not vanish is
`D.criticalPointPairCorrection k x r c s`. -/
theorem IsPairCorrection.eq_criticalPointPairCorrection (h : D.IsPairCorrection k s r x c t)
    (h0 : s x ≠ 0) : t = D.criticalPointPairCorrection k x r c s := by
  rcases isPairCorrection_def.1 h with ⟨hx, -⟩ | ⟨-, ht⟩
  exacts [(h0 hx).elim, ht]

/-- A correction of a pair at a point `x` where the pair does not vanish and
`‖s x‖ ≤ 2 * ‖(s x).1‖` is `(0, -c₂)`, for `c₂` the critical-point correction of `s` at `x`
with shift `c`. -/
theorem IsPairCorrection.eq_criticalPoint (h : D.IsPairCorrection k s r x c t) (h0 : s x ≠ 0)
    (h₁ : ‖s x‖ ≤ 2 * ‖(s x).1‖) :
    t = fun y ↦ (0, -D.criticalPointCorrection k x r c s y) :=
  (h.eq_criticalPointPairCorrection h0).trans (D.criticalPointPairCorrection_of_le h₁)

/-- A correction of a pair at a point `x` with `2 * ‖(s x).1‖ < ‖s x‖` is `(-c₁, 0)`, for `c₁`
the critical-point correction of the swapped pair at `x` with shift `c`. -/
theorem IsPairCorrection.eq_criticalPoint_swap (h : D.IsPairCorrection k s r x c t)
    (h₂ : 2 * ‖(s x).1‖ < ‖s x‖) :
    t = fun y ↦ (-D.criticalPointCorrection k x r c (fun y ↦ (s y).swap) y, 0) := by
  refine (h.eq_criticalPointPairCorrection fun h0 ↦ ?_).trans
    (D.criticalPointPairCorrection_of_lt h₂)
  simp [h0] at h₂

/-- The centre of a correction of a pair is a zero of the pair or a point of
`pencilCriticalSet J k s`. -/
theorem IsPairCorrection.eq_zero_or_mem_pencilCriticalSet (h : D.IsPairCorrection k s r x c t) :
    s x = 0 ∨ x ∈ pencilCriticalSet J k s :=
  (isPairCorrection_def.1 h).imp And.left And.left

/-- For `r > 0`, a correction of a pair at `x` with radius `r` vanishes off the image under
`(D.chart k x).symm` of the open ball of radius `r`. -/
theorem IsPairCorrection.apply_eq_zero (h : D.IsPairCorrection k s r x c t) (hr : 0 < r) {y : M}
    (hy : y ∉ (D.chart k x).symm '' ball 0 r) : t y = 0 := by
  rcases isPairCorrection_iff.1 h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · simp only [D.basePointCorrection_apply_eq_zero hr _ hy, Prod.mk_zero_zero]
  · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]
  · simp only [D.criticalPointCorrection_apply_eq_zero hr _ _ hy, neg_zero, Prod.mk_zero_zero]

end RescaledUnitaryCharts

end SymplecticGeometry

end
