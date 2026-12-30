/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import SymplecticGeometry.Analysis.SpecialFunctions.Trigonometric.Arctan
import SymplecticGeometry.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.ODE.Regularity

/-!
# Flow lines on a simplex

A flow line on the simplex, `Floer.SimplexFlowLine n`, is the curve `s ↦ simplexFlow n s x` of a
point `x` of the simplex; it is determined by its point at time `0`
(`Floer.SimplexFlowLine.equivOrderPolytope`), and `ℝ` acts on flow lines by translation of time,
`(a +ᵥ ℓ) s = ℓ (s + a)`. Its start vertex `Floer.SimplexFlowLine.startVertex ℓ` counts the
positive coordinates of its points and its end vertex `Floer.SimplexFlowLine.endVertex ℓ` the
coordinates equal to `1`; neither depends on the point, and the line runs from the first of these
vertices at time `-∞` to the second at time `∞`. The counting is done for every point of the
simplex in `SymplecticGeometry.Analysis.Convex.OrderedSimplex` (`apply_pos_iff_le_card_add`,
`apply_eq_one_iff_le_card_add`).

The coordinates that move along a non-constant line are those strictly between `0` and `1`, a
block of consecutive coordinates. Along the line each `tan (π x_k / 2)` is multiplied by the same
factor `exp (-π² s)` (`Floer.SimplexFlowLine.tan_pi_mul_apply_div_two`), so the quotient
`Floer.SimplexFlowLine.ratio ℓ j = tan (π x_j / 2) / tan (π x_{j+1} / 2)` does not depend on the
point `x` of the line. It lies in `[0, 1]`, and is positive exactly when both coordinates `j` and
`j + 1` move. The end vertices and the ratios determine a line up to translation
(`Floer.SimplexFlowLine.exists_vadd_eq_iff`), and translation acts freely on the non-constant
lines: the first moving coordinate fixes the time, and the ratios carry it to the next ones. Any
ratios in `(0, 1]` at the places between moving coordinates occur, on the line whose point has
`tan (π x_k / 2)` equal to the product of the ratios from `k` to the last moving coordinate.

Each coordinate of a flow line solves `ẏ = -π sin (π y)` with `y` in `[0, 1]`, so it decreases
(`Floer.SimplexFlowLine.antitone_apply`), and the integral of the absolute value of its derivative
is the drop of that coordinate from the start vertex to the end vertex. If a chain of flow lines
starts at the vertex `n` and ends at the vertex `0`, each line starting where the one before ends,
these drops add up to `1` in every coordinate.

## Main definitions

* `Floer.SimplexFlowLine n`, the line `Floer.SimplexFlowLine.through x hx` through a point of the
  simplex, the line as a continuous curve `Floer.SimplexFlowLine.curve ℓ` in
  `orderPolytope (Fin n)`, and the action `AddAction ℝ (Floer.SimplexFlowLine n)` of translations;
* `Floer.SimplexFlowLine.curveThrough s x`, the point at time `s` of the line through `x` as a
  point of the simplex, smooth in `x` (`Floer.SimplexFlowLine.contDiffOn_coe_curveThrough`) and
  jointly in `s` and `x` (`Floer.SimplexFlowLine.contDiffOn_coe_curveThrough_prod`);
* `Floer.SimplexFlowLine.startVertex ℓ` and `Floer.SimplexFlowLine.endVertex ℓ`;
* `Floer.SimplexFlowLine.ratio ℓ j`, the ratio of a flow line at the place between the
  coordinates `j` and `j + 1`.

## Main results

* `Floer.SimplexFlowLine.tendsto_atBot`, `Floer.SimplexFlowLine.tendsto_atTop`: a flow line
  tends to its start vertex at `-∞` and to its end vertex at `∞`; it is constant exactly when
  the two agree (`Floer.SimplexFlowLine.startVertex_eq_endVertex_iff_forall_apply_eq`), and it
  then stays at `simplexVertex n ℓ.startVertex`
  (`Floer.SimplexFlowLine.startVertex_eq_endVertex_iff_simplexVertex_eq`).
* `Floer.SimplexFlowLine.eventually_eventually_curveThrough_atTop`,
  `Floer.SimplexFlowLine.eventually_eventually_curveThrough_atBot`: for `s` (respectively `-s`)
  large, the lines through all points of the simplex near `ℓ 0` are at time `s` in a given
  neighbourhood of the end (respectively start) vertex of `ℓ`, though their own vertices may
  differ from those of `ℓ`.
* `Floer.SimplexFlowLine.tendsto_apply_of_tendsto_atTop`,
  `Floer.SimplexFlowLine.tendsto_apply_of_tendsto_atBot`: flow lines whose points at time `0`
  converge to those of `ℓ`, and which keep its end (respectively start) vertex, tend to that vertex
  as the time tends to `∞` (respectively `-∞`), jointly in the line and the time.
* `Floer.SimplexFlowLine.existsUnique_vadd_eq`: two non-constant flow lines with the same end
  vertices and the same ratios differ by exactly one translation.
* `Floer.SimplexFlowLine.exists_startVertex_eq_endVertex_eq_ratio_eq`: for `b < a`, any ratios in
  `(0, 1]` at the places between the coordinates that move are those of a line from `a` to `b`.
* `Floer.SimplexFlowLine.integral_abs_deriv_apply`: `∫ |ℓ̇_j|` is the difference of the coordinate
  `j` of the start vertex and of the end vertex;
  `Floer.SimplexFlowLine.sum_integral_abs_deriv_apply_eq_one`: over a chain of flow lines that
  starts at the vertex `n` and ends at the vertex `0`, these integrals add up to `1`.
* `Floer.SimplexFlowLine.card_filter_apply_mem_Ioo`: the coordinates of a point of a line in
  `(0, 1)` number the difference of its start and end vertices, so that they number `n` in all
  over a chain of flow lines that starts at the vertex `n` and ends at the vertex `0`
  (`Floer.SimplexFlowLine.sum_card_filter_apply_mem_Ioo`); they take that many distinct
  values exactly when no two of them are equal
  (`Floer.SimplexFlowLine.card_image_filter_apply_mem_Ioo_eq_iff`), which fails on the line
  through the point with all coordinates `1 / 2`
  (`Floer.SimplexFlowLine.card_image_filter_through_half_apply_mem_Ioo`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.
-/

public section

open Finset Set TauCeti

namespace SymplecticGeometry

namespace Floer

/-! ### Flow lines on the simplex -/

section FlowLine

open Filter
open scoped Topology

variable {n : ℕ}

/-- A **flow line on the simplex**: a curve `ℝ → Fin n → ℝ` that is the flow line
`s ↦ simplexFlow n s x` of `simplexFlowField n` of some point `x` of `orderPolytope (Fin n)`.
It is constant when `x` is a vertex (`simplexFlow_simplexVertex`). -/
structure SimplexFlowLine (n : ℕ) where
  /-- The curve. -/
  toFun : ℝ → Fin n → ℝ
  exists_eq_simplexFlow' : ∃ x ∈ orderPolytope (Fin n), toFun = fun s ↦ simplexFlow n s x

namespace SimplexFlowLine

instance : FunLike (SimplexFlowLine n) ℝ (Fin n → ℝ) where
  coe := toFun
  coe_injective ℓ₁ ℓ₂ h := by cases ℓ₁; cases ℓ₂; congr

@[simp]
theorem coe_mk (f : ℝ → Fin n → ℝ) (h) : ⇑(⟨f, h⟩ : SimplexFlowLine n) = f :=
  (rfl)

@[ext]
theorem ext {ℓ₁ ℓ₂ : SimplexFlowLine n} (h : ∀ s, ℓ₁ s = ℓ₂ s) : ℓ₁ = ℓ₂ :=
  DFunLike.ext _ _ h

theorem exists_eq_simplexFlow (ℓ : SimplexFlowLine n) :
    ∃ x ∈ orderPolytope (Fin n), ∀ s, ℓ s = simplexFlow n s x := by
  obtain ⟨x, hx, h⟩ := ℓ.exists_eq_simplexFlow'
  exact ⟨x, hx, fun s ↦ congrFun h s⟩

/-- Every point of a flow line lies in the simplex. -/
theorem apply_mem_orderPolytope (ℓ : SimplexFlowLine n) (s : ℝ) :
    ℓ s ∈ orderPolytope (Fin n) := by
  obtain ⟨x, hx, h⟩ := ℓ.exists_eq_simplexFlow
  exact h s ▸ simplexFlow_mem_orderPolytope s hx

/-- Every coordinate of a point of a flow line lies in `[0, 1]`. -/
theorem apply_mem_Icc (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) : ℓ s k ∈ Icc (0 : ℝ) 1 :=
  apply_mem_Icc_of_mem_orderPolytope (ℓ.apply_mem_orderPolytope s) k

/-- A flow line is the flow line of its point at time `0`. -/
theorem apply_eq_simplexFlow (ℓ : SimplexFlowLine n) (s : ℝ) :
    ℓ s = simplexFlow n s (ℓ 0) := by
  obtain ⟨x, hx, h⟩ := ℓ.exists_eq_simplexFlow
  rw [h, h, simplexFlow_simplexFlow s 0 hx, add_zero]

theorem coe_eq_simplexFlow (ℓ : SimplexFlowLine n) : ⇑ℓ = fun s ↦ simplexFlow n s (ℓ 0) :=
  funext ℓ.apply_eq_simplexFlow

/-- A flow line on the simplex is a flow line of `simplexFlowField n`. -/
theorem hasDerivAt (ℓ : SimplexFlowLine n) (s : ℝ) :
    HasDerivAt ℓ (simplexFlowField n (ℓ s)) s := by
  have h := hasDerivAt_simplexFlow (ℓ.apply_mem_orderPolytope 0) s
  rwa [← ℓ.apply_eq_simplexFlow, ← ℓ.coe_eq_simplexFlow] at h

/-- A flow line is differentiable. -/
@[fun_prop]
theorem differentiable (ℓ : SimplexFlowLine n) : Differentiable ℝ ℓ :=
  fun s ↦ (ℓ.hasDerivAt s).differentiableAt

/-- A flow line is continuous. -/
@[fun_prop]
theorem continuous (ℓ : SimplexFlowLine n) : Continuous ℓ :=
  ℓ.differentiable.continuous

/-- A flow line on the simplex is Lipschitz with constant `π`, for the sup norm on `Fin n → ℝ`:
its derivative is the flow field, of norm at most `π` (`norm_simplexFlowField_le`). -/
theorem lipschitzWith (ℓ : SimplexFlowLine n) : LipschitzWith NNReal.pi ℓ :=
  lipschitzWith_of_nnNorm_deriv_le ℓ.differentiable fun s ↦ by
    rw [(ℓ.hasDerivAt s).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_real_pi]
    exact norm_simplexFlowField_le _

/-- A flow line is smooth: it solves `ℓ' = simplexFlowField n ℓ` for a smooth field. -/
theorem contDiff (ℓ : SimplexFlowLine n) : ContDiff ℝ (⊤ : ℕ∞) ℓ := by
  simpa using contDiff_succ_of_hasDerivAt (n := ⊤) (X := fun _ ↦ simplexFlowField n)
    ((contDiff_simplexFlowField n _).comp contDiff_snd) ℓ.hasDerivAt

/-- A flow line as a continuous curve `ℝ → orderPolytope (Fin n)` in the simplex. -/
def curve (ℓ : SimplexFlowLine n) : C(ℝ, orderPolytope (Fin n)) :=
  ⟨fun s ↦ ⟨ℓ s, ℓ.apply_mem_orderPolytope s⟩, ℓ.continuous.subtype_mk _⟩

theorem curve_apply (ℓ : SimplexFlowLine n) (s : ℝ) :
    ℓ.curve s = ⟨ℓ s, ℓ.apply_mem_orderPolytope s⟩ :=
  (rfl)

@[simp]
theorem coe_curve_apply (ℓ : SimplexFlowLine n) (s : ℝ) :
    (ℓ.curve s : Fin n → ℝ) = ℓ s := by
  rw [curve_apply]

/-- A flow line, read as a function of the first coordinate of `ℝ × ℝ`, is `Cᵏ` for every `k`. -/
theorem contDiff_coe_curve_comp_fst (ℓ : SimplexFlowLine n) {k : ℕ∞} :
    ContDiff ℝ k fun z : ℝ × ℝ ↦ (ℓ.curve z.1 : Fin n → ℝ) := by
  simp only [coe_curve_apply]
  exact (ℓ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).comp contDiff_fst

/-- A flow line is determined by its point at time `0`. -/
theorem ext_apply_zero {ℓ₁ ℓ₂ : SimplexFlowLine n} (h : ℓ₁ 0 = ℓ₂ 0) : ℓ₁ = ℓ₂ :=
  ext fun s ↦ by rw [apply_eq_simplexFlow, h, ← apply_eq_simplexFlow]

theorem ext_apply_zero_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} : ℓ₁ = ℓ₂ ↔ ℓ₁ 0 = ℓ₂ 0 :=
  ⟨fun h ↦ h ▸ rfl, ext_apply_zero⟩

/-- For `n = 0` the simplex is a point, and there is only one flow line. -/
instance : Subsingleton (SimplexFlowLine 0) :=
  ⟨fun _ _ ↦ ext_apply_zero (Subsingleton.elim _ _)⟩

/-- The flow line of `simplexFlowField n` through a point `x` of the simplex, which is at `x` at
time `0` (`through_apply_zero`). -/
noncomputable def through (x : Fin n → ℝ) (hx : x ∈ orderPolytope (Fin n)) :
    SimplexFlowLine n :=
  ⟨fun s ↦ simplexFlow n s x, x, hx, rfl⟩

@[simp]
theorem through_apply (x : Fin n → ℝ) (hx : x ∈ orderPolytope (Fin n)) (s : ℝ) :
    through x hx s = simplexFlow n s x :=
  (rfl)

@[simp high]
theorem through_apply_zero (x : Fin n → ℝ) (hx : x ∈ orderPolytope (Fin n)) :
    through x hx 0 = x := by
  rw [through_apply, simplexFlow_zero hx]

@[simp]
theorem through_apply_zero_self (ℓ : SimplexFlowLine n) :
    through (ℓ 0) (ℓ.apply_mem_orderPolytope 0) = ℓ :=
  ext_apply_zero (through_apply_zero _ _)

/-- Flow lines on the simplex correspond to their points at time `0`. -/
noncomputable def equivOrderPolytope : SimplexFlowLine n ≃ orderPolytope (Fin n) where
  toFun ℓ := ℓ.curve 0
  invFun x := through x x.property
  left_inv := through_apply_zero_self
  right_inv x := Subtype.ext (through_apply_zero x.val x.property)

/-- The point of the simplex that corresponds to a flow line is its curve's value at time `0`. -/
theorem equivOrderPolytope_apply (ℓ : SimplexFlowLine n) : equivOrderPolytope ℓ = ℓ.curve 0 :=
  (rfl)

@[simp]
theorem coe_equivOrderPolytope_apply (ℓ : SimplexFlowLine n) :
    (equivOrderPolytope ℓ : Fin n → ℝ) = ℓ 0 := by
  rw [equivOrderPolytope_apply, coe_curve_apply]

@[simp]
theorem equivOrderPolytope_symm_apply (x : orderPolytope (Fin n)) :
    equivOrderPolytope.symm x = through x x.property :=
  (rfl)

open Classical in
/-- The point at time `s` of the flow line through `x`, as a point of the simplex, for `x` in the
simplex; for `x` off the simplex it is an arbitrary point of the simplex. As a function of `x`, it
is smooth on the simplex (`contDiffOn_coe_curveThrough`). -/
noncomputable def curveThrough (s : ℝ) (x : Fin n → ℝ) : orderPolytope (Fin n) :=
  if hx : x ∈ orderPolytope (Fin n) then (through x hx).curve s else Classical.arbitrary _

open Classical in
theorem curveThrough_def (s : ℝ) (x : Fin n → ℝ) :
    curveThrough s x =
      if hx : x ∈ orderPolytope (Fin n) then (through x hx).curve s else Classical.arbitrary _ :=
  (rfl)

/-- On the simplex, `curveThrough s x` is the point at time `s` of the flow line through `x`. -/
@[simp]
theorem curveThrough_of_mem (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    curveThrough s x = (through x hx).curve s := by
  rw [curveThrough_def, dite_eq_left_of_eq_true (eq_true hx)]

theorem coe_curveThrough_of_mem (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    (curveThrough s x : Fin n → ℝ) = simplexFlow n s x := by
  rw [curveThrough_of_mem s hx, coe_curve_apply, through_apply]

/-- The point at time `s` of the flow line through `x` is smooth jointly in `s` and in `x` on the
simplex, since the flow is (`contDiffOn_simplexFlow`). -/
theorem contDiffOn_coe_curveThrough_prod {k : ℕ∞} :
    ContDiffOn ℝ k (fun p : ℝ × (Fin n → ℝ) ↦ (curveThrough p.1 p.2 : Fin n → ℝ))
      (univ ×ˢ orderPolytope (Fin n)) :=
  (contDiffOn_simplexFlow n k).congr fun p hp ↦ coe_curveThrough_of_mem p.1 hp.2

/-- The point at time `s` of the flow line through `x` is smooth in `x` on the simplex. -/
theorem contDiffOn_coe_curveThrough (s : ℝ) {k : ℕ∞} :
    ContDiffOn ℝ k (fun x ↦ (curveThrough s x : Fin n → ℝ)) (orderPolytope (Fin n)) :=
  contDiffOn_coe_curveThrough_prod.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hx ↦ ⟨mem_univ s, hx⟩

/-! #### Translations -/

/-- The translate `a +ᵥ ℓ` of a flow line by a time `a`, `s ↦ ℓ (s + a)`. -/
instance : VAdd ℝ (SimplexFlowLine n) where
  vadd a ℓ := ⟨fun s ↦ ℓ (s + a), ℓ a, ℓ.apply_mem_orderPolytope a, funext fun s ↦ by
    rw [apply_eq_simplexFlow, ← simplexFlow_simplexFlow s a (ℓ.apply_mem_orderPolytope 0),
      ← apply_eq_simplexFlow]⟩

@[simp]
theorem vadd_apply (a : ℝ) (ℓ : SimplexFlowLine n) (s : ℝ) : (a +ᵥ ℓ) s = ℓ (s + a) :=
  (rfl)

/-- The curve of the translate `a +ᵥ ℓ` is the curve of `ℓ` shifted in time by `a`. -/
@[simp]
theorem curve_vadd (a : ℝ) (ℓ : SimplexFlowLine n) (s : ℝ) :
    (a +ᵥ ℓ).curve s = ℓ.curve (s + a) :=
  Subtype.ext (by simp)

/-- The point at time `0` of the translate `a +ᵥ ℓ` is the point of `ℓ` at time `a`. -/
theorem vadd_apply_zero (a : ℝ) (ℓ : SimplexFlowLine n) : (a +ᵥ ℓ) 0 = ℓ a := by
  simp

instance : AddAction ℝ (SimplexFlowLine n) where
  zero_vadd ℓ := ext fun s ↦ by simp
  add_vadd a b ℓ := ext fun s ↦ by simp [add_assoc]

theorem vadd_through (a : ℝ) (x : Fin n → ℝ) (hx : x ∈ orderPolytope (Fin n)) :
    a +ᵥ through x hx = through (simplexFlow n a x) (simplexFlow_mem_orderPolytope a hx) :=
  ext fun s ↦ by simp [simplexFlow_simplexFlow s a hx]

/-- The flow line through the point `ℓ c` of a flow line `ℓ` is the translate `c +ᵥ ℓ`. -/
theorem through_eq_vadd {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) {ℓ : SimplexFlowLine n}
    {c : ℝ} (h : x = ℓ c) : through x hx = c +ᵥ ℓ :=
  ext_apply_zero (by rw [through_apply_zero, vadd_apply_zero, h])

/-! #### The end vertices of a flow line -/

/-- Along a flow line, a coordinate is positive at one time exactly when it is positive at time
`0`. -/
theorem apply_pos_iff (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) : 0 < ℓ s k ↔ 0 < ℓ 0 k := by
  have h0 := (ℓ.apply_mem_Icc s k).1
  have h0' := (ℓ.apply_mem_Icc 0 k).1
  rw [h0.lt_iff_ne', h0'.lt_iff_ne', ne_eq, ne_eq, ℓ.apply_eq_simplexFlow s,
    simplexFlow_apply_eq_zero_iff s (ℓ.apply_mem_orderPolytope 0)]

/-- Along a flow line, a coordinate is `1` at one time exactly when it is `1` at time `0`. -/
theorem apply_eq_one_iff (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) : ℓ s k = 1 ↔ ℓ 0 k = 1 := by
  rw [ℓ.apply_eq_simplexFlow s, simplexFlow_apply_eq_one_iff s (ℓ.apply_mem_orderPolytope 0)]

/-- Along a flow line, a coordinate is `0` at one time exactly when it is `0` at time `0`. -/
theorem apply_eq_zero_iff (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) : ℓ s k = 0 ↔ ℓ 0 k = 0 := by
  rw [ℓ.apply_eq_simplexFlow s, simplexFlow_apply_eq_zero_iff s (ℓ.apply_mem_orderPolytope 0)]

/-- The **start vertex** of a flow line on the simplex: the number of positive coordinates of its
points, which does not depend on the point (`val_startVertex`). The line tends to the vertex
`simplexVertex n ℓ.startVertex` as the time goes to `-∞` (`tendsto_atBot`). -/
noncomputable def startVertex (ℓ : SimplexFlowLine n) : Fin (n + 1) :=
  ⟨#{k | 0 < ℓ 0 k}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩

/-- The **end vertex** of a flow line on the simplex: the number of coordinates of its points
that are equal to `1`, which does not depend on the point (`val_endVertex`). The line tends to
the vertex `simplexVertex n ℓ.endVertex` as the time goes to `∞` (`tendsto_atTop`). -/
noncomputable def endVertex (ℓ : SimplexFlowLine n) : Fin (n + 1) :=
  ⟨#{k | ℓ 0 k = 1}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩

/-- The start vertex of a flow line is the number of positive coordinates of any of its
points. -/
theorem val_startVertex (ℓ : SimplexFlowLine n) (s : ℝ) :
    (ℓ.startVertex : ℕ) = #{k | 0 < ℓ s k} := by
  simp only [apply_pos_iff]
  rfl

/-- The end vertex of a flow line is the number of coordinates equal to `1` of any of its
points. -/
theorem val_endVertex (ℓ : SimplexFlowLine n) (s : ℝ) :
    (ℓ.endVertex : ℕ) = #{k | ℓ s k = 1} := by
  simp only [apply_eq_one_iff]
  rfl

/-- The coordinate `k` of a point of a flow line is positive exactly when the coordinate `k` of
the start vertex is `1`. -/
theorem apply_pos_iff_le_startVertex_add (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) :
    0 < ℓ s k ↔ n ≤ ℓ.startVertex + k := by
  rw [val_startVertex ℓ s]
  exact apply_pos_iff_le_card_add (ℓ.apply_mem_orderPolytope s) k

/-- The coordinate `k` of a point of a flow line is `1` exactly when the coordinate `k` of the
end vertex is `1`. -/
theorem apply_eq_one_iff_le_endVertex_add (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) :
    ℓ s k = 1 ↔ n ≤ ℓ.endVertex + k := by
  rw [val_endVertex ℓ s]
  exact apply_eq_one_iff_le_card_add (ℓ.apply_mem_orderPolytope s) k

/-- Two flow lines have the same start vertex exactly when the same coordinates of their points
at time `0` are positive. -/
theorem startVertex_eq_startVertex_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} :
    ℓ₁.startVertex = ℓ₂.startVertex ↔ ∀ k, (0 < ℓ₁ 0 k ↔ 0 < ℓ₂ 0 k) := by
  refine ⟨fun h k ↦ by rw [apply_pos_iff_le_startVertex_add, apply_pos_iff_le_startVertex_add, h],
    fun h ↦ Fin.ext ?_⟩
  rw [val_startVertex ℓ₁ 0, val_startVertex ℓ₂ 0]
  exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ h k)

/-- Two flow lines have the same end vertex exactly when the same coordinates of their points at
time `0` are equal to `1`. -/
theorem endVertex_eq_endVertex_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} :
    ℓ₁.endVertex = ℓ₂.endVertex ↔ ∀ k, (ℓ₁ 0 k = 1 ↔ ℓ₂ 0 k = 1) := by
  refine ⟨fun h k ↦ by
      rw [apply_eq_one_iff_le_endVertex_add, apply_eq_one_iff_le_endVertex_add, h],
    fun h ↦ Fin.ext ?_⟩
  rw [val_endVertex ℓ₁ 0, val_endVertex ℓ₂ 0]
  exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ h k)

/-- In a family of flow lines whose end vertex is that at `τ₀` near `τ₀`, a coordinate equal to
`1` at `τ₀` is `1` on every line near `τ₀`, at every time. -/
theorem eventually_apply_eq_one {X : Type*} [TopologicalSpace X] {ℓ : X → SimplexFlowLine n}
    {τ₀ : X} (he : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).endVertex = (ℓ τ₀).endVertex) {k : Fin n}
    (hk : ℓ τ₀ 0 k = 1) : ∀ᶠ τ in 𝓝 τ₀, ∀ s, ℓ τ s k = 1 := by
  filter_upwards [he] with τ hτ s
  rwa [apply_eq_one_iff, endVertex_eq_endVertex_iff.1 hτ]

/-- In a family of flow lines whose start vertex is that at `τ₀` near `τ₀`, a coordinate equal
to `0` at `τ₀` is `0` on every line near `τ₀`, at every time. -/
theorem eventually_apply_eq_zero {X : Type*} [TopologicalSpace X] {ℓ : X → SimplexFlowLine n}
    {τ₀ : X} (hs : ∀ᶠ τ in 𝓝 τ₀, (ℓ τ).startVertex = (ℓ τ₀).startVertex) {k : Fin n}
    (hk : ℓ τ₀ 0 k = 0) : ∀ᶠ τ in 𝓝 τ₀, ∀ s, ℓ τ s k = 0 := by
  have h0 (τ : X) : 0 ≤ ℓ τ 0 k := ((ℓ τ).apply_mem_Icc 0 k).1
  filter_upwards [hs] with τ hτ s
  have h := startVertex_eq_startVertex_iff.1 hτ k
  rw [(h0 τ).lt_iff_ne', (h0 τ₀).lt_iff_ne', ne_eq, ne_eq, not_iff_not] at h
  rw [apply_eq_zero_iff, h, hk]

/-- Each point of a flow line has a positive barycentric coordinate (`simplexCoordsToBary`) at the
start vertex of the line. -/
theorem simplexCoordsToBary_startVertex_pos (ℓ : SimplexFlowLine n) (s : ℝ) :
    0 < simplexCoordsToBary n (ℓ s) ℓ.startVertex :=
  simplexCoordsToBary_pos_of_val_eq_card (ℓ.apply_mem_orderPolytope s) (ℓ.val_startVertex s)

/-- A flow line one of whose points has barycentric coordinate `0` at each vertex outside a set
`S`, so that the point lies in the face spanned by `S`, starts at a vertex of `S`. -/
theorem startVertex_mem_of_simplexCoordsToBary_eq_zero (ℓ : SimplexFlowLine n)
    {S : Set (Fin (n + 1))} (s : ℝ) (h : ∀ v ∉ S, simplexCoordsToBary n (ℓ s) v = 0) :
    ℓ.startVertex ∈ S := by
  by_contra hv
  exact (ℓ.simplexCoordsToBary_startVertex_pos s).ne' (h _ hv)

/-- As the time goes to `-∞`, a flow line tends to the vertex `simplexVertex n ℓ.startVertex`. -/
theorem tendsto_atBot (ℓ : SimplexFlowLine n) :
    Tendsto ℓ atBot (𝓝 (simplexVertex n ℓ.startVertex)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  rw [ℓ.coe_eq_simplexFlow]
  simp only [simplexFlow_apply, simplexVertex_apply,
    ← ℓ.apply_pos_iff_le_startVertex_add 0 k]
  have hk := ℓ.apply_mem_Icc 0 k
  split_ifs with h
  · exact tendsto_simplexFlowCoord_atBot ⟨h, hk.2⟩
  · rw [le_antisymm (not_lt.1 h) hk.1]
    simp

/-- As the time goes to `∞`, a flow line tends to the vertex `simplexVertex n ℓ.endVertex`. -/
theorem tendsto_atTop (ℓ : SimplexFlowLine n) :
    Tendsto ℓ atTop (𝓝 (simplexVertex n ℓ.endVertex)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  rw [ℓ.coe_eq_simplexFlow]
  simp only [simplexFlow_apply, simplexVertex_apply,
    ← ℓ.apply_eq_one_iff_le_endVertex_add 0 k]
  have hk := ℓ.apply_mem_Icc 0 k
  split_ifs with h
  · simp [h]
  · exact tendsto_simplexFlowCoord_atTop ⟨hk.1, lt_of_le_of_ne hk.2 h⟩

/-- As the time goes to `-∞`, a flow line, as a curve in the simplex, tends to the vertex
`simplexVertexPt n ℓ.startVertex`. -/
theorem tendsto_curve_atBot (ℓ : SimplexFlowLine n) :
    Tendsto ℓ.curve atBot (𝓝 (simplexVertexPt n ℓ.startVertex)) :=
  tendsto_subtype_rng.2 ℓ.tendsto_atBot

/-- As the time goes to `∞`, a flow line, as a curve in the simplex, tends to the vertex
`simplexVertexPt n ℓ.endVertex`. -/
theorem tendsto_curve_atTop (ℓ : SimplexFlowLine n) :
    Tendsto ℓ.curve atTop (𝓝 (simplexVertexPt n ℓ.endVertex)) :=
  tendsto_subtype_rng.2 ℓ.tendsto_atTop

/-- At a fixed time `s`, the point at time `s` of the flow line through a point of the simplex
tends, as that point tends to `ℓ 0` within the simplex, to the point `ℓ.curve s` of `ℓ`. -/
theorem tendsto_curveThrough (ℓ : SimplexFlowLine n) (s : ℝ) :
    Tendsto (curveThrough s) (𝓝[orderPolytope (Fin n)] (ℓ 0)) (𝓝 (ℓ.curve s)) := by
  have h := ((contDiffOn_coe_curveThrough (k := 0) s).continuousOn (ℓ 0)
    (ℓ.apply_mem_orderPolytope 0)).tendsto
  rw [curveThrough_of_mem s (ℓ.apply_mem_orderPolytope 0), through_apply_zero_self] at h
  exact tendsto_subtype_rng.2 h

/-- If the points `ℓ' k (c k)` of flow lines `ℓ' k` tend to the point `ℓ 0` of a flow line `ℓ`
and the times `s' k` tend to `s`, then the points `ℓ' k (c k + s' k)` tend to `ℓ s`: the flow on
the simplex is continuous jointly in the time and the point (`continuousOn_simplexFlow`). -/
theorem tendsto_apply_add {ι : Type*} {l : Filter ι} {ℓ' : ι → SimplexFlowLine n}
    {ℓ : SimplexFlowLine n} {c s' : ι → ℝ} {s : ℝ}
    (hc : Tendsto (fun k ↦ ℓ' k (c k)) l (𝓝 (ℓ 0))) (hs : Tendsto s' l (𝓝 s)) :
    Tendsto (fun k ↦ ℓ' k (c k + s' k)) l (𝓝 (ℓ s)) := by
  have hcont : Tendsto (fun p : ℝ × (Fin n → ℝ) ↦ simplexFlow n p.1 p.2)
      (𝓝[univ ×ˢ orderPolytope (Fin n)] (s, ℓ 0)) (𝓝 (ℓ s)) := by
    rw [ℓ.apply_eq_simplexFlow s]
    exact (continuousOn_simplexFlow n (s, ℓ 0)
      ⟨mem_univ s, ℓ.apply_mem_orderPolytope 0⟩).tendsto
  have hmem : Tendsto (fun k ↦ (s' k, ℓ' k (c k))) l
      (𝓝[univ ×ˢ orderPolytope (Fin n)] (s, ℓ 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds hc,
      .of_forall fun k ↦ ⟨mem_univ _, (ℓ' k).apply_mem_orderPolytope _⟩⟩
  -- The point at time `c k + s' k` is the point at time `s' k` of the flow through `ℓ' k (c k)`.
  refine (hcont.comp hmem).congr fun k ↦ ?_
  rw [Function.comp_apply, ← vadd_apply_zero, ← apply_eq_simplexFlow, vadd_apply, add_comm]

/-- The form of `SimplexFlowLine.tendsto_apply_add` for the curves in the simplex: if
`ℓ' k (c k) → ℓ 0` and `s' k → s`, then `(ℓ' k).curve (c k + s' k) → ℓ.curve s`. -/
theorem tendsto_curve_add {ι : Type*} {l : Filter ι} {ℓ' : ι → SimplexFlowLine n}
    {ℓ : SimplexFlowLine n} {c s' : ι → ℝ} {s : ℝ}
    (hc : Tendsto (fun k ↦ ℓ' k (c k)) l (𝓝 (ℓ 0))) (hs : Tendsto s' l (𝓝 s)) :
    Tendsto (fun k ↦ (ℓ' k).curve (c k + s' k)) l (𝓝 (ℓ.curve s)) :=
  tendsto_subtype_rng.2 (by simpa using tendsto_apply_add hc hs)

/-- **A family of flow lines at large times.** If the points at time `0` of flow lines `ℓ' i`
tend to that of a flow line `ℓ`, the lines eventually end at the end vertex of `ℓ`, and the times
`t i` tend to `∞`, then the points `ℓ' i (t i)` tend to the end vertex of `ℓ`. This is
`SimplexFlowLine.tendsto_atTop` for a family: a coordinate of `ℓ 0` below `1` stays below some
`a < 1` on the lines `ℓ' i`, and the flow is monotone in the initial value
(`strictMonoOn_simplexFlowCoord`). -/
theorem tendsto_apply_of_tendsto_atTop {ι : Type*} {l : Filter ι} {ℓ' : ι → SimplexFlowLine n}
    {ℓ : SimplexFlowLine n} {t : ι → ℝ} (h₀ : Tendsto (fun i ↦ ℓ' i 0) l (𝓝 (ℓ 0)))
    (he : ∀ᶠ i in l, (ℓ' i).endVertex = ℓ.endVertex) (ht : Tendsto t l atTop) :
    Tendsto (fun i ↦ ℓ' i (t i)) l (𝓝 (simplexVertex n ℓ.endVertex)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  rw [simplexVertex_apply]
  split_ifs with hk
  · exact tendsto_const_nhds.congr' (he.mono fun i hi ↦
      (((ℓ' i).apply_eq_one_iff_le_endVertex_add _ k).2 (by rwa [hi])).symm)
  have hy : ℓ 0 k < 1 := lt_of_le_of_ne (ℓ.apply_mem_Icc 0 k).2
    (mt (ℓ.apply_eq_one_iff_le_endVertex_add 0 k).1 hk)
  obtain ⟨a, hya, ha⟩ := exists_between hy
  have ha₀ : 0 ≤ a := (ℓ.apply_mem_Icc 0 k).1.trans hya.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_simplexFlowCoord_atTop ⟨ha₀, ha⟩).comp ht)
    (.of_forall fun i ↦ ((ℓ' i).apply_mem_Icc _ k).1)
    (((tendsto_order.1 (tendsto_pi_nhds.1 h₀ k)).2 a hya).mono fun i hi ↦ ?_)
  rw [(ℓ' i).apply_eq_simplexFlow, simplexFlow_apply]
  exact (strictMonoOn_simplexFlowCoord (t i)).monotoneOn ((ℓ' i).apply_mem_Icc 0 k)
    ⟨ha₀, ha.le⟩ hi.le

/-- **A family of flow lines at large negative times.** If the points at time `0` of flow lines
`ℓ' i` tend to that of a flow line `ℓ`, the lines eventually start at the start vertex of `ℓ`, and
the times `t i` tend to `-∞`, then the points `ℓ' i (t i)` tend to the start vertex of `ℓ`. This
is `SimplexFlowLine.tendsto_atBot` for a family. -/
theorem tendsto_apply_of_tendsto_atBot {ι : Type*} {l : Filter ι} {ℓ' : ι → SimplexFlowLine n}
    {ℓ : SimplexFlowLine n} {t : ι → ℝ} (h₀ : Tendsto (fun i ↦ ℓ' i 0) l (𝓝 (ℓ 0)))
    (hs : ∀ᶠ i in l, (ℓ' i).startVertex = ℓ.startVertex) (ht : Tendsto t l atBot) :
    Tendsto (fun i ↦ ℓ' i (t i)) l (𝓝 (simplexVertex n ℓ.startVertex)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  rw [simplexVertex_apply]
  split_ifs with hk
  · have hy : 0 < ℓ 0 k := (ℓ.apply_pos_iff_le_startVertex_add 0 k).2 hk
    obtain ⟨a, ha, hya⟩ := exists_between hy
    have ha₁ : a ≤ 1 := hya.le.trans (ℓ.apply_mem_Icc 0 k).2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_simplexFlowCoord_atBot ⟨ha, ha₁⟩).comp ht) tendsto_const_nhds
      (((tendsto_order.1 (tendsto_pi_nhds.1 h₀ k)).1 a hya).mono fun i hi ↦ ?_)
      (.of_forall fun i ↦ ((ℓ' i).apply_mem_Icc _ k).2)
    rw [(ℓ' i).apply_eq_simplexFlow, simplexFlow_apply]
    exact (strictMonoOn_simplexFlowCoord (t i)).monotoneOn ⟨ha.le, ha₁⟩
      ((ℓ' i).apply_mem_Icc 0 k) hi.le
  · refine tendsto_const_nhds.congr' (hs.mono fun i hi ↦ ?_)
    have h0 := ((ℓ' i).apply_mem_Icc (t i) k).1
    exact (le_antisymm (not_lt.1 (mt ((ℓ' i).apply_pos_iff_le_startVertex_add _ k).1
      (by rwa [hi]))) h0).symm

/-- A property of the points of the simplex near the end vertex of `ℓ` holds, for `s` large, at
the points at time `s` of the flow lines through all points of the simplex near `ℓ 0`. -/
theorem eventually_eventually_curveThrough_atTop (ℓ : SimplexFlowLine n)
    {p : orderPolytope (Fin n) → Prop} (hp : ∀ᶠ y in 𝓝 (simplexVertexPt n ℓ.endVertex), p y) :
    ∀ᶠ s in atTop, ∀ᶠ c in 𝓝[orderPolytope (Fin n)] (ℓ 0), p (curveThrough s c) := by
  obtain ⟨U, hUp, hU, hmem⟩ := eventually_nhds_iff.1 hp
  filter_upwards [ℓ.tendsto_curve_atTop.eventually (hU.mem_nhds hmem)] with s hs
  exact ((ℓ.tendsto_curveThrough s).eventually (hU.mem_nhds hs)).mono fun c hc ↦ hUp _ hc

/-- A property of the points of the simplex near the start vertex of `ℓ` holds, for `-s` large,
at the points at time `s` of the flow lines through all points of the simplex near `ℓ 0`. -/
theorem eventually_eventually_curveThrough_atBot (ℓ : SimplexFlowLine n)
    {p : orderPolytope (Fin n) → Prop} (hp : ∀ᶠ y in 𝓝 (simplexVertexPt n ℓ.startVertex), p y) :
    ∀ᶠ s in atBot, ∀ᶠ c in 𝓝[orderPolytope (Fin n)] (ℓ 0), p (curveThrough s c) := by
  obtain ⟨U, hUp, hU, hmem⟩ := eventually_nhds_iff.1 hp
  filter_upwards [ℓ.tendsto_curve_atBot.eventually (hU.mem_nhds hmem)] with s hs
  exact ((ℓ.tendsto_curveThrough s).eventually (hU.mem_nhds hs)).mono fun c hc ↦ hUp _ hc

/-- A flow line ends at a vertex no larger than the one it starts from. -/
theorem endVertex_le_startVertex (ℓ : SimplexFlowLine n) : ℓ.endVertex ≤ ℓ.startVertex := by
  rw [Fin.le_iff_val_le_val, val_endVertex ℓ 0, val_startVertex ℓ 0]
  exact card_filter_eq_one_le_card_filter_pos (ℓ 0)

@[simp]
theorem startVertex_vadd (a : ℝ) (ℓ : SimplexFlowLine n) :
    (a +ᵥ ℓ).startVertex = ℓ.startVertex :=
  Fin.ext <| by rw [val_startVertex _ 0, val_startVertex ℓ a, vadd_apply, zero_add]

@[simp]
theorem endVertex_vadd (a : ℝ) (ℓ : SimplexFlowLine n) :
    (a +ᵥ ℓ).endVertex = ℓ.endVertex :=
  Fin.ext <| by rw [val_endVertex _ 0, val_endVertex ℓ a, vadd_apply, zero_add]

/-- The two end vertices of a flow line agree exactly when a point of it, or equivalently each
point of it, is a vertex of the simplex. -/
theorem startVertex_eq_endVertex_iff_exists_simplexVertex_eq (ℓ : SimplexFlowLine n) (s : ℝ) :
    ℓ.startVertex = ℓ.endVertex ↔ ∃ i, simplexVertex n i = ℓ s := by
  rw [Fin.ext_iff, val_startVertex ℓ s, val_endVertex ℓ s, eq_comm]
  exact card_filter_eq_one_eq_card_filter_pos_iff (ℓ.apply_mem_orderPolytope s)

/-- The two end vertices of a flow line agree exactly when a point of it, or equivalently each
point of it, is the vertex `simplexVertex n ℓ.startVertex`. -/
theorem startVertex_eq_endVertex_iff_simplexVertex_eq (ℓ : SimplexFlowLine n) (s : ℝ) :
    ℓ.startVertex = ℓ.endVertex ↔ simplexVertex n ℓ.startVertex = ℓ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ (ℓ.startVertex_eq_endVertex_iff_exists_simplexVertex_eq s).2 ⟨_, h⟩⟩
  obtain ⟨i, hi⟩ := (ℓ.startVertex_eq_endVertex_iff_exists_simplexVertex_eq s).1 h
  have hie : i = ℓ.endVertex := Fin.ext <| by
    rw [val_endVertex ℓ s, ← hi, card_filter_simplexVertex_eq_one]
  rwa [h, ← hie]

/-- A flow line is constant exactly when its two end vertices agree. -/
theorem startVertex_eq_endVertex_iff_forall_apply_eq (ℓ : SimplexFlowLine n) :
    ℓ.startVertex = ℓ.endVertex ↔ ∀ s, ℓ s = ℓ 0 := by
  constructor
  · intro h s
    obtain ⟨i, hi⟩ := (ℓ.startVertex_eq_endVertex_iff_exists_simplexVertex_eq 0).1 h
    rw [ℓ.apply_eq_simplexFlow, ← hi, simplexFlow_simplexVertex]
  · intro h
    have hc : ⇑ℓ = fun _ ↦ ℓ 0 := funext h
    have hbot := ℓ.tendsto_atBot
    have htop := ℓ.tendsto_atTop
    rw [hc] at hbot htop
    exact simplexVertex_injective n
      ((tendsto_nhds_unique tendsto_const_nhds hbot).symm.trans
        (tendsto_nhds_unique tendsto_const_nhds htop))

/-- A constant flow line is the only flow line with its start and end vertices: a family of flow
lines with fixed vertices through a constant line does not move. -/
theorem eq_of_startVertex_eq_endVertex {ℓ₁ ℓ₂ : SimplexFlowLine n}
    (h : ℓ₁.startVertex = ℓ₁.endVertex) (hs : ℓ₂.startVertex = ℓ₁.startVertex)
    (he : ℓ₂.endVertex = ℓ₁.endVertex) : ℓ₂ = ℓ₁ := by
  have h₂ : ℓ₂.startVertex = ℓ₂.endVertex := hs.trans (h.trans he.symm)
  refine ext_apply_zero ?_
  rw [← (ℓ₁.startVertex_eq_endVertex_iff_simplexVertex_eq 0).1 h,
    ← (ℓ₂.startVertex_eq_endVertex_iff_simplexVertex_eq 0).1 h₂, hs]

/-! #### The ratios of a flow line -/

section Ratio

open Real

/-- Along a flow line, `tan (π y / 2)` of each coordinate `y` is multiplied by `exp (-π² s)` in
time `s`. For a coordinate equal to `1` both sides are `0`, as `tan (π / 2) = 0` in Mathlib. -/
theorem tan_pi_mul_apply_div_two (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) :
    tan (π * ℓ s k / 2) = exp (-π ^ 2 * s) * tan (π * ℓ 0 k / 2) := by
  rcases eq_or_ne (ℓ 0 k) 1 with h | h
  · rw [(ℓ.apply_eq_one_iff s k).2 h, h, mul_one, tan_pi_div_two, mul_zero]
  rw [ℓ.apply_eq_simplexFlow s, simplexFlow_apply, tan_pi_mul_simplexFlowCoord_div_two s h]

/-- The **ratio** of a flow line `ℓ` at the place `j` between the coordinates `j` and `j + 1`:
`tan (π x_j / 2) / tan (π x_{j+1} / 2)` at the point `x = ℓ 0`, and at any other point of the line
(`ratio_eq`). Where `x_{j+1} = 1` it is `0`, since `tan (π / 2) = 0` in Mathlib.

It lies in `[0, 1]` (`ratio_nonneg`, `ratio_le_one`), and it is positive exactly at the places
strictly between two coordinates that move along the line (`ratio_pos_iff`); at the other places,
in particular where a coordinate stops moving, it is `0`. So for a broken flow line, the cube
coordinate of a place is read as the ratio there of the level whose moving coordinates include
both coordinates of the place, and as `0` at a place where one level ends and the next starts. -/
noncomputable def ratio (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) : ℝ :=
  tan (π * ℓ 0 ⟨j, by omega⟩ / 2) / tan (π * ℓ 0 ⟨j + 1, by omega⟩ / 2)

theorem ratio_def (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) :
    ℓ.ratio j = tan (π * ℓ 0 ⟨j, by omega⟩ / 2) / tan (π * ℓ 0 ⟨j + 1, by omega⟩ / 2) :=
  (rfl)

/-- The ratio of a flow line is the same at each point of the line. -/
theorem ratio_eq (ℓ : SimplexFlowLine n) (s : ℝ) (j : Fin (n - 1)) :
    ℓ.ratio j = tan (π * ℓ s ⟨j, by omega⟩ / 2) / tan (π * ℓ s ⟨j + 1, by omega⟩ / 2) := by
  rw [ℓ.tan_pi_mul_apply_div_two s, ℓ.tan_pi_mul_apply_div_two s,
    mul_div_mul_left _ _ (exp_pos _).ne', ratio_def]

@[simp]
theorem ratio_vadd (a : ℝ) (ℓ : SimplexFlowLine n) : (a +ᵥ ℓ).ratio = ℓ.ratio :=
  funext fun j ↦ by rw [ratio_def, vadd_apply_zero, ← ratio_eq]

/-- A coordinate of a flow line that is not `1` has `π y / 2` in the interval on which `tan` is
strictly increasing. -/
theorem pi_mul_apply_div_two_mem_Ioo (ℓ : SimplexFlowLine n) {s : ℝ} {k : Fin n}
    (h1 : ℓ s k ≠ 1) : π * ℓ s k / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
  have hk := ℓ.apply_mem_Icc s k
  exact
    pi_mul_div_two_mem_Ioo_of_mem_Ioo ⟨neg_one_lt_zero.trans_le hk.1, lt_of_le_of_ne hk.2 h1⟩

/-- The ratios of a flow line lie in `[0, 1]`. -/
theorem ratio_mem_Icc (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) : ℓ.ratio j ∈ Icc (0 : ℝ) 1 := by
  have hle : ℓ 0 ⟨j, by omega⟩ ≤ ℓ 0 ⟨j + 1, by omega⟩ :=
    monotone_of_mem_orderPolytope (ℓ.apply_mem_orderPolytope 0) (Fin.mk_le_mk.2 (Nat.le_succ _))
  rw [ratio_def]
  rcases eq_or_ne (ℓ 0 ⟨j + 1, by omega⟩) 1 with h | h
  · rw [h, mul_one, tan_pi_div_two, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  have hA :=
    ℓ.pi_mul_apply_div_two_mem_Ioo (hle.trans_lt (lt_of_le_of_ne (ℓ.apply_mem_Icc 0 _).2 h)).ne
  have hB := ℓ.pi_mul_apply_div_two_mem_Ioo h
  have := (ℓ.apply_mem_Icc 0 ⟨j, by omega⟩).1
  have h0 : 0 ≤ tan (π * ℓ 0 ⟨j, by omega⟩ / 2) :=
    tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) hA.2.le
  have hAB := strictMonoOn_tan.monotoneOn hA hB (by gcongr)
  exact ⟨div_nonneg h0 (h0.trans hAB), div_le_one_of_le₀ hAB (h0.trans hAB)⟩

theorem ratio_nonneg (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) : 0 ≤ ℓ.ratio j :=
  (ℓ.ratio_mem_Icc j).1

theorem ratio_le_one (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) : ℓ.ratio j ≤ 1 :=
  (ℓ.ratio_mem_Icc j).2

/-- A coordinate that moves along a flow line has a positive `tan (π y / 2)`. -/
theorem tan_pi_mul_apply_div_two_pos (ℓ : SimplexFlowLine n) {s : ℝ} {k : Fin n}
    (h0 : 0 < ℓ s k) (h1 : ℓ s k ≠ 1) : 0 < tan (π * ℓ s k / 2) := by
  have := pi_pos
  exact tan_pos_of_pos_of_lt_pi_div_two (by positivity) (ℓ.pi_mul_apply_div_two_mem_Ioo h1).2

/-- The ratio of a flow line at the place `j` is positive exactly when both coordinates `j` and
`j + 1` move along the line, that is, when `n - ℓ.startVertex ≤ j` and
`j + 1 < n - ℓ.endVertex`. -/
theorem ratio_pos_iff (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) :
    0 < ℓ.ratio j ↔ n ≤ (ℓ.startVertex : ℕ) + j ∧ (j : ℕ) + 2 + ℓ.endVertex ≤ n := by
  have hj := ℓ.apply_pos_iff_le_startVertex_add 0 ⟨j, by omega⟩
  have hj' := ℓ.apply_eq_one_iff_le_endVertex_add 0 ⟨j + 1, by omega⟩
  simp only at hj hj'
  have hiff : n ≤ (ℓ.startVertex : ℕ) + j ∧ (j : ℕ) + 2 + ℓ.endVertex ≤ n ↔
      0 < ℓ 0 ⟨j, by omega⟩ ∧ ℓ 0 ⟨j + 1, by omega⟩ ≠ 1 := by
    rw [hj, ne_eq, hj']
    omega
  rw [hiff]
  refine ⟨fun h ↦ ⟨?_, fun h1 ↦ ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · refine lt_of_le_of_ne (ℓ.apply_mem_Icc 0 _).1 fun h0 ↦ ?_
    rw [ratio_def, ← h0, mul_zero, zero_div, tan_zero, zero_div] at h
    exact h.false
  · rw [ratio_def, h1, mul_one, tan_pi_div_two, div_zero] at h
    exact h.false
  · have hle : ℓ 0 ⟨j, by omega⟩ ≤ ℓ 0 ⟨j + 1, by omega⟩ :=
      monotone_of_mem_orderPolytope (ℓ.apply_mem_orderPolytope 0) (Fin.mk_le_mk.2 (Nat.le_succ _))
    rw [ratio_def]
    exact div_pos (ℓ.tan_pi_mul_apply_div_two_pos h0
      (lt_of_le_of_lt hle (lt_of_le_of_ne (ℓ.apply_mem_Icc 0 _).2 h1)).ne)
      (ℓ.tan_pi_mul_apply_div_two_pos (h0.trans_le hle) h1)

/-- Translation acts freely on the flow lines that are not constant. -/
theorem vadd_left_injective {ℓ : SimplexFlowLine n} (h : ℓ.startVertex ≠ ℓ.endVertex) :
    Function.Injective fun t : ℝ ↦ t +ᵥ ℓ := by
  intro t t' htt'
  -- some coordinate `k` moves, and `tan (π ℓ_k / 2)` is multiplied by `exp (-π² t)` in time `t`
  rw [Ne, ℓ.startVertex_eq_endVertex_iff_exists_simplexVertex_eq 0, exists_simplexVertex_eq_iff]
    at h
  push Not at h
  obtain ⟨k, hk0, hk1⟩ := h (ℓ.apply_mem_orderPolytope 0)
  have hpos := ℓ.tan_pi_mul_apply_div_two_pos
    (lt_of_le_of_ne (ℓ.apply_mem_Icc 0 k).1 (Ne.symm hk0))
    hk1
  have := congrArg (fun ℓ' : SimplexFlowLine n ↦ tan (π * ℓ' 0 k / 2)) htt'
  simp only [vadd_apply_zero] at this
  rw [ℓ.tan_pi_mul_apply_div_two t, ℓ.tan_pi_mul_apply_div_two t'] at this
  have hpi : π ^ 2 ≠ 0 := by positivity
  have := exp_injective (mul_right_cancel₀ hpos.ne' this)
  exact mul_left_cancel₀ (neg_ne_zero.2 hpi) this

/-- Two flow lines with the same end vertices, whose moving coordinates have their
`tan (π y / 2)` multiplied by `exp (-π² t)` from the first line to the second, differ by the
translation by `t`. -/
private theorem vadd_eq_of_tan_eq {ℓ₁ ℓ₂ : SimplexFlowLine n}
    (hs : ℓ₁.startVertex = ℓ₂.startVertex) (he : ℓ₁.endVertex = ℓ₂.endVertex) (t : ℝ)
    (h : ∀ k : Fin n, n ≤ ℓ₁.startVertex + k → ¬n ≤ ℓ₁.endVertex + k →
      exp (-π ^ 2 * t) * tan (π * ℓ₁ 0 k / 2) = tan (π * ℓ₂ 0 k / 2)) :
    t +ᵥ ℓ₁ = ℓ₂ := by
  refine ext_apply_zero (funext fun k ↦ ?_)
  rw [vadd_apply_zero]
  have hx₁ := ℓ₁.apply_mem_Icc t k
  have hx₂ := ℓ₂.apply_mem_Icc 0 k
  by_cases h1 : n ≤ ℓ₁.endVertex + k
  · rw [(ℓ₁.apply_eq_one_iff_le_endVertex_add t k).2 h1,
      (ℓ₂.apply_eq_one_iff_le_endVertex_add 0 k).2 (he ▸ h1)]
  by_cases h0 : n ≤ ℓ₁.startVertex + k
  · have hn₁ := mt (ℓ₁.apply_eq_one_iff_le_endVertex_add t k).1 h1
    have hn₂ := mt (ℓ₂.apply_eq_one_iff_le_endVertex_add 0 k).1 (he ▸ h1)
    have := pi_pos
    have := injOn_tan (ℓ₁.pi_mul_apply_div_two_mem_Ioo hn₁) (ℓ₂.pi_mul_apply_div_two_mem_Ioo hn₂)
      (by rw [tan_pi_mul_apply_div_two, h k h0 h1])
    field_simp at this
    linarith
  · rw [le_antisymm (not_lt.1 (mt (ℓ₁.apply_pos_iff_le_startVertex_add t k).1 h0)) hx₁.1,
      le_antisymm (not_lt.1 (mt (ℓ₂.apply_pos_iff_le_startVertex_add 0 k).1 (hs ▸ h0))) hx₂.1]

/-- Two flow lines differ by a translation exactly when they have the same end vertices and the
same ratios. -/
theorem exists_vadd_eq_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} :
    (∃ t : ℝ, t +ᵥ ℓ₁ = ℓ₂) ↔ ℓ₁.startVertex = ℓ₂.startVertex ∧
      ℓ₁.endVertex = ℓ₂.endVertex ∧ ℓ₁.ratio = ℓ₂.ratio := by
  refine ⟨fun ⟨t, h⟩ ↦ h ▸ by simp, fun ⟨hs, he, hr⟩ ↦ ?_⟩
  by_cases hc : ℓ₁.startVertex = ℓ₁.endVertex
  · -- a constant line has no moving coordinate
    exact ⟨0, vadd_eq_of_tan_eq hs he 0 fun k h0 h1 ↦ (h1 (hc ▸ h0)).elim⟩
  have hlt : (ℓ₁.endVertex : ℕ) < ℓ₁.startVertex :=
    lt_of_le_of_ne (Fin.le_iff_val_le_val.1 ℓ₁.endVertex_le_startVertex)
      (fun h ↦ hc (Fin.ext h.symm))
  have hn := ℓ₁.startVertex.isLt
  -- the first moving coordinate fixes the time `t`
  set a : ℕ := (ℓ₁.startVertex : ℕ)
  set b : ℕ := (ℓ₁.endVertex : ℕ)
  obtain ⟨T₁, hT₁def⟩ : ∃ T : Fin n → ℝ, ∀ k, T k = tan (π * ℓ₁ 0 k / 2) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨T₂, hT₂def⟩ : ∃ T : Fin n → ℝ, ∀ k, T k = tan (π * ℓ₂ 0 k / 2) := ⟨_, fun _ ↦ rfl⟩
  have hT₁ (k : Fin n) (h0 : n ≤ a + k) (h1 : ¬n ≤ b + k) : 0 < T₁ k :=
    hT₁def k ▸ ℓ₁.tan_pi_mul_apply_div_two_pos ((ℓ₁.apply_pos_iff_le_startVertex_add 0 k).2 h0)
      (mt (ℓ₁.apply_eq_one_iff_le_endVertex_add 0 k).1 h1)
  have hT₂ (k : Fin n) (h0 : n ≤ a + k) (h1 : ¬n ≤ b + k) : 0 < T₂ k :=
    hT₂def k ▸ ℓ₂.tan_pi_mul_apply_div_two_pos
      ((ℓ₂.apply_pos_iff_le_startVertex_add 0 k).2 (hs ▸ h0))
      (mt (ℓ₂.apply_eq_one_iff_le_endVertex_add 0 k).1 (he ▸ h1))
  have hk₀ : n - a < n := by omega
  set c := T₂ ⟨n - a, hk₀⟩ / T₁ ⟨n - a, hk₀⟩
  have hc : 0 < c := div_pos (hT₂ _ (by simp only; omega) (by simp only; omega))
    (hT₁ _ (by simp only; omega) (by simp only; omega))
  set t := -log c / π ^ 2
  have hexp : exp (-π ^ 2 * t) = c := by
    rw [show -π ^ 2 * t = log c by simp only [t]; field_simp, exp_log hc]
  refine ⟨t, vadd_eq_of_tan_eq hs he t fun k h0 h1 ↦ ?_⟩
  -- the ratios carry the equation from each moving coordinate to the next
  have key : ∀ m : ℕ, ∀ hm : n - a + m < n - b,
      exp (-π ^ 2 * t) * T₁ ⟨n - a + m, by omega⟩ = T₂ ⟨n - a + m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hexp]
      exact div_mul_cancel₀ _ (hT₁ _ (by simp only; omega) (by simp only; omega)).ne'
    | succ m ih =>
      intro hm
      have hr' := congrFun hr ⟨n - a + m, by omega⟩
      simp only [ratio_def, ← hT₁def, ← hT₂def] at hr'
      have h₁ := hT₁ ⟨n - a + m, by omega⟩ (by simp only; omega) (by simp only; omega)
      have h₁' := hT₁ ⟨n - a + m + 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      have h₂' := hT₂ ⟨n - a + m + 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      have ih' := ih (by omega)
      rw [div_eq_div_iff h₁'.ne' h₂'.ne', ← ih'] at hr'
      have : T₁ ⟨n - a + m, by omega⟩ * T₂ ⟨n - a + m + 1, by omega⟩ =
          T₁ ⟨n - a + m, by omega⟩ * (exp (-π ^ 2 * t) * T₁ ⟨n - a + m + 1, by omega⟩) := by
        linear_combination hr'
      exact (mul_left_cancel₀ h₁.ne' this).symm
  have hk : k = ⟨n - a + (k - (n - a)), by omega⟩ := Fin.ext (by simp only; omega)
  rw [hk, ← hT₁def, ← hT₂def]
  exact key _ (by omega)

/-- Two flow lines that are not constant, with the same end vertices and the same ratios, differ
by exactly one translation. -/
theorem existsUnique_vadd_eq {ℓ₁ ℓ₂ : SimplexFlowLine n} (h : ℓ₁.startVertex ≠ ℓ₁.endVertex)
    (hs : ℓ₁.startVertex = ℓ₂.startVertex) (he : ℓ₁.endVertex = ℓ₂.endVertex)
    (hr : ℓ₁.ratio = ℓ₂.ratio) : ∃! t : ℝ, t +ᵥ ℓ₁ = ℓ₂ := by
  obtain ⟨t, ht⟩ := exists_vadd_eq_iff.2 ⟨hs, he, hr⟩
  exact ⟨t, ht, fun t' ht' ↦ vadd_left_injective h (ht'.trans ht.symm)⟩

/-- For `b ≤ a`, given positive values `T k` at the coordinates `k` with `n - a ≤ k < n - b`,
increasing in `k`, some flow line runs from the vertex `a` to the vertex `b`, and its point `x` at
time `0` has `tan (π x_k / 2) = T k` at each of these coordinates. -/
theorem exists_startVertex_eq_endVertex_eq_tan_eq {a b : Fin (n + 1)} (hab : b ≤ a)
    (T : Fin n → ℝ) (hT : ∀ k : Fin n, n ≤ (a : ℕ) + k → ¬n ≤ (b : ℕ) + k → 0 < T k)
    (hmono : ∀ k k' : Fin n, k ≤ k' → n ≤ (a : ℕ) + k → ¬n ≤ (b : ℕ) + k' → T k ≤ T k') :
    ∃ ℓ : SimplexFlowLine n, ℓ.startVertex = a ∧ ℓ.endVertex = b ∧
      ∀ k : Fin n, n ≤ (a : ℕ) + k → ¬n ≤ (b : ℕ) + k → tan (π * ℓ 0 k / 2) = T k := by
  have := pi_pos
  have : (b : ℕ) ≤ a := Fin.le_iff_val_le_val.1 hab
  -- the point is `1` from `n - b` on, `(2 / π) arctan (T k)` from `n - a` to `n - b`, and `0`
  -- before `n - a`
  set x : Fin n → ℝ := fun k ↦
    if n ≤ b + k then 1 else if n ≤ a + k then 2 / π * arctan (T k) else 0
  have harc (k : Fin n) (h0 : n ≤ a + k) (h1 : ¬n ≤ b + k) :
      0 < 2 / π * arctan (T k) ∧ 2 / π * arctan (T k) < 1 :=
    ⟨mul_pos (by positivity) (arctan_pos.2 (hT k h0 h1)),
      (two_div_pi_mul_arctan_mem_Ioo _).2⟩
  have hxmov (k : Fin n) (h1 : ¬n ≤ b + k) (h0 : n ≤ a + k) :
      x k = 2 / π * arctan (T k) := by
    simp only [x, h1, h0, ↓reduceIte]
  have hI (k : Fin n) : 0 ≤ x k ∧ x k ≤ 1 := by
    simp only [x]
    split_ifs with h1 h0
    · norm_num
    · exact ⟨(harc k h0 h1).1.le, (harc k h0 h1).2.le⟩
    · norm_num
  have hx : x ∈ orderPolytope (Fin n) := by
    refine mem_orderPolytope.2 ⟨hI, fun k k' hkk' ↦ ?_⟩
    have : (k : ℕ) ≤ k' := hkk'
    by_cases h1' : n ≤ b + k'
    · simp only [x, h1', ↓reduceIte]
      exact (hI k).2
    by_cases h0 : n ≤ a + k
    · rw [hxmov k (by omega) h0, hxmov k' h1' (by omega)]
      exact mul_le_mul_of_nonneg_left (arctan_le_arctan_iff.2 (hmono k k' hkk' h0 h1'))
        (by positivity)
    · simp only [x, show ¬n ≤ b + k by omega, h0, ↓reduceIte]
      exact (hI k').1
  have hpos (k : Fin n) : 0 < x k ↔ n ≤ a + k := by
    simp only [x]
    split_ifs with h1 h0
    · simp only [zero_lt_one, true_iff]
      omega
    · simp only [(harc k h0 h1).1, h0]
    · simp [h0]
  have hone (k : Fin n) : x k = 1 ↔ n ≤ b + k := by
    simp only [x]
    split_ifs with h1 h0
    · simp [h1]
    · simp only [(harc k h0 h1).2.ne, h1]
    · simp [h1]
  have hv {i j : Fin (n + 1)} (h : ∀ k : Fin n, n ≤ i + k ↔ n ≤ j + k) : i = j :=
    simplexVertex_injective n (funext fun k ↦ by simp only [simplexVertex_apply, h])
  refine ⟨through x hx, hv fun k ↦ ?_, hv fun k ↦ ?_, fun k h0 h1 ↦ ?_⟩
  · rw [← (through x hx).apply_pos_iff_le_startVertex_add 0 k, through_apply_zero, hpos]
  · rw [← (through x hx).apply_eq_one_iff_le_endVertex_add 0 k, through_apply_zero, hone]
  · rw [through_apply_zero, hxmov k h1 h0, tan_pi_mul_two_div_pi_mul_arctan_div_two]

/-- For `b < a`, any ratios in `(0, 1]` at the places strictly between the coordinates that move
on a line from the vertex `a` to the vertex `b`, that is, at the places `j` with
`n - a ≤ j` and `j + 1 < n - b`, are the ratios there of a flow line from `a` to `b`. -/
theorem exists_startVertex_eq_endVertex_eq_ratio_eq {a b : Fin (n + 1)} (hab : b < a)
    (r : Fin (n - 1) → ℝ)
    (hr : ∀ j : Fin (n - 1), n ≤ (a : ℕ) + j → (j : ℕ) + 2 + b ≤ n → r j ∈ Set.Ioc 0 1) :
    ∃ ℓ : SimplexFlowLine n, ℓ.startVertex = a ∧ ℓ.endVertex = b ∧
      ∀ j : Fin (n - 1), n ≤ (a : ℕ) + j → (j : ℕ) + 2 + b ≤ n → ℓ.ratio j = r j := by
  -- the line has `tan (π x_k / 2) = ∏_{k ≤ i < n - b - 1} r_i` at its moving coordinates `k`;
  -- these values are positive and, as the factors are at most `1`, increasing in `k`
  set f : ℕ → ℝ := fun i ↦ if h : i < n - 1 then r ⟨i, h⟩ else 1
  have hf (k i : ℕ) (h0 : n ≤ a + k) (hi : i ∈ Finset.Ico k (n - b - 1)) :
      f i ∈ Set.Ioc 0 1 := by
    rw [Finset.mem_Ico] at hi
    simp only [f, show i < n - 1 by omega, ↓reduceDIte]
    exact hr _ (by simp only; omega) (by simp only; omega)
  set T : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.Ico k (n - b - 1), f i
  have hT (k : ℕ) (h0 : n ≤ a + k) : 0 < T k := prod_pos fun i hi ↦ (hf k i h0 hi).1
  have hTsucc (k : ℕ) (hk : k + 2 + b ≤ n) : T k = f k * T (k + 1) :=
    prod_eq_prod_Ico_succ_bot (by omega) f
  obtain ⟨ℓ, hs, he, htan⟩ := exists_startVertex_eq_endVertex_eq_tan_eq hab.le (fun k ↦ T k)
    (fun k h0 _ ↦ hT k h0) fun k k' hkk' h0 _ ↦
      prod_le_prod_of_subset_of_le_one₀ (Finset.Ico_subset_Ico_left hkk')
        (fun i hi ↦ (hf k i h0 hi).1.le) fun i hi _ ↦ (hf k i h0 hi).2
  -- the ratio at `j` is then the quotient of two consecutive products, that is `r j`
  refine ⟨ℓ, hs, he, fun j h0 h1 ↦ ?_⟩
  rw [ratio_def, htan _ (by simp only; omega) (by simp only; omega),
    htan _ (by simp only; omega) (by simp only; omega)]
  simp only
  rw [hTsucc j h1, mul_div_cancel_right₀ _ (hT (j + 1) (by omega)).ne']
  simp only [f, j.isLt, ↓reduceDIte]

end Ratio

/-! #### The coordinates along a flow line -/

section Coordinate

open MeasureTheory Real

/-- Each coordinate of a flow line solves `ẏ = -π sin (π y)`. -/
theorem hasDerivAt_apply (ℓ : SimplexFlowLine n) (j : Fin n) (s : ℝ) :
    HasDerivAt (fun s ↦ ℓ s j) (-π * sin (π * ℓ s j)) s := by
  simpa using hasDerivAt_pi.1 (ℓ.hasDerivAt s) j

/-- The derivative of a coordinate of a flow line. -/
theorem deriv_apply (ℓ : SimplexFlowLine n) (j : Fin n) (s : ℝ) :
    deriv (fun s ↦ ℓ s j) s = -π * sin (π * ℓ s j) :=
  (ℓ.hasDerivAt_apply j s).deriv

/-- The derivative of a coordinate of a flow line is nonpositive. -/
theorem deriv_apply_nonpos (ℓ : SimplexFlowLine n) (j : Fin n) (s : ℝ) :
    deriv (fun s ↦ ℓ s j) s ≤ 0 := by
  obtain ⟨hj₀, hj₁⟩ := ℓ.apply_mem_Icc s j
  rw [ℓ.deriv_apply, neg_mul, neg_nonpos]
  exact mul_nonneg pi_pos.le (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos])
    (by nlinarith [pi_pos]))

/-- Each coordinate of a flow line is antitone in time. -/
theorem antitone_apply (ℓ : SimplexFlowLine n) (j : Fin n) : Antitone fun s ↦ ℓ s j :=
  antitone_of_deriv_nonpos (by fun_prop) (ℓ.deriv_apply_nonpos j)

/-- The derivative of a coordinate of a flow line is continuous. -/
theorem continuous_deriv_apply (ℓ : SimplexFlowLine n) (j : Fin n) :
    Continuous fun s ↦ deriv (fun s ↦ ℓ s j) s := by
  simp only [ℓ.deriv_apply]
  fun_prop

/-- The derivative of a coordinate of a flow line is integrable on `ℝ`. -/
theorem integrable_deriv_apply (ℓ : SimplexFlowLine n) (j : Fin n) :
    Integrable fun s ↦ deriv (fun s ↦ ℓ s j) s :=
  integrable_deriv_of_nonpos (fun s ↦ (ℓ.hasDerivAt_apply j s).differentiableAt.hasDerivAt)
    (ℓ.deriv_apply_nonpos j) (tendsto_pi_nhds.1 ℓ.tendsto_atBot j)
    (tendsto_pi_nhds.1 ℓ.tendsto_atTop j)

/-- The total variation of a coordinate of a flow line is the change of that coordinate between
its start vertex and its end vertex. -/
theorem integral_abs_deriv_apply (ℓ : SimplexFlowLine n) (j : Fin n) :
    ∫ s, |deriv (fun s ↦ ℓ s j) s| =
      simplexVertex n ℓ.startVertex j - simplexVertex n ℓ.endVertex j := by
  simp only [abs_of_nonpos (ℓ.deriv_apply_nonpos j _), integral_neg]
  rw [integral_of_hasDerivAt_of_tendsto
    (fun s ↦ (ℓ.hasDerivAt_apply j s).differentiableAt.hasDerivAt)
    (ℓ.integrable_deriv_apply j) (tendsto_pi_nhds.1 ℓ.tendsto_atBot j)
    (tendsto_pi_nhds.1 ℓ.tendsto_atTop j), neg_sub]

/-- Along a chain of flow lines from the vertex `a` to the vertex `b`, each starting where the one
before ends, the changes of a function of the vertices from the start to the end of each line add
up to its change from `a` to `b`. -/
theorem sum_sub_vertex {G : Type*} [AddCommGroup G] (f : Fin (n + 1) → G) {k : ℕ}
    (ℓ : Fin (k + 1) → SimplexFlowLine n) {a b : Fin (n + 1)} (h₀ : (ℓ 0).startVertex = a)
    (hsucc : ∀ i : Fin k, (ℓ i.succ).startVertex = (ℓ i.castSucc).endVertex)
    (hlast : (ℓ (Fin.last k)).endVertex = b) :
    ∑ i, (f (ℓ i).startVertex - f (ℓ i).endVertex) = f a - f b := by
  induction k generalizing a with
  | zero => rw [Fin.sum_univ_one, h₀, ← hlast, Fin.last_zero]
  | succ k ih =>
    rw [Fin.sum_univ_succ, ih (fun i ↦ ℓ i.succ) rfl (fun i ↦ hsucc i.succ) hlast, h₀, hsucc 0,
      Fin.castSucc_zero]
    abel

/-- Along a chain of flow lines from the vertex `a` to the vertex `b`, each starting where the one
before ends, the total variations of a coordinate add up to its change from `a` to `b`. -/
theorem sum_integral_abs_deriv_apply {k : ℕ} (ℓ : Fin (k + 1) → SimplexFlowLine n)
    {a b : Fin (n + 1)} (h₀ : (ℓ 0).startVertex = a)
    (hsucc : ∀ i : Fin k, (ℓ i.succ).startVertex = (ℓ i.castSucc).endVertex)
    (hlast : (ℓ (Fin.last k)).endVertex = b) (j : Fin n) :
    ∑ i, ∫ s, |deriv (fun s ↦ ℓ i s j) s| = simplexVertex n a j - simplexVertex n b j := by
  simp only [integral_abs_deriv_apply]
  exact sum_sub_vertex (fun v ↦ simplexVertex n v j) ℓ h₀ hsucc hlast

/-- If a chain of flow lines starts at the vertex `n` and ends at the vertex `0`, each line starting
where the one before ends, the total variations of each coordinate add up to `1`. -/
theorem sum_integral_abs_deriv_apply_eq_one {k : ℕ} (ℓ : Fin (k + 1) → SimplexFlowLine n)
    (h₀ : (ℓ 0).startVertex = Fin.last n)
    (hsucc : ∀ i : Fin k, (ℓ i.succ).startVertex = (ℓ i.castSucc).endVertex)
    (hlast : (ℓ (Fin.last k)).endVertex = 0) (j : Fin n) :
    ∑ i, ∫ s, |deriv (fun s ↦ ℓ i s j) s| = 1 := by
  simp [sum_integral_abs_deriv_apply ℓ h₀ hsucc hlast, simplexVertex_last, simplexVertex_zero]

end Coordinate

/-! #### The moving coordinates of a flow line -/

section Moving

/-- The coordinates of a point of a flow line that lie strictly between `0` and `1`, which are
the coordinates that move along the line, number the difference of its start and end vertices. -/
theorem card_filter_apply_mem_Ioo (ℓ : SimplexFlowLine n) (s : ℝ) :
    #{k | ℓ s k ∈ Ioo (0 : ℝ) 1} = (ℓ.startVertex : ℕ) - ℓ.endVertex := by
  have h : #{k | 0 < ℓ s k} = #{k | ℓ s k ∈ Ioo (0 : ℝ) 1} + #{k | ℓ s k = 1} := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun k _ h h' ↦ h.2.ne h'), ← filter_or]
    refine congrArg card (filter_congr fun k _ ↦ ?_)
    rcases (ℓ.apply_mem_Icc s k).2.lt_or_eq with h | h
    · simp [h, h.ne]
    · simp [h]
  rw [val_startVertex ℓ s, val_endVertex ℓ s]
  omega

/-- If a chain of flow lines starts at the vertex `n` and ends at the vertex `0`, each line starting
where the one before ends, then the coordinates strictly between `0` and `1` of a point of each
line number `n` in all. -/
theorem sum_card_filter_apply_mem_Ioo {k : ℕ} (ℓ : Fin (k + 1) → SimplexFlowLine n)
    (h₀ : (ℓ 0).startVertex = Fin.last n)
    (hsucc : ∀ i : Fin k, (ℓ i.succ).startVertex = (ℓ i.castSucc).endVertex)
    (hlast : (ℓ (Fin.last k)).endVertex = 0) (s : Fin (k + 1) → ℝ) :
    ∑ i, #{j | ℓ i (s i) j ∈ Ioo (0 : ℝ) 1} = n := by
  have h := sum_sub_vertex (fun v ↦ ((v : ℕ) : ℤ)) ℓ h₀ hsucc hlast
  rw [Fin.val_last, Fin.val_zero, Nat.cast_zero, sub_zero] at h
  rw [← Int.natCast_inj, Nat.cast_sum, ← h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_filter_apply_mem_Ioo,
    Nat.cast_sub (Fin.le_iff_val_le_val.1 (ℓ i).endVertex_le_startVertex)]

/-- A point of a flow line takes at most as many distinct values strictly between `0` and `1` as
the difference of the start and end vertices of the line. -/
theorem card_image_filter_apply_mem_Ioo_le (ℓ : SimplexFlowLine n) (s : ℝ) :
    #(({k | ℓ s k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)).image (ℓ s)) ≤
      (ℓ.startVertex : ℕ) - ℓ.endVertex :=
  card_image_le.trans_eq (ℓ.card_filter_apply_mem_Ioo s)

/-- A point of a flow line takes as many distinct values strictly between `0` and `1` as the
difference of the start and end vertices of the line exactly when no two of its coordinates in
`(0, 1)` are equal. -/
theorem card_image_filter_apply_mem_Ioo_eq_iff (ℓ : SimplexFlowLine n) (s : ℝ) :
    #(({k | ℓ s k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)).image (ℓ s)) =
        (ℓ.startVertex : ℕ) - ℓ.endVertex ↔
      Set.InjOn (ℓ s) {k | ℓ s k ∈ Ioo (0 : ℝ) 1} := by
  rw [← ℓ.card_filter_apply_mem_Ioo s, card_image_iff, coe_filter]
  simp

/-- For `0 < n`, the flow line through the point of the simplex all of whose coordinates are
`1 / 2` runs from the vertex `n` to the vertex `0`, but each of its points takes a single value
strictly between `0` and `1`: the coordinates stay equal along the line. -/
theorem card_image_filter_through_half_apply_mem_Ioo (hn : 0 < n) (s : ℝ) :
    let ℓ := through (fun _ : Fin n ↦ (1 / 2 : ℝ)) (const_mem_orderPolytope (by norm_num))
    ℓ.startVertex = Fin.last n ∧ ℓ.endVertex = 0 ∧
      #(({k | ℓ s k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)).image (ℓ s)) = 1 := by
  intro ℓ
  have hs : ℓ.startVertex = Fin.last n := Fin.ext <| by
    simp [ℓ, val_startVertex _ 0]
  have he : ℓ.endVertex = 0 := Fin.ext <| by
    rw [val_endVertex _ 0]
    norm_num [ℓ]
  refine ⟨hs, he, ?_⟩
  have h := ℓ.card_filter_apply_mem_Ioo s
  rw [hs, he, Fin.val_last, Fin.val_zero, Nat.sub_zero] at h
  have hne : ({k | ℓ s k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)) = Finset.univ :=
    eq_univ_of_card _ (h.trans (Fintype.card_fin n).symm)
  rw [hne, card_eq_one]
  exact ⟨ℓ s ⟨0, hn⟩, eq_singleton_iff_unique_mem.2 ⟨mem_image_of_mem _ (Finset.mem_univ _),
    fun r hr ↦ by obtain ⟨k, -, rfl⟩ := mem_image.1 hr; simp [ℓ]⟩⟩

end Moving

end SimplexFlowLine

end FlowLine

end Floer

end SymplecticGeometry

end
