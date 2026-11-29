/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2
public import TauCeti.Analysis.Complex.Euclidean.Space
import SymplecticGeometry.Data.Sym.Card

/-!
# The chart variables of the equations of bad parameters

The right inverse `badParameterSolution` of the equations of bad parameters
(`GaussianDel/BadParameters.lean`) is rational in a point `z`, a direction `u` normalized by
`u k = 1`, a scalar `μ` on the unit circle and the coordinates `w (.inr e)` of the Hessian that
it keeps, those with `k ∉ e`. This file names the real coordinates of such data, in which the
solution is later written as a quotient of polynomials: the type `BadParameterChartVar k` has

* the real and imaginary parts of the `z j`, indexed by `σ ⊕ σ` as in
  `TauCeti.complexToRealEuclidean`;
* the real and imaginary parts of the `u j` with `j ≠ k`;
* one coordinate `t`, the parameter of a chart of the circle, in which `μ` is rational;
* the real and imaginary parts of the `w (.inr e)` with `k ∉ e`.

Since `j ↦ s(k, j)` is a bijection from `σ` onto the `e : Sym2 σ` with `k ∈ e`
(`Sym2.equivSubtypeMem`), there are `n.choose 2` kept Hessian coordinates, `n = card σ`
(`Sym2.card_subtype_notMem`), so the chart has `n ^ 2 + 3 n - 1` coordinates, one less than the
real dimension of `EuclideanSpace ℂ (σ ⊕ Sym2 σ)` (`card_badParameterChartVar`).

A point `x : BadParameterChartVar k → R`, for a commutative `ℂ`-algebra `R`, is read as complex
data by the linear forms `chartZ`, `chartZbar`, `chartU`, `chartUbar` and `chartW`
(`zⱼ = x(Re zⱼ) + i x(Im zⱼ)`, `z̄ⱼ = x(Re zⱼ) - i x(Im zⱼ)`, and so on), and `chartT` reads off
`t`. They commute with `ℂ`-algebra maps (`map_chartZ`, …), so that over
`R = MvPolynomial (BadParameterChartVar k) ℂ` at `x = X` they give polynomials whose values are
the readings of the point. At the complexification of a real point `x`, the readings of `z` and
`u` are the coordinates of `chartPointZ x` and `chartPointU x`, and those of `z̄` and `ū` are
their conjugates.

## Main definitions

* `SymplecticGeometry.BadParameterChartVar`: the real coordinates of a chart.
* `SymplecticGeometry.chartZ`, `chartZbar`, `chartU`, `chartUbar`, `chartT`, `chartW`: the
  readings of a point over a `ℂ`-algebra.
* `SymplecticGeometry.chartPointZ`, `SymplecticGeometry.chartPointU`: the vectors `z` and `u`
  of a real point.

## Main results

* `SymplecticGeometry.card_badParameterChartVar`: the chart has `n ^ 2 + 3 n - 1` coordinates.
* `SymplecticGeometry.chartZbar_ofReal`, `SymplecticGeometry.chartUbar_ofReal`: at a real point,
  the readings of `z̄` and `ū` are the conjugates of those of `z` and `u`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open ComplexConjugate

namespace SymplecticGeometry

variable {σ : Type*}

/-- The real coordinates of a chart of the equations of bad parameters at the index `k`: the
real and imaginary parts of the `z j` (`σ ⊕ σ`, as in `TauCeti.complexToRealEuclidean`), those
of the `u j` with `j ≠ k`, the circle parameter `t`, and the real and imaginary parts of the
kept Hessian coordinates `w (.inr e)`, `k ∉ e`. -/
@[expose] def BadParameterChartVar (k : σ) : Type _ :=
  (σ ⊕ σ) ⊕ ({j // j ≠ k} ⊕ {j // j ≠ k}) ⊕ Unit ⊕ ({e : Sym2 σ // k ∉ e} ⊕ {e : Sym2 σ // k ∉ e})

namespace BadParameterChartVar

variable {k : σ}

instance [Fintype σ] [DecidableEq σ] : Fintype (BadParameterChartVar k) :=
  inferInstanceAs (Fintype ((σ ⊕ σ) ⊕ ({j // j ≠ k} ⊕ {j // j ≠ k}) ⊕ Unit ⊕
    ({e : Sym2 σ // k ∉ e} ⊕ {e : Sym2 σ // k ∉ e})))

instance [DecidableEq σ] : DecidableEq (BadParameterChartVar k) :=
  -- Instance search does not find this summand inside the whole sum by itself.
  letI : DecidableEq ({e : Sym2 σ // k ∉ e} ⊕ {e : Sym2 σ // k ∉ e}) := inferInstance
  inferInstanceAs (DecidableEq ((σ ⊕ σ) ⊕ ({j // j ≠ k} ⊕ {j // j ≠ k}) ⊕ Unit ⊕
    ({e : Sym2 σ // k ∉ e} ⊕ {e : Sym2 σ // k ∉ e})))

/-- The coordinate `Re z j` of the chart. -/
def zRe (j : σ) : BadParameterChartVar k := .inl (.inl j)

/-- The coordinate `Im z j` of the chart. -/
def zIm (j : σ) : BadParameterChartVar k := .inl (.inr j)

/-- The coordinate `Re u j` of the chart, for `j ≠ k`. -/
def uRe (j : {j // j ≠ k}) : BadParameterChartVar k := .inr (.inl (.inl j))

/-- The coordinate `Im u j` of the chart, for `j ≠ k`. -/
def uIm (j : {j // j ≠ k}) : BadParameterChartVar k := .inr (.inl (.inr j))

/-- The circle parameter `t` of the chart. -/
def t : BadParameterChartVar k := .inr (.inr (.inl ()))

/-- The coordinate `Re w (.inr e)` of the chart, for `k ∉ e`. -/
def wRe (e : {e : Sym2 σ // k ∉ e}) : BadParameterChartVar k := .inr (.inr (.inr (.inl e)))

/-- The coordinate `Im w (.inr e)` of the chart, for `k ∉ e`. -/
def wIm (e : {e : Sym2 σ // k ∉ e}) : BadParameterChartVar k := .inr (.inr (.inr (.inr e)))

end BadParameterChartVar

/-- **The number of chart variables.** The chart at `k` has `n ^ 2 + 3 n - 1` real coordinates,
`n = card σ`, one less than the real dimension `2 (n + n (n + 1) / 2)` of
`EuclideanSpace ℂ (σ ⊕ Sym2 σ)`. -/
theorem card_badParameterChartVar [Fintype σ] [DecidableEq σ] (k : σ) :
    Fintype.card (BadParameterChartVar k) = Fintype.card σ ^ 2 + 3 * Fintype.card σ - 1 := by
  -- The chart type and its `Fintype` instance are by definition those of this sum.
  rw [show Fintype.card (BadParameterChartVar k) = Fintype.card ((σ ⊕ σ) ⊕
    ({j // j ≠ k} ⊕ {j // j ≠ k}) ⊕ Unit ⊕ ({e : Sym2 σ // k ∉ e} ⊕ {e : Sym2 σ // k ∉ e}))
    from rfl]
  simp only [Fintype.card_sum, Sym2.card_subtype_notMem k,
    Fintype.card_subtype_compl, Fintype.card_unique]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card σ = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨k⟩).ne'
  have h2 : (n + 1).choose 2 + (n + 1).choose 2 = (n + 1) * n := by
    rw [← two_mul, Nat.choose_two_right, Nat.add_sub_cancel,
      Nat.mul_div_cancel' ((Nat.even_mul_succ_self n).two_dvd.trans (by rw [mul_comm]))]
  have hsq : (n + 1) ^ 2 = (n + 1) * n + (n + 1) := by ring
  rw [hn, hsq, ← h2]
  omega

/-! ### The readings of a point -/

section Readings

open BadParameterChartVar

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {k : σ}

/-- The reading `zⱼ = x(Re zⱼ) + i x(Im zⱼ)` of a point `x` of the chart. -/
def chartZ (x : BadParameterChartVar k → R) (j : σ) : R :=
  x (zRe j) + Complex.I • x (zIm j)

/-- The reading `z̄ⱼ = x(Re zⱼ) - i x(Im zⱼ)` of a point `x` of the chart. -/
def chartZbar (x : BadParameterChartVar k → R) (j : σ) : R :=
  x (zRe j) - Complex.I • x (zIm j)

/-- The circle parameter `t` of a point `x` of the chart. -/
def chartT {α : Type*} (x : BadParameterChartVar k → α) : α :=
  x t

theorem chartZ_apply (x : BadParameterChartVar k → R) (j : σ) :
    chartZ x j = x (zRe j) + Complex.I • x (zIm j) := (rfl)

theorem chartZbar_apply (x : BadParameterChartVar k → R) (j : σ) :
    chartZbar x j = x (zRe j) - Complex.I • x (zIm j) := (rfl)

theorem chartT_def {α : Type*} (x : BadParameterChartVar k → α) : chartT x = x t := (rfl)

/-- A `ℂ`-algebra map commutes with `chartZ`. -/
theorem map_chartZ (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (j : σ) :
    f (chartZ x j) = chartZ (f ∘ x) j := by
  simp [chartZ_apply]

/-- A `ℂ`-algebra map commutes with `chartZbar`. -/
theorem map_chartZbar (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (j : σ) :
    f (chartZbar x j) = chartZbar (f ∘ x) j := by
  simp [chartZbar_apply]

/-- A map commutes with `chartT`. -/
theorem chartT_comp {α β : Type*} (f : α → β) (x : BadParameterChartVar k → α) :
    chartT (f ∘ x) = f (chartT x) := (rfl)

variable [DecidableEq σ]

/-- The reading of `uⱼ` of a point `x` of the chart: `1` for `j = k`, and
`x(Re uⱼ) + i x(Im uⱼ)` otherwise. -/
def chartU (x : BadParameterChartVar k → R) (j : σ) : R :=
  if h : j = k then 1 else x (uRe ⟨j, h⟩) + Complex.I • x (uIm ⟨j, h⟩)

/-- The reading of `ūⱼ` of a point `x` of the chart: `1` for `j = k`, and
`x(Re uⱼ) - i x(Im uⱼ)` otherwise. -/
def chartUbar (x : BadParameterChartVar k → R) (j : σ) : R :=
  if h : j = k then 1 else x (uRe ⟨j, h⟩) - Complex.I • x (uIm ⟨j, h⟩)

/-- The reading of the kept Hessian coordinates of a point `x` of the chart:
`x(Re wₑ) + i x(Im wₑ)` for `k ∉ e`, and `0` for `k ∈ e`. -/
def chartW (x : BadParameterChartVar k → R) (e : Sym2 σ) : R :=
  if h : k ∈ e then 0 else x (wRe ⟨e, h⟩) + Complex.I • x (wIm ⟨e, h⟩)

@[simp]
theorem chartU_self (x : BadParameterChartVar k → R) : chartU x k = 1 := by simp [chartU]

theorem chartU_of_ne (x : BadParameterChartVar k → R) {j : σ} (h : j ≠ k) :
    chartU x j = x (uRe ⟨j, h⟩) + Complex.I • x (uIm ⟨j, h⟩) := by simp [chartU, h]

@[simp]
theorem chartUbar_self (x : BadParameterChartVar k → R) : chartUbar x k = 1 := by simp [chartUbar]

theorem chartUbar_of_ne (x : BadParameterChartVar k → R) {j : σ} (h : j ≠ k) :
    chartUbar x j = x (uRe ⟨j, h⟩) - Complex.I • x (uIm ⟨j, h⟩) := by simp [chartUbar, h]

theorem chartW_of_mem (x : BadParameterChartVar k → R) {e : Sym2 σ} (h : k ∈ e) :
    chartW x e = 0 := by simp [chartW, h]

theorem chartW_of_notMem (x : BadParameterChartVar k → R) {e : Sym2 σ} (h : k ∉ e) :
    chartW x e = x (wRe ⟨e, h⟩) + Complex.I • x (wIm ⟨e, h⟩) := by simp [chartW, h]

/-- A `ℂ`-algebra map commutes with `chartU`. -/
theorem map_chartU (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (j : σ) :
    f (chartU x j) = chartU (f ∘ x) j := by
  by_cases h : j = k
  · subst h; simp
  · simp [chartU_of_ne _ h]

/-- A `ℂ`-algebra map commutes with `chartUbar`. -/
theorem map_chartUbar (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (j : σ) :
    f (chartUbar x j) = chartUbar (f ∘ x) j := by
  by_cases h : j = k
  · subst h; simp
  · simp [chartUbar_of_ne _ h]

/-- A `ℂ`-algebra map commutes with `chartW`. -/
theorem map_chartW (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (e : Sym2 σ) :
    f (chartW x e) = chartW (f ∘ x) e := by
  by_cases h : k ∈ e
  · simp [chartW_of_mem _ h]
  · simp [chartW_of_notMem _ h]

end Readings

/-! ### Real points -/

section RealPoint

open BadParameterChartVar

variable {k : σ}

/-- The point `z` of a real point `x` of the chart, with `zⱼ = x(Re zⱼ) + i x(Im zⱼ)`. -/
noncomputable def chartPointZ (x : BadParameterChartVar k → ℝ) : EuclideanSpace ℂ σ :=
  WithLp.toLp 2 (chartZ fun i ↦ (x i : ℂ))

theorem chartPointZ_apply (x : BadParameterChartVar k → ℝ) (j : σ) :
    chartPointZ x j = chartZ (fun i ↦ (x i : ℂ)) j := (rfl)

@[simp]
theorem re_chartPointZ (x : BadParameterChartVar k → ℝ) (j : σ) :
    (chartPointZ x j).re = x (zRe j) := by
  simp [chartPointZ_apply, chartZ_apply]

@[simp]
theorem im_chartPointZ (x : BadParameterChartVar k → ℝ) (j : σ) :
    (chartPointZ x j).im = x (zIm j) := by
  simp [chartPointZ_apply, chartZ_apply]

/-- The real coordinates of the point `z` of a real point `x` of the chart, split as by
`TauCeti.complexToRealEuclidean`, are the coordinates `x (zRe i)` and `x (zIm i)`. -/
theorem complexToRealEuclidean_chartPointZ [Fintype σ] (x : BadParameterChartVar k → ℝ) :
    TauCeti.complexToRealEuclidean σ (chartPointZ x) =
      WithLp.toLp 2 (Sum.elim (fun i ↦ x (zRe i)) (fun i ↦ x (zIm i))) := by
  ext (i | i) <;> simp [TauCeti.complexToRealEuclidean_apply]

/-- At the complexification of a real point `x`, the reading of `z̄ⱼ` is the conjugate of
`(chartPointZ x)ⱼ`. -/
theorem chartZbar_ofReal (x : BadParameterChartVar k → ℝ) (j : σ) :
    chartZbar (fun i ↦ (x i : ℂ)) j = conj (chartPointZ x j) := by
  simp [chartZbar_apply, chartPointZ_apply, chartZ_apply, sub_eq_add_neg]

variable [DecidableEq σ]

/-- The direction `u` of a real point `x` of the chart, with `u k = 1` and
`uⱼ = x(Re uⱼ) + i x(Im uⱼ)` for `j ≠ k`. -/
noncomputable def chartPointU (x : BadParameterChartVar k → ℝ) : EuclideanSpace ℂ σ :=
  WithLp.toLp 2 (chartU fun i ↦ (x i : ℂ))

theorem chartPointU_apply (x : BadParameterChartVar k → ℝ) (j : σ) :
    chartPointU x j = chartU (fun i ↦ (x i : ℂ)) j := (rfl)

@[simp]
theorem chartPointU_self (x : BadParameterChartVar k → ℝ) : chartPointU x k = 1 := by
  rw [chartPointU_apply, chartU_self]

theorem chartPointU_of_ne (x : BadParameterChartVar k → ℝ) {j : σ} (h : j ≠ k) :
    chartPointU x j = x (uRe ⟨j, h⟩) + x (uIm ⟨j, h⟩) * Complex.I := by
  rw [chartPointU_apply, chartU_of_ne _ h, smul_eq_mul, mul_comm]

/-- At the complexification of a real point `x`, the reading of `ūⱼ` is the conjugate of
`(chartPointU x)ⱼ`. -/
theorem chartUbar_ofReal (x : BadParameterChartVar k → ℝ) (j : σ) :
    chartUbar (fun i ↦ (x i : ℂ)) j = conj (chartPointU x j) := by
  by_cases h : j = k
  · subst h; simp
  · simp [chartUbar_of_ne _ h, chartPointU_of_ne _ h, sub_eq_add_neg, mul_comm]

end RealPoint

end SymplecticGeometry

end
