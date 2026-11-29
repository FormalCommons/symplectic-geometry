/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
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
data by the affine forms `readZ`, `readZbar`, `readU`, `readUbar` and `readW`
(`zⱼ = x(Re zⱼ) + i x(Im zⱼ)`, `z̄ⱼ = x(Re zⱼ) - i x(Im zⱼ)`, and so on; `readU` and
`readUbar` are `1` at `k`), and `readT` reads off `t`. They commute with `ℂ`-algebra maps
(`map_readZ`, …), so that over `R = MvPolynomial (BadParameterChartVar k) ℂ` at `x = X` they
give polynomials of degree at most one whose values are the readings of the point. At the
complexification of a real point `x`, the readings of `z` and `u` are the coordinates of
`pointZ x` and `pointU x`, and those of `z̄` and `ū` are their conjugates. The vector `pointZ x`
is the inverse of the real/complex splitting `TauCeti.complexToRealEuclideanIsometry σ` at the
`z` block of `x`.

## Main definitions

* `SymplecticGeometry.BadParameterChartVar`: the real coordinates of a chart.
* `SymplecticGeometry.BadParameterChartVar.readZ`, `readZbar`, `readU`, `readUbar`, `readT`,
  `readW`: the readings of a point over a `ℂ`-algebra.
* `SymplecticGeometry.BadParameterChartVar.pointZ`, `pointU`: the vectors `z` and `u` of a real
  point.
* `SymplecticGeometry.BadParameterChartVar.mkPoint`: the real point with given `z`, `u`, `t` and
  kept Hessian coordinates.

## Main results

* `SymplecticGeometry.card_badParameterChartVar`: the chart has `n ^ 2 + 3 n - 1` coordinates.
* `SymplecticGeometry.BadParameterChartVar.readZbar_ofReal`,
  `SymplecticGeometry.BadParameterChartVar.readUbar_ofReal`: at a real point, the readings of
  `z̄` and `ū` are the conjugates of those of `z` and `u`.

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
  -- The kept Hessian coordinates are as many as the pairs of `{j // j ≠ k}`.
  have hkept : Fintype.card {e : Sym2 σ // k ∉ e} = Fintype.card (Sym2 {j // j ≠ k}) := by
    rw [Sym2.card_subtype_notMem, Sym2.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨k⟩)]
  have h₁ := Fintype.card_sum_sym2_subtype_ne_add_one k
  have h₂ := Fintype.two_mul_card_sum_sym2 σ
  simp only [Fintype.card_sum, Fintype.card_unique, hkept] at h₁ h₂ ⊢
  generalize Fintype.card σ ^ 2 = m at *
  omega

/-! ### The readings of a point -/

namespace BadParameterChartVar

section Readings

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {k : σ}

/-- The reading `zⱼ = x(Re zⱼ) + i x(Im zⱼ)` of a point `x` of the chart. -/
def readZ (x : BadParameterChartVar k → R) (j : σ) : R :=
  x (zRe j) + Complex.I • x (zIm j)

/-- The reading `z̄ⱼ = x(Re zⱼ) - i x(Im zⱼ)` of a point `x` of the chart. -/
def readZbar (x : BadParameterChartVar k → R) (j : σ) : R :=
  x (zRe j) - Complex.I • x (zIm j)

/-- The circle parameter `t` of a point `x` of the chart. -/
def readT {α : Type*} (x : BadParameterChartVar k → α) : α :=
  x t

theorem readZ_apply (x : BadParameterChartVar k → R) (j : σ) :
    readZ x j = x (zRe j) + Complex.I • x (zIm j) := (rfl)

theorem readZbar_apply (x : BadParameterChartVar k → R) (j : σ) :
    readZbar x j = x (zRe j) - Complex.I • x (zIm j) := (rfl)

theorem readT_def {α : Type*} (x : BadParameterChartVar k → α) : readT x = x t := (rfl)

/-- A `ℂ`-algebra map commutes with `readZ`. -/
theorem map_readZ (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (j : σ) :
    f (readZ x j) = readZ (f ∘ x) j := by
  simp [readZ_apply]

/-- A `ℂ`-algebra map commutes with `readZbar`. -/
theorem map_readZbar (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (j : σ) :
    f (readZbar x j) = readZbar (f ∘ x) j := by
  simp [readZbar_apply]

/-- A map commutes with `readT`. -/
theorem readT_comp {α β : Type*} (f : α → β) (x : BadParameterChartVar k → α) :
    readT (f ∘ x) = f (readT x) := (rfl)

variable [DecidableEq σ]

/-- The reading of `uⱼ` of a point `x` of the chart: `1` for `j = k`, and
`x(Re uⱼ) + i x(Im uⱼ)` otherwise. -/
def readU (x : BadParameterChartVar k → R) (j : σ) : R :=
  if h : j = k then 1 else x (uRe ⟨j, h⟩) + Complex.I • x (uIm ⟨j, h⟩)

/-- The reading of `ūⱼ` of a point `x` of the chart: `1` for `j = k`, and
`x(Re uⱼ) - i x(Im uⱼ)` otherwise. -/
def readUbar (x : BadParameterChartVar k → R) (j : σ) : R :=
  if h : j = k then 1 else x (uRe ⟨j, h⟩) - Complex.I • x (uIm ⟨j, h⟩)

/-- The reading of the kept Hessian coordinates of a point `x` of the chart:
`x(Re wₑ) + i x(Im wₑ)` for `k ∉ e`, and `0` for `k ∈ e`. -/
def readW (x : BadParameterChartVar k → R) (e : Sym2 σ) : R :=
  if h : k ∈ e then 0 else x (wRe ⟨e, h⟩) + Complex.I • x (wIm ⟨e, h⟩)

@[simp]
theorem readU_self (x : BadParameterChartVar k → R) : readU x k = 1 := by simp [readU]

theorem readU_of_ne (x : BadParameterChartVar k → R) {j : σ} (h : j ≠ k) :
    readU x j = x (uRe ⟨j, h⟩) + Complex.I • x (uIm ⟨j, h⟩) := by simp [readU, h]

@[simp]
theorem readUbar_self (x : BadParameterChartVar k → R) : readUbar x k = 1 := by simp [readUbar]

theorem readUbar_of_ne (x : BadParameterChartVar k → R) {j : σ} (h : j ≠ k) :
    readUbar x j = x (uRe ⟨j, h⟩) - Complex.I • x (uIm ⟨j, h⟩) := by simp [readUbar, h]

theorem readW_of_mem (x : BadParameterChartVar k → R) {e : Sym2 σ} (h : k ∈ e) :
    readW x e = 0 := by simp [readW, h]

theorem readW_of_notMem (x : BadParameterChartVar k → R) {e : Sym2 σ} (h : k ∉ e) :
    readW x e = x (wRe ⟨e, h⟩) + Complex.I • x (wIm ⟨e, h⟩) := by simp [readW, h]

/-- A `ℂ`-algebra map commutes with `readU`. -/
theorem map_readU (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (j : σ) :
    f (readU x j) = readU (f ∘ x) j := by
  by_cases h : j = k
  · subst h; simp
  · simp [readU_of_ne _ h]

/-- A `ℂ`-algebra map commutes with `readUbar`. -/
theorem map_readUbar (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (j : σ) :
    f (readUbar x j) = readUbar (f ∘ x) j := by
  by_cases h : j = k
  · subst h; simp
  · simp [readUbar_of_ne _ h]

/-- A `ℂ`-algebra map commutes with `readW`. -/
theorem map_readW (f : R →ₐ[ℂ] S) (x : BadParameterChartVar k → R) (e : Sym2 σ) :
    f (readW x e) = readW (f ∘ x) e := by
  by_cases h : k ∈ e
  · simp [readW_of_mem _ h]
  · simp [readW_of_notMem _ h]

end Readings

/-! ### Real points -/

section RealPoint

variable {k : σ}

/-- The point `z` of a real point `x` of the chart: the complex vector whose real and imaginary
parts are the coordinates `x (zRe j)` and `x (zIm j)`, that is, the inverse of
`TauCeti.complexToRealEuclideanIsometry σ` at the `z` block of `x`. -/
noncomputable def pointZ [Fintype σ] (x : BadParameterChartVar k → ℝ) : EuclideanSpace ℂ σ :=
  (TauCeti.complexToRealEuclideanIsometry σ).symm
    (WithLp.toLp 2 fun s ↦ x (Sum.elim zRe zIm s))

theorem pointZ_def [Fintype σ] (x : BadParameterChartVar k → ℝ) :
    pointZ x = (TauCeti.complexToRealEuclideanIsometry σ).symm
      (WithLp.toLp 2 fun s ↦ x (Sum.elim zRe zIm s)) := (rfl)

@[simp]
theorem re_pointZ [Fintype σ] (x : BadParameterChartVar k → ℝ) (j : σ) :
    (pointZ x j).re = x (zRe j) := by
  simp [pointZ_def]

@[simp]
theorem im_pointZ [Fintype σ] (x : BadParameterChartVar k → ℝ) (j : σ) :
    (pointZ x j).im = x (zIm j) := by
  simp [pointZ_def]

/-- The coordinates of `pointZ x` are the readings of `z` at the complexification of `x`. -/
theorem pointZ_apply [Fintype σ] (x : BadParameterChartVar k → ℝ) (j : σ) :
    pointZ x j = readZ (fun i ↦ (x i : ℂ)) j := by
  apply Complex.ext <;> simp [readZ_apply]

/-- At the complexification of a real point `x`, the reading of `z̄ⱼ` is the conjugate of
`(pointZ x)ⱼ`. -/
theorem readZbar_ofReal [Fintype σ] (x : BadParameterChartVar k → ℝ) (j : σ) :
    readZbar (fun i ↦ (x i : ℂ)) j = conj (pointZ x j) := by
  apply Complex.ext <;> simp [readZbar_apply]

/-- The real point of the chart with the given `z`, `u`, circle parameter `τ` and Hessian
coordinates `w`: its coordinates are the real and imaginary parts of the `z j`, of the `u j` with
`j ≠ k` and of the `w e` with `k ∉ e`, and `τ`. -/
noncomputable def mkPoint (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ) :
    BadParameterChartVar k → ℝ
  | .inl (.inl j) => (z j).re
  | .inl (.inr j) => (z j).im
  | .inr (.inl (.inl j)) => (u j).re
  | .inr (.inl (.inr j)) => (u j).im
  | .inr (.inr (.inl _)) => τ
  | .inr (.inr (.inr (.inl e))) => (w e).re
  | .inr (.inr (.inr (.inr e))) => (w e).im

@[simp]
theorem mkPoint_t (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ) :
    mkPoint (k := k) z u τ w t = τ := (rfl)

@[simp]
theorem mkPoint_zRe (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ) (j : σ) :
    mkPoint (k := k) z u τ w (zRe j) = (z j).re := (rfl)

@[simp]
theorem mkPoint_zIm (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ) (j : σ) :
    mkPoint (k := k) z u τ w (zIm j) = (z j).im := (rfl)

@[simp]
theorem mkPoint_uRe (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ) (j : {j // j ≠ k}) :
    mkPoint z u τ w (uRe j) = (u j).re := (rfl)

@[simp]
theorem mkPoint_uIm (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ) (j : {j // j ≠ k}) :
    mkPoint z u τ w (uIm j) = (u j).im := (rfl)

@[simp]
theorem mkPoint_wRe (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ)
    (e : {e : Sym2 σ // k ∉ e}) : mkPoint z u τ w (wRe e) = (w e).re := (rfl)

@[simp]
theorem mkPoint_wIm (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ)
    (e : {e : Sym2 σ // k ∉ e}) : mkPoint z u τ w (wIm e) = (w e).im := (rfl)

@[simp]
theorem pointZ_mkPoint [Fintype σ] (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ) :
    pointZ (mkPoint (k := k) z u τ w) = z := by
  ext j
  apply Complex.ext
  · rw [re_pointZ, mkPoint_zRe]
  · rw [im_pointZ, mkPoint_zIm]

variable [DecidableEq σ]

/-- The direction `u` of a real point `x` of the chart, with `u k = 1` and
`uⱼ = x(Re uⱼ) + i x(Im uⱼ)` for `j ≠ k`. -/
noncomputable def pointU (x : BadParameterChartVar k → ℝ) : EuclideanSpace ℂ σ :=
  WithLp.toLp 2 (readU fun i ↦ (x i : ℂ))

theorem pointU_apply (x : BadParameterChartVar k → ℝ) (j : σ) :
    pointU x j = readU (fun i ↦ (x i : ℂ)) j := (rfl)

@[simp]
theorem pointU_self (x : BadParameterChartVar k → ℝ) : pointU x k = 1 := by
  rw [pointU_apply, readU_self]

theorem pointU_of_ne (x : BadParameterChartVar k → ℝ) {j : σ} (h : j ≠ k) :
    pointU x j = x (uRe ⟨j, h⟩) + x (uIm ⟨j, h⟩) * Complex.I := by
  rw [pointU_apply, readU_of_ne _ h, smul_eq_mul, mul_comm]

@[simp]
theorem re_pointU_of_ne (x : BadParameterChartVar k → ℝ) {j : σ} (h : j ≠ k) :
    (pointU x j).re = x (uRe ⟨j, h⟩) := by
  simp [pointU_of_ne _ h]

@[simp]
theorem im_pointU_of_ne (x : BadParameterChartVar k → ℝ) {j : σ} (h : j ≠ k) :
    (pointU x j).im = x (uIm ⟨j, h⟩) := by
  simp [pointU_of_ne _ h]

/-- At the complexification of a real point `x`, the reading of `ūⱼ` is the conjugate of
`(pointU x)ⱼ`. -/
theorem readUbar_ofReal (x : BadParameterChartVar k → ℝ) (j : σ) :
    readUbar (fun i ↦ (x i : ℂ)) j = conj (pointU x j) := by
  by_cases h : j = k
  · subst h; simp
  · simp [readUbar_of_ne _ h, pointU_of_ne _ h, sub_eq_add_neg, mul_comm]

/-- If `u k = 1`, the direction of `mkPoint z u τ w` is `u`. -/
theorem pointU_mkPoint {u : EuclideanSpace ℂ σ} (hu : u k = 1) (z : EuclideanSpace ℂ σ) (τ : ℝ)
    (w : Sym2 σ → ℂ) : pointU (mkPoint (k := k) z u τ w) = u := by
  ext j
  by_cases h : j = k
  · subst h; rw [pointU_self, hu]
  · rw [pointU_of_ne _ h, mkPoint_uRe, mkPoint_uIm]
    exact Complex.re_add_im (u j)

/-- At the complexification of `mkPoint z u τ w`, the reading of a kept Hessian coordinate `e`,
`k ∉ e`, is `w e`. -/
theorem readW_mkPoint (z u : EuclideanSpace ℂ σ) (τ : ℝ) (w : Sym2 σ → ℂ) {e : Sym2 σ}
    (he : k ∉ e) : readW (fun i ↦ (mkPoint (k := k) z u τ w i : ℂ)) e = w e := by
  rw [readW_of_notMem _ he, mkPoint_wRe, mkPoint_wIm, smul_eq_mul, mul_comm]
  exact Complex.re_add_im (w e)

end RealPoint

end BadParameterChartVar

end SymplecticGeometry

end
