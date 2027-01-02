/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Sobolev.Mollification.Interior

/-!
# Iterated derivatives of the mollification of a weakly differentiable map

Tau Ceti's `TauCeti.HasWeakFDerivOn.fderiv_normed_convolution` says that, at a point `x` whose
closed ball of radius `ρ.rOut` lies in `Ω`, the derivative of the mollification `ρ ⋆ u` is the
mollification of a weak derivative of `u` on `Ω`. This file iterates it.

Let `J j : E → E [×j]→L[ℝ] F` be a family in which, for each `j < k`, the field `J (j + 1)`,
curried in its first variable by `continuousMultilinearCurryLeftEquiv`, is a weak derivative of
`J j` on `Ω`. Then for `j ≤ k` the `j`-th derivative of the mollification of
`u = continuousMultilinearCurryFin0 ℝ E F ∘ J 0` at such a point `x` is the mollification of `J j`
(`TauCeti.iteratedFDeriv_normed_convolution_of_hasWeakFDerivOn`).

`TauCeti.iteratedFDeriv_normed_convolution_of_hasWeakFDerivOn_fin` states the same for a finite
jet `J : E → ∀ j : Fin (k + 1), E [×j]→L[ℝ] F`.

The proof is an induction on `j`. It adapts Tau Ceti's
`TauCeti.Wkp.iteratedGradientChain_smoothField_value`, the same induction for the iterated weak
gradients of a real-valued element of `TauCeti.Wkp`, to iterated Fréchet derivatives of a
vector-valued map, as in Tau Ceti's `ContDiffBump.iteratedFDeriv_normed_convolution` for smooth
maps. The set of points whose closed ball of radius `ρ.rOut` lies in `Ω` is open
(`Metric.isOpen_setOf_closedBall_subset`), so the identity at order `j` holds near `x`, and its
derivative at `x` is given by the first-order result; a linear isometry equivalence, here the
currying, commutes with the mollification (`LinearIsometryEquiv.convolution_lsmul_comp`).

## Main results

* `TauCeti.iteratedFDeriv_normed_convolution_of_hasWeakFDerivOn`: the iterated derivatives of
  the mollification of a map with iterated weak derivatives are the mollified weak derivatives.
* `TauCeti.iteratedFDeriv_normed_convolution_of_hasWeakFDerivOn_fin`: the same for a finite jet.
* `LinearIsometryEquiv.convolution_lsmul_comp`: a linear isometry equivalence commutes with the
  convolution by a scalar kernel.
* `Metric.isOpen_setOf_closedBall_subset`: the points whose closed ball of radius `r` lies in an
  open set form an open set.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §5.3.1.
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped Convolution

namespace LinearIsometryEquiv

variable {G F F' : Type*} [MeasurableSpace G] [AddGroup G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- A linear isometry equivalence commutes with the convolution of a scalar kernel and a
vector-valued map. No integrability is needed: where the convolution integral does not exist,
both sides are zero. -/
theorem convolution_lsmul_comp (L : F ≃ₗᵢ[ℝ] F') (f : G → ℝ) (g : G → F) (μ : Measure G)
    (x : G) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y ↦ L (g y)) x =
      L ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x) := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, ← map_smul]
  exact L.toContinuousLinearEquiv.integral_comp_comm _

end LinearIsometryEquiv

namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For an open set `Ω` in a proper normed space, the points whose closed ball of radius `r`
lies in `Ω` form an open set. -/
theorem isOpen_setOf_closedBall_subset [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω) (r : ℝ) :
    IsOpen {x | closedBall x r ⊆ Ω} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_closedBall x r).exists_thickening_subset_open hΩ hx
  filter_upwards [ball_mem_nhds x hδ] with y hy
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  refine (closedBall_subset_ball' ?_).trans ((thickening_closedBall hδ hr x).symm ▸ hδΩ)
  rw [add_comm]
  exact add_lt_add_left (mem_ball.1 hy) r

end Metric

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- **Iterated derivatives of a mollification.** Let `J j : E → E [×j]→L[ℝ] F` be a family of
fields such that, for every `j < k`, the field `J (j + 1)`, read as a map into
`E →L[ℝ] E [×j]→L[ℝ] F` through `continuousMultilinearCurryLeftEquiv`, is a weak derivative of
`J j` on `Ω`. Let `u` be `J 0` read as a map into `F`. Then for every `j ≤ k` and every normalized
bump `ρ`, the `j`-th derivative of the mollification `ρ ⋆ u` at a point `x` whose closed ball of
radius `ρ.rOut` lies in `Ω` is the mollification of `J j` at `x`. -/
theorem iteratedFDeriv_normed_convolution_of_hasWeakFDerivOn {k : ℕ}
    (J : (j : ℕ) → E → E [×j]→L[ℝ] F)
    (hJ : ∀ j < k, HasWeakFDerivOn μ Ω (J j)
      fun y ↦ continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F (J (j + 1) y))
    (ρ : ContDiffBump (0 : E)) {j : ℕ} (hj : j ≤ k) {x : E}
    (hx : closedBall x ρ.rOut ⊆ Ω) :
    iteratedFDeriv ℝ j
        (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          fun y ↦ continuousMultilinearCurryFin0 ℝ E F (J 0 y)) x =
      (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] J j) x := by
  induction j generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← LinearIsometryEquiv.convolution_lsmul_comp]
    simp
  | succ j ih =>
    -- Near `x`, the `j`-th derivative of `ρ ⋆ u` is `ρ ⋆ J j`.
    have hnhds : iteratedFDeriv ℝ j
        (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          fun y ↦ continuousMultilinearCurryFin0 ℝ E F (J 0 y)) =ᶠ[nhds x]
        ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] J j :=
      Filter.eventually_of_mem
        ((Metric.isOpen_setOf_closedBall_subset Ω.isOpen ρ.rOut).mem_nhds hx)
        fun y hy ↦ ih (Nat.le_of_succ_le hj) hy
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hnhds.fderiv_eq,
      (hJ j hj).fderiv_normed_convolution ρ hx, LinearIsometryEquiv.symm_apply_eq,
      LinearIsometryEquiv.convolution_lsmul_comp]
/-- **Iterated derivatives of a mollification**, for a finite jet. Let
`J : E → ∀ j : Fin (k + 1), E [×j]→L[ℝ] F` be such that, for every `j < k`, the component
`j + 1`, read as a map into `E →L[ℝ] E [×j]→L[ℝ] F` through
`continuousMultilinearCurryLeftEquiv`, is a weak derivative of the component `j` on `Ω`. Then for
every `j ≤ k`, the `j`-th derivative of the mollification of the component `0`, read as a map
into `F`, at a point `x` whose closed ball of radius `ρ.rOut` lies in `Ω`, is the mollification
of the component `j` at `x`. -/
theorem iteratedFDeriv_normed_convolution_of_hasWeakFDerivOn_fin {k : ℕ}
    (J : E → ∀ j : Fin (k + 1), E [×j]→L[ℝ] F)
    (hJ : ∀ j : Fin k, HasWeakFDerivOn μ Ω (fun y ↦ J y j.castSucc)
      fun y ↦ continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F (J y j.succ))
    (ρ : ContDiffBump (0 : E)) (j : Fin (k + 1)) {x : E} (hx : closedBall x ρ.rOut ⊆ Ω) :
    iteratedFDeriv ℝ j
        (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          fun y ↦ continuousMultilinearCurryFin0 ℝ E F (J y 0)) x =
      (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y ↦ J y j) x := by
  -- Extend the jet by zero to a family indexed by `ℕ`.
  let J' : (i : ℕ) → E → E [×i]→L[ℝ] F := fun i y ↦ if h : i < k + 1 then J y ⟨i, h⟩ else 0
  have hJ' (i : ℕ) (hi : i < k + 1) : J' i = fun y ↦ J y ⟨i, hi⟩ := funext fun y ↦ by
    simp only [J', hi, ↓reduceDIte]
  have h := iteratedFDeriv_normed_convolution_of_hasWeakFDerivOn (μ := μ) (Ω := Ω) J' ?_ ρ
    (Nat.lt_succ_iff.1 j.isLt) hx
  · rw [hJ' j j.isLt, hJ' 0 k.succ_pos] at h
    exact h
  · intro i hi
    rw [hJ' i (by omega), hJ' (i + 1) (by omega)]
    exact hJ ⟨i, hi⟩

end TauCeti
