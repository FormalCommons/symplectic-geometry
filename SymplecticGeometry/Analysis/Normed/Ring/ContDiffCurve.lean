/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve

/-!
# Smooth curves of units, constant near their ends

Let `R` be a normed ring that is also a real normed space, in which geometric series of elements of
norm less than one are summable (for instance a complete `R`), and whose group of units is
preconnected. Then any two units `g₀ g₁ : Rˣ` are joined by a `C^n` curve `γ : ℝ → R` of units
that equals `g₀` for `t ≤ 0` and `g₁` for `1 ≤ t` (`Units.exists_contDiff_curve`).

The units form an open set (`Units.isOpen`), preconnected as the image of `Rˣ`, so this is the
library's `TauCeti.exists_contMDiff_curve_of_isOpen` in the model space `R`.

If moreover multiplication is real-bilinear, a `C^n` family `h t` of units is reached from `1`:
there is a `C^n` family `c t` of units with `c t = 1` for `t ≤ 1/3` and `c t = h t` for
`2/3 ≤ t` (`Units.exists_contDiff_eq_one_eq`). It is `h` at a reparametrized time, frozen at
its value at `1/2` up to that time, times a curve of units from `h(1/2)⁻¹` to `1`.

For a finite-dimensional complex normed space `F`, the units of `F →L[ℂ] F` are path connected by
Tau Ceti's `TauCeti.instPathConnectedSpaceUnitsContinuousLinearMap`, so both theorems apply to
`R = F →L[ℂ] F` by instance inference: smooth paths of complex automorphisms, constant near their
ends.
-/

public section

open scoped Manifold

namespace Units

variable {R : Type*} [NormedRing R] [NormedSpace ℝ R] [HasSummableGeomSeries R]
  [PreconnectedSpace Rˣ]

/-- **Smooth curves of units.** In a normed ring `R` that is a real normed space, has summable
geometric series (for instance is complete) and has preconnected units, any two units `g₀`, `g₁`
are joined by a `C^n` curve `γ : ℝ → R` whose values are all units, with `γ t = g₀` for `t ≤ 0` and
`γ t = g₁` for `1 ≤ t`. -/
theorem exists_contDiff_curve {n : ℕ∞} (g₀ g₁ : Rˣ) :
    ∃ γ : ℝ → R, ContDiff ℝ n γ ∧ (∀ t, IsUnit (γ t)) ∧
      (∀ t ≤ 0, γ t = g₀) ∧ ∀ t, 1 ≤ t → γ t = g₁ := by
  have hc : IsPreconnected {x : R | IsUnit x} := by
    simpa [Set.range, IsUnit] using isPreconnected_range (Units.continuous_val (M := R))
  obtain ⟨γ, hγ, h₀, h₁, hU⟩ := TauCeti.exists_contMDiff_curve_of_isOpen (I := 𝓘(ℝ, R))
    (n := n) Units.isOpen hc g₀.isUnit g₁.isUnit
  exact ⟨γ, contMDiff_iff_contDiff.1 hγ, hU, h₀, h₁⟩

/-- A smooth reparametrization of time, equal to `1/2` for `t ≤ 1/2` and to `t` for `2/3 ≤ t`. -/
private noncomputable def reparam (t : ℝ) : ℝ :=
  1 / 2 + Real.smoothTransition (6 * t - 3) * (t - 1 / 2)

private theorem contDiff_reparam {n : ℕ∞} : ContDiff ℝ n reparam := by
  unfold reparam
  have := (Real.smoothTransition.contDiff (n := n)).comp (contDiff_const.mul contDiff_id |>.sub
    contDiff_const : ContDiff ℝ n fun t : ℝ ↦ 6 * t - 3)
  exact contDiff_const.add (this.mul (contDiff_id.sub contDiff_const))

private theorem reparam_of_le {t : ℝ} (ht : t ≤ 1 / 2) : reparam t = 1 / 2 := by
  rw [reparam, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem reparam_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : reparam t = t := by
  rw [reparam, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- **A smooth family of units is reached from `1`.** In a normed ring `R` as in
`Units.exists_contDiff_curve`, with real-bilinear multiplication, a `C^n` family `h : ℝ → R` of
units is the end of a `C^n` family `c : ℝ → R` of units that starts at `1`: `c t = 1` for
`t ≤ 1/3` and `c t = h t` for `2/3 ≤ t`. -/
theorem exists_contDiff_eq_one_eq [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] {n : ℕ∞}
    {h : ℝ → R} (hh : ContDiff ℝ n h) (hU : ∀ t, IsUnit (h t)) :
    ∃ c : ℝ → R, ContDiff ℝ n c ∧ (∀ t, IsUnit (c t)) ∧ (∀ t ≤ 1 / 3, c t = 1) ∧
      ∀ t, 2 / 3 ≤ t → c t = h t := by
  obtain ⟨u, hu⟩ := hU (1 / 2)
  obtain ⟨P, hP, hPU, hP₀, hP₁⟩ := exists_contDiff_curve (n := n) u⁻¹ 1
  have hs : ContDiff ℝ n fun t : ℝ ↦ 6 * t - 2 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  refine ⟨fun t ↦ h (reparam t) * P (6 * t - 2),
    (ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.contDiff.comp
      ((hh.comp contDiff_reparam).prodMk (hP.comp hs)),
    fun t ↦ (hU _).mul (hPU _), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [reparam_of_le (show t ≤ 1 / 2 by linarith), hP₀ (6 * t - 2) (by linarith), ← hu,
      Units.mul_inv]
  · simp only [reparam_of_ge ht, hP₁ (6 * t - 2) (by linarith), Units.val_one, mul_one]

end Units
