/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.ContMDiff.Curve
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Periodize

/-!
# Joining smooth curves end to end

A complement to Tau Ceti's `TauCeti/Geometry/Manifold/ContMDiff/Curve.lean`, for smooth curves
`γ : ℝ → M` that are only asked to satisfy `γ 0 = x` and `γ 1 = y`, without being constant near
their ends. Composing such a curve with `Real.smoothTransition` keeps its values at `0` and `1`
and makes it constant on `(-∞, 0]` and on `[1, ∞)`, so two of them that meet can be concatenated
with `TauCeti.curveConcat`: the curve `curveConcat (γ₁ ∘ smoothTransition) (γ₂ ∘ smoothTransition)`
is smooth (`ContMDiff.curveConcat_comp_smoothTransition`), starts at `γ₁ 0` and ends at `γ₂ 1`.

Hence being joined by a smooth curve is transitive (`TauCeti.exists_contMDiff_curve_trans`) and
symmetric (`TauCeti.exists_contMDiff_curve_symm`). The concatenation step is the one in the proof
of Tau Ceti's `TauCeti.exists_contMDiff_curve`, preceded by the flattening.

Two curves `γ₁` and `γ₂` with `γ₁ 1 = γ₂ 0` and `γ₂ 1 = γ₁ 0` form a loop. Their concatenation,
periodized by the collared smooth transition `ρ = TauCeti.collaredSmoothTransition` and
`Int.fract`, is the `1`-periodic curve `TauCeti.loopConcat γ₁ γ₂`; it is as smooth as `γ₁` and
`γ₂` (`ContMDiff.loopConcat`, from `TauCeti.contMDiff_comp_collaredSmoothTransition_fract`).

## Main results

* `TauCeti.curveConcat_zero`, `TauCeti.curveConcat_one`: a concatenation of two curves starts
  where the first one starts and ends where the second one ends.
* `ContMDiff.curveConcat_comp_smoothTransition`: two smooth curves that meet, flattened at their
  ends and concatenated, give a smooth curve.
* `TauCeti.exists_contMDiff_curve_trans`, `TauCeti.exists_contMDiff_curve_symm`: transitivity and
  symmetry of being joined by a `C^n` curve.
* `TauCeti.loopConcat`: the `1`-periodic concatenation of two curves that form a loop, with
  `TauCeti.loopConcat_periodic`, `TauCeti.loopConcat_zero`, `TauCeti.eqOn_loopConcat` (on
  `[0, 1]` it is the concatenation reparametrized by `ρ`) and `ContMDiff.loopConcat`.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

section Concat

variable {X : Type*}

/-- The concatenation of two curves takes at `0` the value of the first curve at `0`. -/
theorem curveConcat_zero (γ₁ γ₂ : ℝ → X) : curveConcat γ₁ γ₂ 0 = γ₁ 0 := by
  rw [curveConcat_of_le (by norm_num), mul_zero]

/-- The concatenation of two curves takes at `1` the value of the second curve at `1`. -/
@[simp]
theorem curveConcat_one (γ₁ γ₂ : ℝ → X) : curveConcat γ₁ γ₂ 1 = γ₂ 1 := by
  rw [curveConcat_of_lt (by norm_num)]
  norm_num

end Concat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞}

/-- Two `C^n` curves `γ₁` and `γ₂` with `γ₁ 1 = γ₂ 0`, each composed with
`Real.smoothTransition` and then concatenated, give a `C^n` curve. -/
theorem _root_.ContMDiff.curveConcat_comp_smoothTransition {γ₁ γ₂ : ℝ → M}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I n γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I n γ₂) (h : γ₁ 1 = γ₂ 0) :
    ContMDiff 𝓘(ℝ, ℝ) I n
      (curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition)) :=
  (hγ₁.comp Real.smoothTransition.contDiff.contMDiff).curveConcat
    (hγ₂.comp Real.smoothTransition.contDiff.contMDiff)
    (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.one_of_one_le ht, h])
    fun t ht ↦ by rw [comp_apply, Real.smoothTransition.zero_of_nonpos ht]

/-- **Joining by smooth curves is transitive.** If a `C^n` curve runs from `x` at time `0` to `y`
at time `1`, and another from `y` to `z`, then a `C^n` curve runs from `x` to `z`. -/
theorem exists_contMDiff_curve_trans {x y z : M}
    (h₁ : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = x ∧ γ 1 = y)
    (h₂ : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = y ∧ γ 1 = z) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = x ∧ γ 1 = z := by
  obtain ⟨γ₁, hγ₁, h₁₀, h₁₁⟩ := h₁
  obtain ⟨γ₂, hγ₂, h₂₀, h₂₁⟩ := h₂
  exact ⟨_, hγ₁.curveConcat_comp_smoothTransition hγ₂ (h₁₁.trans h₂₀.symm),
    by simp [h₁₀], by simp [h₂₁]⟩

/-- **Joining by smooth curves is symmetric.** If a `C^n` curve runs from `x` at time `0` to `y`
at time `1`, then a `C^n` curve runs from `y` to `x`: the same curve run backwards. -/
theorem exists_contMDiff_curve_symm {n : WithTop ℕ∞} {x y : M}
    (h : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = x ∧ γ 1 = y) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = y ∧ γ 1 = x := by
  obtain ⟨γ, hγ, h₀, h₁⟩ := h
  refine ⟨γ ∘ fun s ↦ 1 - s, hγ.comp (by fun_prop : ContDiff ℝ n fun s : ℝ ↦ 1 - s).contMDiff,
    ?_, ?_⟩ <;> simp [h₀, h₁]

section Loop

variable {X : Type*}

/-- The loop concatenation of two curves `γ₁ γ₂ : ℝ → X`: both are flattened at their ends by
`Real.smoothTransition` and concatenated by `TauCeti.curveConcat`, and the result is made
`1`-periodic by the collared smooth transition `ρ = TauCeti.collaredSmoothTransition`, as
`t ↦ curveConcat (γ₁ ∘ smoothTransition) (γ₂ ∘ smoothTransition) (ρ (fract t))`. When
`γ₁ 1 = γ₂ 0` and `γ₂ 1 = γ₁ 0`, it runs on `[0, 1]` through `γ₁` and then through `γ₂`. -/
noncomputable def loopConcat (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition)
    (collaredSmoothTransition (Int.fract t))

theorem loopConcat_def (γ₁ γ₂ : ℝ → X) (t : ℝ) :
    loopConcat γ₁ γ₂ t = curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition)
      (collaredSmoothTransition (Int.fract t)) := (rfl)

/-- The loop concatenation of two curves is `1`-periodic. -/
theorem loopConcat_periodic (γ₁ γ₂ : ℝ → X) : Periodic (loopConcat γ₁ γ₂) 1 := fun t ↦ by
  rw [loopConcat_def, loopConcat_def, Int.fract_add_one]

/-- The loop concatenation of two curves starts where the first one starts. -/
@[simp]
theorem loopConcat_zero (γ₁ γ₂ : ℝ → X) : loopConcat γ₁ γ₂ 0 = γ₁ 0 := by
  rw [loopConcat_def, Int.fract_zero, collaredSmoothTransition_zero, curveConcat_zero,
    comp_apply, Real.smoothTransition.zero]

/-- For two curves with `γ₂ 1 = γ₁ 0`, on `[0, 1]` their loop concatenation is the concatenation
of `γ₁ ∘ smoothTransition` and `γ₂ ∘ smoothTransition` reparametrized by the collared smooth
transition. -/
theorem eqOn_loopConcat {γ₁ γ₂ : ℝ → X} (h : γ₂ 1 = γ₁ 0) :
    EqOn (loopConcat γ₁ γ₂)
      (curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition) ∘
        collaredSmoothTransition) (Icc 0 1) :=
  eqOn_comp_collaredSmoothTransition_fract (by
    rw [curveConcat_zero, curveConcat_one, comp_apply, comp_apply, Real.smoothTransition.zero,
      Real.smoothTransition.one, h])

end Loop

/-- The loop concatenation of two `C^n` curves `γ₁` and `γ₂` with `γ₁ 1 = γ₂ 0` and
`γ₂ 1 = γ₁ 0` is `C^n`. -/
theorem _root_.ContMDiff.loopConcat {γ₁ γ₂ : ℝ → M} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I n γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I n γ₂) (h₁ : γ₁ 1 = γ₂ 0) (h₂ : γ₂ 1 = γ₁ 0) :
    ContMDiff 𝓘(ℝ, ℝ) I n (TauCeti.loopConcat γ₁ γ₂) := by
  rw [show TauCeti.loopConcat γ₁ γ₂ = _ from funext (loopConcat_def γ₁ γ₂)]
  exact contMDiff_comp_collaredSmoothTransition_fract (mod_cast le_top)
    (hγ₁.curveConcat_comp_smoothTransition hγ₂ h₁) (by
      rw [curveConcat_zero, curveConcat_one, comp_apply, comp_apply, Real.smoothTransition.zero,
        Real.smoothTransition.one, h₂])

end TauCeti
