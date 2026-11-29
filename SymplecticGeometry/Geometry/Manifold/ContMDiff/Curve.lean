/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.ContMDiff.Curve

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

## Main results

* `ContMDiff.curveConcat_comp_smoothTransition`: two smooth curves that meet, flattened at their
  ends and concatenated, give a smooth curve.
* `TauCeti.exists_contMDiff_curve_trans`, `TauCeti.exists_contMDiff_curve_symm`: transitivity and
  symmetry of being joined by a `C^n` curve.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

section Concat

variable {X : Type*}

/-- The concatenation of `γ₁ ∘ Real.smoothTransition` and `γ₂ ∘ Real.smoothTransition` starts at
`γ₁ 0`. -/
theorem curveConcat_comp_smoothTransition_zero (γ₁ γ₂ : ℝ → X) :
    curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition) 0 = γ₁ 0 := by
  rw [curveConcat_of_le (by norm_num), mul_zero, comp_apply, Real.smoothTransition.zero]

/-- The concatenation of `γ₁ ∘ Real.smoothTransition` and `γ₂ ∘ Real.smoothTransition` ends at
`γ₂ 1`. -/
theorem curveConcat_comp_smoothTransition_one (γ₁ γ₂ : ℝ → X) :
    curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition) 1 = γ₂ 1 := by
  rw [curveConcat_of_lt (by norm_num), comp_apply, show (3 * 1 - 2 : ℝ) = 1 by norm_num,
    Real.smoothTransition.one]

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
    (curveConcat_comp_smoothTransition_zero γ₁ γ₂).trans h₁₀,
    (curveConcat_comp_smoothTransition_one γ₁ γ₂).trans h₂₁⟩

/-- **Joining by smooth curves is symmetric.** If a `C^n` curve runs from `x` at time `0` to `y`
at time `1`, then a `C^n` curve runs from `y` to `x`: the same curve run backwards. -/
theorem exists_contMDiff_curve_symm {x y : M}
    (h : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = x ∧ γ 1 = y) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = y ∧ γ 1 = x := by
  obtain ⟨γ, hγ, h₀, h₁⟩ := h
  refine ⟨γ ∘ fun s ↦ 1 - s, hγ.comp (by fun_prop : ContDiff ℝ n fun s : ℝ ↦ 1 - s).contMDiff,
    ?_, ?_⟩ <;> simp [h₀, h₁]

end TauCeti
