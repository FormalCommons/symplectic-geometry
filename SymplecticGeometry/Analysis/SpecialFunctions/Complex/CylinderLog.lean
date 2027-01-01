/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Smooth local inverses of the cylinder exponential

The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` onto the punctured plane,
`Complex.cylinderExp` read with `t` in `ℝ`, has a smooth local right inverse near every point
`z₀ ≠ 0`: the real and imaginary parts, divided by `2π`, of Tau Ceti's branch
`z ↦ log z₀ + log (z / z₀)` of the logarithm, which is holomorphic at `z₀`
(`Complex.contDiffAt_log_add_log_div`) and a logarithm of every `z ≠ 0`
(`Complex.exp_log_add_log_div`).

## Main results

* `Complex.exists_contDiffAt_cylinderExp_mk_eq`: a map `ψ : ℂ → ℝ × ℝ`, smooth at `z₀ ≠ 0`, with
  `e^{2π(ψ₁(z) + i ψ₂(z))} = z` for `z` near `z₀`.
-/

public section

open Filter Topology Real

namespace Complex

/-- **A smooth local inverse of the cylinder exponential.** Near every `z₀ ≠ 0`, some map
`ψ : ℂ → ℝ × ℝ`, `C^n` at `z₀` as a real map, gives coordinates `(s, t) = ψ z` with
`e^{2π(s + i t)} = z`. -/
theorem exists_contDiffAt_cylinderExp_mk_eq {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {n : WithTop ℕ∞} :
    ∃ ψ : ℂ → ℝ × ℝ, ContDiffAt ℝ n ψ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, cylinderExp ((ψ z).1, ((ψ z).2 : AddCircle (1 : ℝ))) = z := by
  set L : ℂ → ℂ := fun z ↦ log z₀ + log (z / z₀)
  refine ⟨fun z ↦ ((L z).re / (2 * π), (L z).im / (2 * π)), ?_, ?_⟩
  · have hL : ContDiffAt ℝ n L z₀ := (contDiffAt_log_add_log_div hz₀).restrict_scalars ℝ
    exact ((reCLM.contDiff.comp_contDiffAt z₀ hL).div_const _).prodMk
      ((imCLM.contDiff.comp_contDiffAt z₀ hL).div_const _)
  · filter_upwards [eventually_ne_nhds hz₀] with z hz
    have h : 2 * π * ((((L z).re / (2 * π) : ℝ) : ℂ) + (((L z).im / (2 * π) : ℝ) : ℂ) * I) =
        L z := by
      push_cast
      field_simp
      exact re_add_im (L z)
    rw [cylinderExp_mk, h, exp_log_add_log_div hz₀ hz]

end Complex

end
