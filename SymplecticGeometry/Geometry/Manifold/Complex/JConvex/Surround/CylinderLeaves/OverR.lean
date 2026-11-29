/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod

/-!
# The leaves near the cylinder over the radius `R`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Let `ψ` be a family of
leaves `r ↦ ψ u r` that is smooth in `(u, r)` on `[u₀, u₂] × [r₁, ∞)` with `∂ψ/∂u > 0` there, as
`exists_smoothed_gluedLeafFamily` (`CylinderLeaves/Smoothing.lean`) gives with `u₀ = -64 δ²`.
At a radius `rₐ ≥ r₁`, the height `R_a u = ψ u rₐ` that the leaf `u` reaches there is then
smooth and strictly increasing in `u` on `[u₀, u₂]`.

## Main results

* `SymplecticGeometry.contDiffOn_and_strictMonoOn_apply_right`: `u ↦ ψ u rₐ` is smooth and
  strictly increasing on `[u₀, u₂]`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5–4.6.
-/

public section

open Set
open scoped ContDiff

namespace SymplecticGeometry

variable {ψ : ℝ → ℝ → ℝ} {u₀ u₂ r₁ rₐ : ℝ}

/-- **The height of the leaves at a radius.** If a family of leaves `ψ` is smooth in `(u, r)` on
`[u₀, u₂] × [r₁, ∞)` with `∂ψ/∂u > 0` there, then for `rₐ ≥ r₁` the height `u ↦ ψ u rₐ` of the
leaves at the radius `rₐ` is smooth and strictly increasing on `[u₀, u₂]`. -/
theorem contDiffOn_and_strictMonoOn_apply_right
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc u₀ u₂ ×ˢ Ici r₁))
    (hpos : ∀ x ∈ Icc u₀ u₂ ×ˢ Ici r₁, 0 < deriv (fun u' ↦ ψ u' x.2) x.1) (hrₐ : r₁ ≤ rₐ) :
    ContDiffOn ℝ ∞ (fun u ↦ ψ u rₐ) (Icc u₀ u₂) ∧ StrictMonoOn (fun u ↦ ψ u rₐ) (Icc u₀ u₂) :=
  have hs := hψ.uncurry_right rₐ (mem_Ici.2 hrₐ)
  ⟨hs, strictMonoOn_of_deriv_pos (convex_Icc u₀ u₂) hs.continuousOn
    fun u hu ↦ hpos (u, rₐ) ⟨interior_subset hu, mem_Ici.2 hrₐ⟩⟩

end SymplecticGeometry

end
