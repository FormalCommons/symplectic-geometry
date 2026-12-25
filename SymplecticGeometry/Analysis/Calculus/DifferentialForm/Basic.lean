/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SymplecticGeometry.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The exterior derivative in a basis, and of a family of forms

For a basis `b` of a finite-dimensional normed space `E`, with dual basis `b^*_i = b.coord i`,
the exterior derivative of a form `ω` on `E` (Mathlib's `extDeriv` and `extDerivWithin`) is
`dω = ∑ᵢ ε_{b^*_i} (∂_{b_i} ω)`, where `ε_ξ` is the exterior product with a covector
(`ContinuousAlternatingMap.extProdCLM`). This follows from
`ContinuousAlternatingMap.alternatizeUncurryFin_eq_sum_coord_smulRight`.

The file also shows that the exterior derivative of a family of forms loses one order of
smoothness, jointly in the parameter and the point, and that subtracting a constant form does
not change the exterior derivative.

## Main results

* `extDerivWithin_eq_sum_extProdCLM_coord`: the expansion of `extDerivWithin ω s x`.
* `extDeriv_eq_sum_extProdCLM_coord`: the expansion of `extDeriv ω x`.
* `ContDiff.extDeriv`: if a family of forms `ω_x` is jointly `C^m` in the parameter `x` and
  the point, then `x ↦ dω_x(g x)` is `C^k` for a `C^k` map `g` and `k + 1 ≤ m`. This is the
  parametric version of Tau Ceti's `TauCeti.contDiff_extDeriv`, as Mathlib's `ContDiff.fderiv`
  is for `fderiv`.
* `ContinuousAlternatingMap.extDeriv_sub_const`: subtracting a constant form does not change the
  exterior derivative, as Tau Ceti's `ContinuousAlternatingMap.extDeriv_const_add` says for adding
  one.
-/

public section

namespace SymplecticGeometry

open ContinuousAlternatingMap

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] {n : ℕ}

/-- In a basis `b`, the exterior derivative within `s` of a form `ω` is
`∑ᵢ ε_{b^*_i} (∂_{b_i} ω)`, with the derivatives taken within `s`. -/
theorem extDerivWithin_eq_sum_extProdCLM_coord (b : Module.Basis ι 𝕜 E)
    (ω : E → E [⋀^Fin n]→L[𝕜] F) (s : Set E) (x : E) :
    extDerivWithin ω s x =
      ∑ i, extProdCLM n (LinearMap.toContinuousLinearMap (b.coord i))
        (fderivWithin 𝕜 ω s x (b i)) := by
  rw [extDerivWithin, alternatizeUncurryFin_eq_sum_coord_smulRight b]
  simp only [extProdCLM_apply]

/-- In a basis `b`, the exterior derivative of a form `ω` is `∑ᵢ ε_{b^*_i} (∂_{b_i} ω)`. -/
theorem extDeriv_eq_sum_extProdCLM_coord (b : Module.Basis ι 𝕜 E)
    (ω : E → E [⋀^Fin n]→L[𝕜] F) (x : E) :
    extDeriv ω x =
      ∑ i, extProdCLM n (LinearMap.toContinuousLinearMap (b.coord i))
        (fderiv 𝕜 ω x (b i)) := by
  rw [extDeriv, alternatizeUncurryFin_eq_sum_coord_smulRight b]
  simp only [extProdCLM_apply]

end SymplecticGeometry

section Family

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ}

/-- The exterior derivative of a family of forms `ω x`, jointly `C^m` in the parameter `x` and
the point, is `C^k` along a `C^k` map `g`, for `k + 1 ≤ m`. -/
protected theorem ContDiff.extDeriv {ω : G → E → E [⋀^Fin n]→L[𝕜] F} {g : G → E}
    {k m : WithTop ℕ∞} (hω : ContDiff 𝕜 m (Function.uncurry ω)) (hg : ContDiff 𝕜 k g)
    (hkm : k + 1 ≤ m) : ContDiff 𝕜 k fun x ↦ extDeriv (ω x) (g x) := by
  -- `extDeriv ω y` is by definition `alternatizeUncurryFin (fderiv 𝕜 ω y)`.
  simp only [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 E F).contDiff.comp
    (hω.fderiv hg hkm)

/-- Subtracting a constant form does not change the exterior derivative. -/
@[simp]
theorem ContinuousAlternatingMap.extDeriv_sub_const (ω : E → E [⋀^Fin n]→L[𝕜] F)
    (c : E [⋀^Fin n]→L[𝕜] F) : extDeriv (fun y ↦ ω y - c) = extDeriv ω := by
  ext1 x
  simp only [extDeriv, fderiv_sub_const]

end Family

end
