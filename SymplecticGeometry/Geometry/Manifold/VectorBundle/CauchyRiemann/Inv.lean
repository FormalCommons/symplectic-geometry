/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import SymplecticGeometry.Analysis.Normed.Operator.BoundedSMul
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Inv

/-!
# `∂` and `∂̄` of the inverse of a complex function

For a function `g : M → ℂ` on a manifold, an almost complex structure `j` and a point `x` with
`g x ≠ 0`, `∂ (g⁻¹) x = -(g x ^ 2)⁻¹ • ∂ g x`
(`TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv`) and
`∂̄ (g⁻¹) x = -(g x ^ 2)⁻¹ • ∂̄ g x`
(`TauCeti.SmoothAlmostComplexStructure.dbarFunction_fun_inv`), from the derivative of the
inverse (`mvfderiv_fun_inv`). This holds also where `g` is not differentiable at `x`, since both
sides then vanish. In particular `g⁻¹` and `g` have the same zeros of `∂` away from the zeros of
`g` (`TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv_eq_zero_iff`), and, for a
Riemannian metric on the tangent spaces, `‖∂̄ (g⁻¹) x‖ < ‖∂ (g⁻¹) x‖` exactly where
`‖∂̄ g x‖ < ‖∂ g x‖`, since both sides are multiplied by the same nonzero scalar
(`SmoothAlmostComplexStructure.norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff`).

## Main results

* `TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_fun_inv`.
* `TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv_eq_zero_iff`.
* `SmoothAlmostComplexStructure.norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff`,
  in the namespace `TauCeti`.
-/

public section

open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {g : M → ℂ} {x : M}

namespace TauCeti.SmoothAlmostComplexStructure

variable [IsManifold I ∞ M] (j : SmoothAlmostComplexStructure I M)

/-- At a point `x` with `g x ≠ 0`, `∂ (g⁻¹) x = -(g x ^ 2)⁻¹ • ∂ g x`. -/
theorem delFunction_fun_inv (hx : g x ≠ 0) :
    j.delFunction (fun y ↦ (g y)⁻¹) x = -(g x ^ 2)⁻¹ • j.delFunction g x := by
  ext v
  rw [smul_apply, delFunction_apply, delFunction_apply, mvfderiv_fun_inv hx, smul_apply,
    smul_apply]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- At a point `x` with `g x ≠ 0`, `∂̄ (g⁻¹) x = -(g x ^ 2)⁻¹ • ∂̄ g x`. -/
theorem dbarFunction_fun_inv (hx : g x ≠ 0) :
    j.dbarFunction (fun y ↦ (g y)⁻¹) x = -(g x ^ 2)⁻¹ • j.dbarFunction g x := by
  ext v
  rw [smul_apply, dbarFunction_apply, dbarFunction_apply, mvfderiv_fun_inv hx, smul_apply,
    smul_apply]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- At a point `x` with `g x ≠ 0`, `∂` of `g⁻¹` vanishes exactly where `∂ g` does. -/
theorem delFunction_fun_inv_eq_zero_iff (hx : g x ≠ 0) :
    j.delFunction (fun y ↦ (g y)⁻¹) x = 0 ↔ j.delFunction g x = 0 := by
  rw [j.delFunction_fun_inv hx, smul_eq_zero, or_iff_right (by simpa using hx)]

open Bundle in
/-- For a Riemannian metric on the tangent spaces and a point `x` with `g x ≠ 0`, `∂̄` of `g⁻¹`
has smaller norm than `∂` of `g⁻¹` at `x` exactly where `∂̄ g` has smaller norm than `∂ g`. -/
theorem norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (hx : g x ≠ 0) :
    ‖j.dbarFunction (fun y ↦ (g y)⁻¹) x‖ < ‖j.delFunction (fun y ↦ (g y)⁻¹) x‖ ↔
      ‖j.dbarFunction g x‖ < ‖j.delFunction g x‖ := by
  rw [j.dbarFunction_fun_inv hx, j.delFunction_fun_inv hx, norm_smul, norm_smul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hx))))

end TauCeti.SmoothAlmostComplexStructure

end
