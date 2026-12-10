/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Complex-linear parts and composition with complex-linear maps

For linear complex structures `J`, `J'`, `J''` on `V`, `W`, `U` and a map `G : W → U` that is
complex linear for `J'` and `J''`, taking Tau Ceti's complex-linear part
(`TauCeti.complexLinearPart`) or complex-antilinear part (`TauCeti.complexAntilinearPart`) of a
map `F : V → W` commutes with composing on the left by `G`. Likewise, for a map `T : U → V` that
is complex linear for `J''` and `J`, both parts commute with composing on the right by `T`.

When the target `W` is a complex module whose real structure is compatible with the complex one,
and `J'` is multiplication by `i` (`TauCeti.AlmostComplexStructure.ofComplexModule W`), both
parts of a real-linear map `F : V → W` also commute with complex scalars, for any endomorphism
`J` of `V`. Tau Ceti's `TauCeti.complexLinearPart J J'` is itself linear over the scalars of
`J` and `J'` (`map_smul`); this file adds complex scalars.

If moreover `V` and `W` carry real inner products and `F` preserves the forms
`ω(v, w) = ⟪i v, w⟫_ℝ`, the complex-linear part of `F` for multiplication by `i` on both sides
vanishes only at `0`: from `∂F v = 0` we get `F v = i • F (i • v)`, and then the positive number
`ω(v, i v) = ‖i v‖²` would equal `ω(F v, F (i v)) = -‖F (i v)‖² ≤ 0`. Tau Ceti's
`ContinuousLinearMap.complexLinearPart_injective` is this fact for complex inner product spaces,
where the real inner product is the real part of the complex one; here the real inner products
need not come from complex ones.

## Main results

* `TauCeti.IsComplexLinear.complexLinearPart_comp`: `∂(G ∘ F) = G ∘ ∂F`.
* `TauCeti.IsComplexLinear.complexAntilinearPart_comp`: `∂̄(G ∘ F) = G ∘ ∂̄F`.
* `TauCeti.IsComplexLinear.complexLinearPart_comp_right`: `∂(F ∘ T) = ∂F ∘ T`.
* `TauCeti.IsComplexLinear.complexAntilinearPart_comp_right`: `∂̄(F ∘ T) = ∂̄F ∘ T`.
* `TauCeti.complexLinearPart_complex_smul`: `∂(c • F) = c • ∂F` for `c : ℂ`.
* `TauCeti.complexAntilinearPart_complex_smul`: `∂̄(c • F) = c • ∂̄F` for `c : ℂ`.
* `TauCeti.complexLinearPart_apply_ne_zero`: the complex-linear part of a real-linear map
  preserving the forms `⟪i v, w⟫_ℝ` vanishes only at `0`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  §2.2.
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §2.6.
-/

public section

namespace TauCeti

variable {𝕜 V W U : Type*} [Field 𝕜] [AddCommMonoid V] [Module 𝕜 V] [AddCommGroup W]
  [Module 𝕜 W] [AddCommGroup U] [Module 𝕜 U] {J : V →ₗ[𝕜] V} {J' : W →ₗ[𝕜] W}
  {J'' : U →ₗ[𝕜] U} {G : W →ₗ[𝕜] U}

/-- Composing on the left with a complex-linear map commutes with taking the complex-linear
part: `∂(G ∘ F) = G ∘ ∂F`. -/
theorem IsComplexLinear.complexLinearPart_comp (hG : IsComplexLinear J' J'' G) (F : V →ₗ[𝕜] W) :
    complexLinearPart J J'' (G ∘ₗ F) = G ∘ₗ complexLinearPart J J' F := by
  ext v
  simp [hG.apply]

/-- Composing on the left with a complex-linear map commutes with taking the complex-antilinear
part: `∂̄(G ∘ F) = G ∘ ∂̄F`. -/
theorem IsComplexLinear.complexAntilinearPart_comp (hG : IsComplexLinear J' J'' G)
    (F : V →ₗ[𝕜] W) :
    complexAntilinearPart J J'' (G ∘ₗ F) = G ∘ₗ complexAntilinearPart J J' F := by
  ext v
  simp [hG.apply]

/-- Composing on the right with a complex-linear map commutes with taking the complex-linear
part: `∂(F ∘ T) = ∂F ∘ T`. -/
theorem IsComplexLinear.complexLinearPart_comp_right {T : U →ₗ[𝕜] V}
    (hT : IsComplexLinear J'' J T) (F : V →ₗ[𝕜] W) :
    complexLinearPart J'' J' (F ∘ₗ T) = complexLinearPart J J' F ∘ₗ T := by
  ext v
  simp [hT.apply]

/-- Composing on the right with a complex-linear map commutes with taking the complex-antilinear
part: `∂̄(F ∘ T) = ∂̄F ∘ T`. -/
theorem IsComplexLinear.complexAntilinearPart_comp_right {T : U →ₗ[𝕜] V}
    (hT : IsComplexLinear J'' J T) (F : V →ₗ[𝕜] W) :
    complexAntilinearPart J'' J' (F ∘ₗ T) = complexAntilinearPart J J' F ∘ₗ T := by
  ext v
  simp [hT.apply]

section ComplexScalars

variable {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [Module ℂ W] [IsScalarTower ℝ ℂ W]

/-- For a real-linear map `F` into a complex module and any endomorphism `J` of its source, the
complex-linear part for multiplication by `i` on the target commutes with complex scalars:
`∂(c • F) = c • ∂F`. -/
@[simp]
theorem complexLinearPart_complex_smul (J : V →ₗ[ℝ] V) (c : ℂ) (F : V →ₗ[ℝ] W) :
    complexLinearPart J (AlmostComplexStructure.ofComplexModule W).toLinearMap (c • F) =
      c • complexLinearPart J (AlmostComplexStructure.ofComplexModule W).toLinearMap F := by
  ext v
  simp only [complexLinearPart_apply, LinearMap.smul_apply,
    AlmostComplexStructure.ofComplexModule_apply, smul_comm Complex.I c, smul_comm (2⁻¹ : ℝ) c,
    smul_sub]

/-- For a real-linear map `F` into a complex module and any endomorphism `J` of its source, the
complex-antilinear part for multiplication by `i` on the target commutes with complex scalars:
`∂̄(c • F) = c • ∂̄F`. -/
@[simp]
theorem complexAntilinearPart_complex_smul (J : V →ₗ[ℝ] V) (c : ℂ) (F : V →ₗ[ℝ] W) :
    complexAntilinearPart J (AlmostComplexStructure.ofComplexModule W).toLinearMap (c • F) =
      c • complexAntilinearPart J (AlmostComplexStructure.ofComplexModule W).toLinearMap F := by
  ext v
  simp only [complexAntilinearPart_apply, LinearMap.smul_apply,
    AlmostComplexStructure.ofComplexModule_apply, smul_comm Complex.I c, smul_comm (2⁻¹ : ℝ) c,
    smul_add]

end ComplexScalars

section Inner

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Module ℂ V]
  [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Module ℂ W]
  [IsScalarTower ℝ ℂ W]

/-- **The complex-linear part of a symplectic map vanishes only at `0`.** If a real-linear map
`F` between complex modules with real inner products preserves the forms `ω(v, w) = ⟪i v, w⟫_ℝ`,
then its complex-linear part for multiplication by `i` on both sides is nonzero at each
`v ≠ 0`. -/
theorem complexLinearPart_apply_ne_zero {F : V →ₗ[ℝ] W}
    (hF : ∀ v w, inner ℝ (Complex.I • F v) (F w) = inner ℝ (Complex.I • v) w) {v : V}
    (hv : v ≠ 0) :
    complexLinearPart (AlmostComplexStructure.ofComplexModule V).toLinearMap
      (AlmostComplexStructure.ofComplexModule W).toLinearMap F v ≠ 0 := by
  rw [complexLinearPart_apply]
  refine smul_ne_zero (by norm_num) fun h ↦ ?_
  simp only [AlmostComplexStructure.ofComplexModule_apply] at h
  have hIv : Complex.I • v ≠ 0 := smul_ne_zero Complex.I_ne_zero hv
  have h1 := hF v (Complex.I • v)
  rw [sub_eq_zero.1 h, Complex.I_smul_I_smul, inner_neg_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have := pow_pos (norm_pos_iff.2 hIv) 2
  nlinarith [sq_nonneg ‖F (Complex.I • v)‖]

end Inner

end TauCeti

end
