/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.KadecSnobar

/-!
# Complements with bounded projections, and slices of a subspace of a product

Over `ℝ` or `ℂ`, a closed subspace `W` of finite codimension `n` of a normed space has, for every
`ε > 0`, a complement `C` such that the projection onto `C` along `W` has norm at most `√n + ε`
(`Submodule.exists_isCompl_norm_projection_apply_le`). This is Tau Ceti's form of the
Garling–Gordon theorem, `Submodule.exists_isIdempotentElem_ker_eq_norm_le_sqrt_finrank_add`, read
through the complement `C = range P` of `W = ker P`. In a finite-dimensional space every subspace
qualifies, with the bound `√(dim F) + ε` uniform in the subspace
(`Submodule.exists_isCompl_norm_projection_apply_le_sqrt_finrank_add`).

Let `V` be a subspace of `M₁ × M₂` that contains the graph `{(τ z, z)}` of a linear map
`τ : M₂ → M₁`, and let `C` be a complement in `M₁` of `W = {x | (x, 0) ∈ V}`. Composing `τ` with
the projection onto `C` along `W` gives a map `σ` with `σ z ∈ C` and `(σ z, z) ∈ V` for every `z`
(`Submodule.projection_apply_mem_and_prodMk_mem`): it is the slice map of
`Submodule.existsUnique_linearMap_mem_and_prodMk_mem`, when `V` is transverse to `M₁ × {0}`.
With `C` as above, its norm is at most `(√(dim M₁) + ε) ‖τ‖`
(`Submodule.exists_isCompl_and_norm_le_sqrt_finrank_add_mul`).

## References

* D. J. H. Garling and Y. Gordon, *Relations between some constants associated with finite
  dimensional Banach spaces*, Israel J. Math. **9** (1971), 346–361.
-/

public section

open Module

namespace Submodule

section Algebraic

variable {R M₁ M₂ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂]

/-- Let `V` be a submodule of `M₁ × M₂` that contains the graph `{(τ z, z)}` of a linear map
`τ : M₂ → M₁`, and let `C` be a complement in `M₁` of `W = {x | (x, 0) ∈ V}`. Then the projection
`σ z` of `τ z` onto `C` along `W` satisfies `σ z ∈ C` and `(σ z, z) ∈ V`. -/
theorem projection_apply_mem_and_prodMk_mem {V : Submodule R (M₁ × M₂)} {C : Submodule R M₁}
    (hC : IsCompl (V.comap (LinearMap.inl R M₁ M₂)) C) {τ : M₂ →ₗ[R] M₁}
    (hτ : ∀ z, (τ z, z) ∈ V) (z : M₂) :
    C.projection _ hC.symm (τ z) ∈ C ∧ (C.projection _ hC.symm (τ z), z) ∈ V := by
  refine ⟨projection_apply_mem _ _, ?_⟩
  have hW : LinearMap.inl R M₁ M₂ (τ z - C.projection _ hC.symm (τ z)) ∈ V :=
    sub_projection_mem hC.symm (τ z)
  convert V.sub_mem (hτ z) hW using 1
  simp

end Algebraic

variable {𝕜 X F M₁ M₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup M₁] [NormedSpace 𝕜 M₁] [FiniteDimensional 𝕜 M₁]
  [NormedAddCommGroup M₂] [NormedSpace 𝕜 M₂]

/-- Over `ℝ` or `ℂ`, a closed subspace `W` of finite codimension of a normed space `X` has, for
every `ε > 0`, a complement `C` such that the projection onto `C` along `W` has norm at most
`√(dim (X ⧸ W)) + ε`. -/
theorem exists_isCompl_norm_projection_apply_le (W : Submodule 𝕜 X) (hW : IsClosed (W : Set X))
    [FiniteDimensional 𝕜 (X ⧸ W)] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Submodule 𝕜 X, ∃ h : IsCompl W C,
      ∀ x, ‖C.projection W h.symm x‖ ≤ (√(finrank 𝕜 (X ⧸ W)) + ε) * ‖x‖ := by
  obtain ⟨P, hP, hker, hPn⟩ := W.exists_isIdempotentElem_ker_eq_norm_le_sqrt_finrank_add hW hε
  have hP' := ContinuousLinearMap.IsIdempotentElem.toLinearMap hP
  subst hker
  refine ⟨LinearMap.range (P : X →ₗ[𝕜] X), (LinearMap.IsIdempotentElem.isCompl hP').symm,
    fun x ↦ ?_⟩
  rw [← LinearMap.IsIdempotentElem.eq_projection hP', ContinuousLinearMap.coe_coe]
  exact (P.le_opNorm x).trans (by gcongr)

/-- Over `ℝ` or `ℂ`, every subspace `W` of a finite-dimensional normed space `F` has, for every
`ε > 0`, a complement `C` such that the projection onto `C` along `W` has norm at most
`√(dim F) + ε`, a bound that does not depend on `W`. -/
theorem exists_isCompl_norm_projection_apply_le_sqrt_finrank_add (W : Submodule 𝕜 F) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : Submodule 𝕜 F, ∃ h : IsCompl W C,
      ∀ x, ‖C.projection W h.symm x‖ ≤ (√(finrank 𝕜 F) + ε) * ‖x‖ := by
  obtain ⟨C, h, hC⟩ :=
    W.exists_isCompl_norm_projection_apply_le W.isClosed_of_finiteDimensional hε
  refine ⟨C, h, fun x ↦ (hC x).trans ?_⟩
  gcongr
  exact_mod_cast W.finrank_quotient_le

/-- Let `V` be a subspace of `M₁ × M₂`, with `M₁` finite-dimensional over `ℝ` or `ℂ`, that
contains the graph `{(τ z, z)}` of a continuous linear map `τ : M₂ → M₁`, and let `ε > 0`. Then
`W = {x | (x, 0) ∈ V}` has a complement `C` in `M₁` and there is a continuous linear map
`σ : M₂ → M₁` with `σ z ∈ C` and `(σ z, z) ∈ V` for every `z`, and `‖σ‖ ≤ (√(dim M₁) + ε) ‖τ‖`.
When `V ⊔ (M₁ × {0}) = M₁ × M₂`, this `σ` is the unique such map
(`Submodule.existsUnique_linearMap_mem_and_prodMk_mem`). -/
theorem exists_isCompl_and_norm_le_sqrt_finrank_add_mul (V : Submodule 𝕜 (M₁ × M₂))
    (τ : M₂ →L[𝕜] M₁) (hτ : ∀ z, (τ z, z) ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Submodule 𝕜 M₁, IsCompl (V.comap (LinearMap.inl 𝕜 M₁ M₂)) C ∧
      ∃ σ : M₂ →L[𝕜] M₁, (∀ z, σ z ∈ C ∧ (σ z, z) ∈ V) ∧
        ‖σ‖ ≤ (√(finrank 𝕜 M₁) + ε) * ‖τ‖ := by
  obtain ⟨C, h, hC⟩ :=
    (V.comap (LinearMap.inl 𝕜 M₁ M₂)).exists_isCompl_norm_projection_apply_le_sqrt_finrank_add hε
  set π : M₁ →L[𝕜] M₁ := LinearMap.toContinuousLinearMap (C.projection _ h.symm)
  have hπ (x : M₁) : π x = C.projection _ h.symm x := by
    simp only [π, LinearMap.coe_toContinuousLinearMap']
  refine ⟨C, h, π ∘L τ, fun z ↦ ?_, ?_⟩
  · simpa [hπ] using projection_apply_mem_and_prodMk_mem h (τ := τ) hτ z
  · refine (π.opNorm_comp_le τ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact π.opNorm_le_bound (by positivity) fun x ↦ (hπ x).symm ▸ hC x

end Submodule

end
