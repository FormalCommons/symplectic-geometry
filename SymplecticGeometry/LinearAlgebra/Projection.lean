/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Projection

/-!
# Complementary submodules

For complementary submodules `p` and `q` of `E`, Mathlib's
`LinearMap.ofIsComplProdEquiv h : ((p →ₗ F) × (q →ₗ F)) ≃ₗ (E →ₗ F)` glues a pair of linear
maps on `p` and on `q` into one on `E`. This file gives its value,
`LinearMap.ofIsComplProdEquiv_apply`: the equivalence sends `(φ, ψ)` to `ofIsCompl h φ ψ`, the
map that is `φ` on `p` and `ψ` on `q`.

It also reads a submodule `V` of `E` in the product `p × q` through Mathlib's
`Submodule.prodEquivOfIsCompl`: the first factor `p × {0}` is the image of `p`
(`Submodule.map_prodEquivOfIsCompl_symm_eq_range_inl`), so `V` and `p` span `E` exactly when the
image of `V` and the first factor span `p × q`
(`Submodule.map_prodEquivOfIsCompl_symm_sup_range_inl_eq_top_iff`).

Finally, the projection `Submodule.projectionOnto p q h` onto `p` along `q` takes the value
`y ∈ p` at `x` exactly when `x - y ∈ q` (`Submodule.projectionOnto_apply_eq_iff_sub_mem`).
-/

public section

namespace LinearMap

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] [Module R E]
  {F : Type*} [AddCommGroup F] [Module R F] {p q : Submodule R E}

/-- The equivalence `LinearMap.ofIsComplProdEquiv` glues a pair of linear maps on complementary
submodules into the linear map `ofIsCompl h φ.1 φ.2`. -/
@[simp]
theorem ofIsComplProdEquiv_apply (h : IsCompl p q) (φ : (p →ₗ[R] F) × (q →ₗ[R] F)) :
    ofIsComplProdEquiv h φ = ofIsCompl h φ.1 φ.2 :=
  rfl

end LinearMap

namespace Submodule

variable {R : Type*} [Ring R] {E : Type*} [AddCommGroup E] [Module R E] {p q : Submodule R E}

/-- Read in the product `p × q` of complementary submodules, the submodule `p` is the first
factor `p × {0}`. -/
theorem map_prodEquivOfIsCompl_symm_eq_range_inl (h : IsCompl p q) :
    p.map ((prodEquivOfIsCompl p q h).symm : E →ₗ[R] p × q) =
      LinearMap.range (LinearMap.inl R p q) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, (prodEquivOfIsCompl_symm_apply_left p q h ⟨v, hv⟩).symm⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u, u.property, prodEquivOfIsCompl_symm_apply_left p q h u⟩

/-- **Transversality to the first factor.** For complementary submodules `p` and `q` of `E`, a
submodule `V` of `E` and `p` span `E` if and only if the image of `V` in `p × q` and the first
factor `p × {0}` span `p × q`. -/
theorem map_prodEquivOfIsCompl_symm_sup_range_inl_eq_top_iff (h : IsCompl p q)
    (V : Submodule R E) :
    V.map ((prodEquivOfIsCompl p q h).symm : E →ₗ[R] p × q) ⊔
        LinearMap.range (LinearMap.inl R p q) = ⊤ ↔ V ⊔ p = ⊤ := by
  rw [← map_prodEquivOfIsCompl_symm_eq_range_inl h, ← map_sup,
    LinearMap.map_eq_top_iff (LinearEquiv.range _), LinearEquiv.ker, sup_bot_eq]

/-- The projection onto `p` along a complement `q` sends `x` to `y ∈ p` if and only if
`x - y ∈ q`. -/
theorem projectionOnto_apply_eq_iff_sub_mem (h : IsCompl p q) {x : E} {y : p} :
    p.projectionOnto q h x = y ↔ x - y ∈ q := by
  rw [← projectionOnto_apply_eq_zero_iff h, map_sub, projectionOnto_apply_left, sub_eq_zero]

end Submodule

end
