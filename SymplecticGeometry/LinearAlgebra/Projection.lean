/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SymplecticGeometry.LinearAlgebra.FiniteDimensional.Submodule

/-!
# Complementary submodules

For complementary submodules `p` and `q` of `E`, Mathlib's
`LinearMap.ofIsComplProdEquiv h : ((p →ₗ F) × (q →ₗ F)) ≃ₗ (E →ₗ F)` glues a pair of linear
maps on `p` and on `q` into one on `E`. This file gives its value,
`LinearMap.ofIsComplProdEquiv_apply`: the equivalence sends `(φ, ψ)` to `ofIsCompl h φ ψ`, the
map that is `φ` on `p` and `ψ` on `q`. For an idempotent linear map `p`, the vector `v - p v`
lies in the kernel of `p` (`LinearMap.IsIdempotentElem.sub_apply_mem_ker`).

It also reads a submodule `V` of `E` in the product `p × q` through Mathlib's
`Submodule.prodEquivOfIsCompl`: the first factor `p × {0}` is the image of `p`
(`Submodule.map_prodEquivOfIsCompl_symm_eq_range_inl`), so `V` and `p` span `E` exactly when the
image of `V` and the first factor span `p × q`
(`Submodule.map_prodEquivOfIsCompl_symm_sup_range_inl_eq_top_iff`).

Finally, the projection `Submodule.projectionOnto p q h` onto `p` along `q` takes the value
`y ∈ p` at `x` exactly when `x - y ∈ q` (`Submodule.projectionOnto_apply_eq_iff_sub_mem`).

Over a division ring, for complementary subspaces `p` and `q` of a finite-dimensional `E` and a
subspace `t` of a finite-dimensional `F` of complementary dimension to `q` and with
`dim p ≤ dim t`, some injective linear map `E → F` sends `q` onto a complement of `t`
(`Submodule.exists_injective_isCompl_map`): glue an injective map `p → t` with an isomorphism of
`q` onto a complement of `t`.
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

/-- An idempotent linear map `p` kills `v - p v`: this vector is the component of `v` in the
kernel of `p`, along the range of `p`. -/
theorem IsIdempotentElem.sub_apply_mem_ker {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {p : M →ₗ[R] M} (hp : IsIdempotentElem p) (v : M) : v - p v ∈ LinearMap.ker p :=
  sub_mem_ker_iff.2 (IsIdempotentElem.mem_range_iff hp |>.1 ⟨v, rfl⟩).symm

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

/-- **Sending a subspace onto a complement.** Let `p` and `q` be complementary subspaces of a
finite-dimensional space `E` over a division ring, and `t` a subspace of a finite-dimensional `F`
with `dim p ≤ dim t` and `dim q + dim t = dim F`. Then some injective linear map `E → F` sends
`q` onto a complement of `t`. -/
theorem exists_injective_isCompl_map {K E F : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    {p q : Submodule K E} (h : IsCompl p q) {t : Submodule K F}
    (hp : Module.finrank K p ≤ Module.finrank K t)
    (hq : Module.finrank K q + Module.finrank K t = Module.finrank K F) :
    ∃ A : E →ₗ[K] F, Function.Injective A ∧ IsCompl t (q.map A) := by
  obtain ⟨c, htc⟩ := t.exists_isCompl
  obtain ⟨φ, hφ⟩ := finrank_le_iff_exists_linearMap.1 hp
  obtain ⟨ψ, hψ, hψc⟩ := c.exists_linearMap_injective_range_eq (F := q)
    (by have := finrank_add_eq_of_isCompl htc; omega)
  have hmap : q.map (LinearMap.ofIsCompl h (t.subtype ∘ₗ φ) ψ) = c := by
    have h1 : LinearMap.ofIsCompl h (t.subtype ∘ₗ φ) ψ ∘ₗ q.subtype = ψ := by ext; simp
    calc q.map (LinearMap.ofIsCompl h (t.subtype ∘ₗ φ) ψ)
        = LinearMap.range (LinearMap.ofIsCompl h (t.subtype ∘ₗ φ) ψ ∘ₗ q.subtype) := by
          rw [LinearMap.range_comp, range_subtype]
        _ = c := by rw [h1, hψc]
  refine ⟨_, ?_, hmap ▸ htc⟩
  -- `ofIsCompl h f g` is `f.coprod g` after the splitting `E ≃ p × q`, and the `coprod` of two
  -- injective maps with disjoint ranges is injective.
  rw [LinearMap.ofIsCompl, LinearMap.coe_comp]
  refine Function.Injective.comp ?_ (prodEquivOfIsCompl p q h).symm.injective
  have hd : Disjoint (LinearMap.range (t.subtype ∘ₗ φ)) (LinearMap.range ψ) :=
    htc.disjoint.mono ((LinearMap.range_comp_le_range _ _).trans (range_subtype t).le) hψc.le
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ hd,
    LinearMap.ker_eq_bot.2 hψ, LinearMap.ker_comp, ker_subtype, comap_bot,
    LinearMap.ker_eq_bot.2 hφ, prod_bot]

end Submodule

end
