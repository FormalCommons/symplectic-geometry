/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.Projection

/-!
# Projections along the orthogonal of a subspace for a bilinear form

Let `B` be a bilinear form on a module `M` over a commutative ring and `W` a submodule that is
complementary to its `B`-orthogonal. This file characterizes the projection onto `W` along the
`B`-orthogonal of `W`: it sends `v` to the unique `w ∈ W` with `B u w = B u v` for all `u ∈ W`
(`LinearMap.BilinForm.projection_orthogonal_eq_iff`). It also compares the orthogonals of `W`
for two forms: forms that agree on `W × M` have the same orthogonal of `W`
(`LinearMap.BilinForm.orthogonal_eq_orthogonal_of_forall`), and for forms that agree on `W × W`
the converse holds when `W` and its orthogonal span `M`
(`LinearMap.BilinForm.orthogonal_eq_orthogonal_iff`). A surjective linear map that carries one
form to another maps orthogonals onto orthogonals
(`LinearMap.BilinForm.map_orthogonal_of_surjective`). In finite dimension, a form whose
quadratic form is anisotropic, such as a positive definite symmetric form, makes every subspace
complementary to its orthogonal (`LinearMap.BilinForm.isCompl_orthogonal_of_anisotropic'`). A
subspace that meets its orthogonal only in `0` is complementary to it
(`LinearMap.BilinForm.isCompl_orthogonal_of_disjoint`) and meets the kernel of the form only in
`0` (`LinearMap.BilinForm.inf_ker_eq_bot_of_disjoint_orthogonal`).
-/

public section

namespace LinearMap.BilinForm

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The projection onto a subspace `W` along its `B`-orthogonal sends `v` to `w` exactly when `w`
lies in `W` and pairs with every vector of `W` as `v` does: `B u w = B u v` for all `u ∈ W`. -/
theorem projection_orthogonal_eq_iff (B : LinearMap.BilinForm R M) {W : Submodule R M}
    (h : IsCompl W (B.orthogonal W)) (v w : M) :
    W.projection (B.orthogonal W) h v = w ↔ w ∈ W ∧ ∀ u ∈ W, B u w = B u v := by
  have hsub (v w : M) : v - w ∈ B.orthogonal W ↔ ∀ u ∈ W, B u w = B u v := by
    simp only [mem_orthogonal_iff, map_sub, sub_eq_zero]
    exact forall₂_congr fun _ _ ↦ eq_comm
  constructor
  · rintro rfl
    exact ⟨Submodule.projection_apply_mem h v, (hsub _ _).mp (Submodule.sub_projection_mem h v)⟩
  · rintro ⟨hw, hwv⟩
    exact Submodule.projection_apply_eq_of_mem_of_sub_mem h hw ((hsub v w).mpr hwv)

end CommRing

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Two bilinear forms that agree on `W × M` have the same orthogonal of `W`. -/
theorem orthogonal_eq_orthogonal_of_forall {B₁ B₂ : LinearMap.BilinForm R M} {W : Submodule R M}
    (h : ∀ w ∈ W, ∀ v, B₁ w v = B₂ w v) : B₁.orthogonal W = B₂.orthogonal W := by
  ext v
  simp only [mem_orthogonal_iff]
  exact forall₂_congr fun w hw ↦ by rw [h w hw v]

/-- Two bilinear forms that agree on `W × W` have the same orthogonal of `W` exactly when they
agree on `W × M`, provided `W` and its `B₁`-orthogonal span `M`. -/
theorem orthogonal_eq_orthogonal_iff {B₁ B₂ : LinearMap.BilinForm R M} {W : Submodule R M}
    (hW : ∀ w ∈ W, ∀ w' ∈ W, B₁ w w' = B₂ w w') (hc : Codisjoint W (B₁.orthogonal W)) :
    B₁.orthogonal W = B₂.orthogonal W ↔ ∀ w ∈ W, ∀ v, B₁ w v = B₂ w v := by
  refine ⟨fun h w hw v ↦ ?_, orthogonal_eq_orthogonal_of_forall⟩
  obtain ⟨w', u, hw', hu, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hc v
  have hu₂ : u ∈ B₂.orthogonal W := h ▸ hu
  rw [map_add, map_add, (mem_orthogonal_iff.1 hu) w hw, (mem_orthogonal_iff.1 hu₂) w hw,
    hW w hw w' hw']

/-- A surjective linear map `f` that carries the form `B` to the form `B'`, in the sense that
`B' (f v) (f w) = B v w`, maps the `B`-orthogonal of `W` onto the `B'`-orthogonal of `f(W)`. -/
theorem map_orthogonal_of_surjective {M' : Type*} [AddCommMonoid M'] [Module R M']
    {B : LinearMap.BilinForm R M} {B' : LinearMap.BilinForm R M'} {f : M →ₗ[R] M'}
    (hf : Function.Surjective f) (h : ∀ v w, B' (f v) (f w) = B v w) (W : Submodule R M) :
    (B.orthogonal W).map f = B'.orthogonal (W.map f) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (h w v).trans (hv w hw)
  · intro hu
    obtain ⟨v, rfl⟩ := hf u
    exact ⟨v, fun w hw ↦ (h w v).symm.trans (hu _ ⟨w, hw, rfl⟩), rfl⟩

end CommSemiring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In finite dimension, a subspace `W` that meets its `B`-orthogonal only in `0` is
complementary to it, for any bilinear form `B`, symmetric or not. Mathlib's
`LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint` gives this for a reflexive form. -/
theorem isCompl_orthogonal_of_disjoint {B : LinearMap.BilinForm K V} {W : Submodule K V}
    (h : Disjoint W (B.orthogonal W)) : IsCompl W (B.orthogonal W) :=
  (Submodule.isCompl_iff_disjoint _ _
    ((finrank_add_finrank_orthogonal' W).symm ▸ le_self_add)).2 h

/-- In finite dimension, if the quadratic form `x ↦ B x x` of `B` is anisotropic, then every
subspace `W` is complementary to its `B`-orthogonal. This applies to a symmetric form whose
quadratic form is positive definite, through `QuadraticMap.PosDef.anisotropic`. Unlike Tau Ceti's
`LinearMap.BilinForm.isCompl_orthogonal_of_anisotropic`, it does not ask `B` to be reflexive. -/
theorem isCompl_orthogonal_of_anisotropic' {B : LinearMap.BilinForm K V}
    (hBa : B.toQuadraticMap.Anisotropic) (W : Submodule K V) : IsCompl W (B.orthogonal W) :=
  isCompl_orthogonal_of_disjoint <|
    Submodule.disjoint_def.2 fun v hv hv' ↦ hBa v <| by
      rw [LinearMap.BilinMap.toQuadraticMap_apply]
      exact mem_orthogonal_iff.1 hv' v hv

/-- In finite dimension, a subspace `W` that meets its `B`-orthogonal only in `0` meets the
kernel of `B`, the vectors `v` with `B v = 0`, only in `0`. -/
theorem inf_ker_eq_bot_of_disjoint_orthogonal {B : LinearMap.BilinForm K V} {W : Submodule K V}
    (h : Disjoint W (B.orthogonal W)) : W ⊓ LinearMap.ker B = ⊥ := by
  have hk := finrank_add_finrank_orthogonal' (B := B) W
  have hle := Submodule.finrank_add_finrank_le_of_disjoint h
  exact Submodule.finrank_eq_zero.mp (by omega)

end Field

end LinearMap.BilinForm

end
