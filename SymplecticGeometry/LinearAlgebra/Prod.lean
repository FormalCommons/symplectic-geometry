/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection

import SymplecticGeometry.LinearAlgebra.Projection

/-!
# Injectivity and surjectivity of sum maps out of a product, and submodules transverse to a factor

Two submodules `p` and `q` of `M` give the sum map `p.subtype.coprod q.subtype : p × q →ₗ[R] M`,
`(x, y) ↦ x + y`. It is injective when `p` and `q` are disjoint
(`Submodule.injective_coprod_subtype_of_disjoint`), by Mathlib's
`LinearMap.ker_coprod_of_disjoint_range`, and surjective exactly when `p ⊔ q = ⊤`
(`Submodule.surjective_coprod_subtype_iff`), by Mathlib's `Submodule.sup_eq_range`. Tau Ceti's
`Submodule.prodEquivSupOfDisjoint` packages the same map as an equivalence onto `p ⊔ q`.

Over a division ring `K`, a linear map `A : V →ₗ[K] W` and a vector `z : W` give the linear map
`A.coprod (toSpanSingleton K W z) : V × K →ₗ[K] W`, `(v, t) ↦ A v + t • z`. It is injective
exactly when `A` is injective and `z` is not in the range of `A`
(`LinearMap.injective_coprod_toSpanSingleton_iff`).

A submodule `V` of `M₁ × M₂` with `V ⊔ (M₁ × {0}) = ⊤`, and a complement `C` in `M₁` of
`W = {x | (x, 0) ∈ V}`, give the map `V → W × M₂`, `v ↦ (π v.1, v.2)`, with `π` the projection
onto `W` along `C`. It is bijective (`Submodule.bijective_projectionOnto_prodMap_comp_subtype`).
Hence `V ∩ (C × M₂)` is the graph of a unique linear map `σ : M₂ → M₁`
(`Submodule.existsUnique_linearMap_mem_and_prodMk_mem`), and every `v ∈ V` splits as
`v.1 = π v.1 + σ v.2` (`Submodule.fst_eq_projectionOnto_add_of_mem`).

If `V` contains the graph `{(τ z, z)}` of a linear map `τ : M₂ → M₁`, then `V` is transverse to
`M₁ × {0}`, since `(x, z) = (τ z, z) + (x - τ z, 0)`
(`Submodule.sup_range_inl_eq_top_of_forall_prodMk_mem`). For a complement `C` of `W`, the map
`σ z = p (τ z)`, with `p` the projection onto `C` along `W`, satisfies `σ z ∈ C` and
`(σ z, z) ∈ V` (`Submodule.projection_apply_mem_and_prodMk_mem`), so it is the map `σ` above.
-/

public section

open Function

/-- The sum map `p × q → M`, `(x, y) ↦ x + y`, of disjoint submodules is injective. -/
theorem Submodule.injective_coprod_subtype_of_disjoint {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {p q : Submodule R M} (h : Disjoint p q) :
    Injective (p.subtype.coprod q.subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _
    (by rwa [range_subtype, range_subtype]), ker_subtype, ker_subtype, prod_bot]

/-- The sum map `p × q → M`, `(x, y) ↦ x + y`, is surjective exactly when `p ⊔ q = ⊤`. -/
theorem Submodule.surjective_coprod_subtype_iff {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (p q : Submodule R M) :
    Surjective (p.subtype.coprod q.subtype) ↔ p ⊔ q = ⊤ := by
  rw [← LinearMap.range_eq_top, sup_eq_range]

/-- Over a division ring, the map `(v, t) ↦ A v + t • z` is injective exactly when `A` is
injective and `z` is not in the range of `A`. -/
theorem LinearMap.injective_coprod_toSpanSingleton_iff {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (A : V →ₗ[K] W) (z : W) :
    Injective (A.coprod (LinearMap.toSpanSingleton K W z)) ↔
      Injective A ∧ z ∉ LinearMap.range A := by
  simp only [injective_iff_map_eq_zero, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
    Prod.forall, Prod.mk_eq_zero, LinearMap.mem_range, not_exists]
  refine ⟨fun h ↦ ⟨fun v hv ↦ (h v 0 (by simp [hv])).1, fun v hv ↦ ?_⟩,
    fun ⟨h, hz⟩ v t hvt ↦ ?_⟩
  · have := (h v (-1) (by simp [hv])).2
    simp at this
  · by_cases ht : t = 0
    · subst ht
      exact ⟨h v (by simpa using hvt), rfl⟩
    · refine absurd ?_ (hz (-t⁻¹ • v))
      rw [map_smul, eq_neg_of_add_eq_zero_left hvt, smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ ht, one_smul]

/-- For a submodule `V` of `M₁ × M₂` transverse to `M₁ × {0}`, and a complement `C` in `M₁` of
`W = {x | (x, 0) ∈ V}`, the map `V → W × M₂`, `v ↦ (π v.1, v.2)`, with `π` the projection onto
`W` along `C`, is bijective. -/
theorem Submodule.bijective_projectionOnto_prodMap_comp_subtype {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {V : Submodule R (M₁ × M₂)}
    (hV : V ⊔ LinearMap.range (LinearMap.inl R M₁ M₂) = ⊤) {C : Submodule R M₁}
    (hC : IsCompl (V.comap (LinearMap.inl R M₁ M₂)) C) :
    Bijective (((V.comap (LinearMap.inl R M₁ M₂)).projectionOnto C hC).prodMap LinearMap.id ∘ₗ
      V.subtype) := by
  set W := V.comap (LinearMap.inl R M₁ M₂)
  have hW : ∀ x : W, ((x : M₁), (0 : M₂)) ∈ V := fun x ↦ x.property
  refine ⟨?_, fun ⟨w, u⟩ ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨⟨x, y⟩, hv⟩ h
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, comp_apply, subtype_apply,
      LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk_eq_zero,
      projectionOnto_apply_eq_zero_iff] at h
    obtain ⟨hxC, rfl⟩ := h
    have hxW : x ∈ W := hv
    have hx : x = 0 := (disjoint_def.1 hC.disjoint) x hxW hxC
    subst hx
    rfl
  · have hu : ((0 : M₁), u) ∈ V ⊔ LinearMap.range (LinearMap.inl R M₁ M₂) := hV ▸ mem_top
    obtain ⟨y, hy, _, ⟨x, rfl⟩, hyx⟩ := mem_sup.1 hu
    have hy2 : y.2 = u := by simpa using congrArg Prod.snd hyx
    set π := W.projectionOnto C hC
    refine ⟨⟨y - ((π y.1 : M₁), 0) + ((w : M₁), 0), V.add_mem (V.sub_mem hy (hW _)) (hW _)⟩, ?_⟩
    simp [π, hy2, projectionOnto_apply_left, - coe_projectionOnto_apply]


/-- Let `C` be a complement in `M₁` of `W = {x | (x, 0) ∈ V}`, with `π` the projection onto `W`
along `C`, and let `σ : M₂ → M₁` be a linear map with `σ z ∈ C` and `(σ z, z) ∈ V` for every `z`.
Then every `v ∈ V` satisfies `v.1 = π v.1 + σ v.2`. -/
theorem Submodule.fst_eq_projectionOnto_add_of_mem {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {V : Submodule R (M₁ × M₂)}
    {C : Submodule R M₁} (hC : IsCompl (V.comap (LinearMap.inl R M₁ M₂)) C)
    {σ : M₂ →ₗ[R] M₁} (hσ : ∀ z, σ z ∈ C ∧ (σ z, z) ∈ V) {v : M₁ × M₂} (hv : v ∈ V) :
    v.1 = ((V.comap (LinearMap.inl R M₁ M₂)).projectionOnto C hC v.1 : M₁) + σ v.2 := by
  set W := V.comap (LinearMap.inl R M₁ M₂)
  set π := W.projectionOnto C hC
  set x := v.1 - π v.1 - σ v.2
  have hxW : x ∈ W := by
    have h : v - (((π v.1 : W) : M₁), 0) - (σ v.2, v.2) ∈ V :=
      V.sub_mem (V.sub_mem hv (π v.1).property) (hσ v.2).2
    rw [mem_comap, LinearMap.inl_apply]
    convert h using 1
    ext <;> simp [x]
  have hπ : v.1 - π v.1 ∈ C := (projectionOnto_apply_eq_iff_sub_mem hC).1 rfl
  have hx : x = 0 := (disjoint_def.1 hC.disjoint) x hxW (C.sub_mem hπ (hσ v.2).1)
  rw [← sub_eq_zero, ← sub_sub, ← hx]

/-- For a submodule `V` of `M₁ × M₂` transverse to `M₁ × {0}`, and a complement `C` in `M₁` of
`W = {x | (x, 0) ∈ V}`, there is exactly one linear map `σ : M₂ → M₁` with `σ z ∈ C` and
`(σ z, z) ∈ V` for every `z`: its graph is `V ∩ (C × M₂)`. -/
theorem Submodule.existsUnique_linearMap_mem_and_prodMk_mem {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {V : Submodule R (M₁ × M₂)}
    (hV : V ⊔ LinearMap.range (LinearMap.inl R M₁ M₂) = ⊤) {C : Submodule R M₁}
    (hC : IsCompl (V.comap (LinearMap.inl R M₁ M₂)) C) :
    ∃! σ : M₂ →ₗ[R] M₁, ∀ z, σ z ∈ C ∧ (σ z, z) ∈ V := by
  set e := LinearEquiv.ofBijective _ (bijective_projectionOnto_prodMap_comp_subtype hV hC)
  have he : ∀ z, ((e.symm (0, z) : V) : M₁ × M₂).1 ∈ C ∧
      ((e.symm (0, z) : V) : M₁ × M₂).2 = z := fun z ↦ by
    have h := e.apply_symm_apply (0, z)
    simp only [e, LinearEquiv.ofBijective_apply, LinearMap.coe_comp, comp_apply, subtype_apply,
      LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk.injEq,
      projectionOnto_apply_eq_zero_iff] at h
    exact h
  set σ := LinearMap.fst R M₁ M₂ ∘ₗ V.subtype ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inr R _ M₂
  have hσ : ∀ z, σ z ∈ C ∧ (σ z, z) ∈ V := fun z ↦ by
    have h : ((e.symm (0, z) : V) : M₁ × M₂) = (σ z, z) := Prod.ext (by simp [σ]) (he z).2
    exact ⟨by simpa [h] using (he z).1, h ▸ (e.symm (0, z)).property⟩
  refine ⟨σ, hσ, fun σ' hσ' ↦ LinearMap.ext fun z ↦ ?_⟩
  have h := fst_eq_projectionOnto_add_of_mem hC hσ' (hσ z).2
  rwa [projectionOnto_apply_of_mem_right hC (hσ z).1, ZeroMemClass.coe_zero, zero_add,
    eq_comm] at h

/-- A submodule `V` of `M₁ × M₂` that contains the graph `{(τ z, z)}` of a linear map
`τ : M₂ → M₁` is transverse to `M₁ × {0}`. -/
theorem Submodule.sup_range_inl_eq_top_of_forall_prodMk_mem {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {V : Submodule R (M₁ × M₂)}
    {τ : M₂ →ₗ[R] M₁} (hτ : ∀ z, (τ z, z) ∈ V) :
    V ⊔ LinearMap.range (LinearMap.inl R M₁ M₂) = ⊤ := by
  refine eq_top_iff.2 fun ⟨x, z⟩ _ ↦
    mem_sup.2 ⟨(τ z, z), hτ z, (x - τ z, 0), ⟨x - τ z, rfl⟩, ?_⟩
  simp

/-- Let `V` be a submodule of `M₁ × M₂` that contains the graph `{(τ z, z)}` of a linear map
`τ : M₂ → M₁`, and let `C` be a complement in `M₁` of `W = {x | (x, 0) ∈ V}`. Then the projection
`σ z` of `τ z` onto `C` along `W` satisfies `σ z ∈ C` and `(σ z, z) ∈ V`. -/
theorem Submodule.projection_apply_mem_and_prodMk_mem {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {V : Submodule R (M₁ × M₂)}
    {C : Submodule R M₁} (hC : IsCompl (V.comap (LinearMap.inl R M₁ M₂)) C) {τ : M₂ →ₗ[R] M₁}
    (hτ : ∀ z, (τ z, z) ∈ V) (z : M₂) :
    C.projection _ hC.symm (τ z) ∈ C ∧ (C.projection _ hC.symm (τ z), z) ∈ V := by
  refine ⟨projection_apply_mem _ _, ?_⟩
  have hW : LinearMap.inl R M₁ M₂ (τ z - C.projection _ hC.symm (τ z)) ∈ V :=
    sub_projection_mem hC.symm (τ z)
  convert V.sub_mem (hτ z) hW using 1
  simp

end
