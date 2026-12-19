/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.Union
import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.OpenEmbedding

/-!
# Local orientability of the union of two implicit atlases with one index set

Let `𝒜₁` and `𝒜₂` be implicit atlases with boundary of the same virtual dimension on `X₁` and
`X₂`, with the same index set, groups and obstruction spaces, and `𝒜₁.union 𝒜₂` their union on
`X₁ ⊕ X₂` (`TauCeti.ImplicitAtlasWithBoundary.union`). This file proves that the union is locally
orientable, in the sense of `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable`, exactly when
both atlases are.

Both conditions of local orientability are checked one summand at a time.

* **Off the boundary.** The first summand `X₁_I` is open in `X₁_I ⊕ X₂_I`, and an element `g` of
  `Γ_I` acts on it as it acts in `𝒜₁`, so `g` acts on the local homology of the union at a point
  `x` of `X₁_I` as it acts on that of `X₁_I`
  (`TauCeti.ImplicitAtlas.forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding`). The group
  `Γ_I`, its representation on `E_I` and the expected dimension `d + dim E_I` are the same for
  the union and for `𝒜₁`, so the two conditions at `x` agree. Symmetrically for `X₂_I`.
* **On the boundary atlas.** The boundary `∂X₁_I` is open in the boundary `∂X₁_I ⊕ ∂X₂_I` of the
  union, as the preimage of the open summand `X₁_I`, and the same argument applies to the
  boundary atlases.

The converse directions are instances of
`TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.of_isOpenEmbedding`, along `Sum.inl` and
`Sum.inr`.

The proof follows Tau Ceti's `TauCeti.ImplicitAtlas.IsLocallyOrientable.sum`,
`TauCeti.ImplicitAtlas.IsLocallyOrientable.of_sum_left` and
`TauCeti.ImplicitAtlas.isLocallyOrientable_sum_iff` for the disjoint union `sum`, indexed by
`A₁ ⊕ A₂`; with one index set no comparison of groups or determinants is needed.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.union`: the union of locally orientable
  atlases is locally orientable.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.of_union_left`,
  `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.of_union_right`: if the union is locally
  orientable, so are the two atlases.
* `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_union_iff`: the two together.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.2 and §5.2.
-/

public section

open CategoryTheory Set Topology

universe w

namespace TauCeti

namespace ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d : ℤ} {𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d}
  {𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d}

/-- **The union of locally orientable atlases with boundary is locally orientable.** For
locally orientable implicit atlases with boundary `𝒜₁` and `𝒜₂` of the same virtual dimension,
with the same index set, groups and obstruction spaces, and thickenings in one universe, the union
`𝒜₁.union 𝒜₂` on `X₁ ⊕ X₂` is locally orientable. -/
theorem IsLocallyOrientable.union (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) :
    (𝒜₁.union 𝒜₂).IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 ⟨fun I z hz hzb hz₀ ↦ ?_,
    ImplicitAtlas.isLocallyOrientable_iff.2 fun I z hz hz₀ ↦ ?_⟩
  · -- Off the boundary: a point of `X₁_I ⊕ X₂_I` lies in one of the two summands.
    obtain x | y := z
    · exact (ImplicitAtlas.forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding ρ d
        IsOpenEmbedding.inl (ImplicitAtlas.unionAct_inl I) x).2 <|
          (isLocallyOrientable_iff.1 h₁).1 I x ((inl_mem_regLocus_union 𝒜₁ 𝒜₂).1 hz)
            ((inl_mem_boundary_union 𝒜₁ 𝒜₂).not.1 hzb)
            ((inl_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hz₀)
    · exact (ImplicitAtlas.forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding ρ d
        IsOpenEmbedding.inr (ImplicitAtlas.unionAct_inr I) y).2 <|
          (isLocallyOrientable_iff.1 h₂).1 I y ((inr_mem_regLocus_union 𝒜₁ 𝒜₂).1 hz)
            ((inr_mem_boundary_union 𝒜₁ 𝒜₂).not.1 hzb)
            ((inr_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hz₀)
  · -- On the boundary atlas: a point of `∂X₁_I ⊕ ∂X₂_I` lies in one of the two summands.
    rw [regLocus_boundaryAtlas, mem_preimage] at hz
    rw [mem_kuranishiZeroSet_boundaryAtlas] at hz₀
    obtain ⟨x | y, hzb⟩ := z
    · have hxb := (inl_mem_boundary_union 𝒜₁ 𝒜₂).1 hzb
      exact (ImplicitAtlas.forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding ρ (d - 1)
        (T := fun I ↦ (𝒜₁.union 𝒜₂).boundary I) (T' := fun I ↦ 𝒜₁.boundary I)
        (act := ImplicitAtlas.restrictAct (ImplicitAtlas.unionAct act₁ act₂)
          (𝒜₁.union 𝒜₂).boundary (𝒜₁.union 𝒜₂).act_mem_boundary)
        (act' := ImplicitAtlas.restrictAct act₁ 𝒜₁.boundary 𝒜₁.act_mem_boundary)
        (isOpenEmbedding_inl_boundary_union 𝒜₁ 𝒜₂ I) (fun g z ↦ Subtype.ext <| by
          simp only [ImplicitAtlas.coe_restrictAct_apply, ImplicitAtlas.unionAct_inl])
        ⟨x, hxb⟩).2 <|
          ImplicitAtlas.isLocallyOrientable_iff.1 h₁.boundaryAtlas I ⟨x, hxb⟩
            (by rw [regLocus_boundaryAtlas]; exact (inl_mem_regLocus_union 𝒜₁ 𝒜₂).1 hz)
            ((mem_kuranishiZeroSet_boundaryAtlas _).2
              ((inl_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hz₀))
    · have hyb := (inr_mem_boundary_union 𝒜₁ 𝒜₂).1 hzb
      exact (ImplicitAtlas.forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding ρ (d - 1)
        (T := fun I ↦ (𝒜₁.union 𝒜₂).boundary I) (T' := fun I ↦ 𝒜₂.boundary I)
        (act := ImplicitAtlas.restrictAct (ImplicitAtlas.unionAct act₁ act₂)
          (𝒜₁.union 𝒜₂).boundary (𝒜₁.union 𝒜₂).act_mem_boundary)
        (act' := ImplicitAtlas.restrictAct act₂ 𝒜₂.boundary 𝒜₂.act_mem_boundary)
        (isOpenEmbedding_inr_boundary_union 𝒜₁ 𝒜₂ I) (fun g z ↦ Subtype.ext <| by
          simp only [ImplicitAtlas.coe_restrictAct_apply, ImplicitAtlas.unionAct_inr])
        ⟨y, hyb⟩).2 <|
          ImplicitAtlas.isLocallyOrientable_iff.1 h₂.boundaryAtlas I ⟨y, hyb⟩
            (by rw [regLocus_boundaryAtlas]; exact (inr_mem_regLocus_union 𝒜₁ 𝒜₂).1 hz)
            ((mem_kuranishiZeroSet_boundaryAtlas _).2
              ((inr_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hz₀))

/-- If the union `𝒜₁.union 𝒜₂` of two atlases with boundary is locally orientable, then so is the
first atlas `𝒜₁`. -/
theorem IsLocallyOrientable.of_union_left (h : (𝒜₁.union 𝒜₂).IsLocallyOrientable) :
    𝒜₁.IsLocallyOrientable :=
  h.of_isOpenEmbedding (fun _ ↦ Sum.inl) (fun _ ↦ .inl) ImplicitAtlas.unionAct_inl
    (fun _ _ ↦ (inl_mem_regLocus_union 𝒜₁ 𝒜₂).2)
    (fun _ _ ↦ (inl_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).2) fun _ _ ↦ inl_mem_boundary_union 𝒜₁ 𝒜₂

/-- If the union `𝒜₁.union 𝒜₂` of two atlases with boundary is locally orientable, then so is the
second atlas `𝒜₂`. -/
theorem IsLocallyOrientable.of_union_right (h : (𝒜₁.union 𝒜₂).IsLocallyOrientable) :
    𝒜₂.IsLocallyOrientable :=
  h.of_isOpenEmbedding (fun _ ↦ Sum.inr) (fun _ ↦ .inr) ImplicitAtlas.unionAct_inr
    (fun _ _ ↦ (inr_mem_regLocus_union 𝒜₁ 𝒜₂).2)
    (fun _ _ ↦ (inr_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).2) fun _ _ ↦ inr_mem_boundary_union 𝒜₁ 𝒜₂

/-- **The union of two atlases with boundary is locally orientable exactly when both atlases
are.** For implicit atlases with boundary `𝒜₁` and `𝒜₂` of the same virtual dimension, with the
same index set, groups and obstruction spaces, and thickenings in one universe, the union
`𝒜₁.union 𝒜₂` on `X₁ ⊕ X₂` is locally orientable if and only if `𝒜₁` and `𝒜₂` are. -/
@[simp]
theorem isLocallyOrientable_union_iff :
    (𝒜₁.union 𝒜₂).IsLocallyOrientable ↔ 𝒜₁.IsLocallyOrientable ∧ 𝒜₂.IsLocallyOrientable :=
  ⟨fun h ↦ ⟨h.of_union_left, h.of_union_right⟩, fun h ↦ h.1.union h.2⟩
end ImplicitAtlasWithBoundary

end TauCeti

end
