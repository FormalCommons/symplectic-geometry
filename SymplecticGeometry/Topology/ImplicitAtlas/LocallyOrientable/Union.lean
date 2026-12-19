/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.Union
import Mathlib.Topology.LocalAtTarget
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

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
  (`TauCeti.localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding`). The group `Γ_I`, its
  representation on `E_I` and the expected dimension `d + dim E_I` are the same for the union and
  for `𝒜₁`, so the two conditions at `x` agree. Symmetrically for `X₂_I`.
* **On the boundary atlas.** The boundary `∂X₁_I` is open in the boundary `∂X₁_I ⊕ ∂X₂_I` of the
  union, as the preimage of the open summand `X₁_I`, and the same argument applies to the
  boundary atlases.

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

variable (𝒜₁ 𝒜₂) in
/-- The boundary `∂X₁_I` of `𝒜₁` is an open subspace of the boundary of the union, through
`Sum.inl`. -/
private theorem isOpenEmbedding_boundary_inl (I : Finset A) :
    IsOpenEmbedding fun x : 𝒜₁.boundary I ↦
      (⟨.inl x, (inl_mem_boundary_union 𝒜₁ 𝒜₂).2 x.property⟩ : (𝒜₁.union 𝒜₂).boundary I) :=
  (((𝒜₁.union 𝒜₂).boundary I).restrictPreimage_isOpenEmbedding IsOpenEmbedding.inl).comp
    (Homeomorph.setCongr (ext fun _ ↦ (inl_mem_boundary_union 𝒜₁ 𝒜₂).symm)).isOpenEmbedding

variable (𝒜₁ 𝒜₂) in
/-- The boundary `∂X₂_I` of `𝒜₂` is an open subspace of the boundary of the union, through
`Sum.inr`. -/
private theorem isOpenEmbedding_boundary_inr (I : Finset A) :
    IsOpenEmbedding fun y : 𝒜₂.boundary I ↦
      (⟨.inr y, (inr_mem_boundary_union 𝒜₁ 𝒜₂).2 y.property⟩ : (𝒜₁.union 𝒜₂).boundary I) :=
  (((𝒜₁.union 𝒜₂).boundary I).restrictPreimage_isOpenEmbedding IsOpenEmbedding.inr).comp
    (Homeomorph.setCongr (ext fun _ ↦ (inr_mem_boundary_union 𝒜₁ 𝒜₂).symm)).isOpenEmbedding

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- Off the boundary, at a point `x` of the first summand, an element `g` of `Γ_I` fixing `x` acts
on the local homology of the union at `x` by an integer `c` exactly when it acts on that of
`X₁_I` at `x` by `c`. -/
private theorem interior_inl_iff {I : Finset A} (x : T₁ I) (g : (α : I) → Γ α)
    (hg : act₁ I g x = x) (n : ℕ) (c : ℤ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (ImplicitAtlas.unionAct act₁ act₂ I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq
          ((ImplicitAtlas.unionAct_inl I g x).trans (congrArg Sum.inl hg))) n = c • 𝟙 _ ↔
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act₁ I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n = c • 𝟙 _ :=
  localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding _ IsOpenEmbedding.inl x
    (ImplicitAtlas.unionAct_inl I g) _ _ n c

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- Off the boundary, at a point `y` of the second summand, an element `g` of `Γ_I` fixing `y`
acts on the local homology of the union at `y` by an integer `c` exactly when it acts on that of
`X₂_I` at `y` by `c`. -/
private theorem interior_inr_iff {I : Finset A} (y : T₂ I) (g : (α : I) → Γ α)
    (hg : act₂ I g y = y) (n : ℕ) (c : ℤ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (ImplicitAtlas.unionAct act₁ act₂ I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq
          ((ImplicitAtlas.unionAct_inr I g y).trans (congrArg Sum.inr hg))) n = c • 𝟙 _ ↔
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act₂ I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n = c • 𝟙 _ :=
  localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding _ IsOpenEmbedding.inr y
    (ImplicitAtlas.unionAct_inr I g) _ _ n c

/-- On the boundary, at a point `x` of `∂X₁_I`, an element `g` of `Γ_I` fixing `x` acts on the
local homology of the boundary of the union at `x` by an integer `c` exactly when it acts on that
of `∂X₁_I` at `x` by `c`. -/
private theorem boundary_inl_iff {I : Finset A} (x : 𝒜₁.boundary I) (g : (α : I) → Γ α)
    (hg : ImplicitAtlas.restrictAct act₁ 𝒜₁.boundary 𝒜₁.act_mem_boundary I g x = x)
    (hg' : ImplicitAtlas.restrictAct (ImplicitAtlas.unionAct act₁ act₂) (𝒜₁.union 𝒜₂).boundary
      (𝒜₁.union 𝒜₂).act_mem_boundary I g ⟨.inl x, (inl_mem_boundary_union 𝒜₁ 𝒜₂).2 x.property⟩ =
        ⟨.inl x, (inl_mem_boundary_union 𝒜₁ 𝒜₂).2 x.property⟩) (n : ℕ) (c : ℤ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (ImplicitAtlas.restrictAct (ImplicitAtlas.unionAct act₁ act₂) (𝒜₁.union 𝒜₂).boundary
          (𝒜₁.union 𝒜₂).act_mem_boundary I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg') n = c • 𝟙 _ ↔
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (ImplicitAtlas.restrictAct act₁ 𝒜₁.boundary 𝒜₁.act_mem_boundary I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n = c • 𝟙 _ :=
  localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding _ (isOpenEmbedding_boundary_inl 𝒜₁ 𝒜₂ I)
    x (fun z ↦ Subtype.ext <| by
      simp only [Homeomorph.coe_toContinuousMap, ImplicitAtlas.coe_restrictAct_apply,
        ImplicitAtlas.unionAct_inl]) _ _ n c

/-- On the boundary, at a point `y` of `∂X₂_I`, an element `g` of `Γ_I` fixing `y` acts on the
local homology of the boundary of the union at `y` by an integer `c` exactly when it acts on that
of `∂X₂_I` at `y` by `c`. -/
private theorem boundary_inr_iff {I : Finset A} (y : 𝒜₂.boundary I) (g : (α : I) → Γ α)
    (hg : ImplicitAtlas.restrictAct act₂ 𝒜₂.boundary 𝒜₂.act_mem_boundary I g y = y)
    (hg' : ImplicitAtlas.restrictAct (ImplicitAtlas.unionAct act₁ act₂) (𝒜₁.union 𝒜₂).boundary
      (𝒜₁.union 𝒜₂).act_mem_boundary I g ⟨.inr y, (inr_mem_boundary_union 𝒜₁ 𝒜₂).2 y.property⟩ =
        ⟨.inr y, (inr_mem_boundary_union 𝒜₁ 𝒜₂).2 y.property⟩) (n : ℕ) (c : ℤ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (ImplicitAtlas.restrictAct (ImplicitAtlas.unionAct act₁ act₂) (𝒜₁.union 𝒜₂).boundary
          (𝒜₁.union 𝒜₂).act_mem_boundary I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg') n = c • 𝟙 _ ↔
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (ImplicitAtlas.restrictAct act₂ 𝒜₂.boundary 𝒜₂.act_mem_boundary I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n = c • 𝟙 _ :=
  localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding _ (isOpenEmbedding_boundary_inr 𝒜₁ 𝒜₂ I)
    y (fun z ↦ Subtype.ext <| by
      simp only [Homeomorph.coe_toContinuousMap, ImplicitAtlas.coe_restrictAct_apply,
        ImplicitAtlas.unionAct_inr]) _ _ n c

/-- **The union of locally orientable atlases with boundary is locally orientable.** For
locally orientable implicit atlases with boundary `𝒜₁` and `𝒜₂` of the same virtual dimension,
with the same index set, groups and obstruction spaces, and thickenings in one universe, the union
`𝒜₁.union 𝒜₂` on `X₁ ⊕ X₂` is locally orientable. -/
theorem IsLocallyOrientable.union (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) :
    (𝒜₁.union 𝒜₂).IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 ⟨fun I x hx hxb hx₀ g hg n hn ↦ ?_,
    ImplicitAtlas.isLocallyOrientable_iff.2 fun I x hx hx₀ g hg n hn ↦ ?_⟩
  · -- Off the boundary: a point of `X₁_I ⊕ X₂_I` lies in one of the two summands.
    obtain x | y := x
    · have hg₁ := hg
      rw [ImplicitAtlas.unionAct_inl, Sum.inl.injEq] at hg₁
      rw [toCore_union, ImplicitAtlas.Core.inl_mem_regLocus_union] at hx
      rw [toCore_union, ImplicitAtlas.Core.inl_mem_kuranishiZeroSet_union] at hx₀
      rw [inl_mem_boundary_union] at hxb
      exact (interior_inl_iff x g hg₁ n _).2 (h₁.localHomologyMap_eq hx hxb hx₀ hg₁ hn)
    · have hg₂ := hg
      rw [ImplicitAtlas.unionAct_inr, Sum.inr.injEq] at hg₂
      rw [toCore_union, ImplicitAtlas.Core.inr_mem_regLocus_union] at hx
      rw [toCore_union, ImplicitAtlas.Core.inr_mem_kuranishiZeroSet_union] at hx₀
      rw [inr_mem_boundary_union] at hxb
      exact (interior_inr_iff y g hg₂ n _).2 (h₂.localHomologyMap_eq hx hxb hx₀ hg₂ hn)
  · -- On the boundary atlas: a point of `∂X₁_I ⊕ ∂X₂_I` lies in one of the two summands.
    obtain ⟨x | y, hxb⟩ := x
    · rw [inl_mem_boundary_union] at hxb
      have hg₁ : ImplicitAtlas.restrictAct act₁ 𝒜₁.boundary 𝒜₁.act_mem_boundary I g ⟨x, hxb⟩ =
          ⟨x, hxb⟩ := by
        have := congrArg Subtype.val hg
        rw [ImplicitAtlas.coe_restrictAct_apply, ImplicitAtlas.unionAct_inl, Sum.inl.injEq] at this
        exact Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply g _).trans this)
      rw [regLocus_boundaryAtlas, mem_preimage, toCore_union,
        ImplicitAtlas.Core.inl_mem_regLocus_union] at hx
      rw [mem_kuranishiZeroSet_boundaryAtlas, toCore_union,
        ImplicitAtlas.Core.inl_mem_kuranishiZeroSet_union] at hx₀
      exact (boundary_inl_iff ⟨x, hxb⟩ g hg₁ hg n _).2 (h₁.boundaryAtlas.localHomologyMap_eq
        (by rwa [regLocus_boundaryAtlas]) ((mem_kuranishiZeroSet_boundaryAtlas _).2 hx₀) hg₁ hn)
    · rw [inr_mem_boundary_union] at hxb
      have hg₂ : ImplicitAtlas.restrictAct act₂ 𝒜₂.boundary 𝒜₂.act_mem_boundary I g ⟨y, hxb⟩ =
          ⟨y, hxb⟩ := by
        have := congrArg Subtype.val hg
        rw [ImplicitAtlas.coe_restrictAct_apply, ImplicitAtlas.unionAct_inr, Sum.inr.injEq] at this
        exact Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply g _).trans this)
      rw [regLocus_boundaryAtlas, mem_preimage, toCore_union,
        ImplicitAtlas.Core.inr_mem_regLocus_union] at hx
      rw [mem_kuranishiZeroSet_boundaryAtlas, toCore_union,
        ImplicitAtlas.Core.inr_mem_kuranishiZeroSet_union] at hx₀
      exact (boundary_inr_iff ⟨y, hxb⟩ g hg₂ hg n _).2 (h₂.boundaryAtlas.localHomologyMap_eq
        (by rwa [regLocus_boundaryAtlas]) ((mem_kuranishiZeroSet_boundaryAtlas _).2 hx₀) hg₂ hn)


/-- If the union `𝒜₁.union 𝒜₂` of two atlases with boundary is locally orientable, then so is the
first atlas `𝒜₁`. -/
theorem IsLocallyOrientable.of_union_left (h : (𝒜₁.union 𝒜₂).IsLocallyOrientable) :
    𝒜₁.IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 ⟨fun I x hx hxb hx₀ g hg n hn ↦ ?_,
    ImplicitAtlas.isLocallyOrientable_iff.2 fun I x hx hx₀ g hg n hn ↦ ?_⟩
  · refine (interior_inl_iff x g hg n _).1 (h.localHomologyMap_eq ?_ ?_ ?_
      ((ImplicitAtlas.unionAct_inl I g x).trans (congrArg Sum.inl hg)) hn)
    · rwa [toCore_union, ImplicitAtlas.Core.inl_mem_regLocus_union]
    · rwa [inl_mem_boundary_union]
    · rwa [toCore_union, ImplicitAtlas.Core.inl_mem_kuranishiZeroSet_union]
  · have hg' : ImplicitAtlas.restrictAct (ImplicitAtlas.unionAct act₁ act₂)
        (𝒜₁.union 𝒜₂).boundary (𝒜₁.union 𝒜₂).act_mem_boundary I g
          ⟨.inl x, (inl_mem_boundary_union 𝒜₁ 𝒜₂).2 x.property⟩ =
        ⟨.inl x, (inl_mem_boundary_union 𝒜₁ 𝒜₂).2 x.property⟩ := by
      refine Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply g _).trans ?_)
      rw [ImplicitAtlas.unionAct_inl,
        ← ImplicitAtlas.coe_restrictAct_apply (hC := 𝒜₁.act_mem_boundary), hg]
    rw [regLocus_boundaryAtlas] at hx
    rw [mem_kuranishiZeroSet_boundaryAtlas] at hx₀
    refine (boundary_inl_iff x g hg hg' n _).1 (h.boundaryAtlas.localHomologyMap_eq ?_ ?_ hg' hn)
    · rw [regLocus_boundaryAtlas, mem_preimage, toCore_union,
        ImplicitAtlas.Core.inl_mem_regLocus_union]
      exact hx
    · rw [mem_kuranishiZeroSet_boundaryAtlas, toCore_union,
        ImplicitAtlas.Core.inl_mem_kuranishiZeroSet_union]
      exact hx₀

/-- If the union `𝒜₁.union 𝒜₂` of two atlases with boundary is locally orientable, then so is the
second atlas `𝒜₂`. -/
theorem IsLocallyOrientable.of_union_right (h : (𝒜₁.union 𝒜₂).IsLocallyOrientable) :
    𝒜₂.IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 ⟨fun I y hy hyb hy₀ g hg n hn ↦ ?_,
    ImplicitAtlas.isLocallyOrientable_iff.2 fun I y hy hy₀ g hg n hn ↦ ?_⟩
  · refine (interior_inr_iff y g hg n _).1 (h.localHomologyMap_eq ?_ ?_ ?_
      ((ImplicitAtlas.unionAct_inr I g y).trans (congrArg Sum.inr hg)) hn)
    · rwa [toCore_union, ImplicitAtlas.Core.inr_mem_regLocus_union]
    · rwa [inr_mem_boundary_union]
    · rwa [toCore_union, ImplicitAtlas.Core.inr_mem_kuranishiZeroSet_union]
  · have hg' : ImplicitAtlas.restrictAct (ImplicitAtlas.unionAct act₁ act₂)
        (𝒜₁.union 𝒜₂).boundary (𝒜₁.union 𝒜₂).act_mem_boundary I g
          ⟨.inr y, (inr_mem_boundary_union 𝒜₁ 𝒜₂).2 y.property⟩ =
        ⟨.inr y, (inr_mem_boundary_union 𝒜₁ 𝒜₂).2 y.property⟩ := by
      refine Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply g _).trans ?_)
      rw [ImplicitAtlas.unionAct_inr,
        ← ImplicitAtlas.coe_restrictAct_apply (hC := 𝒜₂.act_mem_boundary), hg]
    rw [regLocus_boundaryAtlas] at hy
    rw [mem_kuranishiZeroSet_boundaryAtlas] at hy₀
    refine (boundary_inr_iff y g hg hg' n _).1 (h.boundaryAtlas.localHomologyMap_eq ?_ ?_ hg' hn)
    · rw [regLocus_boundaryAtlas, mem_preimage, toCore_union,
        ImplicitAtlas.Core.inr_mem_regLocus_union]
      exact hy
    · rw [mem_kuranishiZeroSet_boundaryAtlas, toCore_union,
        ImplicitAtlas.Core.inr_mem_kuranishiZeroSet_union]
      exact hy₀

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
