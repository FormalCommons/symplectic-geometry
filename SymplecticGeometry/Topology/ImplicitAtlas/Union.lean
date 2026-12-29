/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Constructions.SumProd
import SymplecticGeometry.Topology.Maps.Embedding

/-!
# The union of two implicit atlases with one index set

Let `𝒜₁` and `𝒜₂` be implicit atlases with boundary of the same virtual dimension `d` on spaces
`X₁` and `X₂`, with boundaries `∂X₁` and `∂X₂`, indexed by the same set `A`, with the same groups
`Γ_α` and obstruction representations `E_α`. Their *union*
`TauCeti.ImplicitAtlasWithBoundary.union 𝒜₁ 𝒜₂` is the implicit atlas with boundary on
`X₁ ⊕ X₂`, with boundary `∂X₁ ⊕ ∂X₂`, indexed by `A`, whose thickening at a finite `I ⊆ A` is
`X₁_I ⊕ X₂_I`, with the action of `Γ_I` on both summands, and whose Kuranishi maps, regular loci,
footprint maps, boundaries and local product models are those of `𝒜₁` on the first summand and
those of `𝒜₂` on the second. This is the disjoint union of atlases with the same index set that
Pardon uses in the disjoint union property of the virtual fundamental class [Pardon2016, §5.2].

Tau Ceti's disjoint union `TauCeti.ImplicitAtlas.sum` is a different atlas: it is defined only
for atlases without boundary (Tau Ceti has no sum of atlases with boundary), it is indexed by
`A₁ ⊕ A₂`, and its thickening at an index set with indices of both atlases is empty. No
reindexing of it gives thickenings `X₁_I ⊕ X₂_I`, so the union is built here.

## Main definitions

* `TauCeti.ImplicitAtlas.unionAct`: the action of `Γ_I` on `X₁_I ⊕ X₂_I`.
* `TauCeti.ImplicitAtlas.Core.union`: the union of the data and axioms other than the local
  product models.
* `TauCeti.ImplicitAtlasWithBoundary.union`: the union of two implicit atlases with boundary.

The construction of `TauCeti.ImplicitAtlas.Core.union` follows Tau Ceti's
`TauCeti.ImplicitAtlas.Core.sum`: the footprint map is the sum of the two footprint maps,
through `Homeomorph.subtypeSum`, and each axiom is checked on the two summands. The local
product models of `TauCeti.ImplicitAtlasWithBoundary.union`, charts of `𝒜₁` or `𝒜₂` lifted
along `Sum.inl` or `Sum.inr` by `OpenPartialHomeomorph.liftOpenEmbedding`, follow
`TauCeti.ImplicitAtlas.sum` and `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_sum_inl`
and `_inr`. The lemmas on the data of the union mirror Tau Ceti's ones for `sum`
(`sumAct`, `sumKuranishi`, `baseHomeomorph_sum_inl`, `footprintMap_sum_inl`, `toCore_sum`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 3.1.1 and 3.2.1, and §5.2.
-/

public section

open Set Topology

namespace TauCeti

variable {A : Type*}

namespace ImplicitAtlas

section Action

variable {Γ : A → Type*} [∀ α, Group (Γ α)]
  {T₁ T₂ : Finset A → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, TopologicalSpace (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}

/-- The action of `Γ_I` on the thickening `X₁_I ⊕ X₂_I` of the union of two atlases: on each
summand, the action of the atlas it comes from. -/
def unionAct (act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I))
    (act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)) (I : Finset A) :
    ((α : I) → Γ α) →* (T₁ I ⊕ T₂ I ≃ₜ T₁ I ⊕ T₂ I) where
  toFun g := (act₁ I g).sumCongr (act₂ I g)
  map_one' := by simp only [map_one]; exact Homeomorph.sumCongr_refl
  map_mul' g g' := by simp only [map_mul]; exact (Homeomorph.sumCongr_trans ..).symm

@[simp]
theorem unionAct_inl (I : Finset A) (g : (α : I) → Γ α) (x : T₁ I) :
    unionAct act₁ act₂ I g (.inl x) = .inl (act₁ I g x) :=
  (rfl)

@[simp]
theorem unionAct_inr (I : Finset A) (g : (α : I) → Γ α) (y : T₂ I) :
    unionAct act₁ act₂ I g (.inr y) = .inr (act₂ I g y) :=
  (rfl)

end Action

section Kuranishi

variable {E : A → Type*} {T₁ T₂ : Finset A → Type*}

/-- The Kuranishi maps of the union of two atlases: `s₁ I α` on the first summand and `s₂ I α`
on the second. -/
def unionKuranishi (s₁ : ∀ (I : Finset A) (α : I), T₁ I → E α)
    (s₂ : ∀ (I : Finset A) (α : I), T₂ I → E α) (I : Finset A) (α : I) : T₁ I ⊕ T₂ I → E α :=
  Sum.elim (s₁ I α) (s₂ I α)

variable {s₁ : ∀ (I : Finset A) (α : I), T₁ I → E α} {s₂ : ∀ (I : Finset A) (α : I), T₂ I → E α}

@[simp]
theorem unionKuranishi_inl (I : Finset A) (α : I) (x : T₁ I) :
    unionKuranishi s₁ s₂ I α (.inl x) = s₁ I α x :=
  (rfl)

@[simp]
theorem unionKuranishi_inr (I : Finset A) (α : I) (y : T₂ I) :
    unionKuranishi s₁ s₂ I α (.inr y) = s₂ I α y :=
  (rfl)

@[simp high]
theorem inl_mem_kuranishiZeroSet_unionKuranishi [∀ α, Zero (E α)] {I J : Finset A} {x : T₁ J} :
    (.inl x : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (unionKuranishi s₁ s₂) I J ↔
      x ∈ kuranishiZeroSet s₁ I J := by
  simp only [mem_kuranishiZeroSet, unionKuranishi_inl]

@[simp high]
theorem inr_mem_kuranishiZeroSet_unionKuranishi [∀ α, Zero (E α)] {I J : Finset A} {y : T₂ J} :
    (.inr y : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (unionKuranishi s₁ s₂) I J ↔
      y ∈ kuranishiZeroSet s₂ I J := by
  simp only [mem_kuranishiZeroSet, unionKuranishi_inr]

/-- On the first summand, the extra obstruction `s_(J \ I)` of the union is that of `s₁`. -/
@[simp]
theorem kuranishiSdiff_unionKuranishi_inl [DecidableEq A] (I J : Finset A) (x : T₁ J) :
    kuranishiSdiff (unionKuranishi s₁ s₂) I J (.inl x) = kuranishiSdiff s₁ I J x := by
  ext α
  simp only [kuranishiSdiff_apply, unionKuranishi_inl]

/-- On the second summand, the extra obstruction `s_(J \ I)` of the union is that of `s₂`. -/
@[simp]
theorem kuranishiSdiff_unionKuranishi_inr [DecidableEq A] (I J : Finset A) (y : T₂ J) :
    kuranishiSdiff (unionKuranishi s₁ s₂) I J (.inr y) = kuranishiSdiff s₂ I J y := by
  ext α
  simp only [kuranishiSdiff_apply, unionKuranishi_inr]

end Kuranishi



variable [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]

namespace Core

variable (𝒜₁ : ImplicitAtlas.Core Γ E ρ T₁ act₁ X₁) (𝒜₂ : ImplicitAtlas.Core Γ E ρ T₂ act₂ X₂)

/-- The footprint map `ψ_IJ` of the union of two atlases: `ψ₁_IJ` on the first summand and
`ψ₂_IJ` on the second. -/
private def unionFootprintMap {I J : Finset A} (h : I ⊆ J) :
    kuranishiZeroSet (unionKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J → T₁ I ⊕ T₂ I
  | ⟨.inl x, hx⟩ => .inl (𝒜₁.footprintMap h ⟨x, inl_mem_kuranishiZeroSet_unionKuranishi.1 hx⟩)
  | ⟨.inr y, hy⟩ => .inr (𝒜₂.footprintMap h ⟨y, inr_mem_kuranishiZeroSet_unionKuranishi.1 hy⟩)

private theorem unionFootprintMap_inl {I J : Finset A} (h : I ⊆ J) (x : T₁ J)
    (hx : (.inl x : T₁ J ⊕ T₂ J) ∈
      kuranishiZeroSet (unionKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J) :
    unionFootprintMap 𝒜₁ 𝒜₂ h ⟨.inl x, hx⟩ =
      .inl (𝒜₁.footprintMap h ⟨x, inl_mem_kuranishiZeroSet_unionKuranishi.1 hx⟩) :=
  (rfl)

private theorem unionFootprintMap_inr {I J : Finset A} (h : I ⊆ J) (y : T₂ J)
    (hy : (.inr y : T₁ J ⊕ T₂ J) ∈
      kuranishiZeroSet (unionKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J) :
    unionFootprintMap 𝒜₁ 𝒜₂ h ⟨.inr y, hy⟩ =
      .inr (𝒜₂.footprintMap h ⟨y, inr_mem_kuranishiZeroSet_unionKuranishi.1 hy⟩) :=
  (rfl)

/-- The points of `Z_IJ` of the union in the first summand form a copy of `Z₁_IJ`. -/
private def zeroSetInlHomeomorph (I J : Finset A) :
    {x : T₁ J // (.inl x : T₁ J ⊕ T₂ J) ∈
      kuranishiZeroSet (unionKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J} ≃ₜ
        kuranishiZeroSet 𝒜₁.kuranishi I J where
  toFun x := ⟨x.val, inl_mem_kuranishiZeroSet_unionKuranishi.1 x.property⟩
  invFun z := ⟨z.val, inl_mem_kuranishiZeroSet_unionKuranishi.2 z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The points of `Z_IJ` of the union in the second summand form a copy of `Z₂_IJ`. -/
private def zeroSetInrHomeomorph (I J : Finset A) :
    {y : T₂ J // (.inr y : T₁ J ⊕ T₂ J) ∈
      kuranishiZeroSet (unionKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J} ≃ₜ
        kuranishiZeroSet 𝒜₂.kuranishi I J where
  toFun y := ⟨y.val, inr_mem_kuranishiZeroSet_unionKuranishi.1 y.property⟩
  invFun z := ⟨z.val, inr_mem_kuranishiZeroSet_unionKuranishi.2 z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The footprint map of the union is the sum of `ψ₁_IJ` and `ψ₂_IJ` through
`Homeomorph.subtypeSum`. -/
private theorem unionFootprintMap_eq {I J : Finset A} (h : I ⊆ J) :
    unionFootprintMap 𝒜₁ 𝒜₂ h =
      Sum.map (𝒜₁.footprintMap h ∘ zeroSetInlHomeomorph 𝒜₁ 𝒜₂ I J)
        (𝒜₂.footprintMap h ∘ zeroSetInrHomeomorph 𝒜₁ 𝒜₂ I J) ∘ Homeomorph.subtypeSum := by
  funext z
  obtain ⟨x | y, hx⟩ := z
  · rw [unionFootprintMap_inl, Function.comp_apply, Homeomorph.subtypeSum_apply_inl, Sum.map_inl]
    rfl
  · rw [unionFootprintMap_inr, Function.comp_apply, Homeomorph.subtypeSum_apply_inr, Sum.map_inr]
    rfl

private theorem continuous_unionFootprintMap {I J : Finset A} (h : I ⊆ J) :
    Continuous (unionFootprintMap 𝒜₁ 𝒜₂ h) := by
  rw [unionFootprintMap_eq]
  exact (((𝒜₁.continuous_footprintMap h).comp (zeroSetInlHomeomorph 𝒜₁ 𝒜₂ I J).continuous).sumMap
    ((𝒜₂.continuous_footprintMap h).comp (zeroSetInrHomeomorph 𝒜₁ 𝒜₂ I J).continuous)).comp
      Homeomorph.subtypeSum.continuous

private theorem isOpenMap_unionFootprintMap {I J : Finset A} (h : I ⊆ J) :
    IsOpenMap (unionFootprintMap 𝒜₁ 𝒜₂ h) := by
  rw [unionFootprintMap_eq]
  exact (((𝒜₁.isOpenMap_footprintMap h).comp (zeroSetInlHomeomorph 𝒜₁ 𝒜₂ I J).isOpenMap).sumMap
    ((𝒜₂.isOpenMap_footprintMap h).comp (zeroSetInrHomeomorph 𝒜₁ 𝒜₂ I J).isOpenMap)).comp
      Homeomorph.subtypeSum.isOpenMap

private theorem inl_mem_range_unionFootprintMap {I J : Finset A} (h : I ⊆ J) (x : T₁ I) :
    .inl x ∈ range (unionFootprintMap 𝒜₁ 𝒜₂ h) ↔ x ∈ range (𝒜₁.footprintMap h) := by
  constructor
  · rintro ⟨⟨z | z, hz⟩, hzx⟩
    · rw [unionFootprintMap_inl, Sum.inl.injEq] at hzx
      exact ⟨_, hzx⟩
    · simp [unionFootprintMap_inr] at hzx
  · rintro ⟨z, rfl⟩
    exact ⟨⟨.inl z.val, inl_mem_kuranishiZeroSet_unionKuranishi.2 z.property⟩,
      unionFootprintMap_inl 𝒜₁ 𝒜₂ h _ _⟩

private theorem inr_mem_range_unionFootprintMap {I J : Finset A} (h : I ⊆ J) (y : T₂ I) :
    .inr y ∈ range (unionFootprintMap 𝒜₁ 𝒜₂ h) ↔ y ∈ range (𝒜₂.footprintMap h) := by
  constructor
  · rintro ⟨⟨z | z, hz⟩, hzy⟩
    · simp [unionFootprintMap_inl] at hzy
    · rw [unionFootprintMap_inr, Sum.inr.injEq] at hzy
      exact ⟨_, hzy⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨.inr z.val, inr_mem_kuranishiZeroSet_unionKuranishi.2 z.property⟩,
      unionFootprintMap_inr 𝒜₁ 𝒜₂ h _ _⟩

/-- The **union** of the data and axioms, other than the local product models, of implicit
atlases `𝒜₁` on `X₁` and `𝒜₂` on `X₂` with the same index set, groups and obstruction spaces: its
thickening at `I` is `X₁_I ⊕ X₂_I`, and its Kuranishi maps, regular loci and footprint maps are
those of `𝒜₁` on the first summand and those of `𝒜₂` on the second. -/
def union : ImplicitAtlas.Core Γ E ρ (fun I ↦ T₁ I ⊕ T₂ I) (unionAct act₁ act₂) (X₁ ⊕ X₂) where
  baseHomeomorph := 𝒜₁.baseHomeomorph.sumCongr 𝒜₂.baseHomeomorph
  kuranishi := unionKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi
  continuous_kuranishi I α :=
    (𝒜₁.continuous_kuranishi I α).sumElim (𝒜₂.continuous_kuranishi I α)
  kuranishi_act
    | I, α, g, .inl x => 𝒜₁.kuranishi_act I α g x
    | I, α, g, .inr y => 𝒜₂.kuranishi_act I α g y
  regLocus I := {z | Sum.elim (· ∈ 𝒜₁.regLocus I) (· ∈ 𝒜₂.regLocus I) z}
  isOpen_regLocus I := isOpen_sum_iff.2 ⟨𝒜₁.isOpen_regLocus I, 𝒜₂.isOpen_regLocus I⟩
  act_mem_regLocus
    | I, g, .inl x, hx => 𝒜₁.act_mem_regLocus I g x hx
    | I, g, .inr y, hy => 𝒜₂.act_mem_regLocus I g y hy
  footprintMap _ _ := unionFootprintMap 𝒜₁ 𝒜₂
  continuous_footprintMap _ _ := continuous_unionFootprintMap 𝒜₁ 𝒜₂
  footprintMap_act I J h g x hx := by
    obtain ⟨x | y, hx'⟩ := x
    · simp only [unionAct_inl, unionFootprintMap_inl]
      exact congrArg Sum.inl (𝒜₁.footprintMap_act h g ⟨x, _⟩ _)
    · simp only [unionAct_inr, unionFootprintMap_inr]
      exact congrArg Sum.inr (𝒜₂.footprintMap_act h g ⟨y, _⟩ _)
  footprintMap_self
    | I, .inl x => by
      rw [unionFootprintMap_inl]
      exact congrArg Sum.inl (𝒜₁.footprintMap_self I x)
    | I, .inr y => by
      rw [unionFootprintMap_inr]
      exact congrArg Sum.inr (𝒜₂.footprintMap_self I y)
  footprintMap_footprintMap I J K hIJ hJK x hx hx' := by
    obtain ⟨x | y, hx₀⟩ := x
    · simp only [unionFootprintMap_inl]
      exact congrArg Sum.inl (𝒜₁.footprintMap_footprintMap hIJ hJK ⟨x, _⟩ _ _)
    · simp only [unionFootprintMap_inr]
      exact congrArg Sum.inr (𝒜₂.footprintMap_footprintMap hIJ hJK ⟨y, _⟩ _ _)
  kuranishi_footprintMap
    | _, _, h, ⟨.inl x, hx⟩, α => by
      rw [unionFootprintMap_inl, unionKuranishi_inl, unionKuranishi_inl]
      exact 𝒜₁.kuranishi_footprintMap h ⟨x, _⟩ α
    | _, _, h, ⟨.inr y, hy⟩, α => by
      rw [unionFootprintMap_inr, unionKuranishi_inr, unionKuranishi_inr]
      exact 𝒜₂.kuranishi_footprintMap h ⟨y, _⟩ α
  isOpen_range_footprintMap I J h := by
    refine isOpen_sum_iff.2 ⟨?_, ?_⟩
    · rw [show Sum.inl ⁻¹' range (unionFootprintMap 𝒜₁ 𝒜₂ h) = range (𝒜₁.footprintMap h) from
        ext (inl_mem_range_unionFootprintMap 𝒜₁ 𝒜₂ h)]
      exact 𝒜₁.isOpen_range_footprintMap h
    · rw [show Sum.inr ⁻¹' range (unionFootprintMap 𝒜₁ 𝒜₂ h) = range (𝒜₂.footprintMap h) from
        ext (inr_mem_range_unionFootprintMap 𝒜₁ 𝒜₂ h)]
      exact 𝒜₂.isOpen_range_footprintMap h
  range_footprintMap_inter I J₁ J₂ h₁ h₂ := by
    ext (x | y)
    · simp only [mem_inter_iff, inl_mem_range_unionFootprintMap]
      exact Set.ext_iff.1 (𝒜₁.range_footprintMap_inter h₁ h₂) x
    · simp only [mem_inter_iff, inr_mem_range_unionFootprintMap]
      exact Set.ext_iff.1 (𝒜₂.range_footprintMap_inter h₁ h₂) y
  footprintMap_mem_range_iff I J K hIJ hJK x := by
    obtain ⟨x | y, hx⟩ := x
    · rw [unionFootprintMap_inl, inl_mem_range_unionFootprintMap,
        inl_mem_range_unionFootprintMap]
      exact 𝒜₁.footprintMap_mem_range_iff hIJ hJK ⟨x, _⟩
    · rw [unionFootprintMap_inr, inr_mem_range_unionFootprintMap,
        inr_mem_range_unionFootprintMap]
      exact 𝒜₂.footprintMap_mem_range_iff hIJ hJK ⟨y, _⟩
  isQuotientMap_footprintMap _ _ h :=
    IsOpenQuotientMap.isQuotientMap
      ⟨rangeFactorization_surjective, (continuous_unionFootprintMap 𝒜₁ 𝒜₂ h).rangeFactorization,
        (isOpenMap_unionFootprintMap 𝒜₁ 𝒜₂ h).subtype_mk _⟩
  footprintMap_eq_footprintMap_iff I J h x y := by
    obtain ⟨x | x, hx⟩ := x <;> obtain ⟨y | y, hy⟩ := y
    · rw [unionFootprintMap_inl, unionFootprintMap_inl, Sum.inl.injEq,
        𝒜₁.footprintMap_eq_footprintMap_iff]
      simp
    · simp [unionFootprintMap_inl, unionFootprintMap_inr]
    · simp [unionFootprintMap_inl, unionFootprintMap_inr]
    · rw [unionFootprintMap_inr, unionFootprintMap_inr, Sum.inr.injEq,
        𝒜₂.footprintMap_eq_footprintMap_iff]
      simp
  mem_regLocus_of_footprintMap_mem I J h x hx := by
    obtain ⟨x | y, hx'⟩ := x
    · rw [unionFootprintMap_inl] at hx
      exact 𝒜₁.mem_regLocus_of_footprintMap_mem h ⟨x, _⟩ hx
    · rw [unionFootprintMap_inr] at hx
      exact 𝒜₂.mem_regLocus_of_footprintMap_mem h ⟨y, _⟩ hx
  eq_one_of_act_eq I J h x hx g hg hgx := by
    obtain ⟨x | y, hx'⟩ := x
    · rw [unionFootprintMap_inl] at hx
      rw [unionAct_inl, Sum.inl.injEq] at hgx
      exact 𝒜₁.eq_one_of_act_eq h ⟨x, _⟩ hx g hg hgx
    · rw [unionFootprintMap_inr] at hx
      rw [unionAct_inr, Sum.inr.injEq] at hgx
      exact 𝒜₂.eq_one_of_act_eq h ⟨y, _⟩ hx g hg hgx
  exists_footprintMap_eq
    | .inl y => by
      obtain ⟨I, x, hx, hxy⟩ := 𝒜₁.exists_footprintMap_eq y
      exact ⟨I, ⟨.inl x.val, inl_mem_kuranishiZeroSet_unionKuranishi.2 x.property⟩, hx, by
        rw [unionFootprintMap_inl]
        exact congrArg Sum.inl hxy⟩
    | .inr y => by
      obtain ⟨I, x, hx, hxy⟩ := 𝒜₂.exists_footprintMap_eq y
      exact ⟨I, ⟨.inr x.val, inr_mem_kuranishiZeroSet_unionKuranishi.2 x.property⟩, hx, by
        rw [unionFootprintMap_inr]
        exact congrArg Sum.inr hxy⟩

@[simp]
theorem baseHomeomorph_union_inl (x : T₁ ∅) :
    (𝒜₁.union 𝒜₂).baseHomeomorph (.inl x) = .inl (𝒜₁.baseHomeomorph x) :=
  (rfl)

@[simp]
theorem baseHomeomorph_union_inr (y : T₂ ∅) :
    (𝒜₁.union 𝒜₂).baseHomeomorph (.inr y) = .inr (𝒜₂.baseHomeomorph y) :=
  (rfl)

@[simp]
theorem baseHomeomorph_union_symm_inl (x : X₁) :
    (𝒜₁.union 𝒜₂).baseHomeomorph.symm (.inl x) = .inl (𝒜₁.baseHomeomorph.symm x) :=
  (rfl)

@[simp]
theorem baseHomeomorph_union_symm_inr (y : X₂) :
    (𝒜₁.union 𝒜₂).baseHomeomorph.symm (.inr y) = .inr (𝒜₂.baseHomeomorph.symm y) :=
  (rfl)

@[simp]
theorem kuranishi_union : (𝒜₁.union 𝒜₂).kuranishi = unionKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi :=
  (rfl)

theorem inl_mem_kuranishiZeroSet_union {I J : Finset A} {x : T₁ J} :
    (.inl x : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J ↔
      x ∈ kuranishiZeroSet 𝒜₁.kuranishi I J := by
  rw [kuranishi_union, inl_mem_kuranishiZeroSet_unionKuranishi]

theorem inr_mem_kuranishiZeroSet_union {I J : Finset A} {y : T₂ J} :
    (.inr y : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J ↔
      y ∈ kuranishiZeroSet 𝒜₂.kuranishi I J := by
  rw [kuranishi_union, inr_mem_kuranishiZeroSet_unionKuranishi]

@[simp]
theorem inl_mem_regLocus_union {I : Finset A} {x : T₁ I} :
    (.inl x : T₁ I ⊕ T₂ I) ∈ (𝒜₁.union 𝒜₂).regLocus I ↔ x ∈ 𝒜₁.regLocus I :=
  Iff.rfl

@[simp]
theorem inr_mem_regLocus_union {I : Finset A} {y : T₂ I} :
    (.inr y : T₁ I ⊕ T₂ I) ∈ (𝒜₁.union 𝒜₂).regLocus I ↔ y ∈ 𝒜₂.regLocus I :=
  Iff.rfl

/-- On the first summand, the footprint map `ψ_IJ` of the union is `ψ₁_IJ`. -/
@[simp]
theorem footprintMap_union_inl {I J : Finset A} (h : I ⊆ J) (x : T₁ J)
    (hx : (.inl x : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J) :
    (𝒜₁.union 𝒜₂).footprintMap h ⟨.inl x, hx⟩ =
      .inl (𝒜₁.footprintMap h ⟨x, (inl_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hx⟩) :=
  (rfl)

/-- On the second summand, the footprint map `ψ_IJ` of the union is `ψ₂_IJ`. -/
@[simp]
theorem footprintMap_union_inr {I J : Finset A} (h : I ⊆ J) (y : T₂ J)
    (hy : (.inr y : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J) :
    (𝒜₁.union 𝒜₂).footprintMap h ⟨.inr y, hy⟩ =
      .inr (𝒜₂.footprintMap h ⟨y, (inr_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hy⟩) :=
  (rfl)

end Core

end ImplicitAtlas

namespace ImplicitAtlasWithBoundary

variable [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]

variable {bd₁ : Set X₁} {bd₂ : Set X₂} {d : ℤ}
  (𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d)

/-- **The union of two implicit atlases with boundary with one index set.** For atlases `𝒜₁` on
`(X₁, ∂X₁)` and `𝒜₂` on `(X₂, ∂X₂)` of the same virtual dimension, with the same index set,
groups and obstruction spaces, the atlas with boundary on `X₁ ⊕ X₂`, with boundary
`∂X₁ ⊕ ∂X₂`, whose thickening at `I` is `X₁_I ⊕ X₂_I` with boundary `∂X₁_I ⊕ ∂X₂_I`. Its data
other than the boundaries are `TauCeti.ImplicitAtlas.Core.union`, and its local product models
are those of `𝒜₁` on the first summand and those of `𝒜₂` on the second. -/
noncomputable def union : ImplicitAtlasWithBoundary Γ E ρ (fun I ↦ T₁ I ⊕ T₂ I)
    (ImplicitAtlas.unionAct act₁ act₂) (X₁ ⊕ X₂) (Sum.inl '' bd₁ ∪ Sum.inr '' bd₂) d where
  toCore := 𝒜₁.toCore.union 𝒜₂.toCore
  boundary I := {z | Sum.elim (· ∈ 𝒜₁.boundary I) (· ∈ 𝒜₂.boundary I) z}
  isClosed_boundary I := isClosed_sum_iff.2 ⟨𝒜₁.isClosed_boundary I, 𝒜₂.isClosed_boundary I⟩
  act_mem_boundary
    | I, g, .inl x, hx => 𝒜₁.act_mem_boundary I g x hx
    | I, g, .inr y, hy => 𝒜₂.act_mem_boundary I g y hy
  boundary_empty := by
    ext (x | y)
    · simp [𝒜₁.boundary_empty]
    · simp [𝒜₂.boundary_empty]
  footprintMap_mem_boundary_iff
    | _, _, h, ⟨.inl x, hx⟩ => by
      rw [ImplicitAtlas.Core.footprintMap_union_inl]
      exact 𝒜₁.footprintMap_mem_boundary_iff h _
    | _, _, h, ⟨.inr y, hy⟩ => by
      rw [ImplicitAtlas.Core.footprintMap_union_inr]
      exact 𝒜₂.footprintMap_mem_boundary_iff h _
  exists_openPartialHomeomorph I J h x hx := by
    obtain ⟨x | x, hx'⟩ := x
    · rcases 𝒜₁.exists_openPartialHomeomorph h ⟨x, _⟩ hx with
        ⟨n, hn, e, hxe, hdisj, he⟩ | ⟨n, hn, e, hxe, hb, he⟩
      · refine .inl ⟨n, hn, e.liftOpenEmbedding .inl, ⟨x, hxe, rfl⟩, ?_, ?_⟩
        · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
          rintro s hs₁ hs₂ _ hz
          obtain ⟨z, hz', rfl⟩ := hs₁ hz
          exact disjoint_left.1 hdisj hz' (hs₂ hz)
        · rintro _ ⟨y, hy, rfl⟩
          rw [OpenPartialHomeomorph.liftOpenEmbedding_apply, he y hy,
            ImplicitAtlas.Core.kuranishi_union]
          exact (ImplicitAtlas.kuranishiSdiff_unionKuranishi_inl ..).symm
      · refine .inr ⟨n, hn, e.liftOpenEmbedding .inl, ⟨x, hxe, rfl⟩, ?_, ?_⟩
        · rintro _ ⟨y, hy, rfl⟩
          rw [OpenPartialHomeomorph.liftOpenEmbedding_apply]
          exact hb y hy
        · rintro _ ⟨y, hy, rfl⟩
          rw [OpenPartialHomeomorph.liftOpenEmbedding_apply, he y hy,
            ImplicitAtlas.Core.kuranishi_union]
          exact (ImplicitAtlas.kuranishiSdiff_unionKuranishi_inl ..).symm
    · rcases 𝒜₂.exists_openPartialHomeomorph h ⟨x, _⟩ hx with
        ⟨n, hn, e, hxe, hdisj, he⟩ | ⟨n, hn, e, hxe, hb, he⟩
      · refine .inl ⟨n, hn, e.liftOpenEmbedding .inr, ⟨x, hxe, rfl⟩, ?_, ?_⟩
        · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
          rintro s hs₁ hs₂ _ hz
          obtain ⟨z, hz', rfl⟩ := hs₁ hz
          exact disjoint_left.1 hdisj hz' (hs₂ hz)
        · rintro _ ⟨y, hy, rfl⟩
          rw [OpenPartialHomeomorph.liftOpenEmbedding_apply, he y hy,
            ImplicitAtlas.Core.kuranishi_union]
          exact (ImplicitAtlas.kuranishiSdiff_unionKuranishi_inr ..).symm
      · refine .inr ⟨n, hn, e.liftOpenEmbedding .inr, ⟨x, hxe, rfl⟩, ?_, ?_⟩
        · rintro _ ⟨y, hy, rfl⟩
          rw [OpenPartialHomeomorph.liftOpenEmbedding_apply]
          exact hb y hy
        · rintro _ ⟨y, hy, rfl⟩
          rw [OpenPartialHomeomorph.liftOpenEmbedding_apply, he y hy,
            ImplicitAtlas.Core.kuranishi_union]
          exact (ImplicitAtlas.kuranishiSdiff_unionKuranishi_inr ..).symm

@[simp]
theorem toCore_union : (𝒜₁.union 𝒜₂).toCore = 𝒜₁.toCore.union 𝒜₂.toCore :=
  (rfl)

/-- The identification `X₁_∅ ⊕ X₂_∅ ≃ₜ X₁ ⊕ X₂` of the union is that of `𝒜₁` on the first
summand and that of `𝒜₂` on the second. -/
theorem coe_baseHomeomorph_union :
    ⇑(𝒜₁.union 𝒜₂).baseHomeomorph = Sum.map 𝒜₁.baseHomeomorph 𝒜₂.baseHomeomorph :=
  funext fun z ↦ by cases z <;> rfl

theorem kuranishi_union : (𝒜₁.union 𝒜₂).kuranishi =
    ImplicitAtlas.unionKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi :=
  (rfl)

@[simp]
theorem inl_mem_boundary_union {I : Finset A} {x : T₁ I} :
    (.inl x : T₁ I ⊕ T₂ I) ∈ (𝒜₁.union 𝒜₂).boundary I ↔ x ∈ 𝒜₁.boundary I :=
  Iff.rfl

@[simp]
theorem inr_mem_boundary_union {I : Finset A} {y : T₂ I} :
    (.inr y : T₁ I ⊕ T₂ I) ∈ (𝒜₁.union 𝒜₂).boundary I ↔ y ∈ 𝒜₂.boundary I :=
  Iff.rfl

/-- A point `x` of `X₁_I` is a regular point of the union exactly when it is one of `𝒜₁`. -/
theorem inl_mem_regLocus_union {I : Finset A} {x : T₁ I} :
    (.inl x : T₁ I ⊕ T₂ I) ∈ (𝒜₁.union 𝒜₂).regLocus I ↔ x ∈ 𝒜₁.regLocus I :=
  ImplicitAtlas.Core.inl_mem_regLocus_union 𝒜₁.toCore 𝒜₂.toCore

/-- A point `y` of `X₂_I` is a regular point of the union exactly when it is one of `𝒜₂`. -/
theorem inr_mem_regLocus_union {I : Finset A} {y : T₂ I} :
    (.inr y : T₁ I ⊕ T₂ I) ∈ (𝒜₁.union 𝒜₂).regLocus I ↔ y ∈ 𝒜₂.regLocus I :=
  ImplicitAtlas.Core.inr_mem_regLocus_union 𝒜₁.toCore 𝒜₂.toCore

/-- A point `x` of `X₁_J` lies in the zero set `Z_IJ` of the union exactly when it lies in that
of `𝒜₁`. -/
theorem inl_mem_kuranishiZeroSet_union {I J : Finset A} {x : T₁ J} :
    (.inl x : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J ↔
      x ∈ kuranishiZeroSet 𝒜₁.kuranishi I J :=
  ImplicitAtlas.Core.inl_mem_kuranishiZeroSet_union 𝒜₁.toCore 𝒜₂.toCore

/-- A point `y` of `X₂_J` lies in the zero set `Z_IJ` of the union exactly when it lies in that
of `𝒜₂`. -/
theorem inr_mem_kuranishiZeroSet_union {I J : Finset A} {y : T₂ J} :
    (.inr y : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J ↔
      y ∈ kuranishiZeroSet 𝒜₂.kuranishi I J :=
  ImplicitAtlas.Core.inr_mem_kuranishiZeroSet_union 𝒜₁.toCore 𝒜₂.toCore

/-- The boundary `∂X₁_I` of `𝒜₁` is an open subspace of the boundary `∂X₁_I ⊕ ∂X₂_I` of the
union, through `Sum.inl`. -/
theorem isOpenEmbedding_inl_boundary_union (I : Finset A) :
    IsOpenEmbedding fun x : 𝒜₁.boundary I ↦
      (⟨.inl x, (inl_mem_boundary_union 𝒜₁ 𝒜₂).2 x.property⟩ : (𝒜₁.union 𝒜₂).boundary I) :=
  IsOpenEmbedding.inl.restrict_of_mem_iff fun _ ↦ inl_mem_boundary_union 𝒜₁ 𝒜₂

/-- The boundary `∂X₂_I` of `𝒜₂` is an open subspace of the boundary `∂X₁_I ⊕ ∂X₂_I` of the
union, through `Sum.inr`. -/
theorem isOpenEmbedding_inr_boundary_union (I : Finset A) :
    IsOpenEmbedding fun y : 𝒜₂.boundary I ↦
      (⟨.inr y, (inr_mem_boundary_union 𝒜₁ 𝒜₂).2 y.property⟩ : (𝒜₁.union 𝒜₂).boundary I) :=
  IsOpenEmbedding.inr.restrict_of_mem_iff fun _ ↦ inr_mem_boundary_union 𝒜₁ 𝒜₂

/-- On the first summand, the footprint map `ψ_IJ` of the union is `ψ₁_IJ`. -/
@[simp]
theorem footprintMap_union_inl {I J : Finset A} (h : I ⊆ J) (x : T₁ J)
    (hx : (.inl x : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J) :
    (𝒜₁.union 𝒜₂).footprintMap h ⟨.inl x, hx⟩ =
      .inl (𝒜₁.footprintMap h ⟨x, (inl_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hx⟩) :=
  (rfl)

/-- On the second summand, the footprint map `ψ_IJ` of the union is `ψ₂_IJ`. -/
@[simp]
theorem footprintMap_union_inr {I J : Finset A} (h : I ⊆ J) (y : T₂ J)
    (hy : (.inr y : T₁ J ⊕ T₂ J) ∈ kuranishiZeroSet (𝒜₁.union 𝒜₂).kuranishi I J) :
    (𝒜₁.union 𝒜₂).footprintMap h ⟨.inr y, hy⟩ =
      .inr (𝒜₂.footprintMap h ⟨y, (inr_mem_kuranishiZeroSet_union 𝒜₁ 𝒜₂).1 hy⟩) :=
  (rfl)

end ImplicitAtlasWithBoundary

end TauCeti

end
