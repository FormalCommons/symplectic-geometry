/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Prod
public import TauCeti.Topology.ImplicitAtlas.CellLike.Prod

/-!
# Products of isomorphisms of cell-like stratified atlases, and products of transports

Let `σ₁, τ₁` be cell-like stratifications of implicit atlases with boundary `𝒜₁, 𝒜₁'` on `X₁`,
indexed by `A₁`, and `σ₂, τ₂` ones of `𝒜₂, 𝒜₂'` on `X₂`, indexed by `A₂`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon, Definition 6.1.6). Tau Ceti's
product `σ₁.prod σ₂` stratifies the product atlas `𝒜₁.prod 𝒜₂` by `S₁ × S₂` (Pardon, §6.3).

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.prod`: isomorphisms
  `Φ₁ : σ₁ ≅ τ₁` and `Φ₂ : σ₂ ≅ τ₂` give an isomorphism `σ₁.prod σ₂ ≅ τ₁.prod τ₂`. Its isomorphism
  of atlases is the product `TauCeti.ImplicitAtlas.Core.Iso.prod` of those of `Φ₁` and `Φ₂`, read
  through `TauCeti.ImplicitAtlasWithBoundary.toCore_prod` (by
  `TauCeti.ImplicitAtlas.Core.Iso.ofEq`), so that its homeomorphism of thickenings at
  `I ⊆ A₁ ⊕ A₂` is `Φ₁_(I.toLeft) × Φ₂_(I.toRight)`; its order isomorphism is
  `OrderIso.prodCongr` of those of `Φ₁` and `Φ₂`. It respects identities, inverses and
  composites.
* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.prodTransportIso`: for homeomorphisms
  `e₁ : X₁ ≃ₜ Y₁` and `e₂ : X₂ ≃ₜ Y₂`, the product of the transports of `σ₁` along `e₁` and of
  `σ₂` along `e₂` is isomorphic to the transport of `σ₁.prod σ₂` along `e₁.prodCongr e₂`, by
  identities of thickenings and the identity of `S₁ × S₂`. The two atlases with boundary are
  equal (`TauCeti.ImplicitAtlasWithBoundary.prod_transport`), but only by a theorem, since Tau
  Ceti's `TauCeti.ImplicitAtlasWithBoundary.prod` does not expose its definition, so the two
  stratifications have different types and are compared by an isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6,
  §5.2 and §6.3.
-/

public section

open Set

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

universe u v u' v' u'' v''

variable {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁] {bd₁ : Set X₁} {d₁ : ℤ}
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂] {bd₂ : Set X₂} {d₂ : ℤ}
  {𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ X₁ bd₁ d₁}
  {𝒜₂ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ X₂ bd₂ d₂}
  {S₁ S₂ : Type*} [Preorder S₁] [Preorder S₂] {dim₁ : S₁ → ℤ} {dim₂ : S₂ → ℤ}
  {bdS₁ : LowerSet S₁} {bdS₂ : LowerSet S₂}

/-! ### Products of isomorphisms -/

section IsoProd

variable {Γ₁' : A₁ → Type u'} [∀ a, Group (Γ₁' a)] [∀ a, Finite (Γ₁' a)]
  {E₁' : A₁ → Type v'} [∀ a, NormedAddCommGroup (E₁' a)] [∀ a, NormedSpace ℝ (E₁' a)]
  [∀ a, FiniteDimensional ℝ (E₁' a)] {ρ₁' : ∀ a, Representation ℝ (Γ₁' a) (E₁' a)}
  {T₁' : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁' I)] [∀ I, T2Space (T₁' I)]
  {act₁' : ∀ I : Finset A₁, ((a : I) → Γ₁' a) →* (T₁' I ≃ₜ T₁' I)} {bd₁' : Set X₁} {d₁' : ℤ}
  {Γ₂' : A₂ → Type u'} [∀ b, Group (Γ₂' b)] [∀ b, Finite (Γ₂' b)]
  {E₂' : A₂ → Type v'} [∀ b, NormedAddCommGroup (E₂' b)] [∀ b, NormedSpace ℝ (E₂' b)]
  [∀ b, FiniteDimensional ℝ (E₂' b)] {ρ₂' : ∀ b, Representation ℝ (Γ₂' b) (E₂' b)}
  {T₂' : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂' I)] [∀ I, T2Space (T₂' I)]
  {act₂' : ∀ I : Finset A₂, ((b : I) → Γ₂' b) →* (T₂' I ≃ₜ T₂' I)} {bd₂' : Set X₂} {d₂' : ℤ}
  {𝒜₁' : ImplicitAtlasWithBoundary Γ₁' E₁' ρ₁' T₁' act₁' X₁ bd₁' d₁'}
  {𝒜₂' : ImplicitAtlasWithBoundary Γ₂' E₂' ρ₂' T₂' act₂' X₂ bd₂' d₂'}
  {S₁' S₂' : Type*} [Preorder S₁'] [Preorder S₂'] {dim₁' : S₁' → ℤ} {dim₂' : S₂' → ℤ}
  {bdS₁' : LowerSet S₁'} {bdS₂' : LowerSet S₂'}
  {σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁} {σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂}
  {τ₁ : 𝒜₁'.CellLikeStratification S₁' dim₁' bdS₁'}
  {τ₂ : 𝒜₂'.CellLikeStratification S₂' dim₂' bdS₂'}

/-- The **product of isomorphisms of cell-like stratified atlases** `Φ₁ : σ₁ ≅ τ₁` and
`Φ₂ : σ₂ ≅ τ₂`: the isomorphism `σ₁.prod σ₂ ≅ τ₁.prod τ₂` whose isomorphism of atlases is the
product of those of `Φ₁` and `Φ₂` (`TauCeti.ImplicitAtlas.Core.Iso.prod`) and whose order
isomorphism `S₁ × S₂ ≃o S₁' × S₂'` is the product of those of `Φ₁` and `Φ₂`. -/
noncomputable def Iso.prod (Φ₁ : σ₁.Iso τ₁) (Φ₂ : σ₂.Iso τ₂) : (σ₁.prod σ₂).Iso (τ₁.prod τ₂) where
  -- The cores of the product atlases with boundary are the products of the cores only by
  -- `toCore_prod`, a theorem outside Tau Ceti's file, so the product isomorphism of cores is
  -- read through it.
  toIso := (ImplicitAtlas.Core.Iso.ofEq (toCore_prod 𝒜₁ 𝒜₂)).trans
    ((Φ₁.toIso.prod Φ₂.toIso).trans (ImplicitAtlas.Core.Iso.ofEq (toCore_prod 𝒜₁' 𝒜₂').symm))
  orderIso := Φ₁.orderIso.prodCongr Φ₂.orderIso
  dim_orderIso s := by
    simp only [OrderIso.prodCongr_apply, Prod.map_fst, Prod.map_snd, Φ₁.dim_orderIso,
      Φ₂.dim_orderIso]
  preimage_orderIso_bdS := by
    ext s
    simp [Φ₁.orderIso_mem_bdS_iff, Φ₂.orderIso_mem_bdS_iff]
  stratum_thickeningHomeomorph I x := by
    simp [stratum_prod]

variable (Φ₁ : σ₁.Iso τ₁) (Φ₂ : σ₂.Iso τ₂)

@[simp]
theorem Iso.prod_orderIso : (Φ₁.prod Φ₂).orderIso = Φ₁.orderIso.prodCongr Φ₂.orderIso :=
  (rfl)

/-- The isomorphism of atlases of `Φ₁.prod Φ₂` is the product of those of `Φ₁` and `Φ₂`, read
through the equalities `toCore_prod` of the cores of the product atlases with boundary. -/
theorem Iso.prod_toIso :
    (Φ₁.prod Φ₂).toIso = (ImplicitAtlas.Core.Iso.ofEq (toCore_prod 𝒜₁ 𝒜₂)).trans
      ((Φ₁.toIso.prod Φ₂.toIso).trans (ImplicitAtlas.Core.Iso.ofEq (toCore_prod 𝒜₁' 𝒜₂').symm)) :=
  (rfl)

/-- The homeomorphism of thickenings of `Φ₁.prod Φ₂` at `I ⊆ A₁ ⊕ A₂` is
`Φ₁_(I.toLeft) × Φ₂_(I.toRight)`. -/
@[simp]
theorem Iso.prod_toIso_thickeningHomeomorph (I : Finset (A₁ ⊕ A₂)) :
    (Φ₁.prod Φ₂).toIso.thickeningHomeomorph I =
      (Φ₁.toIso.thickeningHomeomorph I.toLeft).prodCongr
        (Φ₂.toIso.thickeningHomeomorph I.toRight) := by
  ext <;> simp [Iso.prod_toIso]

@[simp]
theorem Iso.prod_toIso_groupEquiv_inl (a : A₁) :
    (Φ₁.prod Φ₂).toIso.groupEquiv (.inl a) = Φ₁.toIso.groupEquiv a := by
  ext
  rw [Iso.prod_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv,
    ImplicitAtlas.Core.Iso.trans_groupEquiv, ImplicitAtlas.Core.Iso.ofEq_groupEquiv,
    ImplicitAtlas.Core.Iso.ofEq_groupEquiv, ImplicitAtlas.Core.Iso.prod_groupEquiv_inl]
  -- Composites with identities, over the groups `Sum.elim Γ₁ Γ₂ (.inl a)`, which are `Γ₁ a` by
  -- definition.
  rfl

@[simp]
theorem Iso.prod_toIso_groupEquiv_inr (b : A₂) :
    (Φ₁.prod Φ₂).toIso.groupEquiv (.inr b) = Φ₂.toIso.groupEquiv b := by
  ext
  rw [Iso.prod_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv,
    ImplicitAtlas.Core.Iso.trans_groupEquiv, ImplicitAtlas.Core.Iso.ofEq_groupEquiv,
    ImplicitAtlas.Core.Iso.ofEq_groupEquiv, ImplicitAtlas.Core.Iso.prod_groupEquiv_inr]
  -- As for `Iso.prod_toIso_groupEquiv_inl`.
  rfl

@[simp]
theorem Iso.prod_toIso_obstructionEquiv_inl (a : A₁) :
    (Φ₁.prod Φ₂).toIso.obstructionEquiv (.inl a) = Φ₁.toIso.obstructionEquiv a := by
  ext
  rw [Iso.prod_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
    ImplicitAtlas.Core.Iso.trans_obstructionEquiv, ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv,
    ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv,
    ImplicitAtlas.Core.Iso.prod_obstructionEquiv_inl]
  -- Composites with identities, over the spaces `Sum.elim E₁ E₂ (.inl a)`, which are `E₁ a` by
  -- definition.
  rfl

@[simp]
theorem Iso.prod_toIso_obstructionEquiv_inr (b : A₂) :
    (Φ₁.prod Φ₂).toIso.obstructionEquiv (.inr b) = Φ₂.toIso.obstructionEquiv b := by
  ext
  rw [Iso.prod_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
    ImplicitAtlas.Core.Iso.trans_obstructionEquiv, ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv,
    ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv,
    ImplicitAtlas.Core.Iso.prod_obstructionEquiv_inr]
  -- As for `Iso.prod_toIso_obstructionEquiv_inl`.
  rfl

variable (σ₁ σ₂) in
/-- The product of the identity isomorphisms is the identity isomorphism of the product. -/
@[simp]
theorem Iso.refl_prod : (Iso.refl σ₁).prod (Iso.refl σ₂) = Iso.refl (σ₁.prod σ₂) := by
  ext1
  · -- `simp` leaves goals whose sides differ only in instances that agree by definition.
    ext (_ | _) <;> simp <;> rfl
  · simp

/-- The inverse of a product of isomorphisms is the product of the inverses. -/
@[simp]
theorem Iso.prod_symm : (Φ₁.prod Φ₂).symm = Φ₁.symm.prod Φ₂.symm := by
  ext1
  · -- `simp` leaves goals whose sides differ only in instances that agree by definition.
    ext (_ | _) <;> simp <;> rfl
  · ext <;> simp

/-- The composite of products of isomorphisms is the product of the composites. -/
theorem Iso.prod_trans {Γ₁'' : A₁ → Type u''} [∀ a, Group (Γ₁'' a)] [∀ a, Finite (Γ₁'' a)]
    {E₁'' : A₁ → Type v''} [∀ a, NormedAddCommGroup (E₁'' a)] [∀ a, NormedSpace ℝ (E₁'' a)]
    [∀ a, FiniteDimensional ℝ (E₁'' a)] {ρ₁'' : ∀ a, Representation ℝ (Γ₁'' a) (E₁'' a)}
    {T₁'' : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁'' I)] [∀ I, T2Space (T₁'' I)]
    {act₁'' : ∀ I : Finset A₁, ((a : I) → Γ₁'' a) →* (T₁'' I ≃ₜ T₁'' I)} {bd₁'' : Set X₁}
    {d₁'' : ℤ} {Γ₂'' : A₂ → Type u''} [∀ b, Group (Γ₂'' b)] [∀ b, Finite (Γ₂'' b)]
    {E₂'' : A₂ → Type v''} [∀ b, NormedAddCommGroup (E₂'' b)] [∀ b, NormedSpace ℝ (E₂'' b)]
    [∀ b, FiniteDimensional ℝ (E₂'' b)] {ρ₂'' : ∀ b, Representation ℝ (Γ₂'' b) (E₂'' b)}
    {T₂'' : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂'' I)] [∀ I, T2Space (T₂'' I)]
    {act₂'' : ∀ I : Finset A₂, ((b : I) → Γ₂'' b) →* (T₂'' I ≃ₜ T₂'' I)} {bd₂'' : Set X₂}
    {d₂'' : ℤ} {𝒜₁'' : ImplicitAtlasWithBoundary Γ₁'' E₁'' ρ₁'' T₁'' act₁'' X₁ bd₁'' d₁''}
    {𝒜₂'' : ImplicitAtlasWithBoundary Γ₂'' E₂'' ρ₂'' T₂'' act₂'' X₂ bd₂'' d₂''}
    {S₁'' S₂'' : Type*} [Preorder S₁''] [Preorder S₂''] {dim₁'' : S₁'' → ℤ}
    {dim₂'' : S₂'' → ℤ} {bdS₁'' : LowerSet S₁''} {bdS₂'' : LowerSet S₂''}
    {τ₁' : 𝒜₁''.CellLikeStratification S₁'' dim₁'' bdS₁''}
    {τ₂' : 𝒜₂''.CellLikeStratification S₂'' dim₂'' bdS₂''} (Ψ₁ : τ₁.Iso τ₁') (Ψ₂ : τ₂.Iso τ₂') :
    (Φ₁.trans Ψ₁).prod (Φ₂.trans Ψ₂) = (Φ₁.prod Φ₂).trans (Ψ₁.prod Ψ₂) := by
  ext1
  · -- `simp` leaves goals whose sides differ only in instances that agree by definition.
    ext (_ | _) <;> simp <;> rfl
  · simp [OrderIso.prodCongr_trans_prodCongr]

end IsoProd

/-! ### Products of transports -/

section Transport

variable {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂] {bdY₁ : Set Y₁}
  {bdY₂ : Set Y₂} (σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁)
  (σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂) (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂)
  (hbd₁ : bd₁ = e₁ ⁻¹' bdY₁) (hbd₂ : bd₂ = e₂ ⁻¹' bdY₂)
  (hbd : bd₁ ×ˢ univ ∪ univ ×ˢ bd₂ = e₁.prodCongr e₂ ⁻¹' (bdY₁ ×ˢ univ ∪ univ ×ˢ bdY₂))

/-- **The product of transports is the transport of the product**, up to isomorphism: the
product of the transports of `σ₁` along `e₁ : X₁ ≃ₜ Y₁` and of `σ₂` along `e₂ : X₂ ≃ₜ Y₂` is
isomorphic to the transport of `σ₁.prod σ₂` along `e₁.prodCongr e₂`, by the identities of the
thickenings, isotropy groups and obstruction spaces and the identity of `S₁ × S₂`. -/
noncomputable def prodTransportIso :
    ((σ₁.transport e₁ hbd₁).prod (σ₂.transport e₂ hbd₂)).Iso
      ((σ₁.prod σ₂).transport (e₁.prodCongr e₂) hbd) :=
  .ofToIso
    (ImplicitAtlas.Core.Iso.ofEq (congrArg toCore (prod_transport 𝒜₁ 𝒜₂ e₁ e₂ hbd₁ hbd₂ hbd)))
    fun I x ↦ by simp

@[simp]
theorem prodTransportIso_orderIso :
    (prodTransportIso σ₁ σ₂ e₁ e₂ hbd₁ hbd₂ hbd).orderIso = OrderIso.refl (S₁ × S₂) :=
  Iso.ofToIso_orderIso ..

@[simp]
theorem prodTransportIso_toIso_thickeningHomeomorph (I : Finset (A₁ ⊕ A₂)) :
    (prodTransportIso σ₁ σ₂ e₁ e₂ hbd₁ hbd₂ hbd).toIso.thickeningHomeomorph I =
      Homeomorph.refl _ := by
  rw [prodTransportIso, Iso.ofToIso_toIso, ImplicitAtlas.Core.Iso.ofEq_thickeningHomeomorph]

@[simp]
theorem prodTransportIso_toIso_groupEquiv (α : A₁ ⊕ A₂) :
    (prodTransportIso σ₁ σ₂ e₁ e₂ hbd₁ hbd₂ hbd).toIso.groupEquiv α = MulEquiv.refl _ := by
  rw [prodTransportIso, Iso.ofToIso_toIso, ImplicitAtlas.Core.Iso.ofEq_groupEquiv]

@[simp]
theorem prodTransportIso_toIso_obstructionEquiv (α : A₁ ⊕ A₂) :
    (prodTransportIso σ₁ σ₂ e₁ e₂ hbd₁ hbd₂ hbd).toIso.obstructionEquiv α =
      LinearEquiv.refl ℝ _ := by
  rw [prodTransportIso, Iso.ofToIso_toIso, ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv]

end Transport

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
