/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel.Prod
public import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Prod
public import TauCeti.Topology.ImplicitAtlas.CellLike.Prod
import SymplecticGeometry.Algebra.Group.Equiv.Cast
import SymplecticGeometry.Algebra.Module.Equiv.Cast
import SymplecticGeometry.Logic.Basic
import SymplecticGeometry.Topology.Homeomorph.Cast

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
* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.prod_relabelSymm_square`: for
  `Φ : (σ₁.prod σ₂).transport φ ≅ τ.relabel i` and embeddings of the three index sets that are
  equivalences and commute with `i`, the isomorphism induced by `Φ` on the relabellings, as a
  restriction of an implicit atlas on a flow category diagram builds its product isomorphisms,
  relabelled back along the equivalences, is the transport of the product of `Iso.relabelSymm`
  of `relabelCongrIso` at `σ₁` and `σ₂`, followed by `Φ`. It is the product analogue of
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabelSymm_square`, and its
  proof follows that one, comparing the isotropy groups, obstruction spaces and thickenings
  index by index.
* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.prod_relabelRelabelSymm_square`:
  the same for two successive relabellings, as a double restriction builds its product
  isomorphisms, compared with a single relabelling through `relabelRelabelRelabelSymmIso` on
  both factors and on the target. It is the product analogue of
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabelRelabelSymm_square`, and
  its proof combines the steps of that one and of `Iso.prod_relabelSymm_square`.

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
  rw [Iso.prod_toIso, ImplicitAtlas.Core.Iso.ofEq_trans_groupEquiv,
    ImplicitAtlas.Core.Iso.trans_ofEq_groupEquiv, ImplicitAtlas.Core.Iso.prod_groupEquiv_inl]

@[simp]
theorem Iso.prod_toIso_groupEquiv_inr (b : A₂) :
    (Φ₁.prod Φ₂).toIso.groupEquiv (.inr b) = Φ₂.toIso.groupEquiv b := by
  rw [Iso.prod_toIso, ImplicitAtlas.Core.Iso.ofEq_trans_groupEquiv,
    ImplicitAtlas.Core.Iso.trans_ofEq_groupEquiv, ImplicitAtlas.Core.Iso.prod_groupEquiv_inr]

@[simp]
theorem Iso.prod_toIso_obstructionEquiv_inl (a : A₁) :
    (Φ₁.prod Φ₂).toIso.obstructionEquiv (.inl a) = Φ₁.toIso.obstructionEquiv a := by
  rw [Iso.prod_toIso, ImplicitAtlas.Core.Iso.ofEq_trans_obstructionEquiv,
    ImplicitAtlas.Core.Iso.trans_ofEq_obstructionEquiv,
    ImplicitAtlas.Core.Iso.prod_obstructionEquiv_inl]

@[simp]
theorem Iso.prod_toIso_obstructionEquiv_inr (b : A₂) :
    (Φ₁.prod Φ₂).toIso.obstructionEquiv (.inr b) = Φ₂.toIso.obstructionEquiv b := by
  rw [Iso.prod_toIso, ImplicitAtlas.Core.Iso.ofEq_trans_obstructionEquiv,
    ImplicitAtlas.Core.Iso.trans_ofEq_obstructionEquiv,
    ImplicitAtlas.Core.Iso.prod_obstructionEquiv_inr]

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

/-! ### A square of relabellings of a product along equivalences -/

section RelabelSymmSquare

variable {A₁' A₂' A A' : Type*} [DecidableEq A₁'] [DecidableEq A₂'] [DecidableEq A]
  [DecidableEq A'] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {Y : Type*} [TopologicalSpace Y] {bdY : Set Y} {d : ℤ}
  {ℬ : ImplicitAtlasWithBoundary Γ E ρ T act Y bdY d}
  {S : Type*} [Preorder S] {dim : S → ℤ} {bdS : LowerSet S}
  {σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁} {σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂}
  {τ : ℬ.CellLikeStratification S dim bdS} {φ : X₁ × X₂ ≃ₜ Y}
  {hbd : bd₁ ×ˢ univ ∪ univ ×ˢ bd₂ = φ ⁻¹' bdY} {i : A₁ ⊕ A₂ ↪ A}
  {hi : ⋃ I : Finset (A₁ ⊕ A₂), ℬ.footprint (I.map i) = univ}

/-- **A square of relabellings of a product along equivalences.** Let
`Φ : (σ₁.prod σ₂).transport φ ≅ τ.relabel i`, and let `f₁ : A₁' ↪ A₁`, `f₂ : A₂' ↪ A₂` and
`f : A' ↪ A` be embeddings of index sets that are equivalences `e₁`, `e₂` and `e`, with
`i'.trans f = (f₁.sumMap f₂).trans i`. The isomorphism
`((σ₁.relabel f₁).prod (σ₂.relabel f₂)).transport φ ≅ (τ.relabel f).relabel i'` induced by `Φ`
(through `relabelProdIso`, `transportRelabelIso`, `Iso.relabel`, `relabelRelabelIso` and
`relabelCongrIso`, as a restriction builds its product isomorphisms), relabelled back along the
inverses of `e₁` and `e₂` and composed on its source with `relabelProdIso` and
`transportRelabelIso`, and on its target with `relabelRelabelCongrIso` and with the relabelling
along `i` of `Iso.relabelSymm` of `relabelCongrIso` at `τ`, is the transport of the product of
`Iso.relabelSymm` of `relabelCongrIso` at `σ₁` and at `σ₂`, followed by `Φ`. -/
theorem Iso.prod_relabelSymm_square (Φ : ((σ₁.prod σ₂).transport φ hbd).Iso (τ.relabel i hi))
    (e₁ : A₁' ≃ A₁) (e₂ : A₂' ≃ A₂) (e : A' ≃ A) (i' : A₁' ⊕ A₂' ↪ A') (f₁ : A₁' ↪ A₁)
    (f₂ : A₂' ↪ A₂) (f : A' ↪ A) (hf₁ : f₁ = e₁.toEmbedding) (hf₂ : f₂ = e₂.toEmbedding)
    (hf : f = e.toEmbedding) (hsq : i'.trans f = (f₁.sumMap f₂).trans i)
    (h₁ : ⋃ I : Finset A₁', 𝒜₁.footprint (I.map f₁) = univ)
    (h₂ : ⋃ I : Finset A₂', 𝒜₂.footprint (I.map f₂) = univ)
    (h : ⋃ I : Finset A', ℬ.footprint (I.map f) = univ)
    (hprod : ⋃ I : Finset (A₁' ⊕ A₂'), (𝒜₁.prod 𝒜₂).footprint (I.map (f₁.sumMap f₂)) = univ)
    (hc : ⋃ I : Finset (A₁' ⊕ A₂'),
      ((𝒜₁.prod 𝒜₂).transport φ hbd).footprint (I.map (f₁.sumMap f₂)) = univ)
    (hc' : ⋃ I : Finset (A₁' ⊕ A₂'), (ℬ.relabel i hi).footprint (I.map (f₁.sumMap f₂)) = univ)
    (h' : ⋃ I : Finset (A₁' ⊕ A₂'), (ℬ.relabel f h).footprint (I.map i') = univ)
    (he₁ : ⋃ I : Finset A₁', 𝒜₁.footprint (I.map e₁.toEmbedding) = univ)
    (he₂ : ⋃ I : Finset A₂', 𝒜₂.footprint (I.map e₂.toEmbedding) = univ)
    (he : ⋃ I : Finset A', ℬ.footprint (I.map e.toEmbedding) = univ)
    (hs₁ : ⋃ I : Finset A₁, (𝒜₁.relabel f₁ h₁).footprint (I.map e₁.symm.toEmbedding) = univ)
    (hs₂ : ⋃ I : Finset A₂, (𝒜₂.relabel f₂ h₂).footprint (I.map e₂.symm.toEmbedding) = univ)
    (hs : ⋃ I : Finset A, (ℬ.relabel f h).footprint (I.map e.symm.toEmbedding) = univ)
    (hsprod : ⋃ I : Finset (A₁ ⊕ A₂), ((𝒜₁.relabel f₁ h₁).prod (𝒜₂.relabel f₂ h₂)).footprint
      (I.map (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding)) = univ)
    (hΨ : ⋃ I : Finset (A₁ ⊕ A₂),
      (((𝒜₁.relabel f₁ h₁).prod (𝒜₂.relabel f₂ h₂)).transport φ hbd).footprint
        (I.map (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding)) = univ)
    (hΨ' : ⋃ I : Finset (A₁ ⊕ A₂), ((ℬ.relabel f h).relabel i' h').footprint
      (I.map (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding)) = univ)
    (hi' : ⋃ I : Finset (A₁ ⊕ A₂),
      ((ℬ.relabel f h).relabel e.symm.toEmbedding hs).footprint (I.map i) = univ) :
    ((relabelProdIso e₁.symm.toEmbedding e₂.symm.toEmbedding (σ₁.relabel f₁ h₁)
        (σ₂.relabel f₂ h₂) hs₁ hs₂ hsprod).symm.transport φ hbd hbd).trans
      ((((σ₁.relabel f₁ h₁).prod (σ₂.relabel f₂ h₂)).transportRelabelIso _ hsprod φ hbd).trans
      ((Iso.relabel (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding) hΨ
        ((((relabelProdIso f₁ f₂ σ₁ σ₂ h₁ h₂ hprod).symm.transport φ hbd hbd).trans
          (((σ₁.prod σ₂).transportRelabelIso _ hprod φ hbd).trans
          ((Φ.relabel _ hc).trans (τ.relabelRelabelIso i _ hi hc')))).trans
        ((τ.relabelCongrIso _ hsq.symm _).trans (τ.relabelRelabelIso f i' h h').symm))).trans
      (((τ.relabel f h).relabelRelabelCongrIso h' hΨ' hs hi' (by
          subst hf₁ hf₂ hf
          exact Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm
            (e := Equiv.sumCongr e₁ e₂) hsq)).trans
        ((Iso.relabelSymm e (τ.relabelCongrIso h hf he)).relabel i hi')))) =
    (((Iso.relabelSymm e₁ (σ₁.relabelCongrIso h₁ hf₁ he₁)).prod
        (Iso.relabelSymm e₂ (σ₂.relabelCongrIso h₂ hf₂ he₂))).transport φ hbd hbd).trans Φ := by
  subst hf₁ hf₂ hf
  -- Reassociated, the isomorphism relabelled along `e₁.symm ⊕ e₂.symm` is the one that `Φ`
  -- induces along the square `hsq`, `(Φ.relabel _ hc).trans (τ.relabelRelabelCongrIso …)`,
  -- preceded by `relabelProdIso` and `transportRelabelIso`. Its components at an index are `≍`
  -- to those of `Φ` at the image of that index (`G`, `O`, `H`), so it is generalized to `Ψ`.
  simp only [Iso.trans_assoc, ← relabelRelabelCongrIso_def]
  ext1
  · have G := Φ.relabel_trans_relabelRelabelCongrIso_groupEquiv_heq hsq h hc hc' h'
    have O := Φ.relabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq hsq h hc hc' h'
    have H := Φ.relabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq hsq h hc hc' h'
    generalize (Φ.relabel _ hc).trans (τ.relabelRelabelCongrIso hi hc' h h' hsq.symm) = Ψ
      at G O H ⊢
    ext α x
    -- Isotropy groups: on each side, unfold to `Φ` at the index of `α` in `A₁ ⊕ A₂`, with the
    -- components of `relabelProdIso` at `α` between them.
    · rcases α with a | b <;>
      · simp only [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv, MulEquiv.trans_apply,
          Iso.transport_toIso_groupEquiv, Iso.symm_toIso, ImplicitAtlas.Core.Iso.symm_groupEquiv,
          Iso.relabel_toIso, ImplicitAtlas.Core.Iso.relabelCore_groupEquiv,
          transportRelabelIso_toIso, ImplicitAtlasWithBoundary.transportRelabelIso_groupEquiv,
          relabelCongrIso_toIso, ImplicitAtlas.Core.relabelCongrIso_groupEquiv,
          relabelRelabelCongrIso_toIso, ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
          Iso.relabelSymm_toIso, ImplicitAtlas.Core.relabelRelabelSymmIso_def,
          ImplicitAtlas.Core.relabelReflIso_groupEquiv, Iso.prod_toIso_groupEquiv_inl,
          Iso.prod_toIso_groupEquiv_inr, MulEquiv.refl_apply]
        apply eq_of_heq
        repeat (first | refine (MulEquiv.cast_apply_heq _ _).trans ?_ |
          refine (MulEquiv.cast_symm_apply_heq _ _).trans ?_)
        refine (G _ _).trans (congr_arg₂_heq (fun a ↦ Φ.toIso.groupEquiv a) (by simp) ?_)
        refine (relabelProdIso_toIso_groupEquiv_symm_apply_heq ..).trans
          ((relabelProdIso_toIso_groupEquiv_symm_apply_heq ..).trans ?_)
        apply HEq.symm
        repeat (first | refine (heq_of_eq (MulEquiv.trans_apply _ _ _)).trans ?_ |
          refine (MulEquiv.cast_apply_heq _ _).trans ?_)
        exact HEq.rfl
    -- Obstruction spaces: the same argument.
    · rcases α with a | b <;>
      · simp only [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
          LinearEquiv.trans_apply, Iso.transport_toIso_obstructionEquiv, Iso.symm_toIso,
          ImplicitAtlas.Core.Iso.symm_obstructionEquiv, Iso.relabel_toIso,
          ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv, transportRelabelIso_toIso,
          ImplicitAtlasWithBoundary.transportRelabelIso_obstructionEquiv,
          relabelCongrIso_toIso, ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
          relabelRelabelCongrIso_toIso, ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
          Iso.relabelSymm_toIso, ImplicitAtlas.Core.relabelRelabelSymmIso_def,
          ImplicitAtlas.Core.relabelReflIso_obstructionEquiv, Iso.prod_toIso_obstructionEquiv_inl,
          Iso.prod_toIso_obstructionEquiv_inr, LinearEquiv.refl_apply]
        apply eq_of_heq
        repeat (first | refine (LinearEquiv.cast_apply_heq _ _).trans ?_ |
          refine (LinearEquiv.cast_symm_apply_heq _ _).trans ?_)
        refine (O _ _).trans (congr_arg₂_heq (fun a ↦ Φ.toIso.obstructionEquiv a) (by simp) ?_)
        refine (relabelProdIso_toIso_obstructionEquiv_symm_apply_heq ..).trans
          ((relabelProdIso_toIso_obstructionEquiv_symm_apply_heq ..).trans ?_)
        apply HEq.symm
        repeat (first | refine (heq_of_eq (LinearEquiv.trans_apply ..)).trans ?_ |
          refine (LinearEquiv.cast_apply_heq _ _).trans ?_)
        exact HEq.rfl
    -- Thickenings: both sides are `Φ` at the same set of indices, applied to pairs whose
    -- components agree up to casts.
    · simp only [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
        Homeomorph.trans_apply, Iso.transport_toIso_thickeningHomeomorph, Iso.symm_toIso,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph, Iso.relabel_toIso,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph, transportRelabelIso_toIso,
        ImplicitAtlasWithBoundary.transportRelabelIso_thickeningHomeomorph,
        relabelCongrIso_toIso, ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        relabelRelabelCongrIso_toIso, ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        Iso.relabelSymm_toIso, ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        Iso.prod_toIso_thickeningHomeomorph, relabelProdIso_toIso_thickeningHomeomorph,
        Homeomorph.refl_apply, id_eq]
      apply eq_of_heq
      repeat (first | apply HEq.trans (Homeomorph.cast_apply_heq _ _ _) |
        apply HEq.trans (Homeomorph.cast_symm_apply_heq _ _ _))
      have hJ : Finset.map (e₁.toEmbedding.sumMap e₂.toEmbedding)
          (Finset.map (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding) α) = α :=
        (Equiv.sumCongr e₁ e₂).finset_map_map_symm α
      refine (H _ _).trans (congr_arg₂_heq (fun a ↦ Φ.toIso.thickeningHomeomorph a) hJ ?_)
      refine Prod.heq_of_fst_heq_of_snd_heq (congrArg Finset.toLeft hJ)
        (congrArg Finset.toRight hJ) ?_ ?_ <;>
      · simp only [Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Prod.map_fst,
          Prod.map_snd, Homeomorph.trans_apply]
        repeat apply HEq.trans (Homeomorph.cast_symm_apply_heq _ _ _)
        apply HEq.symm
        repeat apply HEq.trans (Homeomorph.cast_apply_heq _ _ _)
        exact HEq.rfl
  -- Order isomorphisms: every step is the identity of the product preorder.
  · simp only [Iso.trans_orderIso, Iso.relabel_orderIso, relabelRelabelCongrIso_orderIso,
      Iso.relabelSymm_orderIso, relabelCongrIso_orderIso, Iso.transport_orderIso,
      transportRelabelIso_orderIso, Iso.symm_orderIso, relabelProdIso_orderIso,
      Iso.prod_orderIso, OrderIso.refl_trans, OrderIso.trans_refl, OrderIso.symm_refl]
    ext
    rfl

variable {A₁'' A₂'' A'' A₁''' A₂''' A''' : Type*} [DecidableEq A₁''] [DecidableEq A₂'']
  [DecidableEq A''] [DecidableEq A₁'''] [DecidableEq A₂'''] [DecidableEq A''']

/-- **A square of two relabellings of a product.** Let
`Φ : (σ₁.prod σ₂).transport φ ≅ τ.relabel i`. Let `f₁ : A₁' ↪ A₁`, `f₂ : A₂' ↪ A₂`, `f : A' ↪ A`
and `i'` commute with `i` (`hsq`), let `g₁ : A₁'' ↪ A₁'`, `g₂ : A₂'' ↪ A₂'`, `g : A'' ↪ A'` and
`i''` commute with `i'` (`hsq₂`), and let `F₁ : A₁''' ↪ A₁`, `F₂ : A₂''' ↪ A₂`, `F : A''' ↪ A` and
`I` commute with `i` (`hsq₃`), with equivalences `e₁`, `e₂` and `e` such that
`g₁.trans f₁ = e₁.trans F₁`, `g₂.trans f₂ = e₂.trans F₂` and `g.trans f = e.trans F`. The
isomorphism induced by `Φ` along `f₁`, `f₂`, `f` and then along `g₁`, `g₂`, `g` (each step
through `relabelProdIso`, `transportRelabelIso`, `Iso.relabel`, `relabelRelabelIso` and
`relabelCongrIso`, as a double restriction builds its product isomorphisms), relabelled back
along the inverses of `e₁` and `e₂` and composed on its source with `relabelProdIso` and
`transportRelabelIso`, and on its target with `relabelRelabelCongrIso` and with the relabelling
along `I` of `relabelRelabelRelabelSymmIso` at `τ`, is the transport of the product of
`relabelRelabelRelabelSymmIso` at `σ₁` and at `σ₂`, followed by the isomorphism induced by `Φ`
along `F₁`, `F₂` and `F`. -/
theorem Iso.prod_relabelRelabelSymm_square
    (Φ : ((σ₁.prod σ₂).transport φ hbd).Iso (τ.relabel i hi))
    (f₁ : A₁' ↪ A₁) (f₂ : A₂' ↪ A₂) (f : A' ↪ A) (i' : A₁' ⊕ A₂' ↪ A')
    (hsq : i'.trans f = (f₁.sumMap f₂).trans i)
    (g₁ : A₁'' ↪ A₁') (g₂ : A₂'' ↪ A₂') (g : A'' ↪ A') (i'' : A₁'' ⊕ A₂'' ↪ A'')
    (hsq₂ : i''.trans g = (g₁.sumMap g₂).trans i')
    (F₁ : A₁''' ↪ A₁) (F₂ : A₂''' ↪ A₂) (F : A''' ↪ A) (I : A₁''' ⊕ A₂''' ↪ A''')
    (hsq₃ : I.trans F = (F₁.sumMap F₂).trans i)
    (e₁ : A₁'' ≃ A₁''') (e₂ : A₂'' ≃ A₂''') (e : A'' ≃ A''')
    (hr₁ : g₁.trans f₁ = e₁.toEmbedding.trans F₁) (hr₂ : g₂.trans f₂ = e₂.toEmbedding.trans F₂)
    (hr : g.trans f = e.toEmbedding.trans F)
    (h₁ : ⋃ J : Finset A₁', 𝒜₁.footprint (J.map f₁) = univ)
    (h₂ : ⋃ J : Finset A₂', 𝒜₂.footprint (J.map f₂) = univ)
    (h : ⋃ J : Finset A', ℬ.footprint (J.map f) = univ)
    (hprod : ⋃ J : Finset (A₁' ⊕ A₂'), (𝒜₁.prod 𝒜₂).footprint (J.map (f₁.sumMap f₂)) = univ)
    (hc : ⋃ J : Finset (A₁' ⊕ A₂'),
      ((𝒜₁.prod 𝒜₂).transport φ hbd).footprint (J.map (f₁.sumMap f₂)) = univ)
    (hc' : ⋃ J : Finset (A₁' ⊕ A₂'), (ℬ.relabel i hi).footprint (J.map (f₁.sumMap f₂)) = univ)
    (h' : ⋃ J : Finset (A₁' ⊕ A₂'), (ℬ.relabel f h).footprint (J.map i') = univ)
    (hg₁ : ⋃ J : Finset A₁'', (𝒜₁.relabel f₁ h₁).footprint (J.map g₁) = univ)
    (hg₂ : ⋃ J : Finset A₂'', (𝒜₂.relabel f₂ h₂).footprint (J.map g₂) = univ)
    (hg : ⋃ J : Finset A'', (ℬ.relabel f h).footprint (J.map g) = univ)
    (hgprod : ⋃ J : Finset (A₁'' ⊕ A₂''),
      ((𝒜₁.relabel f₁ h₁).prod (𝒜₂.relabel f₂ h₂)).footprint (J.map (g₁.sumMap g₂)) = univ)
    (hgc : ⋃ J : Finset (A₁'' ⊕ A₂''),
      (((𝒜₁.relabel f₁ h₁).prod (𝒜₂.relabel f₂ h₂)).transport φ hbd).footprint
        (J.map (g₁.sumMap g₂)) = univ)
    (hgc' : ⋃ J : Finset (A₁'' ⊕ A₂''),
      ((ℬ.relabel f h).relabel i' h').footprint (J.map (g₁.sumMap g₂)) = univ)
    (hg' : ⋃ J : Finset (A₁'' ⊕ A₂''),
      ((ℬ.relabel f h).relabel g hg).footprint (J.map i'') = univ)
    (hF₁ : ⋃ J : Finset A₁''', 𝒜₁.footprint (J.map F₁) = univ)
    (hF₂ : ⋃ J : Finset A₂''', 𝒜₂.footprint (J.map F₂) = univ)
    (hF : ⋃ J : Finset A''', ℬ.footprint (J.map F) = univ)
    (hFprod : ⋃ J : Finset (A₁''' ⊕ A₂'''),
      (𝒜₁.prod 𝒜₂).footprint (J.map (F₁.sumMap F₂)) = univ)
    (hFc : ⋃ J : Finset (A₁''' ⊕ A₂'''),
      ((𝒜₁.prod 𝒜₂).transport φ hbd).footprint (J.map (F₁.sumMap F₂)) = univ)
    (hFc' : ⋃ J : Finset (A₁''' ⊕ A₂'''),
      (ℬ.relabel i hi).footprint (J.map (F₁.sumMap F₂)) = univ)
    (hF' : ⋃ J : Finset (A₁''' ⊕ A₂'''), (ℬ.relabel F hF).footprint (J.map I) = univ)
    (hs₁ : ⋃ J : Finset A₁''',
      ((𝒜₁.relabel f₁ h₁).relabel g₁ hg₁).footprint (J.map e₁.symm.toEmbedding) = univ)
    (hs₂ : ⋃ J : Finset A₂''',
      ((𝒜₂.relabel f₂ h₂).relabel g₂ hg₂).footprint (J.map e₂.symm.toEmbedding) = univ)
    (hs : ⋃ J : Finset A''',
      ((ℬ.relabel f h).relabel g hg).footprint (J.map e.symm.toEmbedding) = univ)
    (hsprod : ⋃ J : Finset (A₁''' ⊕ A₂'''),
      (((𝒜₁.relabel f₁ h₁).relabel g₁ hg₁).prod ((𝒜₂.relabel f₂ h₂).relabel g₂ hg₂)).footprint
        (J.map (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding)) = univ)
    (hΨ : ⋃ J : Finset (A₁''' ⊕ A₂'''),
      ((((𝒜₁.relabel f₁ h₁).relabel g₁ hg₁).prod ((𝒜₂.relabel f₂ h₂).relabel g₂ hg₂)).transport
        φ hbd).footprint (J.map (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding)) = univ)
    (hΨ' : ⋃ J : Finset (A₁''' ⊕ A₂'''),
      (((ℬ.relabel f h).relabel g hg).relabel i'' hg').footprint
        (J.map (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding)) = univ)
    (hI : ⋃ J : Finset (A₁''' ⊕ A₂'''),
      (((ℬ.relabel f h).relabel g hg).relabel e.symm.toEmbedding hs).footprint (J.map I) = univ) :
    ((relabelProdIso e₁.symm.toEmbedding e₂.symm.toEmbedding ((σ₁.relabel f₁ h₁).relabel g₁ hg₁)
        ((σ₂.relabel f₂ h₂).relabel g₂ hg₂) hs₁ hs₂ hsprod).symm.transport φ hbd hbd).trans
      (((((σ₁.relabel f₁ h₁).relabel g₁ hg₁).prod
          ((σ₂.relabel f₂ h₂).relabel g₂ hg₂)).transportRelabelIso _ hsprod φ hbd).trans
      ((Iso.relabel (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding) hΨ
        ((((relabelProdIso g₁ g₂ (σ₁.relabel f₁ h₁) (σ₂.relabel f₂ h₂) hg₁ hg₂
            hgprod).symm.transport φ hbd hbd).trans
          ((((σ₁.relabel f₁ h₁).prod (σ₂.relabel f₂ h₂)).transportRelabelIso _ hgprod φ hbd).trans
          ((Iso.relabel _ hgc
            ((((relabelProdIso f₁ f₂ σ₁ σ₂ h₁ h₂ hprod).symm.transport φ hbd hbd).trans
              (((σ₁.prod σ₂).transportRelabelIso _ hprod φ hbd).trans
              ((Φ.relabel _ hc).trans (τ.relabelRelabelIso i _ hi hc')))).trans
            ((τ.relabelCongrIso _ hsq.symm _).trans (τ.relabelRelabelIso f i' h h').symm))).trans
          ((τ.relabel f h).relabelRelabelIso i' _ h' hgc')))).trans
        (((τ.relabel f h).relabelCongrIso _ hsq₂.symm _).trans
          ((τ.relabel f h).relabelRelabelIso g i'' hg hg').symm))).trans
      ((((τ.relabel f h).relabel g hg).relabelRelabelCongrIso hg' hΨ' hs hI
          -- Stated through `by`, so that the proof has the expected type itself, and not one
          -- equal to it only after unfolding `Equiv.sumCongr`; `simp` rewrites through it then.
          (by
            exact Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm
              (e := Equiv.sumCongr e₁ e₂) (Function.Embedding.trans_equiv_eq_equiv_trans hsq hsq₂
                hsq₃ (by ext (a | b) <;> [simpa using DFunLike.congr_fun hr₁ a;
                  simpa using DFunLike.congr_fun hr₂ b]) hr))).trans
        ((τ.relabelRelabelRelabelSymmIso h hg hF hr).relabel I hI)))) =
    (((σ₁.relabelRelabelRelabelSymmIso h₁ hg₁ hF₁ hr₁).prod
        (σ₂.relabelRelabelRelabelSymmIso h₂ hg₂ hF₂ hr₂)).transport φ hbd hbd).trans
      ((((relabelProdIso F₁ F₂ σ₁ σ₂ hF₁ hF₂ hFprod).symm.transport φ hbd hbd).trans
        (((σ₁.prod σ₂).transportRelabelIso _ hFprod φ hbd).trans
        ((Φ.relabel _ hFc).trans (τ.relabelRelabelIso i _ hi hFc')))).trans
      ((τ.relabelCongrIso _ hsq₃.symm _).trans (τ.relabelRelabelIso F I hF hF').symm)) := by
  have hr₁' (a : A₁''') : f₁ (g₁ (e₁.symm a)) = F₁ a := by
    simpa using DFunLike.congr_fun hr₁ (e₁.symm a)
  have hr₂' (b : A₂''') : f₂ (g₂ (e₂.symm b)) = F₂ b := by
    simpa using DFunLike.congr_fun hr₂ (e₂.symm b)
  -- Reassociated, the isomorphisms induced by `Φ` along `f₁`, `f₂`, `f` and along `F₁`, `F₂`, `F`
  -- contain `(Φ.relabel _ _).trans (τ.relabelRelabelCongrIso …)`, whose components at an index are
  -- `≍` to those of `Φ` at its image (`G`, `O`, `H` and `G'`, `O'`, `H'`); they are generalized.
  simp only [Iso.trans_assoc, ← relabelRelabelCongrIso_def]
  ext1
  · have G := Φ.relabel_trans_relabelRelabelCongrIso_groupEquiv_heq hsq h hc hc' h'
    have O := Φ.relabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq hsq h hc hc' h'
    have H := Φ.relabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq hsq h hc hc' h'
    have G' := Φ.relabel_trans_relabelRelabelCongrIso_groupEquiv_heq hsq₃ hF hFc hFc' hF'
    have O' := Φ.relabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq hsq₃ hF hFc hFc' hF'
    have H' := Φ.relabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq hsq₃ hF hFc hFc'
      hF'
    generalize (Φ.relabel _ hc).trans (τ.relabelRelabelCongrIso hi hc' h h' hsq.symm) = Ψ
      at G O H ⊢
    generalize (Φ.relabel _ hFc).trans (τ.relabelRelabelCongrIso hi hFc' hF hF' hsq₃.symm) = Ψ'
      at G' O' H' ⊢
    ext α x
    -- Isotropy groups: both sides are `Φ` at indices that agree by `hr₁` and `hr₂`, applied to
    -- elements that agree up to casts and the components of `relabelProdIso`.
    · rcases α with a | b <;>
      · simp only [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv, MulEquiv.trans_apply,
          Iso.transport_toIso_groupEquiv, Iso.symm_toIso, ImplicitAtlas.Core.Iso.symm_groupEquiv,
          Iso.relabel_toIso, ImplicitAtlas.Core.Iso.relabelCore_groupEquiv,
          transportRelabelIso_toIso, ImplicitAtlasWithBoundary.transportRelabelIso_groupEquiv,
          ImplicitAtlas.Core.relabelCongrIso_groupEquiv,
          relabelRelabelCongrIso_toIso, ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
          relabelRelabelRelabelSymmIso_toIso, ImplicitAtlas.Core.Iso.relabelCore_trans,
          ImplicitAtlas.Core.relabelRelabelSymmIso_def,
          ImplicitAtlas.Core.relabelReflIso_groupEquiv, Iso.prod_toIso_groupEquiv_inl,
          Iso.prod_toIso_groupEquiv_inr, MulEquiv.refl_apply]
        apply eq_of_heq
        repeat (first | refine (MulEquiv.cast_apply_heq _ _).trans ?_ |
          refine (MulEquiv.cast_symm_apply_heq _ _).trans ?_)
        refine (G _ _).trans ?_
        apply HEq.symm
        refine (heq_of_eq (MulEquiv.trans_apply _ _ _)).trans ?_
        refine (heq_of_eq (MulEquiv.trans_apply _ _ _)).trans ?_
        refine (heq_of_eq (MulEquiv.trans_apply _ _ _)).trans ?_
        refine (G' _ _).trans
          (congr_arg₂_heq (fun a ↦ Φ.toIso.groupEquiv a) (by simp [hr₁', hr₂']) ?_)
        repeat (first | refine (relabelProdIso_toIso_groupEquiv_symm_apply_heq ..).trans ?_ |
          refine (heq_of_eq (MulEquiv.trans_apply _ _ _)).trans ?_ |
          refine (MulEquiv.cast_apply_heq _ _).trans ?_ |
          refine (MulEquiv.cast_symm_apply_heq _ _).trans ?_)
        apply HEq.symm
        repeat refine (relabelProdIso_toIso_groupEquiv_symm_apply_heq ..).trans ?_
        exact HEq.rfl
    -- Obstruction spaces: the same argument.
    · rcases α with a | b <;>
      · simp only [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
          LinearEquiv.trans_apply, Iso.transport_toIso_obstructionEquiv, Iso.symm_toIso,
          ImplicitAtlas.Core.Iso.symm_obstructionEquiv,
          Iso.relabel_toIso, ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv,
          transportRelabelIso_toIso, ImplicitAtlasWithBoundary.transportRelabelIso_obstructionEquiv,
          ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
          relabelRelabelCongrIso_toIso, ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
          relabelRelabelRelabelSymmIso_toIso, ImplicitAtlas.Core.Iso.relabelCore_trans,
          ImplicitAtlas.Core.relabelRelabelSymmIso_def,
          ImplicitAtlas.Core.relabelReflIso_obstructionEquiv, Iso.prod_toIso_obstructionEquiv_inl,
          Iso.prod_toIso_obstructionEquiv_inr, LinearEquiv.refl_apply]
        apply eq_of_heq
        repeat (first | refine (LinearEquiv.cast_apply_heq _ _).trans ?_ |
          refine (LinearEquiv.cast_symm_apply_heq _ _).trans ?_)
        refine (O _ _).trans ?_
        apply HEq.symm
        refine (heq_of_eq (LinearEquiv.trans_apply ..)).trans ?_
        refine (heq_of_eq (LinearEquiv.trans_apply ..)).trans ?_
        refine (heq_of_eq (LinearEquiv.trans_apply ..)).trans ?_
        refine (O' _ _).trans
          (congr_arg₂_heq (fun a ↦ Φ.toIso.obstructionEquiv a) (by simp [hr₁', hr₂']) ?_)
        repeat (first | refine (relabelProdIso_toIso_obstructionEquiv_symm_apply_heq ..).trans ?_ |
          refine (heq_of_eq (LinearEquiv.trans_apply ..)).trans ?_ |
          refine (LinearEquiv.cast_apply_heq _ _).trans ?_ |
          refine (LinearEquiv.cast_symm_apply_heq _ _).trans ?_)
        apply HEq.symm
        repeat refine (relabelProdIso_toIso_obstructionEquiv_symm_apply_heq ..).trans ?_
        exact HEq.rfl
    -- Thickenings: both sides are `Φ` at the same set of indices, applied to pairs whose
    -- components agree up to casts.
    · simp only [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
        Homeomorph.trans_apply, Iso.transport_toIso_thickeningHomeomorph, Iso.symm_toIso,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph, Iso.relabel_toIso,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph, transportRelabelIso_toIso,
        ImplicitAtlasWithBoundary.transportRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        relabelRelabelCongrIso_toIso, ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        relabelRelabelRelabelSymmIso_toIso, ImplicitAtlas.Core.Iso.relabelCore_trans,
        ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        Iso.prod_toIso_thickeningHomeomorph, relabelProdIso_toIso_thickeningHomeomorph,
        Homeomorph.refl_apply, id_eq]
      apply eq_of_heq
      repeat (first | apply HEq.trans (Homeomorph.cast_apply_heq _ _ _) |
        apply HEq.trans (Homeomorph.cast_symm_apply_heq _ _ _))
      refine (H _ _).trans ?_
      apply HEq.symm
      have hJ : Finset.map (F₁.sumMap F₂) α = Finset.map (f₁.sumMap f₂) (Finset.map (g₁.sumMap g₂)
          (Finset.map (e₁.symm.toEmbedding.sumMap e₂.symm.toEmbedding) α)) := by
        simp only [Finset.map_map]
        congr 1
        ext (a | b) <;> simp [hr₁', hr₂']
      refine (H' _ _).trans (congr_arg₂_heq (fun a ↦ Φ.toIso.thickeningHomeomorph a) hJ ?_)
      refine Prod.heq_of_fst_heq_of_snd_heq (congrArg Finset.toLeft hJ)
        (congrArg Finset.toRight hJ) ?_ ?_ <;>
      · simp only [Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Prod.map_fst,
          Prod.map_snd, Homeomorph.trans_apply]
        repeat (first | apply HEq.trans (Homeomorph.cast_apply_heq _ _ _) |
          apply HEq.trans (Homeomorph.cast_symm_apply_heq _ _ _))
        apply HEq.symm
        repeat apply HEq.trans (Homeomorph.cast_symm_apply_heq _ _ _)
        exact HEq.rfl
  -- Order isomorphisms: every step is the identity of the product preorder.
  · simp only [Iso.trans_orderIso, Iso.relabel_orderIso, relabelRelabelCongrIso_orderIso,
      relabelRelabelRelabelSymmIso_orderIso, Iso.transport_orderIso,
      transportRelabelIso_orderIso, Iso.symm_orderIso, relabelProdIso_orderIso,
      Iso.prod_orderIso, OrderIso.refl_trans, OrderIso.trans_refl, OrderIso.symm_refl]
    ext
    rfl

end RelabelSymmSquare

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
