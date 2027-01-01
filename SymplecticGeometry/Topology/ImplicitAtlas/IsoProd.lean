/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Transport
public import TauCeti.Topology.ImplicitAtlas.Boundary.Prod

/-!
# Products of isomorphisms of implicit atlases, and products of transports

Let `𝒜₁, 𝒜₁'` be implicit atlases (their cores, `TauCeti.ImplicitAtlas.Core`) on `X₁` indexed by
`A₁`, and `𝒜₂, 𝒜₂'` ones on `X₂` indexed by `A₂`. Isomorphisms `Φ₁ : 𝒜₁ ≅ 𝒜₁'` and
`Φ₂ : 𝒜₂ ≅ 𝒜₂'` (`TauCeti.ImplicitAtlas.Core.Iso`) give an isomorphism of Tau Ceti's product
atlases on `X₁ × X₂`, indexed by `A₁ ⊕ A₂` (`TauCeti.ImplicitAtlas.Core.Iso.prod`): at an index
`inl a` or `inr b` its isomorphisms of isotropy groups and of obstruction spaces are those of
`Φ₁` at `a` or of `Φ₂` at `b`, and at `I ⊆ A₁ ⊕ A₂` its homeomorphism of thickenings
`X₁_(I.toLeft) × X₂_(I.toRight)` is the product of those of `Φ₁` at `I.toLeft` and of `Φ₂` at
`I.toRight` [Pardon2016, Definition 6.3.1 and §5.2]. Every condition holds factor by factor. The
product respects identities, inverses and composites (`TauCeti.ImplicitAtlas.Core.Iso.refl_prod`,
`TauCeti.ImplicitAtlas.Core.Iso.prod_symm`, `TauCeti.ImplicitAtlas.Core.Iso.prod_trans`).

Transport along homeomorphisms `e₁ : X₁ ≃ₜ Y₁` and `e₂ : X₂ ≃ₜ Y₂` commutes with products: the
product of the transports is the transport of the product along `e₁.prodCongr e₂`, for cores
(`TauCeti.ImplicitAtlas.Core.prod_transport`) and for atlases with boundary
(`TauCeti.ImplicitAtlasWithBoundary.prod_transport`). Both sides have the same thickenings,
Kuranishi maps, regular loci, footprint maps and boundaries, and their base identifications
`X₁_∅ × X₂_∅ ≃ₜ Y₁ × Y₂` agree.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.3.1 and
  §5.2.
-/

public section

open Set

namespace TauCeti.ImplicitAtlas.Core

universe u v u' v' u'' v''

variable {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁]
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂]

/-! ### Products of isomorphisms -/

section IsoProd

variable {Γ₁' : A₁ → Type u'} [∀ a, Group (Γ₁' a)] [∀ a, Finite (Γ₁' a)]
  {E₁' : A₁ → Type v'} [∀ a, NormedAddCommGroup (E₁' a)] [∀ a, NormedSpace ℝ (E₁' a)]
  [∀ a, FiniteDimensional ℝ (E₁' a)] {ρ₁' : ∀ a, Representation ℝ (Γ₁' a) (E₁' a)}
  {T₁' : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁' I)] [∀ I, T2Space (T₁' I)]
  {act₁' : ∀ I : Finset A₁, ((a : I) → Γ₁' a) →* (T₁' I ≃ₜ T₁' I)}
  {Γ₂' : A₂ → Type u'} [∀ b, Group (Γ₂' b)] [∀ b, Finite (Γ₂' b)]
  {E₂' : A₂ → Type v'} [∀ b, NormedAddCommGroup (E₂' b)] [∀ b, NormedSpace ℝ (E₂' b)]
  [∀ b, FiniteDimensional ℝ (E₂' b)] {ρ₂' : ∀ b, Representation ℝ (Γ₂' b) (E₂' b)}
  {T₂' : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂' I)] [∀ I, T2Space (T₂' I)]
  {act₂' : ∀ I : Finset A₂, ((b : I) → Γ₂' b) →* (T₂' I ≃ₜ T₂' I)}
  {𝒜₁ : ImplicitAtlas.Core Γ₁ E₁ ρ₁ T₁ act₁ X₁} {𝒜₁' : ImplicitAtlas.Core Γ₁' E₁' ρ₁' T₁' act₁' X₁}
  {𝒜₂ : ImplicitAtlas.Core Γ₂ E₂ ρ₂ T₂ act₂ X₂} {𝒜₂' : ImplicitAtlas.Core Γ₂' E₂' ρ₂' T₂' act₂' X₂}

/-- The **product of isomorphisms of implicit atlases** `Φ₁ : 𝒜₁ ≅ 𝒜₁'` and `Φ₂ : 𝒜₂ ≅ 𝒜₂'`:
the isomorphism `𝒜₁.prod 𝒜₂ ≅ 𝒜₁'.prod 𝒜₂'` whose isomorphisms of isotropy groups and of
obstruction spaces at `inl a` and `inr b` are those of `Φ₁` at `a` and of `Φ₂` at `b`, and whose
homeomorphism of thickenings at `I ⊆ A₁ ⊕ A₂` is `Φ₁_(I.toLeft) × Φ₂_(I.toRight)`. -/
def Iso.prod (Φ₁ : 𝒜₁.Iso 𝒜₁') (Φ₂ : 𝒜₂.Iso 𝒜₂') : (𝒜₁.prod 𝒜₂).Iso (𝒜₁'.prod 𝒜₂') where
  groupEquiv
    | .inl a => Φ₁.groupEquiv a
    | .inr b => Φ₂.groupEquiv b
  obstructionEquiv
    | .inl a => Φ₁.obstructionEquiv a
    | .inr b => Φ₂.obstructionEquiv b
  obstructionEquiv_rep
    | .inl a, g, v => by
      simp only [sumElimRep_inl]
      exact Φ₁.obstructionEquiv_rep a g v
    | .inr b, g, v => by
      simp only [sumElimRep_inr]
      exact Φ₂.obstructionEquiv_rep b g v
  thickeningHomeomorph I :=
    (Φ₁.thickeningHomeomorph I.toLeft).prodCongr (Φ₂.thickeningHomeomorph I.toRight)
  thickeningHomeomorph_act I g x := by
    simp only [prodAct_apply, Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd]
    exact Prod.ext (Φ₁.thickeningHomeomorph_act _ _ x.1) (Φ₂.thickeningHomeomorph_act _ _ x.2)
  baseHomeomorph_thickeningHomeomorph x := by
    rw [baseHomeomorph_prod, baseHomeomorph_prod]
    exact Prod.ext (Φ₁.baseHomeomorph_thickeningHomeomorph x.1)
      (Φ₂.baseHomeomorph_thickeningHomeomorph x.2)
  kuranishi_thickeningHomeomorph
    | I, ⟨.inl a, _⟩, x => by
      rw [kuranishi_prod, kuranishi_prod, prodKuranishi_inl, prodKuranishi_inl]
      exact Φ₁.kuranishi_thickeningHomeomorph I.toLeft ⟨a, _⟩ x.1
    | I, ⟨.inr b, _⟩, x => by
      rw [kuranishi_prod, kuranishi_prod, prodKuranishi_inr, prodKuranishi_inr]
      exact Φ₂.kuranishi_thickeningHomeomorph I.toRight ⟨b, _⟩ x.2
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [regLocus_prod, regLocus_prod]
    exact and_congr (Φ₁.thickeningHomeomorph_mem_regLocus_iff _ x.1)
      (Φ₂.thickeningHomeomorph_mem_regLocus_iff _ x.2)
  footprintMap_thickeningHomeomorph I J h x hx := by
    rw [footprintMap_prod, footprintMap_prod]
    exact Prod.ext (Φ₁.footprintMap_thickeningHomeomorph _ ⟨x.val.1, _⟩ _)
      (Φ₂.footprintMap_thickeningHomeomorph _ ⟨x.val.2, _⟩ _)

variable (Φ₁ : 𝒜₁.Iso 𝒜₁') (Φ₂ : 𝒜₂.Iso 𝒜₂')

@[simp]
theorem Iso.prod_groupEquiv_inl (a : A₁) :
    (Φ₁.prod Φ₂).groupEquiv (.inl a) = Φ₁.groupEquiv a :=
  (rfl)

@[simp]
theorem Iso.prod_groupEquiv_inr (b : A₂) :
    (Φ₁.prod Φ₂).groupEquiv (.inr b) = Φ₂.groupEquiv b :=
  (rfl)

@[simp]
theorem Iso.prod_obstructionEquiv_inl (a : A₁) :
    (Φ₁.prod Φ₂).obstructionEquiv (.inl a) = Φ₁.obstructionEquiv a :=
  (rfl)

@[simp]
theorem Iso.prod_obstructionEquiv_inr (b : A₂) :
    (Φ₁.prod Φ₂).obstructionEquiv (.inr b) = Φ₂.obstructionEquiv b :=
  (rfl)

/-- The homeomorphism of thickenings of `Φ₁.prod Φ₂` at `I ⊆ A₁ ⊕ A₂` is
`Φ₁_(I.toLeft) × Φ₂_(I.toRight)`. -/
@[simp]
theorem Iso.prod_thickeningHomeomorph (I : Finset (A₁ ⊕ A₂)) :
    (Φ₁.prod Φ₂).thickeningHomeomorph I =
      (Φ₁.thickeningHomeomorph I.toLeft).prodCongr (Φ₂.thickeningHomeomorph I.toRight) :=
  (rfl)

variable (𝒜₁ 𝒜₂) in
/-- The product of the identity isomorphisms is the identity isomorphism of the product. -/
@[simp]
theorem Iso.refl_prod : (Iso.refl 𝒜₁).prod (Iso.refl 𝒜₂) = Iso.refl (𝒜₁.prod 𝒜₂) := by
  -- `simp` leaves goals whose sides differ only in the instances on `Sum.elim Γ₁ Γ₂ (.inl a)`,
  -- which are those on `Γ₁ a` by definition.
  ext (_ | _) <;> simp <;> rfl

/-- The inverse of a product of isomorphisms is the product of the inverses. -/
@[simp]
theorem Iso.prod_symm : (Φ₁.prod Φ₂).symm = Φ₁.symm.prod Φ₂.symm := by
  -- `simp` leaves goals whose sides differ only in the instances on `Sum.elim Γ₁ Γ₂ (.inl a)`,
  -- which are those on `Γ₁ a` by definition.
  ext (_ | _) <;> simp <;> rfl

/-- The composite of products of isomorphisms is the product of the composites. -/
theorem Iso.prod_trans {Γ₁'' : A₁ → Type u''} [∀ a, Group (Γ₁'' a)] [∀ a, Finite (Γ₁'' a)]
    {E₁'' : A₁ → Type v''} [∀ a, NormedAddCommGroup (E₁'' a)] [∀ a, NormedSpace ℝ (E₁'' a)]
    [∀ a, FiniteDimensional ℝ (E₁'' a)] {ρ₁'' : ∀ a, Representation ℝ (Γ₁'' a) (E₁'' a)}
    {T₁'' : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁'' I)] [∀ I, T2Space (T₁'' I)]
    {act₁'' : ∀ I : Finset A₁, ((a : I) → Γ₁'' a) →* (T₁'' I ≃ₜ T₁'' I)}
    {Γ₂'' : A₂ → Type u''} [∀ b, Group (Γ₂'' b)] [∀ b, Finite (Γ₂'' b)]
    {E₂'' : A₂ → Type v''} [∀ b, NormedAddCommGroup (E₂'' b)] [∀ b, NormedSpace ℝ (E₂'' b)]
    [∀ b, FiniteDimensional ℝ (E₂'' b)] {ρ₂'' : ∀ b, Representation ℝ (Γ₂'' b) (E₂'' b)}
    {T₂'' : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂'' I)] [∀ I, T2Space (T₂'' I)]
    {act₂'' : ∀ I : Finset A₂, ((b : I) → Γ₂'' b) →* (T₂'' I ≃ₜ T₂'' I)}
    {𝒜₁'' : ImplicitAtlas.Core Γ₁'' E₁'' ρ₁'' T₁'' act₁'' X₁}
    {𝒜₂'' : ImplicitAtlas.Core Γ₂'' E₂'' ρ₂'' T₂'' act₂'' X₂}
    (Ψ₁ : 𝒜₁'.Iso 𝒜₁'') (Ψ₂ : 𝒜₂'.Iso 𝒜₂'') :
    (Φ₁.trans Ψ₁).prod (Φ₂.trans Ψ₂) = (Φ₁.prod Φ₂).trans (Ψ₁.prod Ψ₂) := by
  -- `simp` leaves goals whose sides differ only in the instances on `Sum.elim Γ₁ Γ₂ (.inl a)`,
  -- which are those on `Γ₁ a` by definition.
  ext (_ | _) <;> simp <;> rfl

end IsoProd

/-! ### Products of transports -/

variable {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  (𝒜₁ : ImplicitAtlas.Core Γ₁ E₁ ρ₁ T₁ act₁ X₁) (𝒜₂ : ImplicitAtlas.Core Γ₂ E₂ ρ₂ T₂ act₂ X₂)
  (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂)

/-- **Transport commutes with products.** The product of the transports of `𝒜₁` along
`e₁ : X₁ ≃ₜ Y₁` and of `𝒜₂` along `e₂ : X₂ ≃ₜ Y₂` is the transport of `𝒜₁.prod 𝒜₂` along
`e₁.prodCongr e₂`. -/
theorem prod_transport :
    (𝒜₁.transport e₁).prod (𝒜₂.transport e₂) = (𝒜₁.prod 𝒜₂).transport (e₁.prodCongr e₂) :=
  -- Both base identifications send `(x₁, x₂)` to `(e₁ (b₁ x₁), e₂ (b₂ x₂))` by definition of
  -- `Homeomorph.prodCongr` and `Homeomorph.trans`.
  Core.ext (Homeomorph.ext fun _ ↦ by
    rw [baseHomeomorph_prod, baseHomeomorph_transport, baseHomeomorph_transport,
      baseHomeomorph_transport, baseHomeomorph_prod]
    rfl)
    (by rw [kuranishi_prod, kuranishi_transport, kuranishi_transport, kuranishi_transport,
      kuranishi_prod])
    (funext fun I ↦ by rw [regLocus_prod, regLocus_transport, regLocus_transport,
      regLocus_transport, regLocus_prod])
    fun _ _ h x ↦ (footprintMap_prod _ _ h x).trans <| Eq.symm <|
      (footprintMap_transport _ _ h _).trans (footprintMap_prod 𝒜₁ 𝒜₂ h _)

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

universe u v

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
  {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂] {bdY₁ : Set Y₁} {bdY₂ : Set Y₂}
  (𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ X₁ bd₁ d₁)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ X₂ bd₂ d₂)
  (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂) (hbd₁ : bd₁ = e₁ ⁻¹' bdY₁) (hbd₂ : bd₂ = e₂ ⁻¹' bdY₂)

include hbd₁ hbd₂ in
/-- The base boundary `∂X₁ × X₂ ∪ X₁ × ∂X₂` of a product is the preimage along `e₁ × e₂` of
`∂Y₁ × Y₂ ∪ Y₁ × ∂Y₂` when `∂X₁ = e₁⁻¹(∂Y₁)` and `∂X₂ = e₂⁻¹(∂Y₂)`. -/
theorem prod_bd_eq_preimage_prodCongr :
    bd₁ ×ˢ univ ∪ univ ×ˢ bd₂ = e₁.prodCongr e₂ ⁻¹' (bdY₁ ×ˢ univ ∪ univ ×ˢ bdY₂) := by
  subst hbd₁ hbd₂
  rfl

/-- **Transport commutes with products of atlases with boundary.** The product of the transports
of `𝒜₁` along `e₁ : X₁ ≃ₜ Y₁` and of `𝒜₂` along `e₂ : X₂ ≃ₜ Y₂` is the transport of `𝒜₁.prod 𝒜₂`
along `e₁.prodCongr e₂`. -/
theorem prod_transport :
    (𝒜₁.transport e₁ hbd₁).prod (𝒜₂.transport e₂ hbd₂) =
      (𝒜₁.prod 𝒜₂).transport (e₁.prodCongr e₂) (prod_bd_eq_preimage_prodCongr e₁ e₂ hbd₁ hbd₂) :=
  ext (by rw [toCore_prod, toCore_transport, toCore_transport, toCore_transport, toCore_prod,
    ImplicitAtlas.Core.prod_transport]) fun I ↦ by
    rw [boundary_prod, boundary_transport, boundary_transport, boundary_transport, boundary_prod]

end TauCeti.ImplicitAtlasWithBoundary
