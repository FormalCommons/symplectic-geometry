/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso
public import SymplecticGeometry.Topology.ImplicitAtlas.RelabelProd
public import TauCeti.Topology.ImplicitAtlas.CellLike.Prod
import all TauCeti.Topology.ImplicitAtlas.Boundary.Prod

/-!
# Relabelling a product of cell-like stratifications along `Sum.map`

Let `σ₁` and `σ₂` be cell-like stratifications of implicit atlases with boundary `𝒜₁` and `𝒜₂`,
indexed by `A₁` and `A₂` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon,
Definition 6.1.6), and `f₁ : A₁' ↪ A₁`, `f₂ : A₂' ↪ A₂` embeddings whose footprints cover. Tau
Ceti's product `σ₁.prod σ₂` stratifies the product atlas `𝒜₁.prod 𝒜₂`, indexed by `A₁ ⊕ A₂`
(Pardon, §6.3). Relabelling it along `f₁.sumMap f₂ : A₁' ⊕ A₂' ↪ A₁ ⊕ A₂` gives, up to
isomorphism, the product of the relabellings of `σ₁` along `f₁` and of `σ₂` along `f₂`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelProdIso`). Its isomorphism of
atlases is `TauCeti.ImplicitAtlas.Core.relabelProdIso`, and its order isomorphism is the identity of
`S₁ × S₂`: both stratify the thickening at `I ⊆ A₁' ⊕ A₂'` by `σ₁ × σ₂` at the same finite sets of
indices, which are equal but not equal by definition, so the strata correspond through
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.stratum_cast`.

The two sides are stratifications of the atlases with boundary `(𝒜₁.prod 𝒜₂).relabel _ _` and
`(𝒜₁.relabel f₁ hf₁).prod (𝒜₂.relabel f₂ hf₂)`, whose cores are those of the isomorphism of cores
only through `TauCeti.ImplicitAtlasWithBoundary.toCore_prod`, an equality by definition that Tau
Ceti's module does not expose; this file imports that module with `import all` to use it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6,
  §5.2 and §6.3.
-/

public section

open Set

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

section Cast

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)} {X : Type*} [TopologicalSpace X]
  {bd : Set X} {d : ℤ} {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*}
  [Preorder S] {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- The cast `X_I ≃ₜ X_I'` along `I = I'` carries the stratum map `σ_I` to `σ_I'`. -/
theorem stratum_cast {I I' : Finset A} (hI : I = I') (x : T I) :
    σ.stratum I' (Homeomorph.cast T hI x) = σ.stratum I x := by
  subst hI
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

end Cast

universe u v

variable {A₁ A₂ A₁' A₂' : Type*} [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₁']
  [DecidableEq A₂'] (f₁ : A₁' ↪ A₁) (f₂ : A₂' ↪ A₂)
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
  (σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁) (σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂)
  (hf₁ : ⋃ I : Finset A₁', 𝒜₁.footprint (I.map f₁) = univ)
  (hf₂ : ⋃ I : Finset A₂', 𝒜₂.footprint (I.map f₂) = univ)
  (h : ⋃ I : Finset (A₁' ⊕ A₂'), (𝒜₁.prod 𝒜₂).footprint (I.map (f₁.sumMap f₂)) = univ)

/-- **Relabelling a product of cell-like stratifications along `Sum.map`.** The relabelling of the
product `σ₁.prod σ₂` along `f₁.sumMap f₂ : A₁' ⊕ A₂' ↪ A₁ ⊕ A₂` is isomorphic to the product of
the relabellings of `σ₁` along `f₁` and of `σ₂` along `f₂`, by the isomorphism of atlases
`TauCeti.ImplicitAtlas.Core.relabelProdIso` and the identity of `S₁ × S₂`. -/
noncomputable def relabelProdIso :
    ((σ₁.prod σ₂).relabel (f₁.sumMap f₂) h).Iso ((σ₁.relabel f₁ hf₁).prod (σ₂.relabel f₂ hf₂))
    where
  -- The hypotheses `hf₁`, `hf₂` and `h` are stated for the atlases with boundary, and are those of
  -- `TauCeti.ImplicitAtlas.Core.relabelProdIso` by `TauCeti.ImplicitAtlasWithBoundary.toCore_prod`.
  toIso := ImplicitAtlas.Core.relabelProdIso f₁ f₂ hf₁ hf₂ h
  orderIso := OrderIso.refl _
  dim_orderIso s := by rw [OrderIso.refl_apply]
  preimage_orderIso_bdS := by rw [OrderIso.coe_refl, preimage_id]
  stratum_thickeningHomeomorph I x := by
    rw [stratum_prod, stratum_relabel, stratum_relabel, OrderIso.refl_apply, stratum_relabel,
      stratum_prod]
    -- The isomorphism is stated between the cores of the atlases with boundary, which are those
    -- of `TauCeti.ImplicitAtlas.Core.relabelProdIso` only by unfolding
    -- `TauCeti.ImplicitAtlasWithBoundary.prod`, so `rw` cannot match its lemma.
    erw [ImplicitAtlas.Core.relabelProdIso_thickeningHomeomorph]
    rw [Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd]
    exact Prod.ext (σ₁.stratum_cast _ x.1) (σ₂.stratum_cast _ x.2)

/-- The homeomorphism of thickenings of `relabelProdIso` at `I ⊆ A₁' ⊕ A₂'` is that of
`TauCeti.ImplicitAtlas.Core.relabelProdIso`: the product of the casts along
`(I.map (f₁.sumMap f₂)).toLeft = I.toLeft.map f₁` and
`(I.map (f₁.sumMap f₂)).toRight = I.toRight.map f₂`. -/
@[simp]
theorem relabelProdIso_toIso_thickeningHomeomorph (I : Finset (A₁' ⊕ A₂')) :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.thickeningHomeomorph I =
      (Homeomorph.cast T₁ (Finset.toLeft_map_sumMap I f₁ f₂)).prodCongr
        (Homeomorph.cast T₂ (Finset.toRight_map_sumMap I f₁ f₂)) :=
  ImplicitAtlas.Core.relabelProdIso_thickeningHomeomorph f₁ f₂ hf₁ hf₂ h I

/-- The groups of `relabelProdIso` are identified by the identity at a left index. -/
@[simp]
theorem relabelProdIso_toIso_groupEquiv_inl (a : A₁') :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.groupEquiv (.inl a) = MulEquiv.refl _ :=
  ImplicitAtlas.Core.relabelProdIso_groupEquiv_inl f₁ f₂ hf₁ hf₂ h a

/-- The groups of `relabelProdIso` are identified by the identity at a right index. -/
@[simp]
theorem relabelProdIso_toIso_groupEquiv_inr (b : A₂') :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.groupEquiv (.inr b) = MulEquiv.refl _ :=
  ImplicitAtlas.Core.relabelProdIso_groupEquiv_inr f₁ f₂ hf₁ hf₂ h b

/-- The obstruction spaces of `relabelProdIso` are identified by the identity at a left index. -/
@[simp]
theorem relabelProdIso_toIso_obstructionEquiv_inl (a : A₁') :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.obstructionEquiv (.inl a) = LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.relabelProdIso_obstructionEquiv_inl f₁ f₂ hf₁ hf₂ h a

/-- The obstruction spaces of `relabelProdIso` are identified by the identity at a right index. -/
@[simp]
theorem relabelProdIso_toIso_obstructionEquiv_inr (b : A₂') :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.obstructionEquiv (.inr b) =
      LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.relabelProdIso_obstructionEquiv_inr f₁ f₂ hf₁ hf₂ h b

/-- The order isomorphism of `relabelProdIso` is the identity of `S₁ × S₂`. -/
@[simp]
theorem relabelProdIso_orderIso :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).orderIso = OrderIso.refl (S₁ × S₂) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
