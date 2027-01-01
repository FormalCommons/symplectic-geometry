/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.RelabelProd
public import TauCeti.Topology.ImplicitAtlas.CellLike.Prod
import SymplecticGeometry.Topology.Homeomorph.Cast
public import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Basic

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
`Homeomorph.apply_cast`.

The two sides are stratifications of the atlases with boundary `(𝒜₁.prod 𝒜₂).relabel _ _` and
`(𝒜₁.relabel f₁ hf₁).prod (𝒜₂.relabel f₂ hf₂)`, whose cores are those of the isomorphism of cores
only through the equalities `TauCeti.ImplicitAtlasWithBoundary.toCore_relabel_prod` and
`TauCeti.ImplicitAtlasWithBoundary.toCore_prod`, which Tau Ceti does not expose as equalities by
definition. The isomorphism of atlases of `relabelProdIso` is therefore
`TauCeti.ImplicitAtlas.Core.relabelProdIso` composed on both sides with the isomorphisms by
identities along these equalities (`TauCeti.ImplicitAtlas.Core.Iso.ofEq`), as in
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.prod`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6,
  §5.2 and §6.3.
-/

public section

open Set

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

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
    ((σ₁.prod σ₂).relabel (f₁.sumMap f₂) h).Iso
      ((σ₁.relabel f₁ hf₁).prod (σ₂.relabel f₂ hf₂)) :=
  -- The cores of both sides are those of `TauCeti.ImplicitAtlas.Core.relabelProdIso` only by
  -- `toCore_relabel_prod` and `toCore_prod`, so its isomorphism is read through them.
  .ofToIso ((ImplicitAtlas.Core.Iso.ofEq (toCore_relabel_prod f₁ f₂ 𝒜₁ 𝒜₂ h
      (ImplicitAtlas.Core.iUnion_footprint_map_sumMap_eq_univ f₁ f₂ _ _ hf₁ hf₂))).trans
    ((ImplicitAtlas.Core.relabelProdIso f₁ f₂ hf₁ hf₂ _).trans
      (ImplicitAtlas.Core.Iso.ofEq
        (toCore_prod (𝒜₁.relabel f₁ hf₁) (𝒜₂.relabel f₂ hf₂)).symm))) fun I x => by
    rw [stratum_prod, stratum_relabel, stratum_relabel, stratum_relabel, stratum_prod]
    simp only [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
      ImplicitAtlas.Core.Iso.ofEq_thickeningHomeomorph,
      ImplicitAtlas.Core.relabelProdIso_thickeningHomeomorph, Homeomorph.trans_apply,
      Homeomorph.refl_apply, Homeomorph.coe_prodCongr]
    exact Prod.ext (Homeomorph.apply_cast _ σ₁.stratum _ x.1)
      (Homeomorph.apply_cast _ σ₂.stratum _ x.2)

/-- The isomorphism of atlases of `relabelProdIso` is `TauCeti.ImplicitAtlas.Core.relabelProdIso`,
read through the equalities `toCore_relabel_prod` and `toCore_prod` of the cores. -/
theorem relabelProdIso_toIso :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso =
      (ImplicitAtlas.Core.Iso.ofEq (toCore_relabel_prod f₁ f₂ 𝒜₁ 𝒜₂ h
          (ImplicitAtlas.Core.iUnion_footprint_map_sumMap_eq_univ f₁ f₂ _ _ hf₁ hf₂))).trans
        ((ImplicitAtlas.Core.relabelProdIso f₁ f₂ hf₁ hf₂ _).trans
          (ImplicitAtlas.Core.Iso.ofEq
            (toCore_prod (𝒜₁.relabel f₁ hf₁) (𝒜₂.relabel f₂ hf₂)).symm)) :=
  Iso.ofToIso_toIso ..

/-- The homeomorphism of thickenings of `relabelProdIso` at `I ⊆ A₁' ⊕ A₂'` is that of
`TauCeti.ImplicitAtlas.Core.relabelProdIso`: the product of the casts along
`(I.map (f₁.sumMap f₂)).toLeft = I.toLeft.map f₁` and
`(I.map (f₁.sumMap f₂)).toRight = I.toRight.map f₂`. -/
@[simp]
theorem relabelProdIso_toIso_thickeningHomeomorph (I : Finset (A₁' ⊕ A₂')) :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.thickeningHomeomorph I =
      (Homeomorph.cast T₁ (Finset.toLeft_map_sumMap I f₁ f₂)).prodCongr
        (Homeomorph.cast T₂ (Finset.toRight_map_sumMap I f₁ f₂)) := by
  ext x
  all_goals
    rw [relabelProdIso_toIso, ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
      ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
      ImplicitAtlas.Core.Iso.ofEq_thickeningHomeomorph,
      ImplicitAtlas.Core.Iso.ofEq_thickeningHomeomorph,
      ImplicitAtlas.Core.relabelProdIso_thickeningHomeomorph]
    simp only [Homeomorph.trans_apply, Homeomorph.refl_apply, Homeomorph.coe_prodCongr,
      Prod.map_fst, Prod.map_snd, id_eq]

/-- The groups of `relabelProdIso` are identified by the identity at a left index. -/
@[simp]
theorem relabelProdIso_toIso_groupEquiv_inl (a : A₁') :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.groupEquiv (.inl a) = MulEquiv.refl _ := by
  ext
  rw [relabelProdIso_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv,
    ImplicitAtlas.Core.Iso.trans_groupEquiv, ImplicitAtlas.Core.Iso.ofEq_groupEquiv,
    ImplicitAtlas.Core.Iso.ofEq_groupEquiv, ImplicitAtlas.Core.relabelProdIso_groupEquiv_inl]
  -- Composites with identities, over the groups `Sum.elim Γ₁ Γ₂ (.inl (f₁ a))`, which are
  -- `Γ₁ (f₁ a)` by definition.
  rfl

/-- The groups of `relabelProdIso` are identified by the identity at a right index. -/
@[simp]
theorem relabelProdIso_toIso_groupEquiv_inr (b : A₂') :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.groupEquiv (.inr b) = MulEquiv.refl _ := by
  ext
  rw [relabelProdIso_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv,
    ImplicitAtlas.Core.Iso.trans_groupEquiv, ImplicitAtlas.Core.Iso.ofEq_groupEquiv,
    ImplicitAtlas.Core.Iso.ofEq_groupEquiv, ImplicitAtlas.Core.relabelProdIso_groupEquiv_inr]
  -- As for `relabelProdIso_toIso_groupEquiv_inl`.
  rfl

/-- The obstruction spaces of `relabelProdIso` are identified by the identity at a left index. -/
@[simp]
theorem relabelProdIso_toIso_obstructionEquiv_inl (a : A₁') :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.obstructionEquiv (.inl a) =
      LinearEquiv.refl ℝ _ := by
  ext
  rw [relabelProdIso_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
    ImplicitAtlas.Core.Iso.trans_obstructionEquiv, ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv,
    ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv,
    ImplicitAtlas.Core.relabelProdIso_obstructionEquiv_inl]
  -- Composites with identities, over the spaces `Sum.elim E₁ E₂ (.inl (f₁ a))`, which are
  -- `E₁ (f₁ a)` by definition.
  rfl

/-- The obstruction spaces of `relabelProdIso` are identified by the identity at a right index. -/
@[simp]
theorem relabelProdIso_toIso_obstructionEquiv_inr (b : A₂') :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).toIso.obstructionEquiv (.inr b) =
      LinearEquiv.refl ℝ _ := by
  ext
  rw [relabelProdIso_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
    ImplicitAtlas.Core.Iso.trans_obstructionEquiv, ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv,
    ImplicitAtlas.Core.Iso.ofEq_obstructionEquiv,
    ImplicitAtlas.Core.relabelProdIso_obstructionEquiv_inr]
  -- As for `relabelProdIso_toIso_obstructionEquiv_inl`.
  rfl

/-- The order isomorphism of `relabelProdIso` is the identity of `S₁ × S₂`. -/
@[simp]
theorem relabelProdIso_orderIso :
    (relabelProdIso f₁ f₂ σ₁ σ₂ hf₁ hf₂ h).orderIso = OrderIso.refl (S₁ × S₂) :=
  Iso.ofToIso_orderIso ..

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
