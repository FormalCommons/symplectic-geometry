/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Subatlas
public import TauCeti.Topology.ImplicitAtlas.Boundary.Prod
public import TauCeti.Topology.Homeomorph.Cast
public import SymplecticGeometry.Data.Finset.Sum
import SymplecticGeometry.Topology.Homeomorph.Cast
import SymplecticGeometry.Topology.ImplicitAtlas.Subatlas.FromTauCeti

/-!
# Relabelling a product of implicit atlases along `Sum.map`

Let `𝒜₁` and `𝒜₂` be implicit atlases (their cores, `TauCeti.ImplicitAtlas.Core`) indexed by `A₁`
and `A₂`, and `f₁ : A₁' ↪ A₁`, `f₂ : A₂' ↪ A₂` embeddings whose footprints `V₁_(f₁ I₁)` and
`V₂_(f₂ I₂)` cover. Then the footprints of Tau Ceti's product `𝒜₁.prod 𝒜₂` at the images along
`f₁.sumMap f₂ : A₁' ⊕ A₂' ↪ A₁ ⊕ A₂` cover `X₁ × X₂`
(`TauCeti.ImplicitAtlas.Core.iUnion_footprint_map_sumMap_eq_univ`, and
`TauCeti.ImplicitAtlasWithBoundary.iUnion_footprint_map_sumMap_eq_univ` for atlases with
boundary), and the relabelling of the product along `f₁.sumMap f₂` is isomorphic to the product
of the relabellings (`TauCeti.ImplicitAtlas.Core.relabelProdIso`) [Pardon2016, Definition 6.3.1
and §5.2]. For atlases with boundary, the core of the relabelled product is the relabelled product
of the cores (`TauCeti.ImplicitAtlasWithBoundary.toCore_relabel_prod`).

At `I ⊆ A₁' ⊕ A₂'` the thickenings of the two sides are
`X₁_((I.map (f₁.sumMap f₂)).toLeft) × X₂_((I.map (f₁.sumMap f₂)).toRight)` and
`X₁_(I.toLeft.map f₁) × X₂_(I.toRight.map f₂)`, at equal finite sets of indices
(`Finset.toLeft_map_sumMap`, `Finset.toRight_map_sumMap`) that are not equal by definition, so the
isomorphism identifies them by `Homeomorph.cast`. Its isotropy groups and obstruction spaces at
`inl a` and `inr b` are equal by definition, and it identifies them by identities.

The casts carry the Kuranishi maps, the regular loci and the footprint maps of a core along an
equality of finite sets of indices (`Homeomorph.apply_mk_cast`, `Homeomorph.cast_mem_iff`, and
`TauCeti.ImplicitAtlas.Core.footprintMap_cast` in
`SymplecticGeometry.Topology.ImplicitAtlas.Subatlas`), and they are equivariant
(`TauCeti.ImplicitAtlas.cast_act`, the public copy of Tau Ceti's `private` lemma in
`SymplecticGeometry.Topology.ImplicitAtlas.Subatlas.FromTauCeti`). The construction of
`TauCeti.ImplicitAtlas.Core.relabelProdIso` adapts to cores and products Tau Ceti's
`TauCeti.ImplicitAtlas.relabelRelabelIso`, with the same proofs.

An isomorphism `Φ` from the core of the product, transported along `e : X₁ × X₂ ≃ₜ X`, to the core
of the relabelling of an atlas `𝒜` along `ι : A₁ ⊕ A₂ ↪ A` carries this covering to the footprints
of `𝒜` at the images along `(f₁.sumMap f₂).trans ι`
(`TauCeti.ImplicitAtlas.Core.Iso.iUnion_footprint_sumMap_trans_eq_univ`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.3.1 and
  §5.2.
-/

public section

open Set
open Finset hiding range

namespace TauCeti.ImplicitAtlas.Core

universe u v

variable {A₁ A₂ A₁' A₂' : Type*} [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₁']
  [DecidableEq A₂'] (f₁ : A₁' ↪ A₁) (f₂ : A₂' ↪ A₂)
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
  (𝒜₁ : ImplicitAtlas.Core Γ₁ E₁ ρ₁ T₁ act₁ X₁) (𝒜₂ : ImplicitAtlas.Core Γ₂ E₂ ρ₂ T₂ act₂ X₂)

omit [DecidableEq A₁'] [DecidableEq A₂'] in
/-- If the footprints `V₁_(f₁ I₁)` cover `X₁` and the footprints `V₂_(f₂ I₂)` cover `X₂`, then the
footprints of the product atlas at the finite sets `I.map (f₁.sumMap f₂)` cover `X₁ × X₂`. -/
theorem iUnion_footprint_map_sumMap_eq_univ
    (hf₁ : ⋃ I : Finset A₁', 𝒜₁.footprint (I.map f₁) = univ)
    (hf₂ : ⋃ I : Finset A₂', 𝒜₂.footprint (I.map f₂) = univ) :
    ⋃ I : Finset (A₁' ⊕ A₂'), (𝒜₁.prod 𝒜₂).footprint (I.map (f₁.sumMap f₂)) = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨I₁, h₁⟩ := mem_iUnion.1 (hf₁ ▸ mem_univ y.1)
  obtain ⟨I₂, h₂⟩ := mem_iUnion.1 (hf₂ ▸ mem_univ y.2)
  refine mem_iUnion.2 ⟨I₁.disjSum I₂, ?_⟩
  rw [footprint_prod, toLeft_map_sumMap, toRight_map_sumMap, toLeft_disjSum, toRight_disjSum]
  exact ⟨h₁, h₂⟩

variable {𝒜₁ 𝒜₂} (hf₁ : ⋃ I : Finset A₁', 𝒜₁.footprint (I.map f₁) = univ)
  (hf₂ : ⋃ I : Finset A₂', 𝒜₂.footprint (I.map f₂) = univ)
  (h : ⋃ I : Finset (A₁' ⊕ A₂'), (𝒜₁.prod 𝒜₂).footprint (I.map (f₁.sumMap f₂)) = univ)

/-- **Relabelling a product along `Sum.map`.** The relabelling of the product `𝒜₁.prod 𝒜₂` along
`f₁.sumMap f₂ : A₁' ⊕ A₂' ↪ A₁ ⊕ A₂` is isomorphic to the product of the relabellings of `𝒜₁`
along `f₁` and of `𝒜₂` along `f₂`: its groups and obstruction spaces are identified by identities,
and its homeomorphism of thickenings at `I` is the product of the casts along
`(I.map (f₁.sumMap f₂)).toLeft = I.toLeft.map f₁` and
`(I.map (f₁.sumMap f₂)).toRight = I.toRight.map f₂`. -/
noncomputable def relabelProdIso :
    ((𝒜₁.prod 𝒜₂).relabel (f₁.sumMap f₂) h).Iso ((𝒜₁.relabel f₁ hf₁).prod (𝒜₂.relabel f₂ hf₂))
    where
  groupEquiv
    | .inl _ => MulEquiv.refl _
    | .inr _ => MulEquiv.refl _
  obstructionEquiv
    | .inl _ => LinearEquiv.refl ℝ _
    | .inr _ => LinearEquiv.refl ℝ _
  -- At `inl a`, both sides are `ρ₁ (f₁ a)` read through identities; `rfl` closes the goal since
  -- the instances on `Sum.elim E₁ E₂ (.inl (f₁ a))` are those on `E₁ (f₁ a)` only by definition.
  obstructionEquiv_rep
    | .inl _, _, _ => by
      simp only [Sum.elim_inl, Function.Embedding.coe_sumMap, Sum.map_inl, sumElimRep_inl]
      rfl
    | .inr _, _, _ => by
      simp only [Sum.elim_inr, Function.Embedding.coe_sumMap, Sum.map_inr, sumElimRep_inr]
      rfl
  thickeningHomeomorph I :=
    (Homeomorph.cast T₁ (toLeft_map_sumMap I f₁ f₂)).prodCongr
      (Homeomorph.cast T₂ (toRight_map_sumMap I f₁ f₂))
  thickeningHomeomorph_act I g x := by
    simp only [prodAct_apply, relabelAct_apply, Homeomorph.coe_prodCongr, Prod.map_fst,
      Prod.map_snd]
    -- `simp` rewrites only the left side's `relabelAct` by `relabelAct_apply`, so the right
    -- side's actions are rewritten by it in the terms below.
    refine Prod.ext ((ImplicitAtlas.cast_act _ _ _ (fun a _ ha ↦ ?_) _).trans
      (DFunLike.congr_fun (relabelAct_apply f₁ act₁ _ _).symm _))
      ((ImplicitAtlas.cast_act _ _ _ (fun b _ hb ↦ ?_) _).trans
      (DFunLike.congr_fun (relabelAct_apply f₂ act₂ _ _).symm _))
    · obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
      refine (MulEquiv.piFinsetMap_apply_mk (Sum.elim Γ₁ Γ₂) (f₁.sumMap f₂) I g
        ⟨_, mem_toLeft.1 ha'⟩).trans ?_
      symm
      exact MulEquiv.piFinsetMap_apply_mk Γ₁ f₁ I.toLeft _ ⟨a, ha'⟩
    · obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
      refine (MulEquiv.piFinsetMap_apply_mk (Sum.elim Γ₁ Γ₂) (f₁.sumMap f₂) I g
        ⟨_, mem_toRight.1 hb'⟩).trans ?_
      symm
      exact MulEquiv.piFinsetMap_apply_mk Γ₂ f₂ I.toRight _ ⟨b, hb'⟩
  baseHomeomorph_thickeningHomeomorph x := by
    rw [baseHomeomorph_prod, baseHomeomorph_relabel, baseHomeomorph_relabel, baseHomeomorph_relabel,
      baseHomeomorph_prod]
    -- The left and right parts of `∅.map (f₁.sumMap f₂)` and the images of those of `∅` are all
    -- `∅` by definition, so both casts are casts along `rfl`.
    exact congrArg₂ (fun (e₁ : T₁ ∅ ≃ₜ T₁ ∅) (e₂ : T₂ ∅ ≃ₜ T₂ ∅) ↦
      (𝒜₁.baseHomeomorph.prodCongr 𝒜₂.baseHomeomorph) (e₁.prodCongr e₂ x))
      (Homeomorph.cast_refl T₁ _) (Homeomorph.cast_refl T₂ _)
  kuranishi_thickeningHomeomorph
    | I, ⟨.inl a, ha⟩, x => by
      simp only [kuranishi_prod, kuranishi_relabel]
      rw [prodKuranishi_inl, relabelKuranishi_apply]
      exact (Homeomorph.apply_mk_cast T₁ 𝒜₁.kuranishi (toLeft_map_sumMap I f₁ f₂) (f₁ a) _ _
          x.1).trans
        ((prodKuranishi_inl 𝒜₁.kuranishi 𝒜₂.kuranishi _ (f₁ a) _ x).symm.trans
          (relabelKuranishi_apply (f₁.sumMap f₂) (prodKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I
            ⟨.inl a, ha⟩ x).symm)
    | I, ⟨.inr b, hb⟩, x => by
      simp only [kuranishi_prod, kuranishi_relabel]
      rw [prodKuranishi_inr, relabelKuranishi_apply]
      exact (Homeomorph.apply_mk_cast T₂ 𝒜₂.kuranishi (toRight_map_sumMap I f₁ f₂) (f₂ b) _ _
          x.2).trans
        ((prodKuranishi_inr 𝒜₁.kuranishi 𝒜₂.kuranishi _ (f₂ b) _ x).symm.trans
          (relabelKuranishi_apply (f₁.sumMap f₂) (prodKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I
            ⟨.inr b, hb⟩ x).symm)
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [regLocus_prod, regLocus_relabel, regLocus_relabel, regLocus_relabel, regLocus_prod]
    exact and_congr (Homeomorph.cast_mem_iff T₁ 𝒜₁.regLocus _ x.1)
      (Homeomorph.cast_mem_iff T₂ 𝒜₂.regLocus _ x.2)
  footprintMap_thickeningHomeomorph I J hIJ x hx := by
    rw [footprintMap_prod, footprintMap_relabel, footprintMap_relabel, footprintMap_relabel,
      footprintMap_prod]
    exact Prod.ext (𝒜₁.footprintMap_cast _ _ _ _ ⟨x.val.1, _⟩ _)
      (𝒜₂.footprintMap_cast _ _ _ _ ⟨x.val.2, _⟩ _)

@[simp]
theorem relabelProdIso_groupEquiv_inl (a : A₁') :
    (relabelProdIso f₁ f₂ hf₁ hf₂ h).groupEquiv (.inl a) = MulEquiv.refl _ :=
  (rfl)

@[simp]
theorem relabelProdIso_groupEquiv_inr (b : A₂') :
    (relabelProdIso f₁ f₂ hf₁ hf₂ h).groupEquiv (.inr b) = MulEquiv.refl _ :=
  (rfl)

@[simp]
theorem relabelProdIso_obstructionEquiv_inl (a : A₁') :
    (relabelProdIso f₁ f₂ hf₁ hf₂ h).obstructionEquiv (.inl a) = LinearEquiv.refl ℝ _ :=
  (rfl)

@[simp]
theorem relabelProdIso_obstructionEquiv_inr (b : A₂') :
    (relabelProdIso f₁ f₂ hf₁ hf₂ h).obstructionEquiv (.inr b) = LinearEquiv.refl ℝ _ :=
  (rfl)

/-- The homeomorphism of thickenings of `relabelProdIso` at `I ⊆ A₁' ⊕ A₂'` is the product of the
casts along `(I.map (f₁.sumMap f₂)).toLeft = I.toLeft.map f₁` and
`(I.map (f₁.sumMap f₂)).toRight = I.toRight.map f₂`. -/
@[simp]
theorem relabelProdIso_thickeningHomeomorph (I : Finset (A₁' ⊕ A₂')) :
    (relabelProdIso f₁ f₂ hf₁ hf₂ h).thickeningHomeomorph I =
      (Homeomorph.cast T₁ (toLeft_map_sumMap I f₁ f₂)).prodCongr
        (Homeomorph.cast T₂ (toRight_map_sumMap I f₁ f₂)) :=
  (rfl)

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

universe u v

variable {A₁ A₂ A₁' A₂' : Type*} [DecidableEq A₁] [DecidableEq A₂] (f₁ : A₁' ↪ A₁) (f₂ : A₂' ↪ A₂)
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

/-- If the footprints `V₁_(f₁ I₁)` cover `X₁` and the footprints `V₂_(f₂ I₂)` cover `X₂`, then the
footprints of the product of atlases with boundary at the finite sets `I.map (f₁.sumMap f₂)`
cover `X₁ × X₂`. -/
theorem iUnion_footprint_map_sumMap_eq_univ
    (𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ X₁ bd₁ d₁)
    (𝒜₂ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ X₂ bd₂ d₂)
    (hf₁ : ⋃ I : Finset A₁', 𝒜₁.footprint (I.map f₁) = univ)
    (hf₂ : ⋃ I : Finset A₂', 𝒜₂.footprint (I.map f₂) = univ) :
    ⋃ I : Finset (A₁' ⊕ A₂'), (𝒜₁.prod 𝒜₂).footprint (I.map (f₁.sumMap f₂)) = univ := by
  rw [toCore_prod]
  exact ImplicitAtlas.Core.iUnion_footprint_map_sumMap_eq_univ f₁ f₂ _ _ hf₁ hf₂

/-- The core of the relabelling of `𝒜₁.prod 𝒜₂` along `f₁.sumMap f₂` is the relabelling of the
product of the cores. -/
theorem toCore_relabel_prod [DecidableEq A₁'] [DecidableEq A₂']
    (𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ X₁ bd₁ d₁)
    (𝒜₂ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ X₂ bd₂ d₂)
    (h : ⋃ I : Finset (A₁' ⊕ A₂'), (𝒜₁.prod 𝒜₂).footprint (I.map (f₁.sumMap f₂)) = univ)
    (h' : ⋃ I : Finset (A₁' ⊕ A₂'),
      (𝒜₁.toCore.prod 𝒜₂.toCore).footprint (I.map (f₁.sumMap f₂)) = univ) :
    ((𝒜₁.prod 𝒜₂).relabel (f₁.sumMap f₂) h).toCore =
      (𝒜₁.toCore.prod 𝒜₂.toCore).relabel (f₁.sumMap f₂) h' := by
  simp only [toCore_relabel, toCore_prod]

end TauCeti.ImplicitAtlasWithBoundary

namespace TauCeti.ImplicitAtlas.Core.Iso

universe u v

variable {A₁ A₂ A₁' A₂' : Type*} [DecidableEq A₁] [DecidableEq A₂] (f₁ : A₁' ↪ A₁) (f₂ : A₂' ↪ A₂)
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
  {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ a, Group (Γ a)] [∀ a, Finite (Γ a)]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
  [∀ a, FiniteDimensional ℝ (E a)] {ρ : ∀ a, Representation ℝ (Γ a) (E a)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((a : I) → Γ a) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {e : X₁ × X₂ ≃ₜ X} {hP : bd₁ ×ˢ univ ∪ univ ×ˢ bd₂ = e ⁻¹' bd}
  {ι : A₁ ⊕ A₂ ↪ A} {hι : ⋃ I : Finset (A₁ ⊕ A₂), 𝒜.footprint (I.map ι) = univ}

/-- Given an isomorphism `Φ` from the core of the product `𝒜₁.prod 𝒜₂`, transported along `e`, to
the core of the relabelling of `𝒜` along `ι : A₁ ⊕ A₂ ↪ A`, and embeddings `f₁`, `f₂` whose
footprints cover, the regular footprints of `𝒜` at the finite sets
`I.map ((f₁.sumMap f₂).trans ι)` cover `X`: through `Φ`, they are those of the transported product
at `I.map (f₁.sumMap f₂)`, which cover. -/
theorem iUnion_footprint_sumMap_trans_eq_univ
    (Φ : ((𝒜₁.prod 𝒜₂).transport e hP).toCore.Iso (𝒜.relabel ι hι).toCore)
    (hf₁ : ⋃ I : Finset A₁', 𝒜₁.footprint (I.map f₁) = univ)
    (hf₂ : ⋃ I : Finset A₂', 𝒜₂.footprint (I.map f₂) = univ) :
    ⋃ I : Finset (A₁' ⊕ A₂'), 𝒜.footprint (I.map ((f₁.sumMap f₂).trans ι)) = univ := by
  have := Φ.iUnion_footprint_eq_univ (s := fun I : Finset (A₁' ⊕ A₂') ↦ I.map (f₁.sumMap f₂))
    ((𝒜₁.prod 𝒜₂).iUnion_footprint_transport_map _
      (ImplicitAtlasWithBoundary.iUnion_footprint_map_sumMap_eq_univ f₁ f₂ _ _ hf₁ hf₂) _ hP)
  simpa only [ImplicitAtlasWithBoundary.footprint_relabel, Finset.map_map] using this

end TauCeti.ImplicitAtlas.Core.Iso
