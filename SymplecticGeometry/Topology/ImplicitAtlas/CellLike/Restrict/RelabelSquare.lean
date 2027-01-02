/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Iso
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Relabel
import SymplecticGeometry.Algebra.Group.Equiv.Cast
import SymplecticGeometry.Algebra.Module.Equiv.Cast
import SymplecticGeometry.Logic.Basic
import SymplecticGeometry.Topology.Homeomorph.Cast

/-!
# A square of relabellings through the restriction to a closed stratum

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite
preorder `S` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon,
Definition 6.1.6), `r` a stratum, `φ` a homeomorphism from the closed stratum `X^≤r` onto a space
`Y`, and `τ` a stratification of an atlas on `Y` indexed by `A₂`. An isomorphism
`Θ : (σ restricted to r).transport φ ≅ τ.relabel i`, for an embedding `i : A ↪ A₂`, has the
shape of the first compatibility `isoLE` of an implicit atlas of a flow category diagram
(`SymplecticGeometry.FlowCategoryDiagram.ImplicitAtlas`).

Given embeddings `f : A' ↪ A`, `f₂ : A₂' ↪ A₂` and `i' : A' ↪ A₂'` with
`i'.trans f₂ = f.trans i`, the isomorphism `Θ` induces one from the restriction of `σ.relabel f`
to `r`, transported to `Y`, to `(τ.relabel f₂).relabel i'`. It is built in the order in which
the field `isoLE` of `SymplecticGeometry.FlowCategoryDiagram.ImplicitAtlas.restrict` builds it:
`Iso.transportCongr`, then `restrictCellLikeStratificationRelabelIso` transported along `φ`, then
`Iso.ofEq` of `transport_relabel`, then `Θ.relabel f`, then `relabelRelabelCongrIso` along the
square of embeddings.

When `f` and `f₂` are equivalences `e` and `e₂`, this induced isomorphism, relabelled back along
`e.symm`, is `Θ` up to `Iso.relabelSymm` of `relabelCongrIso` on both sides, the one at `σ` being
restricted to the closed stratum of `r` by `Iso.restrictOfEq`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.restrictRelabelSymm_square`).
This is the analogue, through the restriction to a closed stratum, of
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabelSymm_square`, and its proof
follows that one, with the same component `≍` lemmas.

The pieces of the composite are typed only up to unfolding: `Iso.transportCongr` lands in the
transport along `Homeomorph.setCongr _ |>.trans φ`, while the next piece starts at the transport
along `Homeomorph.setCongr _` followed by the transport along `φ`, and `Iso.ofEq` has one side of
`transport_relabel` as both source and target. So the proof applies `Iso.trans_toIso` and
`ImplicitAtlas.Core.Iso.trans_groupEquiv` and their neighbours by `erw`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6 and
  §5.2.
-/

public section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {bd : Set X} {d : ℤ} {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {S : Type*} [Preorder S] [Finite S] {dim : S → ℤ} {bdS : LowerSet S}
  {σ : 𝒜.CellLikeStratification S dim bdS} {r : S}
  {A₂ : Type*} [DecidableEq A₂] {Y : Type*} [TopologicalSpace Y]
  {Γ₂ : A₂ → Type*} [∀ α, Group (Γ₂ α)] [∀ α, Finite (Γ₂ α)]
  {E₂ : A₂ → Type*} [∀ α, NormedAddCommGroup (E₂ α)] [∀ α, NormedSpace ℝ (E₂ α)]
  [∀ α, FiniteDimensional ℝ (E₂ α)] {ρ₂ : ∀ α, Representation ℝ (Γ₂ α) (E₂ α)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((α : I) → Γ₂ α) →* (T₂ I ≃ₜ T₂ I)} {bdY : Set Y} {d₂ : ℤ}
  {ℬ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ Y bdY d₂}
  {S₂ : Type*} [Preorder S₂] {dim₂ : S₂ → ℤ} {bdS₂ : LowerSet S₂}
  {τ : ℬ.CellLikeStratification S₂ dim₂ bdS₂}
  {φ : σ.baseStratum ⁻¹' Iic r ≃ₜ Y} {hbd : Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio r) = φ ⁻¹' bdY}
  {i : A ↪ A₂} {hi : ⋃ I : Finset A, ℬ.footprint (I.map i) = univ}
  {A' A₂' : Type*} [DecidableEq A'] [DecidableEq A₂']

/-- **A square of relabellings along equivalences, through the restriction to a closed
stratum.** Let `Θ : (σ restricted to r).transport φ ≅ τ.relabel i`, and let `f : A' ↪ A` and
`f₂ : A₂' ↪ A₂` be embeddings of index sets that are equivalences `e` and `e₂`, with
`i'.trans f₂ = f.trans i`. Let `Ψ` be the isomorphism from the restriction of `σ.relabel f` to `r`,
transported to `Y` along `φ'` (the homeomorphism `φ` read on the closed stratum of the
relabelling), to `(τ.relabel f₂).relabel i'` that `Θ` induces, built as the field `isoLE` of
`SymplecticGeometry.FlowCategoryDiagram.ImplicitAtlas.restrict` builds it. Then `Ψ` relabelled
back along `e.symm` (after identifying its source by `Iso.transportCongr`,
`restrictCellLikeStratificationRelabelIso` and `transportRelabelIso`) and composed with
`relabelRelabelCongrIso` and with the relabelling
along `i` of `Iso.relabelSymm` of `relabelCongrIso` at `τ`, is the transport along `φ` of the
restriction to `r` (`Iso.restrictOfEq`) of `Iso.relabelSymm` of `relabelCongrIso` at `σ`, followed
by `Θ`. The square `e.symm.trans i = i'.trans e₂.symm` that `relabelRelabelCongrIso` needs is
derived from `hsq` by `Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm`. The hypothesis
`ht` holds always, and is found by `simp`. -/
theorem Iso.restrictRelabelSymm_square
    (Θ : ((σ.restrictCellLikeStratification r).transport φ hbd).Iso (τ.relabel i hi))
    (e : A' ≃ A) (e₂ : A₂' ≃ A₂) (i' : A' ↪ A₂') (f : A' ↪ A) (f₂ : A₂' ↪ A₂)
    (hf : f = e.toEmbedding) (hf₂ : f₂ = e₂.toEmbedding) (hsq : i'.trans f₂ = f.trans i)
    (h₁ : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
    (h₂ : ⋃ I : Finset A₂', ℬ.footprint (I.map f₂) = univ)
    (h₃ : ⋃ I : Finset A', ((σ.restrictAtlas r).transport φ hbd).footprint (I.map f) = univ)
    (h₄ : ⋃ I : Finset A', (ℬ.relabel i hi).footprint (I.map f) = univ)
    (h₅ : ⋃ I : Finset A', (ℬ.relabel f₂ h₂).footprint (I.map i') = univ)
    (h₆ : ⋃ I : Finset A', 𝒜.footprint (I.map e.toEmbedding) = univ)
    (h₇ : ⋃ I : Finset A₂', ℬ.footprint (I.map e₂.toEmbedding) = univ)
    (h₈ : ⋃ I : Finset A, (𝒜.relabel f h₁).footprint (I.map e.symm.toEmbedding) = univ)
    (h₉ : ⋃ I : Finset A₂, (ℬ.relabel f₂ h₂).footprint (I.map e₂.symm.toEmbedding) = univ)
    (h₁₀ : ⋃ I : Finset A, ((ℬ.relabel f₂ h₂).relabel e₂.symm.toEmbedding h₉).footprint
      (I.map i) = univ)
    (φ' : (σ.relabel f h₁).baseStratum ⁻¹' Iic r ≃ₜ Y)
    (hφ' : φ' = (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f h₁ r)).trans φ)
    (hbd' : Subtype.val ⁻¹' ((σ.relabel f h₁).baseStratum ⁻¹' Iio r) = φ' ⁻¹' bdY)
    (h₁₁ : ⋃ I : Finset A, (((σ.relabel f h₁).restrictAtlas r).transport φ' hbd').footprint
      (I.map e.symm.toEmbedding) = univ)
    (ht : (Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).orderIso r = r := by simp) :
    ((Iso.transportCongr
        (((σ.relabel f h₁).relabel e.symm.toEmbedding h₈).restrictCellLikeStratification r)
        ((Homeomorph.setCongr
          ((Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).preimage_baseStratum_Iic_of_eq
            ht)).trans φ)
        (((Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).preimage_restrictAtlas_boundary_of_eq
          ht).trans (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))
        (e' := (Homeomorph.setCongr ((σ.relabel f h₁).preimage_baseStratum_relabel_Iic
          e.symm.toEmbedding h₈ r)).trans φ')
        (by subst hφ'; exact Homeomorph.ext fun _ ↦ rfl)
        (((σ.relabel f h₁).preimage_restrictAtlas_relabel_boundary e.symm.toEmbedding h₈ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd'))).trans <|
      (((σ.relabel f h₁).restrictCellLikeStratificationRelabelIso e.symm.toEmbedding h₈
          r).transport φ' hbd' hbd').trans <|
      (((σ.relabel f h₁).restrictCellLikeStratification r).transportRelabelIso
          e.symm.toEmbedding _ φ' hbd').trans <|
      (((Iso.transportCongr _ φ' hbd' hφ'
            ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
              (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
          ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans <|
          (Iso.ofEq (transport_relabel (σ.restrictCellLikeStratification r) f
            (σ.iUnion_footprint_restrictAtlas_map f h₁ r) φ hbd)).trans <|
          (Θ.relabel f h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)).relabel
            e.symm.toEmbedding h₁₁).trans <|
      ((τ.relabel f₂ h₂).relabelRelabelCongrIso h₅ _ h₉ h₁₀
          (Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm (hf ▸ hf₂ ▸ hsq))).trans
        ((Iso.relabelSymm e₂ (τ.relabelCongrIso h₂ hf₂ h₇)).relabel i h₁₀)) =
    (((Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).restrictOfEq ht).transport φ hbd
      hbd).trans Θ := by
  subst hf hf₂ hφ'
  ext1
  · have G := Θ.relabel_trans_relabelRelabelCongrIso_groupEquiv_heq hsq h₂ h₃ h₄ h₅
    have O := Θ.relabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq hsq h₂ h₃ h₄ h₅
    have H := Θ.relabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq hsq h₂ h₃ h₄ h₅
    generalize (Θ.relabel _ h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm) = Ψ
      at G O H ⊢
    erw [Iso.trans_toIso, Iso.trans_toIso]
    simp only [Iso.trans_toIso, Iso.relabel_toIso, relabelRelabelCongrIso_toIso,
      Iso.relabelSymm_toIso, relabelCongrIso_toIso, transportRelabelIso_toIso,
      Iso.transport_toIso, restrictCellLikeStratificationRelabelIso_toIso]
    erw [Iso.trans_toIso]
    simp only [Iso.trans_toIso, Iso.transport_toIso,
      restrictCellLikeStratificationRelabelIso_toIso,
      ImplicitAtlas.Core.Iso.relabelCore_trans]
    ext α g
    · erw [Iso.ofEq_trans_toIso]
      repeat erw [ImplicitAtlas.Core.Iso.trans_groupEquiv, MulEquiv.trans_apply]
      simp only [ImplicitAtlasWithBoundary.transportRelabelIso_groupEquiv, MulEquiv.refl_apply,
        ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_groupEquiv,
        MulEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
        ImplicitAtlas.Core.relabelCongrIso_groupEquiv,
        ImplicitAtlas.Core.relabelReflIso_groupEquiv,
        ImplicitAtlas.Core.Iso.symm_groupEquiv,
        ImplicitAtlas.Core.Iso.transport_groupEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_groupEquiv,
        Iso.relabelSymm_toIso, relabelCongrIso_toIso, Iso.transportCongr_groupEquiv,
        Iso.restrictOfEq_groupEquiv, restrictAtlasRelabelIso_groupEquiv]
      repeat erw [ImplicitAtlas.Core.Iso.trans_groupEquiv, MulEquiv.trans_apply]
      simp only [Iso.transportCongr_groupEquiv, ImplicitAtlas.Core.Iso.transport_groupEquiv,
        restrictAtlasRelabelIso_groupEquiv]
      apply eq_of_heq
      repeat (first | refine (MulEquiv.cast_apply_heq _ _).trans ?_ |
        refine (MulEquiv.cast_symm_apply_heq _ _).trans ?_)
      refine (G _ _).trans (congr_arg₂_heq (fun a ↦ Θ.toIso.groupEquiv a) (by simp) ?_)
      apply HEq.symm
      repeat refine (MulEquiv.cast_apply_heq _ _).trans ?_
      rfl
    · erw [Iso.ofEq_trans_toIso]
      repeat erw [ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply]
      simp only [ImplicitAtlasWithBoundary.transportRelabelIso_obstructionEquiv,
        LinearEquiv.refl_apply, ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelReflIso_obstructionEquiv,
        ImplicitAtlas.Core.Iso.symm_obstructionEquiv,
        ImplicitAtlas.Core.Iso.transport_obstructionEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv,
        Iso.relabelSymm_toIso, relabelCongrIso_toIso, Iso.transportCongr_obstructionEquiv,
        Iso.restrictOfEq_obstructionEquiv, restrictAtlasRelabelIso_obstructionEquiv]
      repeat erw [ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply]
      simp only [Iso.transportCongr_obstructionEquiv,
        ImplicitAtlas.Core.Iso.transport_obstructionEquiv,
        restrictAtlasRelabelIso_obstructionEquiv]
      apply eq_of_heq
      repeat (first | refine (LinearEquiv.cast_apply_heq _ _).trans ?_ |
        refine (LinearEquiv.cast_symm_apply_heq _ _).trans ?_)
      refine (O _ _).trans (congr_arg₂_heq (fun a ↦ Θ.toIso.obstructionEquiv a) (by simp) ?_)
      apply HEq.symm
      repeat refine (LinearEquiv.cast_apply_heq _ _).trans ?_
      rfl
    · erw [Iso.ofEq_trans_toIso]
      repeat erw [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply]
      simp only [ImplicitAtlasWithBoundary.transportRelabelIso_thickeningHomeomorph,
        Homeomorph.refl_apply, id_eq, ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
        Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.transport_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph,
        Iso.transportCongr_thickeningHomeomorph]
      repeat erw [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply]
      simp only [Iso.transportCongr_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.transport_thickeningHomeomorph]
      have key : ∀ {I J : Finset A} (_ : I = J) (x : σ.stratum I ⁻¹' Iic r)
          (y : σ.stratum J ⁻¹' Iic r), (x : T I) ≍ (y : T J) → x ≍ y := by
        intro I J h x y hxy
        subst h
        exact heq_of_eq (Subtype.ext (eq_of_heq hxy))
      apply eq_of_heq
      repeat (first | refine (Homeomorph.cast_apply_heq _ _ _).trans ?_ |
        refine (Homeomorph.cast_symm_apply_heq _ _ _).trans ?_)
      refine (H _ _).trans ?_
      refine congr_arg₂_heq (fun a ↦ Θ.toIso.thickeningHomeomorph a) (e.finset_map_map_symm α) ?_
      apply key (e.finset_map_map_symm α)
      rw [Iso.coe_restrictOfEq_thickeningHomeomorph_apply]
      simp only [Iso.relabelSymm_toIso, relabelCongrIso_toIso,
        ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      apply HEq.symm
      repeat refine (Homeomorph.cast_apply_heq _ _ _).trans ?_
      refine heq_of_eq ?_
      erw [coe_restrictAtlasRelabelIso_thickeningHomeomorph_apply]
      simp only [Equiv.toFun_as_coe, Homeomorph.coe_toEquiv, Homeomorph.refl_apply, id_eq,
        coe_restrictAtlasRelabelIso_thickeningHomeomorph_apply]
  · apply (Iso.trans_orderIso _ _).trans
    simp only [Iso.trans_orderIso, Iso.relabel_orderIso, relabelRelabelCongrIso_orderIso,
      Iso.relabelSymm_orderIso, relabelCongrIso_orderIso, Iso.transport_orderIso,
      transportRelabelIso_orderIso, transportCongr_orderIso,
      restrictCellLikeStratificationRelabelIso_orderIso, OrderIso.refl_trans,
      OrderIso.trans_refl]
    apply (Iso.trans_orderIso _ _).trans
    simp only [Iso.trans_orderIso, Iso.transport_orderIso, transportCongr_orderIso,
      restrictCellLikeStratificationRelabelIso_orderIso, OrderIso.refl_trans]
    refine (OrderIso.refl_trans _).trans ((Iso.ofEq_trans_orderIso _ _).trans ?_)
    simp only [Iso.trans_orderIso, Iso.relabel_orderIso, relabelRelabelCongrIso_orderIso,
      OrderIso.trans_refl]
    refine (OrderIso.refl_trans _).symm.trans (congrArg (OrderIso.trans · _) ?_)
    ext x
    simp

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
