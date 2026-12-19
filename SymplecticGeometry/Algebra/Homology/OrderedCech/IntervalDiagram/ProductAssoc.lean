/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Product
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Reindex
import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.StaircaseAssoc
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Associativity of the product of homotopy colimits

TODO
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite NonemptyInterval Finset MonoidalClosed Limits

universe w v u

namespace TauCeti

namespace IntervalDiagram

section Desc

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCoproducts.{w} D]
  [MonoidalCategory D] [MonoidalClosed D] [BraidedCategory D] {S T U : Type w}
  [PartialOrder S] [PartialOrder T] [PartialOrder U] [Finite S] [Finite T] [Finite U]
  {A : IntervalDiagram S (CochainComplex D ℤ)} {B : IntervalDiagram T (CochainComplex D ℤ)}
  {C : IntervalDiagram U (CochainComplex D ℤ)}

/-- Morphisms out of `((hocolim A).X i ⊗ (hocolim B).X j) ⊗ (hocolim C).X k` agree when they agree
on the tensor product of the summands of every flag `σ` of `S`, `τ` of `T` and `υ` of `U`. -/
lemma hocolim_tensor_tensor_hom_ext {i j k : ℤ} {Z : D}
    {f g : ((hocolim A).X i ⊗ (hocolim B).X j) ⊗ (hocolim C).X k ⟶ Z}
    (h : ∀ (σ : Finset (LinearExtension S)) (hσ' : IsFlag σ) (p : ℕ) (hσ : #σ = p + 1) (a : ℤ)
      (ha : i + p = a) (τ : Finset (LinearExtension T)) (hτ' : IsFlag τ) (q : ℕ)
      (hτ : #τ = q + 1) (b : ℤ) (hb : j + q = b) (υ : Finset (LinearExtension U))
      (hυ' : IsFlag υ) (r : ℕ) (hυ : #υ = r + 1) (c : ℤ) (hc : k + r = c),
      ((A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ⊗ₘ C.hocolimι hυ' hυ k c hc) ≫ f =
        ((A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ⊗ₘ
          C.hocolimι hυ' hυ k c hc) ≫ g) :
    f = g := by
  refine hocolim_whiskerLeft_hom_ext fun υ hυ' r hυ c hc ↦ ?_
  rw [← cancel_epi (β_ _ _).hom]
  refine curry_injective (hocolim_tensor_hom_ext fun σ hσ' p hσ a ha τ hτ' q hτ b hb ↦ ?_)
  simp only [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
    ← tensorHom_def_assoc, h σ hσ' p hσ a ha τ hτ' q hτ b hb υ hυ' r hυ c hc]

end Desc

section FlagSum

variable {S : Type w} [PartialOrder S] [Finite S] {D : Type u} [Category.{v} D] [Preadditive D]
  [HasCoproducts.{w} D]

/-- `hocolimFlagSum` on equal intervals and in equal degrees agree, up to the identification of
the values of the diagram. -/
lemma hocolimFlagSum_congr (E : IntervalDiagram S (CochainComplex D ℤ)) {I I' : NonemptyInterval S}
    (hI : I = I') {p : ℕ} (n : ℤ) {q q' : ℤ} (hq : q = q') (h : n + p = q) (h' : n + p = q')
    (f : Finset (LinearExtension S) →₀ ℤ) :
    hocolimFlagSum E I p n q h f =
      (eqToHom (congrArg (fun J ↦ E.obj (op J)) hI)).f q ≫ ((E.obj (op I')).XIsoOfEq hq).hom ≫
        hocolimFlagSum E I' p n q' h' f := by
  subst hI hq
  simp

end FlagSum

section Assoc

variable {R : Type v} [CommRing R] {S T U : Type v} [PartialOrder S] [PartialOrder T]
  [PartialOrder U] [Finite S] [Finite T] [Finite U]

variable (A : IntervalDiagram S (CochainComplex (ModuleCat.{v} R) ℤ))
  (B : IntervalDiagram T (CochainComplex (ModuleCat.{v} R) ℤ))
  (C : IntervalDiagram U (CochainComplex (ModuleCat.{v} R) ℤ))

theorem hocolimTensor_assoc :
    (hocolimTensor A B ▷ hocolim C) ≫ hocolimTensor (tensor A B) C ≫
        hocolimMap (tensorAssocIso A B C).hom ≫
          (hocolimReindexIso (OrderIso.prodAssoc S T U) (tensor A (tensor B C))).hom =
      (α_ (hocolim A) (hocolim B) (hocolim C)).hom ≫ (hocolim A ◁ hocolimTensor B C) ≫
        hocolimTensor A (tensor B C) := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor₁₂.hom_ext fun i j k hijk ↦ ?_
  have hn : i + j + k = n := hijk
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ i j k (i + j) n rfl hn]
  refine hocolim_tensor_tensor_hom_ext fun σ hσ' p hσ a ha τ hτ' q hτ b hb υ hυ' r hυ c hc ↦ ?_
  simp only [HomologicalComplex.comp_f, Category.assoc, HomologicalComplex.ι_whiskerRight_assoc,
    HomologicalComplex.ι_ι_associator_hom_assoc _ _ _ i j k (i + j) (j + k) n rfl rfl hn
      (by omega)]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id, Category.assoc,
    hocolimTensor_f A B, ι_hocolimTensorCochain_eq_hocolimFlagSum hσ' hσ hτ' hτ i j (i + j) a b
      rfl ha hb, Units.smul_def, zsmul_tensorHom, Preadditive.zsmul_comp,
    ← whiskerRight_comp_tensorHom, ← whiskerRight_comp_tensorHom, Category.assoc, Category.assoc,
    hocolimFlagSum_tensorHom_hocolimι_hocolimTensor_assoc
      (fun ρ hρ ↦ exists_isFlag_of_mem_support_staircaseSum hσ' hτ' hσ hτ rfl hρ) hυ' hυ
      (i + j) k n (a + b) c hn (by push_cast; omega) hc]
  rw [associator_naturality_assoc, HomologicalComplex.ι_whiskerLeft_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.comp_id, Category.assoc, hocolimTensor_f B C,
    ι_hocolimTensorCochain_eq_hocolimFlagSum hτ' hτ hυ' hυ j k (j + k) b c rfl hb hc,]
  simp only [Units.smul_def]
  rw [tensorHom_zsmul, ← whiskerLeft_comp_tensorHom, ← whiskerLeft_comp_tensorHom]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
  rw [hocolimι_tensorHom_hocolimFlagSum_hocolimTensor hσ' hσ
      (fun ρ hρ ↦ exists_isFlag_of_mem_support_staircaseSum hτ' hυ' hτ hυ rfl hρ)
      i (j + k) n a (b + c) _ ha (by push_cast; omega)]
  simp only [Units.smul_def, Preadditive.comp_zsmul, smul_smul]
  have hs : ((((q : ℤ) * a).negOnePow : ℤ) * (((r : ℤ) * (a + b)).negOnePow : ℤ)) =
      (((r : ℤ) * b).negOnePow : ℤ) * ((((q + r : ℕ) : ℤ) * a).negOnePow : ℤ) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 2
    push_cast
    ring
  rw [hs, hocolimFlagSum_hocolimMap_f_assoc, hocolimReindexIso_hom, hocolimFlagSum_hocolimReindex_f]
  congr 1
  done

end Assoc

end IntervalDiagram

end TauCeti
