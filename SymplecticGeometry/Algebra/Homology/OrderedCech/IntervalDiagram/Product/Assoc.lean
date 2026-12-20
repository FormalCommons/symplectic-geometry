/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Product.Basic
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Reindex
import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Assoc
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Associativity of the product of homotopy colimits

For interval diagrams `A`, `B` and `C` of cochain complexes of modules over a commutative ring on
finite partially ordered sets `S`, `T` and `U`, the shuffle map
`TauCeti.IntervalDiagram.hocolimTensor` is associative
(`TauCeti.IntervalDiagram.hocolimTensor_assoc`). The two maps from
`(hocolim A ⊗ hocolim B) ⊗ hocolim C`, the one through `hocolim (tensor A B) ⊗ hocolim C` and the
one through Mathlib's associator of complexes and `hocolim A ⊗ hocolim (tensor B C)`, agree once
the first is carried to `hocolim (tensor A (tensor B C))` by the associator of the products of
diagrams `TauCeti.IntervalDiagram.tensorAssocIso` and the reindexing along `OrderIso.prodAssoc`
`TauCeti.IntervalDiagram.hocolimReindexIso`.

The proof works summand by summand (`TauCeti.IntervalDiagram.hocolim_tensor_tensor_hom_ext`). On
the summands of flags `σ`, `τ` and `υ` with `p + 1`, `q + 1` and `r + 1` vertices, in degrees `a`,
`b` and `c`, both composites are flag sums (`TauCeti.IntervalDiagram.hocolimFlagSum`) of the
bilinear extension of the signed staircase sum, by
`TauCeti.IntervalDiagram.hocolimFlagSum_tensorHom_hocolimι_hocolimTensor` and
`TauCeti.IntervalDiagram.hocolimι_tensorHom_hocolimFlagSum_hocolimTensor`; the maps of homotopy
colimits move these flag sums along (`TauCeti.IntervalDiagram.hocolimFlagSum_hocolimMap_f`,
`TauCeti.IntervalDiagram.hocolimFlagSum_hocolimReindex_f`). The two functions on flags agree by
the associativity of the signed staircase sum `TauCeti.IntervalDiagram.staircaseSum_assoc`,
restated for the reindexing as
`TauCeti.IntervalDiagram.mapDomain_map_flagEmbedding_staircaseSum_assoc`, the
Koszul signs `(-1) ^ (q * a + r * (a + b))` and `(-1) ^ (r * b + (q + r) * a)` agree, and the
inclusions of the summands agree by Tau Ceti's `HomologicalComplex.ι_ι_associator_hom`.

## Main results

* `TauCeti.IntervalDiagram.hocolimTensor_assoc`: the associativity of the shuffle map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite NonemptyInterval Finset

universe v

namespace TauCeti

namespace IntervalDiagram

section Assoc

/-- The associativity of the signed staircase sum, `staircaseSum_assoc`, with the renaming of
flags along `OrderIso.prodAssoc` written as the push-forward along the image under
`flagEmbedding`, the form in which `hocolimFlagSum_hocolimReindex_f` gives it. -/
theorem mapDomain_map_flagEmbedding_staircaseSum_assoc {S T U : Type*} [PartialOrder S]
    [PartialOrder T] [PartialOrder U] {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} {υ : Finset (LinearExtension U)} (hσ' : IsFlag σ)
    (hτ' : IsFlag τ) (hυ' : IsFlag υ) :
    Finsupp.mapDomain (Finset.map (flagEmbedding (OrderIso.prodAssoc S T U).toOrderHom
        fun _ _ ↦ (OrderIso.prodAssoc S T U).le_iff_le.1))
        ((staircaseSum σ τ).sum fun ρ k ↦ k • staircaseSum ρ υ) =
      (staircaseSum τ υ).sum fun ρ k ↦ k • staircaseSum σ ρ := by
  rw [← staircaseSum_assoc hσ' hτ' hυ', ← OrderIso.prodAssoc_toEquiv,
    domCongr_finsetCongr_eq_mapDomain_map_flagEmbedding]

variable {R : Type v} [CommRing R] {S T U : Type v} [PartialOrder S] [PartialOrder T]
  [PartialOrder U] [Finite S] [Finite T] [Finite U]

variable (A : IntervalDiagram S (CochainComplex (ModuleCat.{v} R) ℤ))
  (B : IntervalDiagram T (CochainComplex (ModuleCat.{v} R) ℤ))
  (C : IntervalDiagram U (CochainComplex (ModuleCat.{v} R) ℤ))

/-- The inclusions of the summand `(X^a ⊗ Y^b) ⊗ Z^c` into `(X ⊗ Y) ⊗ Z` and of
`X^a ⊗ (Y^b ⊗ Z^c)` into `X ⊗ (Y ⊗ Z)` commute with the associators, also after replacing the
complexes `X ⊗ Y`, `(X ⊗ Y) ⊗ Z`, `Y ⊗ Z` and `X ⊗ (Y ⊗ Z)` by equal ones. -/
private lemma ιTensorObj_eqToHom_associator
    {X Y Z XY XYZ YZ W W' : CochainComplex (ModuleCat.{v} R) ℤ} (h₁ : X ⊗ Y = XY)
    (h₂ : XY ⊗ Z = XYZ) (h₃ : Y ⊗ Z = YZ) (h₄ : X ⊗ YZ = W') (h₅ : XYZ = (X ⊗ Y) ⊗ Z)
    (h₆ : X ⊗ (Y ⊗ Z) = W) (h₇ : W = W') (a b c : ℤ) :
    (HomologicalComplex.ιTensorObj X Y a b (a + b) rfl ▷ Z.X c) ≫
        ((eqToHom h₁).f (a + b) ▷ Z.X c) ≫
          HomologicalComplex.ιTensorObj XY Z (a + b) c (a + b + c) rfl ≫
            (eqToHom h₂).f (a + b + c) ≫
              (eqToHom h₅ ≫ (α_ X Y Z).hom ≫ eqToHom h₆).f (a + b + c) ≫
                (eqToHom h₇).f (a + b + c) ≫ (W'.XIsoOfEq (add_assoc a b c)).hom =
      (α_ (X.X a) (Y.X b) (Z.X c)).hom ≫
        (X.X a ◁ HomologicalComplex.ιTensorObj Y Z b c (b + c) rfl) ≫
          (X.X a ◁ (eqToHom h₃).f (b + c)) ≫
            HomologicalComplex.ιTensorObj X YZ a (b + c) (a + (b + c)) rfl ≫
              (eqToHom h₄).f (a + (b + c)) := by
  subst h₂ h₁ h₇ h₃ h₄
  simp only [eqToHom_refl, HomologicalComplex.id_f, MonoidalCategory.id_whiskerRight]
  -- The identities are those of the terms of `X ⊗ Y` and `Y ⊗ Z` written through the monoidal
  -- structure, while the inclusions land in `HomologicalComplex.tensorObj`, which is the same
  -- complex by definition, so `simp` does not cancel them.
  repeat erw [Category.id_comp]
  erw [Category.comp_id]
  rw [HomologicalComplex.ι_ι_associator_hom_assoc X Y Z a b c (a + b) (b + c) (a + b + c) rfl rfl
    rfl (add_assoc a b c).symm]
  erw [HomologicalComplex.ιTensorObj_comp_XIsoOfEq_hom, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]

/-- The **associativity of the shuffle map** `hocolimTensor` (Pardon, Appendix A.7). For interval
diagrams `A`, `B`, `C` on `S`, `T`, `U`, the shuffle map of `tensor A B` and `C` after the shuffle
map of `A` and `B` on the left factor, carried from `hocolim (tensor (tensor A B) C)` to
`hocolim (tensor A (tensor B C))` by the associator of the products of diagrams
`tensorAssocIso` and the reindexing along `OrderIso.prodAssoc`, is the associator of complexes
followed by the shuffle map of `B` and `C` on the right factor and the shuffle map of `A` and
`tensor B C`.

Pardon's Definition A.7.5 defines the map but does not state its associativity.

Milestone: *Homotopy colimit over a finite partially ordered set* (`9J86N`, `6DBAK@1`), the
associativity of the products. -/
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
    ι_hocolimTensorCochain_eq_hocolimFlagSum hτ' hτ hυ' hυ j k (j + k) b c rfl hb hc]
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
  rw [mapDomain_map_flagEmbedding_staircaseSum_assoc hσ' hτ' hυ',
    hocolimFlagSum_congr _ (map_prodAssoc_prodEquiv_symm _ _ _) (add_assoc p q r) n
      (q' := a + (b + c)) _ (by push_cast; omega)]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [tensorAssocIso_hom_app_prodEquiv_symm]
  exact ιTensorObj_eqToHom_associator _ _ _ _ _ _ _ a b c

end Assoc

end IntervalDiagram

end TauCeti
