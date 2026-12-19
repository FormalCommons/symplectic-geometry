/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import SymplecticGeometry.Order.Interval.Basic

/-!
# The product of interval diagrams

Let `A` be an interval diagram on a partially ordered set `S` and `B` one on `T`, with values in
a monoidal category `D`. Their product `TauCeti.IntervalDiagram.tensor A B` is the interval
diagram on `S × T` whose value on the interval `[(s, t), (s', t')]` is `A[s, s'] ⊗ B[t, t']`.
An interval of `S × T` is a pair of intervals of `S` and `T`, and inclusions are inclusions in
both factors (`NonemptyInterval.prodEquiv`), so the arrows of the product are the tensor
products of the arrows of `A` and `B`. For `D` the cochain complexes of modules over a
commutative ring, with Mathlib's tensor product of complexes, this is the diagram `A ⊗ B` on
which Pardon defines the product of homotopy colimits (Appendix A.7).

The product is built from Mathlib's external product of diagrams
`CategoryTheory.MonoidalCategory.externalProduct` (`A ⊠ B`, a diagram on pairs of intervals),
composed with the functor `TauCeti.IntervalDiagram.prodSplit` that splits an interval of `S × T`
into its two factors; the product of maps is Mathlib's `externalProductBifunctor` on maps.

## Main definitions

* `TauCeti.IntervalDiagram.prodSplit`: an interval of `S × T` as a pair of intervals of `S` and
  `T`, as a functor.
* `TauCeti.IntervalDiagram.tensor`: the product of two interval diagrams.
* `TauCeti.IntervalDiagram.tensorMap`: the product of two maps of interval diagrams.
* `TauCeti.IntervalDiagram.tensorAssocIso`: the products `(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)` of
  three interval diagrams agree by the associator of `D`, after reindexing the second along
  `OrderIso.prodAssoc`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite NonemptyInterval
open scoped MonoidalCategory.ExternalProduct CategoryTheory.Prod

universe w₁ w₂ w₃ v u

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w₁} {T : Type w₂} {U : Type w₃} [PartialOrder S] [PartialOrder T]
  [PartialOrder U] {D : Type u} [Category.{v} D] [MonoidalCategory D]

variable (S T) in
/-- The functor sending an interval of `S × T` to the pair of its factors in `S` and `T`
(`NonemptyInterval.prodEquiv`), on the opposite categories of intervals ordered by inclusion. -/
@[expose]
def prodSplit :
    (NonemptyInterval (S × T))ᵒᵖ ⥤ (NonemptyInterval S)ᵒᵖ × (NonemptyInterval T)ᵒᵖ :=
  ((monotone_fst.comp prodEquiv.monotone).functor.prod'
    (monotone_snd.comp prodEquiv.monotone).functor).op ⋙ (prodOpEquiv _ _).functor

@[simp]
lemma prodSplit_obj (I : (NonemptyInterval (S × T))ᵒᵖ) :
    (prodSplit S T).obj I = (op (prodEquiv I.unop).1, op (prodEquiv I.unop).2) :=
  rfl

/-- The *product* of an interval diagram `A` on `S` and an interval diagram `B` on `T`: the
interval diagram on `S × T` whose value on the interval `[(s, t), (s', t')]` is
`A[s, s'] ⊗ B[t, t']`, and whose arrows are the tensor products of those of `A` and `B`
(Pardon, Appendix A.7). It is Mathlib's external product `A ⊠ B` composed with `prodSplit`. -/
@[expose]
def tensor (A : IntervalDiagram S D) (B : IntervalDiagram T D) : IntervalDiagram (S × T) D :=
  prodSplit S T ⋙ A ⊠ B

@[simp]
lemma tensor_obj (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (I : (NonemptyInterval (S × T))ᵒᵖ) :
    (tensor A B).obj I = A.obj (op (prodEquiv I.unop).1) ⊗
      B.obj (op (prodEquiv I.unop).2) :=
  rfl

@[simp]
lemma tensor_map (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    {I J : (NonemptyInterval (S × T))ᵒᵖ} (f : I ⟶ J) :
    (tensor A B).map f =
      A.map (homOfLE (Prod.le_def.1 (prodEquiv.le_iff_le.2 (leOfHom f.unop))).1).op ⊗ₘ
        B.map (homOfLE (Prod.le_def.1 (prodEquiv.le_iff_le.2 (leOfHom f.unop))).2).op := by
  rw [tensorHom_def]
  dsimp only [tensor, Functor.comp_map]
  rw [externalProductBifunctor_obj_map]
  dsimp only [prodSplit_obj]
  congr 3

/-- The product `α ⊗ β : tensor A B ⟶ tensor A' B'` of maps of interval diagrams
`α : A ⟶ A'` and `β : B ⟶ B'`, the tensor product of their components: Mathlib's external
product of `α` and `β`, whiskered by `prodSplit`. -/
def tensorMap {A A' : IntervalDiagram S D} {B B' : IntervalDiagram T D} (α : A ⟶ A')
    (β : B ⟶ B') : tensor A B ⟶ tensor A' B' :=
  Functor.whiskerLeft (prodSplit S T)
    ((externalProductBifunctor (NonemptyInterval S)ᵒᵖ (NonemptyInterval T)ᵒᵖ D).map (α ×ₘ β))

@[simp]
lemma tensorMap_app {A A' : IntervalDiagram S D} {B B' : IntervalDiagram T D} (α : A ⟶ A')
    (β : B ⟶ B') (I : (NonemptyInterval (S × T))ᵒᵖ) :
    (tensorMap α β).app I = α.app (op (prodEquiv I.unop).1) ⊗ₘ
      β.app (op (prodEquiv I.unop).2) := by
  dsimp only [tensorMap, Functor.whiskerLeft_app, externalProductBifunctor_map_app, prodSplit_obj]
  rw [tensorHom_def]

@[simp]
lemma tensorMap_id (A : IntervalDiagram S D) (B : IntervalDiagram T D) :
    tensorMap (𝟙 A) (𝟙 B) = 𝟙 (tensor A B) := by
  ext
  simp

@[simp, reassoc]
lemma tensorMap_comp {A A' A'' : IntervalDiagram S D} {B B' B'' : IntervalDiagram T D}
    (α : A ⟶ A') (α' : A' ⟶ A'') (β : B ⟶ B') (β' : B' ⟶ B'') :
    tensorMap (α ≫ α') (β ≫ β') = tensorMap α β ≫ tensorMap α' β' := by
  ext
  simp [tensorHom_comp_tensorHom]

/-- The product of three interval diagrams, taken as `(A ⊗ B) ⊗ C` on `(S × T) × U` and as
`A ⊗ (B ⊗ C)` on `S × (T × U)` reindexed along the order isomorphism `OrderIso.prodAssoc`: on
each interval the two values agree by the associator of `D`, the three intervals of the factors
being the same (`NonemptyInterval.prodEquiv_map_prodAssoc_fst`,
`NonemptyInterval.prodEquiv_map_prodAssoc_snd_fst`,
`NonemptyInterval.prodEquiv_map_prodAssoc_snd_snd`). -/
def tensorAssocIso (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) :
    tensor (tensor A B) C ≅
      (NonemptyInterval.monotone_map (OrderIso.prodAssoc S T U).toOrderHom).functor.op ⋙
        tensor A (tensor B C) :=
  NatIso.ofComponents (fun I ↦ α_ _ _ _ ≪≫
      (A.mapIso (eqToIso (congrArg op (prodEquiv_map_prodAssoc_fst I.unop)).symm) ⊗ᵢ
      (B.mapIso (eqToIso (congrArg op (prodEquiv_map_prodAssoc_snd_fst I.unop)).symm) ⊗ᵢ
      C.mapIso (eqToIso (congrArg op (prodEquiv_map_prodAssoc_snd_snd I.unop)).symm))))
    fun f ↦ by
      simp only [Functor.comp_map, tensor_map]
      dsimp only [tensor_obj, Functor.comp_obj, prodSplit_obj, Iso.trans_hom, Functor.mapIso_hom,
        tensorIso_hom, eqToIso.hom]
      simp only [Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom,
        ← Functor.map_comp]
      congr 3

@[simp]
lemma tensorAssocIso_hom_app (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) (I : (NonemptyInterval ((S × T) × U))ᵒᵖ) :
    (tensorAssocIso A B C).hom.app I = (α_ _ _ _).hom ≫
      (A.map (eqToHom (congrArg op (prodEquiv_map_prodAssoc_fst I.unop)).symm) ⊗ₘ
      (B.map (eqToHom (congrArg op (prodEquiv_map_prodAssoc_snd_fst I.unop)).symm) ⊗ₘ
      C.map (eqToHom (congrArg op (prodEquiv_map_prodAssoc_snd_snd I.unop)).symm))) :=
  (rfl)

@[simp]
lemma tensorAssocIso_inv_app (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) (I : (NonemptyInterval ((S × T) × U))ᵒᵖ) :
    (tensorAssocIso A B C).inv.app I =
      (A.map (eqToHom (congrArg op (prodEquiv_map_prodAssoc_fst I.unop))) ⊗ₘ
      (B.map (eqToHom (congrArg op (prodEquiv_map_prodAssoc_snd_fst I.unop))) ⊗ₘ
      C.map (eqToHom (congrArg op (prodEquiv_map_prodAssoc_snd_snd I.unop))))) ≫
      (α_ _ _ _).inv :=
  (rfl)

end IntervalDiagram

end TauCeti
