/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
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

## Main definitions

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

universe w₁ w₂ w₃ v u

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w₁} {T : Type w₂} {U : Type w₃} [PartialOrder S] [PartialOrder T]
  [PartialOrder U] {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The *product* of an interval diagram `A` on `S` and an interval diagram `B` on `T`: the
interval diagram on `S × T` whose value on the interval `[(s, t), (s', t')]` is
`A[s, s'] ⊗ B[t, t']`, and whose arrows are the tensor products of those of `A` and `B`
(Pardon, Appendix A.7). -/
@[expose]
def tensor (A : IntervalDiagram S D) (B : IntervalDiagram T D) : IntervalDiagram (S × T) D where
  obj I := A.obj (op (prodEquiv I.unop).1) ⊗ B.obj (op (prodEquiv I.unop).2)
  map {I J} f :=
    have h := Prod.le_def.1 (prodEquiv.le_iff_le.2 (leOfHom f.unop))
    A.map (homOfLE h.1).op ⊗ₘ B.map (homOfLE h.2).op
  map_id I := by simp
  map_comp f g := by
    rw [tensorHom_comp_tensorHom, ← A.map_comp, ← B.map_comp]
    congr 2

lemma tensor_obj (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (I : (NonemptyInterval (S × T))ᵒᵖ) :
    (tensor A B).obj I = A.obj (op (prodEquiv I.unop).1) ⊗
      B.obj (op (prodEquiv I.unop).2) :=
  (rfl)

@[simp]
lemma tensor_map (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    {I J : (NonemptyInterval (S × T))ᵒᵖ} (f : I ⟶ J) :
    (tensor A B).map f =
      A.map (homOfLE (Prod.le_def.1 (prodEquiv.le_iff_le.2 (leOfHom f.unop))).1).op ⊗ₘ
        B.map (homOfLE (Prod.le_def.1 (prodEquiv.le_iff_le.2 (leOfHom f.unop))).2).op :=
  (rfl)

/-- The product `α ⊗ β : tensor A B ⟶ tensor A' B'` of maps of interval diagrams
`α : A ⟶ A'` and `β : B ⟶ B'`, the tensor product of their components. -/
def tensorMap {A A' : IntervalDiagram S D} {B B' : IntervalDiagram T D} (α : A ⟶ A')
    (β : B ⟶ B') : tensor A B ⟶ tensor A' B' where
  app I := α.app (op (prodEquiv I.unop).1) ⊗ₘ β.app (op (prodEquiv I.unop).2)
  naturality I J f := by
    simp only [tensor, tensorHom_comp_tensorHom, NatTrans.naturality]

@[simp]
lemma tensorMap_app {A A' : IntervalDiagram S D} {B B' : IntervalDiagram T D} (α : A ⟶ A')
    (β : B ⟶ B') (I : (NonemptyInterval (S × T))ᵒᵖ) :
    (tensorMap α β).app I = α.app (op (prodEquiv I.unop).1) ⊗ₘ
      β.app (op (prodEquiv I.unop).2) :=
  (rfl)

@[simp]
lemma tensorMap_id (A : IntervalDiagram S D) (B : IntervalDiagram T D) :
    tensorMap (𝟙 A) (𝟙 B) = 𝟙 (tensor A B) := by
  ext I
  simp only [tensorMap_app, NatTrans.id_app]
  exact id_tensorHom_id _ _

@[simp, reassoc]
lemma tensorMap_comp {A A' A'' : IntervalDiagram S D} {B B' B'' : IntervalDiagram T D}
    (α : A ⟶ A') (α' : A' ⟶ A'') (β : B ⟶ B') (β' : B' ⟶ B'') :
    tensorMap (α ≫ α') (β ≫ β') = tensorMap α β ≫ tensorMap α' β' := by
  ext I
  simp only [tensorMap_app, NatTrans.comp_app]
  exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- The product of three interval diagrams, taken as `(A ⊗ B) ⊗ C` on `(S × T) × U` and as
`A ⊗ (B ⊗ C)` on `S × (T × U)` reindexed along the order isomorphism `OrderIso.prodAssoc`: on
each interval the two values agree by the associator of `D`, the three intervals of the factors
being the same (`NonemptyInterval.prodEquiv_map_prodAssoc`). -/
def tensorAssocIso (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) :
    tensor (tensor A B) C ≅
      (NonemptyInterval.monotone_map (OrderIso.prodAssoc S T U).toOrderHom).functor.op ⋙
        tensor A (tensor B C) :=
  NatIso.ofComponents (fun I ↦ α_ _ _ _ ≪≫
      (A.mapIso (eqToIso (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc])) ⊗ᵢ
      (B.mapIso (eqToIso (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc, OrderIso.apply_symm_apply])) ⊗ᵢ
      C.mapIso (eqToIso (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc, OrderIso.apply_symm_apply]))))) fun f ↦ by
    simp only [tensor, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, tensorIso_hom,
      Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom, ← Functor.map_comp]
    congr 2

lemma tensorAssocIso_hom_app (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) (I : (NonemptyInterval ((S × T) × U))ᵒᵖ) :
    (tensorAssocIso A B C).hom.app I = (α_ _ _ _).hom ≫
      (A.map (eqToHom (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc])) ⊗ₘ
      (B.map (eqToHom (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc, OrderIso.apply_symm_apply])) ⊗ₘ
      C.map (eqToHom (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc, OrderIso.apply_symm_apply])))) :=
  (rfl)

lemma tensorAssocIso_inv_app (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) (I : (NonemptyInterval ((S × T) × U))ᵒᵖ) :
    (tensorAssocIso A B C).inv.app I =
      (A.map (eqToHom (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc])) ⊗ₘ
      (B.map (eqToHom (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc, OrderIso.apply_symm_apply])) ⊗ₘ
      C.map (eqToHom (by simp only [Functor.op_obj, Monotone.functor_obj, unop_op,
        prodEquiv_map_prodAssoc, OrderIso.apply_symm_apply])))) ≫
      (α_ _ _ _).inv :=
  (rfl)

end IntervalDiagram

end TauCeti
