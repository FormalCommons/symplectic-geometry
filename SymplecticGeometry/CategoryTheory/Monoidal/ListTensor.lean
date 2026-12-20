/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# Tensor products over a mapped list

A complement to Tau Ceti's `TauCeti.CategoryTheory.Monoidal.ListTensor`: the tensor product
`TauCeti.listTensor X (l.map g)` of a family `X` over the image of a list `l` under a map `g` is
the tensor product of the family `X ∘ g` over `l` (`TauCeti.listTensor_map`).

`TauCeti.listTensorAppendIso_hom_whiskerRight_of_eq` and
`TauCeti.listTensorAppendIso_hom_whiskerLeft_of_eq` carry a relation, through
`TauCeti.listTensorAppendIso`, between a morphism of tensor products over lists and its whiskering
along lists and objects that are only propositionally equal to the given ones, such as the
factors of a stratum and the object of a flow module along it.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w w'

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type w} {κ : Type w'}

/-- The tensor product of a family over the image of a list under a map is the tensor product of
the composite family over the list. -/
lemma listTensor_map (X : ι → C) (g : κ → ι) (l : List κ) :
    listTensor X (l.map g) = listTensor (X ∘ g) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, listTensor_cons, listTensor_cons, ih, Function.comp_apply]

/-- A morphism `g` between the tensor products over lists `M` and `M'`, whiskered on the right by
the tensor product over `L₂`, is a morphism `g'` between the tensor products over `M ++ L₂` and
`M' ++ L₂` through `listTensorAppendIso`. Then the same holds through lists `L₁ = M` and
`L₁' = M'` and objects equal to the tensor products, up to the `eqToHom`s between them. -/
lemma listTensorAppendIso_hom_whiskerRight_of_eq (X : ι → C) {L₁ L₁' L₂ M M' : List ι}
    (g : listTensor X M ⟶ listTensor X M') (g' : listTensor X (M ++ L₂) ⟶ listTensor X (M' ++ L₂))
    (H : (listTensorAppendIso X M L₂).hom ≫ (g ▷ listTensor X L₂) =
      g' ≫ (listTensorAppendIso X M' L₂).hom)
    (hs : L₁ = M) (hs' : L₁' = M') {Y Y' B : C} (eY : Y = listTensor X (L₁ ++ L₂))
    (eY' : Y' = listTensor X L₁' ⊗ listTensor X L₂) (eB : B = listTensor X L₂) :
    eqToHom (by rw [eY, hs]) ≫ g' ≫ eqToHom (by rw [hs']) ≫
        (listTensorAppendIso X L₁' L₂).hom ≫ eqToHom eY'.symm =
      eqToHom eY ≫ (listTensorAppendIso X L₁ L₂).hom ≫ eqToHom (by rw [hs, eB]) ≫
        (g ▷ B) ≫ eqToHom (by rw [eY', hs', eB]) := by
  subst hs hs' eY eY' eB
  simpa using H.symm

/-- A morphism `g` between the tensor products over lists `M` and `M'`, whiskered on the left by
the tensor product over `L₁`, is a morphism `g'` between the tensor products over `L₁ ++ M` and
`L₁ ++ M'` through `listTensorAppendIso`. Then the same holds through lists `L₂ = M` and
`L₂' = M'` and objects equal to the tensor products, up to the `eqToHom`s between them. -/
lemma listTensorAppendIso_hom_whiskerLeft_of_eq (X : ι → C) {L₁ L₂ L₂' M M' : List ι}
    (g : listTensor X M ⟶ listTensor X M') (g' : listTensor X (L₁ ++ M) ⟶ listTensor X (L₁ ++ M'))
    (H : (listTensorAppendIso X L₁ M).hom ≫ (listTensor X L₁ ◁ g) =
      g' ≫ (listTensorAppendIso X L₁ M').hom)
    (hs : L₂ = M) (hs' : L₂' = M') {Y Y' A : C} (eY : Y = listTensor X (L₁ ++ L₂))
    (eY' : Y' = listTensor X L₁ ⊗ listTensor X L₂') (eA : A = listTensor X L₁) :
    eqToHom (by rw [eY, hs]) ≫ g' ≫ eqToHom (by rw [hs']) ≫
        (listTensorAppendIso X L₁ L₂').hom ≫ eqToHom eY'.symm =
      eqToHom eY ≫ (listTensorAppendIso X L₁ L₂).hom ≫ eqToHom (by rw [hs, eA]) ≫
        (A ◁ g) ≫ eqToHom (by rw [eY', hs', eA]) := by
  subst hs hs' eY eY' eA
  simpa using H.symm

end TauCeti

end
