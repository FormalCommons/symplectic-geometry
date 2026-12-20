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
the tensor product of the family `X ∘ g` over `l` (`TauCeti.listTensor_map`); and the tensor
product of a family of morphisms over `l` depends only on the morphisms at the entries of `l`
(`TauCeti.listTensorMap_congr`).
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

/-- The tensor product over a list of a family of morphisms depends only on the morphisms at the
entries of the list. -/
lemma listTensorMap_congr {X Y : ι → C} {f g : ∀ i, X i ⟶ Y i} {l : List ι}
    (h : ∀ i ∈ l, f i = g i) : listTensorMap f l = listTensorMap g l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [listTensorMap_cons, listTensorMap_cons, h a List.mem_cons_self,
      ih fun i hi ↦ h i (List.mem_cons_of_mem a hi)]

end TauCeti

end
