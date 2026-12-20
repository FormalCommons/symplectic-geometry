/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.BoundedOrder.Basic

/-!
# The coordinatewise order on a product, as a type of its own

`SymplecticGeometry.PosetProd I J` is a type synonym for `I × J` that carries the coordinatewise
order of `I × J` and nothing else. Its purpose is categorical: Mathlib makes the product `I × J`
of two categories a category, so on `I × J` the instance search finds that product category, not
the category of the preorder `I × J`. On `PosetProd I J` the only category instance is that of
the preorder, so functors out of the poset `I × J` can be written `PosetProd I J ⥤ C`, and their
`obj`, `map`, composites and colimits elaborate as usual. This follows Mathlib's type synonyms
`OrderDual` and `Lex`.

## Main definitions

* `SymplecticGeometry.PosetProd`: the type synonym, with the order instances of `I × J`.
* `SymplecticGeometry.PosetProd.mk`, `SymplecticGeometry.PosetProd.fst`,
  `SymplecticGeometry.PosetProd.snd`: the element with given coordinates, and the coordinates of
  an element. They are reducible, so that `(mk i j).fst` reduces to `i` wherever it occurs, also
  inside a type such as that of `homOfLE`, as it does for `Prod`.

## Main results

* `SymplecticGeometry.PosetProd.le_def`, `SymplecticGeometry.PosetProd.lt_iff`: the order is
  coordinatewise.
* `SymplecticGeometry.PosetProd.lt_top_iff`: an element is strictly below `⊤` exactly when one of
  its coordinates is.
-/

@[expose] public section

namespace SymplecticGeometry

/-- A type synonym for `I × J`, with the coordinatewise order of `I × J` and none of the other
structure of `I × J`; in particular, its category is that of the preorder. -/
def PosetProd (I J : Type*) : Type _ :=
  I × J

namespace PosetProd

variable {I J : Type*}

/-- The element of `PosetProd I J` with coordinates `i` and `j`. -/
abbrev mk (i : I) (j : J) : PosetProd I J :=
  (i, j)

/-- The first coordinate of an element of `PosetProd I J`. -/
abbrev fst (x : PosetProd I J) : I :=
  Prod.fst (α := I) (β := J) x

/-- The second coordinate of an element of `PosetProd I J`. -/
abbrev snd (x : PosetProd I J) : J :=
  Prod.snd (α := I) (β := J) x

@[simp]
theorem fst_mk (i : I) (j : J) : (mk i j).fst = i :=
  rfl

@[simp]
theorem snd_mk (i : I) (j : J) : (mk i j).snd = j :=
  rfl

@[simp]
theorem mk_fst_snd (x : PosetProd I J) : mk x.fst x.snd = x :=
  rfl

@[ext]
theorem ext {x y : PosetProd I J} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  Prod.ext (α := I) (β := J) h₁ h₂

section Preorder

variable [Preorder I] [Preorder J]

instance : Preorder (PosetProd I J) :=
  inferInstanceAs (Preorder (I × J))

theorem le_def {x y : PosetProd I J} : x ≤ y ↔ x.fst ≤ y.fst ∧ x.snd ≤ y.snd :=
  Iff.rfl

@[simp]
theorem mk_le_mk {i i' : I} {j j' : J} : mk i j ≤ mk i' j' ↔ i ≤ i' ∧ j ≤ j' :=
  Iff.rfl

theorem lt_iff {x y : PosetProd I J} :
    x < y ↔ x.fst < y.fst ∧ x.snd ≤ y.snd ∨ x.fst ≤ y.fst ∧ x.snd < y.snd :=
  Prod.lt_iff (α := I) (β := J)

instance [OrderTop I] [OrderTop J] : OrderTop (PosetProd I J) :=
  inferInstanceAs (OrderTop (I × J))

@[simp]
theorem fst_top [OrderTop I] [OrderTop J] : (⊤ : PosetProd I J).fst = ⊤ :=
  rfl

@[simp]
theorem snd_top [OrderTop I] [OrderTop J] : (⊤ : PosetProd I J).snd = ⊤ :=
  rfl

theorem lt_top_iff [OrderTop I] [OrderTop J] {x : PosetProd I J} :
    x < ⊤ ↔ x.fst < ⊤ ∨ x.snd < ⊤ := by
  simp [lt_iff]

@[simp]
theorem mk_lt_top_iff [OrderTop I] [OrderTop J] {i : I} {j : J} :
    mk i j < ⊤ ↔ i < ⊤ ∨ j < ⊤ := by
  simp [lt_top_iff]

end Preorder

instance [PartialOrder I] [PartialOrder J] : PartialOrder (PosetProd I J) :=
  inferInstanceAs (PartialOrder (I × J))

end PosetProd

end SymplecticGeometry

end
