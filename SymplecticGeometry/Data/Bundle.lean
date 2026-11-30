/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Data.Bundle

/-!
# Equations in the fibres of a bundle, and pointwise operations in those of a pull-back bundle

Two vectors `v, x` of the fibre `E b` and two vectors `v', x'` of `E b'` with
`(b, v) = (b', v')` and `(b, x) = (b', x')` in the total space give the same value to any function
of two vectors of one fibre (`Bundle.TotalSpace.congr_fiber₂`). For a function of one vector,
`congrArg` of a function on the total space does this.

The fibre of the pull-back bundle `f *ᵖ E` at `y` is, by definition, the fibre `E (f y)`. A term
of `E (f y)` can therefore be read as a vector of `(f *ᵖ E) y`, and an equation between two such
terms can be stated at either type. Since `Bundle.Pullback` is not reducible, `simp` does not see
through it, and an equation stated at the type `(f *ᵖ E) y` between terms of type `E (f y)` is
not closed by `simp` even when both sides agree. `Bundle.Pullback.eq_iff` moves such an equation
to the type `E (f y)`, and `Bundle.Pullback.eq_fiber_iff` moves an equation stated at the type
`E (f y)` between terms of type `(f *ᵖ E) y` to the type `(f *ᵖ E) y`. Each applies only where
the type of the equation differs from the type of its two sides, so between them `simp` states
such an equation at the type of its sides. `Bundle.Pullback.fun_eq_iff` does what `eq_iff` does
for an equation between maps from the fibre to itself, such as the coercions to functions of two
endomorphisms of `E (f y)`.

For the same reason `Pi.neg_apply`, `Pi.add_apply`, `Pi.sub_apply` and `Pi.smul_apply` do not
evaluate `-g`, `g + h`, `g - h` or `c • g`, for functions on one of the two types, at a vector of
the other; `Bundle.Pullback.neg_apply_fiber`, `add_apply_fiber`, `sub_apply_fiber` and
`smul_apply_fiber`, and `neg_apply_pullback`, `add_apply_pullback`, `sub_apply_pullback` and
`smul_apply_pullback`, do.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 2 (induced bundles).
-/

public section

namespace Bundle.TotalSpace

/-- If `(b, v) = (b', v')` and `(b, x) = (b', x')` in the total space of `E`, then any function
`f` of a point `b` and two vectors of `E b` takes the same value at `(b, v, x)` and at
`(b', v', x')`. -/
theorem congr_fiber₂ {B F : Type*} {E : B → Type*} {β : Sort*} (f : ∀ b, E b → E b → β)
    {b b' : B} {v x : E b} {v' x' : E b'} (hv : mk' F b v = mk' F b' v')
    (hx : mk' F b x = mk' F b' x') : f b v x = f b' v' x' := by
  obtain ⟨rfl, hv⟩ := TotalSpace.mk.inj hv
  cases hv
  cases eq_of_heq (TotalSpace.mk.inj hx).2
  rfl

end Bundle.TotalSpace

namespace Bundle.Pullback

variable {B B' : Type*} {E : B → Type*} {f : B' → B} {y : B'}

/-- An equation in the fibre of `f *ᵖ E` at `y` between two vectors of `E (f y)` is the same
equation in `E (f y)`. -/
@[simp]
theorem eq_iff {v w : E (f y)} : @Eq ((f *ᵖ E) y) v w ↔ v = w := Iff.rfl

/-- An equation in `E (f y)` between two vectors of the fibre of `f *ᵖ E` at `y` is the same
equation in that fibre. -/
@[simp]
theorem eq_fiber_iff {v w : (f *ᵖ E) y} : @Eq (E (f y)) v w ↔ v = w := Iff.rfl

/-- An equation between two maps `g h : E (f y) → E (f y)`, stated between maps on the fibre of
`f *ᵖ E` at `y`, is the same equation between maps on `E (f y)`. This is `eq_iff` for maps
from the fibre to itself, such as the coercions of continuous linear endomorphisms. -/
@[simp]
theorem fun_eq_iff {g h : E (f y) → E (f y)} :
    @Eq ((f *ᵖ E) y → (f *ᵖ E) y) g h ↔ g = h := Iff.rfl

section Neg

variable {β : Type*} [Neg β]

/-- The negative of a function `g` on `E (f y)`, applied to a vector `v` of the fibre of
`f *ᵖ E` at `y`, is `-g v`. This is `Pi.neg_apply` for a vector of the pull-back fibre. -/
@[simp]
theorem neg_apply_fiber (g : E (f y) → β) (v : (f *ᵖ E) y) : (-g) v = -g v := (rfl)

/-- The negative of a function `g` on the fibre of `f *ᵖ E` at `y`, applied to a vector `v` of
`E (f y)`, is `-g v`. This is `Pi.neg_apply` for a vector of `E (f y)`. -/
@[simp]
theorem neg_apply_pullback (g : (f *ᵖ E) y → β) (v : E (f y)) : (-g) v = -g v := (rfl)

end Neg

section Add

variable {β : Type*} [Add β]

/-- The sum of two functions `g` and `h` on `E (f y)`, applied to a vector `v` of the fibre of
`f *ᵖ E` at `y`, is `g v + h v`. This is `Pi.add_apply` for a vector of the pull-back fibre. -/
@[simp]
theorem add_apply_fiber (g h : E (f y) → β) (v : (f *ᵖ E) y) : (g + h) v = g v + h v := (rfl)

/-- The sum of two functions `g` and `h` on the fibre of `f *ᵖ E` at `y`, applied to a vector `v`
of `E (f y)`, is `g v + h v`. This is `Pi.add_apply` for a vector of `E (f y)`. -/
@[simp]
theorem add_apply_pullback (g h : (f *ᵖ E) y → β) (v : E (f y)) : (g + h) v = g v + h v := (rfl)

end Add

section Sub

variable {β : Type*} [Sub β]

/-- The difference of two functions `g` and `h` on `E (f y)`, applied to a vector `v` of the fibre
of `f *ᵖ E` at `y`, is `g v - h v`. This is `Pi.sub_apply` for a vector of the pull-back fibre. -/
@[simp]
theorem sub_apply_fiber (g h : E (f y) → β) (v : (f *ᵖ E) y) : (g - h) v = g v - h v := (rfl)

/-- The difference of two functions `g` and `h` on the fibre of `f *ᵖ E` at `y`, applied to a
vector `v` of `E (f y)`, is `g v - h v`. This is `Pi.sub_apply` for a vector of `E (f y)`. -/
@[simp]
theorem sub_apply_pullback (g h : (f *ᵖ E) y → β) (v : E (f y)) : (g - h) v = g v - h v := (rfl)

end Sub

section SMul

variable {α β : Type*} [SMul α β]

/-- The multiple `c • g` of a function `g` on `E (f y)`, applied to a vector `v` of the fibre of
`f *ᵖ E` at `y`, is `c • g v`. This is `Pi.smul_apply` for a vector of the pull-back fibre. -/
@[simp]
theorem smul_apply_fiber (c : α) (g : E (f y) → β) (v : (f *ᵖ E) y) : (c • g) v = c • g v :=
  (rfl)

/-- The multiple `c • g` of a function `g` on the fibre of `f *ᵖ E` at `y`, applied to a vector
`v` of `E (f y)`, is `c • g v`. This is `Pi.smul_apply` for a vector of `E (f y)`. -/
@[simp]
theorem smul_apply_pullback (c : α) (g : (f *ᵖ E) y → β) (v : E (f y)) : (c • g) v = c • g v :=
  (rfl)

end SMul

end Bundle.Pullback

end
