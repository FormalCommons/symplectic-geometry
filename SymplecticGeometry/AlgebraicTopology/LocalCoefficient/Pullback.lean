/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient

/-!
# The module operations on the fibres of a pulled-back local system

The fibre at `x` of the pullback `(pullback f).obj L` of a local coefficient system `L` along a
continuous map `f` (Tau Ceti's `TauCeti.LocalCoefficientSystem.pullback`) is by definition the
fibre `L.obj (FundamentalGroupoid.mk (f x))` of `L`, and so are its zero, addition, negation,
subtraction and scalar multiplications.

`simp` rewrites the type of such a fibre to that of the fibre of `L`, by Tau Ceti's
`pullback_obj_obj` and the library's `FundamentalGroupoid.map_obj`, but it leaves instance arguments
alone. So after it, a sum `v + w` in the fibre of the pullback of two values `v w` of sections
of `L` is a sum of vectors of `L.obj (FundamentalGroupoid.mk (f x))` whose instance is still that
of the fibre of the pullback, and an equation with the same sum taken in the fibre of `L` on the
other side is not closed by `rfl` at reducible transparency. The `@[simp]` lemmas of this file
replace such an instance by that of the fibre of `L`, for `0`, `+`, negation, subtraction and
scalar multiplication by `R`, `ℕ` and `ℤ`.

## Main results

* `TauCeti.LocalCoefficientSystem.pullback_obj_obj_zero`: the zero of the fibre of the pullback
  at `x` is that of the fibre of `L` at `f x`.
* `TauCeti.LocalCoefficientSystem.pullback_obj_obj_add`,
  `TauCeti.LocalCoefficientSystem.pullback_obj_obj_neg`,
  `TauCeti.LocalCoefficientSystem.pullback_obj_obj_sub`,
  `TauCeti.LocalCoefficientSystem.pullback_obj_obj_smul`,
  `TauCeti.LocalCoefficientSystem.pullback_obj_obj_nsmul`,
  `TauCeti.LocalCoefficientSystem.pullback_obj_obj_zsmul`: the operations of the fibre of the
  pullback at `x` are those of the fibre of `L` at `f x`.

## Implementation notes

Each left-hand side except that of `pullback_obj_obj_zero` is written with explicit arguments: its
type arguments are those of the fibre of `L`, the form to which `simp` brings them, and its
instance is that of the fibre of the pullback. This is the form of the terms that `simp` leaves
behind; the lemmas are proved by `rfl`. The left-hand side of `pullback_obj_obj_zero` is instead
the `0` of the fibre of the pullback itself, since `simp` does not rewrite the type of a numeral,
and the equation between the two zeros is stated at the type of the fibre of `L`.
All the lemmas of this file are stated at the fibre over `FundamentalGroupoid.mk x` for a point
`x`, where the values of a family over a subset live, and do not apply at the fibre over a
variable object of the fundamental groupoid, whose type `simp` brings to
`L.obj (FundamentalGroupoid.mk (f x.as))`.
The operands of the other lemmas have the type `L.obj (FundamentalGroupoid.mk (f x))` of the
fibre of `L`, as the values of sections of `L` do. They do not apply to variables whose type is
the fibre of the pullback itself: `pullback` is not reducible, so such a variable does not match
an operand of the pattern. For such `v w`, an equation between `v + w` and the same sum taken in
the fibre `L.obj (FundamentalGroupoid.mk (f x))` of `L`, with `v` and `w` read there by `show`, is
brought by `simp` to `v + w = v + w` and left unproved.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.H, for local coefficient systems.
-/

public section

open CategoryTheory

universe u v₁ v₂ w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
  (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : X)

/-- The zero of the fibre at `x` of the pullback of `L` along `f` is the zero of the fibre of
`L` at `f x`. -/
-- Unlike the other lemmas of this file, the left-hand side keeps the fibre of the pullback as its
-- type, since `simp` does not rewrite the type of a numeral. The equation is stated at the type of
-- the right-hand side: the two zeros have the same type only up to unfolding `pullback`, and
-- `simp` needs them to agree reducibly to close the goal that the rewrite leaves.
@[simp]
theorem pullback_obj_obj_zero :
    @Eq (L.obj (FundamentalGroupoid.mk (f x)))
      (0 : ((pullback f).obj L).obj (FundamentalGroupoid.mk x))
      (0 : L.obj (FundamentalGroupoid.mk (f x))) :=
  rfl

/-- The sum in the fibre at `x` of the pullback of `L` along `f` is the sum in the fibre of `L`
at `f x`. -/
@[simp]
theorem pullback_obj_obj_add (v w : L.obj (FundamentalGroupoid.mk (f x))) :
    @HAdd.hAdd (L.obj (FundamentalGroupoid.mk (f x))) (L.obj (FundamentalGroupoid.mk (f x)))
      (L.obj (FundamentalGroupoid.mk (f x)))
      (@instHAdd (((pullback f).obj L).obj (FundamentalGroupoid.mk x)) _) v w = v + w :=
  rfl

/-- The negation in the fibre at `x` of the pullback of `L` along `f` is the negation in the
fibre of `L` at `f x`. -/
@[simp]
theorem pullback_obj_obj_neg (v : L.obj (FundamentalGroupoid.mk (f x))) :
    @Neg.neg (L.obj (FundamentalGroupoid.mk (f x)))
      (inferInstance : Neg (((pullback f).obj L).obj (FundamentalGroupoid.mk x))) v = -v :=
  rfl

/-- The difference in the fibre at `x` of the pullback of `L` along `f` is the difference in
the fibre of `L` at `f x`. -/
@[simp]
theorem pullback_obj_obj_sub (v w : L.obj (FundamentalGroupoid.mk (f x))) :
    @HSub.hSub (L.obj (FundamentalGroupoid.mk (f x))) (L.obj (FundamentalGroupoid.mk (f x)))
      (L.obj (FundamentalGroupoid.mk (f x)))
      (@instHSub (((pullback f).obj L).obj (FundamentalGroupoid.mk x)) _) v w = v - w :=
  rfl

/-- The scalar multiplication in the fibre at `x` of the pullback of `L` along `f` is that of
the fibre of `L` at `f x`. -/
@[simp]
theorem pullback_obj_obj_smul (c : R) (v : L.obj (FundamentalGroupoid.mk (f x))) :
    @HSMul.hSMul R (L.obj (FundamentalGroupoid.mk (f x))) (L.obj (FundamentalGroupoid.mk (f x)))
      (@instHSMul R (((pullback f).obj L).obj (FundamentalGroupoid.mk x)) _) c v = c • v :=
  rfl

/-- The multiplication by a natural number in the fibre at `x` of the pullback of `L` along `f`
is that of the fibre of `L` at `f x`. -/
@[simp]
theorem pullback_obj_obj_nsmul (n : ℕ) (v : L.obj (FundamentalGroupoid.mk (f x))) :
    @HSMul.hSMul ℕ (L.obj (FundamentalGroupoid.mk (f x))) (L.obj (FundamentalGroupoid.mk (f x)))
      (@instHSMul ℕ (((pullback f).obj L).obj (FundamentalGroupoid.mk x)) _) n v = n • v :=
  rfl

/-- The multiplication by an integer in the fibre at `x` of the pullback of `L` along `f` is that
of the fibre of `L` at `f x`. -/
@[simp]
theorem pullback_obj_obj_zsmul (n : ℤ) (v : L.obj (FundamentalGroupoid.mk (f x))) :
    @HSMul.hSMul ℤ (L.obj (FundamentalGroupoid.mk (f x))) (L.obj (FundamentalGroupoid.mk (f x)))
      (@instHSMul ℤ (((pullback f).obj L).obj (FundamentalGroupoid.mk x)) _) n v = n • v :=
  rfl

end TauCeti.LocalCoefficientSystem

end
