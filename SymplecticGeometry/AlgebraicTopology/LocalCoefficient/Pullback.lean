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
fibre `L.obj (FundamentalGroupoid.mk (f x))` of `L`, and so are its addition, negation,
subtraction and scalar multiplication.

`simp` rewrites the type of such a fibre to that of the fibre of `L`, by Tau Ceti's
`pullback_obj_obj` and the library's `FundamentalGroupoid.map_obj`, but it leaves instance arguments
alone. So after it, a sum `v + w` of two vectors of the fibre of the pullback is a sum of vectors of
`L.obj (FundamentalGroupoid.mk (f x))` whose instance is still that of the fibre of the pullback,
and an equation with the same sum taken in the fibre of `L` on the other side is not closed by `rfl`
at reducible transparency. The `@[simp]` lemmas of this file replace such an instance by that of the
fibre of `L`, for `+`, negation, subtraction and `•`.

## Main results

* `TauCeti.LocalCoefficientSystem.pullback_obj_obj_add`,
  `TauCeti.LocalCoefficientSystem.pullback_obj_obj_neg`,
  `TauCeti.LocalCoefficientSystem.pullback_obj_obj_sub`,
  `TauCeti.LocalCoefficientSystem.pullback_obj_obj_smul`: the operations of the fibre of the
  pullback at `x` are those of the fibre of `L` at `f x`.

## Implementation notes

Each left-hand side is written with explicit arguments: its type arguments are those of the fibre
of `L`, the form to which `simp` brings them, and its instance is that of the fibre of the
pullback. This is the form of the terms that `simp` leaves behind; the lemmas are proved by `rfl`.
They are stated at the fibre over `FundamentalGroupoid.mk x` for a point `x`, where the values
of a family over a subset live, and do not apply at the fibre over a variable object of the
fundamental groupoid, whose type `simp` brings to `L.obj (FundamentalGroupoid.mk (f x.as))`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for local coefficient systems.
-/

public section

open CategoryTheory

universe u v₁ v₂ w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
  (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : X)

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

end TauCeti.LocalCoefficientSystem

end
