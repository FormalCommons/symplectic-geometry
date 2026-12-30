/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# Tensor products of trivial representations

The tensor product of two trivial representations of a monoid `G` over a commutative ring `k` is
the trivial representation on the tensor product: `Representation.trivial_tprod_trivial`.
-/

public section

namespace Representation

variable (k G V W : Type*) [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W]

open scoped TensorProduct

/-- The tensor product of the trivial representations on `V` and `W` is the trivial
representation on `V ⊗[k] W`. -/
@[simp]
theorem trivial_tprod_trivial : (trivial k G V).tprod (trivial k G W) = trivial k G (V ⊗[k] W) := by
  ext
  simp

end Representation
