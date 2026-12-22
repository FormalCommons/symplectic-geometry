/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.RepresentationTheory.FunLeft

/-!
# Translation of functions on basis vectors

Tau Ceti's `Representation.funLeft ρ X` is the representation of a group `G` on functions
`X → A` given by `(g • φ) x = ρ g (φ (g⁻¹ • x))`. This file computes it on the functions
`Pi.single x a` that are supported at one point: `Representation.funLeft_single` says that
`g` sends `Pi.single x a` to `Pi.single (g • x) (ρ g a)`.

For the trivial representation of a finite group `G` on a module `V` and the action of `G` on
itself by left multiplication, `(Representation.trivial k G V).funLeft G` is the representation
`V ⊗ k[G]` on `G → V`, `(γ • f) δ = f (γ⁻¹ * δ)`. It extends Mathlib's
`TannakaDuality.FiniteGroup.leftRegular` from `G → k` to `G → V`. There
`Representation.funLeft_single` reads `γ • Pi.single δ v = Pi.single (γ * δ) v`.
-/

public section

namespace Representation

variable {k G A : Type*} [Semiring k] [Group G] [AddCommMonoid A] [Module k A]
variable (ρ : Representation k G A) {X : Type*} [MulAction G X] [DecidableEq X]

/-- The translation representation `Representation.funLeft ρ X` sends the function supported at
`x` with value `a` to the function supported at `g • x` with value `ρ g a`. -/
@[simp]
theorem funLeft_single (g : G) (x : X) (a : A) :
    ρ.funLeft X g (Pi.single x a) = Pi.single (g • x) (ρ g a) := by
  ext y
  rcases eq_or_ne y (g • x) with rfl | hy
  · simp
  · have hy' : g⁻¹ • y ≠ x := fun h ↦ hy (by rw [← h, smul_inv_smul])
    simp [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy']

end Representation

end
