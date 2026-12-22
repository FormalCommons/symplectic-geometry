/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Affinely independent finite sets

Complements to Mathlib's `Mathlib/LinearAlgebra/AffineSpace/Independent.lean`.

## Main results

* `AffineIndependent.notMem_affineSpan_of_subset`: a point of an affinely independent finite set
  `s` lies outside the affine span of each subset `τ` of `s` that does not contain it.
-/

public section

/-- A point `a` of an affinely independent finite set `s` lies outside the affine span of a
subset `τ` of `s` with `a ∉ τ`. -/
theorem AffineIndependent.notMem_affineSpan_of_subset {k V P : Type*} [Ring k] [Nontrivial k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {s τ : Finset P} {a : P}
    (hs : AffineIndependent k ((↑) : s → P)) (hτs : τ ⊆ s) (ha : a ∈ s) (haτ : a ∉ τ) :
    a ∉ affineSpan k (τ : Set P) := fun h =>
  hs.notMem_affineSpan_sdiff ⟨a, ha⟩ {y | (y : P) ∈ τ} <| affineSpan_mono k
    (s₂ := ((↑) : s → P) '' ({y | (y : P) ∈ τ} \ {⟨a, ha⟩})) (fun x hx =>
      ⟨⟨x, hτs hx⟩, ⟨hx, fun e => haτ (by obtain rfl : x = a := congrArg Subtype.val e; exact hx)⟩,
        rfl⟩) h

end
