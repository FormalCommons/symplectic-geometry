/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affinely independent finite sets

Complements to Mathlib's `Mathlib/LinearAlgebra/AffineSpace/Independent.lean`.

## Main results

* `AffineIndependent.notMem_affineSpan_of_subset`: a point of an affinely independent finite set
  `s` lies outside the affine span of each subset `τ` of `s` that does not contain it.
* `AffineIndependent.affineSpan_eq_of_subset_of_card_eq_finrank_add_one`: an affinely
  independent finite set inside an affine subspace whose direction has dimension one less than
  its cardinality spans that subspace.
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

/-- An affinely independent finite set `s` that lies in an affine subspace `sp`, whose direction
has dimension one less than the cardinality of `s`, has affine span `sp`. This is the form of
`AffineIndependent.affineSpan_eq_of_le_of_card_eq_finrank_add_one` for the points of a finset. -/
theorem AffineIndependent.affineSpan_eq_of_subset_of_card_eq_finrank_add_one {k V P : Type*}
    [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P] {s : Finset P}
    {sp : AffineSubspace k P} [FiniteDimensional k sp.direction]
    (hs : AffineIndependent k ((↑) : s → P)) (hsp : (s : Set P) ⊆ sp)
    (hc : s.card = Module.finrank k sp.direction + 1) :
    affineSpan k (s : Set P) = sp := by
  have h := hs.affineSpan_eq_of_le_of_card_eq_finrank_add_one (sp := sp)
    (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact affineSpan_le.2 hsp)
    (by rw [Fintype.card_coe, hc])
  rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h

end
