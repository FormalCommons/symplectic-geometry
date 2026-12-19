/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase

/-!
# The signed sum of staircase flags and its faces

This file sets up the combinatorics of the boundary of the Eilenberg–Zilber shuffle map on flags,
as finitely supported `ℤ`-valued functions on finite sets of a linearly ordered type.

The face operator `TauCeti.IntervalDiagram.flagFaceSum` sends the indicator of a set `s` with at
least two elements to the alternating sum of the indicators of its faces `s.erase v`, with the sign
`(-1) ^ #{j ∈ s | j < v}`, and the indicator of a set with at most one element to `0`. These are
the face terms of the differential of the homotopy colimit on the summand of a flag
(`TauCeti.IntervalDiagram.hocolimι_d`), which a one-vertex flag does not have.

For flags `σ` of `S` with `p + 1` vertices and `τ` of `T` with `q + 1` vertices, the signed
staircase sum `TauCeti.IntervalDiagram.staircaseSum σ τ` is the sum, over the `(p, q)`-shuffles
`c`, of the indicators of the staircase flags of `σ` and `τ` along `c`, with the sign of the
shuffle permutation `c.shufflePerm`: the sign that Tau Ceti's `SSet.shuffleChain` gives to the
lattice path of `c`. It is defined for all finite sets `σ` and `τ`, and is `0` when one of them is
empty, so that it can be evaluated at faces of `σ` or `τ` without a cast; the shuffles are the
subtype `{c : Finset (Fin (p + q)) // #c = p}`.

## Main definitions

* `TauCeti.IntervalDiagram.flagFaceSum`: the face operator, a `ℤ`-linear map.
* `TauCeti.IntervalDiagram.staircaseSum`: the signed staircase sum.

## Main results

* `TauCeti.IntervalDiagram.flagFaceSum_single_of_two_le`,
  `TauCeti.IntervalDiagram.flagFaceSum_single_of_card_le_one`: the value of the face operator on
  the function `Finsupp.single s n`.
* `TauCeti.IntervalDiagram.staircaseSum_eq`: the signed staircase sum of sets with `p + 1` and
  `q + 1` elements, as a sum over the `(p, q)`-shuffles.
* `TauCeti.IntervalDiagram.flagFaceSum_staircaseSum`: the faces of the signed staircase sum, as a
  sum over the shuffles `c` and the vertices `k` of the staircase flag, with the sign
  `sign c * (-1) ^ k`: exactly `k` vertices of a staircase flag lie before its `k`-th vertex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open Finset

universe u w₁ w₂

namespace TauCeti

namespace IntervalDiagram

/-! ### The face operator -/

section Face

variable {α : Type u} [LinearOrder α]

/-- The face operator on finitely supported `ℤ`-valued functions on the finite sets of a linearly
ordered type `α`: the `ℤ`-linear map that sends `Finsupp.single s 1`, for a set `s` with at least
two elements, to `∑ v ∈ s, (-1) ^ #{j ∈ s | j < v} • Finsupp.single (s.erase v) 1`, and sends it
to `0` when `s` has at most one element. -/
def flagFaceSum : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset α →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s ↦
    if 2 ≤ #s then ∑ v ∈ s, ((-1 : ℤ) ^ #{j ∈ s | j < v}) • Finsupp.single (s.erase v) 1 else 0

lemma flagFaceSum_def :
    (flagFaceSum : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset α →₀ ℤ)) =
      Finsupp.linearCombination ℤ fun s ↦ if 2 ≤ #s then
        ∑ v ∈ s, ((-1 : ℤ) ^ #{j ∈ s | j < v}) • Finsupp.single (s.erase v) 1 else 0 := (rfl)

/-- The faces of a set with at least two elements. -/
lemma flagFaceSum_single_of_two_le {s : Finset α} (hs : 2 ≤ #s) (n : ℤ) :
    flagFaceSum (Finsupp.single s n) =
      n • ∑ v ∈ s, ((-1 : ℤ) ^ #{j ∈ s | j < v}) • Finsupp.single (s.erase v) 1 := by
  rw [flagFaceSum_def, Finsupp.linearCombination_single, ite_eq_left hs]

/-- A set with at most one element has no faces. -/
@[simp]
lemma flagFaceSum_single_of_card_le_one {s : Finset α} (hs : #s ≤ 1) (n : ℤ) :
    flagFaceSum (Finsupp.single s n) = 0 := by
  rw [flagFaceSum_def, Finsupp.linearCombination_single, ite_eq_right (by omega), smul_zero]

end Face

/-! ### The signed staircase sum -/

variable {S : Type w₁} {T : Type w₂} [PartialOrder S] [PartialOrder T]

/-- The *signed staircase sum* of finite sets `σ` of `LinearExtension S` and `τ` of
`LinearExtension T` with `p + 1` and `q + 1` elements: the sum, over the `(p, q)`-shuffles `c`,
of `sign c.shufflePerm • Finsupp.single (staircaseFlag hσ hτ hc) 1` (`staircaseSum_eq`). It is
`0` when `σ` or `τ` is empty. -/
def staircaseSum (σ : Finset (LinearExtension S)) (τ : Finset (LinearExtension T)) :
    Finset (LinearExtension (S × T)) →₀ ℤ :=
  if h : 0 < #σ ∧ 0 < #τ then
    ∑ c : {c : Finset (Fin (#σ - 1 + (#τ - 1))) // #c = #σ - 1},
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        Finsupp.single (staircaseFlag (p := #σ - 1) (q := #τ - 1)
          (Nat.sub_add_cancel h.1).symm (Nat.sub_add_cancel h.2).symm c.property) 1
  else 0

/-- The signed staircase sum of sets with `p + 1` and `q + 1` elements, as a sum over the
`(p, q)`-shuffles. -/
lemma staircaseSum_eq {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)}
    {p q : ℕ} (hσ : #σ = p + 1) (hτ : #τ = q + 1) :
    staircaseSum σ τ = ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        Finsupp.single (staircaseFlag hσ hτ c.property) 1 := by
  obtain rfl : p = #σ - 1 := by omega
  obtain rfl : q = #τ - 1 := by omega
  rw [staircaseSum, dite_eq_left (by omega)]

/-- The signed staircase sum vanishes when the first set is empty. -/
@[simp]
lemma staircaseSum_empty_left (τ : Finset (LinearExtension T)) :
    staircaseSum (∅ : Finset (LinearExtension S)) τ = 0 := by
  rw [staircaseSum, dite_eq_right (by simp)]

/-- The signed staircase sum vanishes when the second set is empty. -/
@[simp]
lemma staircaseSum_empty_right (σ : Finset (LinearExtension S)) :
    staircaseSum σ (∅ : Finset (LinearExtension T)) = 0 := by
  rw [staircaseSum, dite_eq_right (by simp)]

/-- The faces of the signed staircase sum of flags `σ` and `τ` with `p + 1` and `q + 1` vertices,
`1 ≤ p + q`: the face of the staircase flag along `c` that removes its `k`-th vertex comes with the
sign `sign c.shufflePerm * (-1) ^ k`, since exactly `k` vertices of the flag lie before that
vertex. -/
theorem flagFaceSum_staircaseSum {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} (hσ' : IsFlag σ) (hτ' : IsFlag τ) {p q : ℕ}
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hpq : 1 ≤ p + q) :
    flagFaceSum (staircaseSum σ τ) = ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ∑ k : Fin (p + q + 1), ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        ((-1 : ℤ) ^ (k : ℕ) • Finsupp.single
          ((staircaseFlag hσ hτ c.property).erase (staircaseVertex hσ hτ c.property k)) 1) := by
  rw [staircaseSum_eq hσ hτ, map_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, flagFaceSum_single_of_two_le (by rw [card_staircaseFlag]; omega), one_smul,
    smul_sum]
  rw [staircaseFlag_def, sum_image fun k _ l _ h ↦ staircaseVertex_injective hσ hτ c.property h,
    ← staircaseFlag_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← orderEmbOfFin_staircaseFlag hσ' hτ' hσ hτ c.property, card_filter_lt_orderEmbOfFin]

end IntervalDiagram

end TauCeti
