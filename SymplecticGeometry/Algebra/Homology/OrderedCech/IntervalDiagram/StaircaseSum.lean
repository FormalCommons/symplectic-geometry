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
* `TauCeti.IntervalDiagram.sum_sum_corner_staircaseFlag_erase_eq_zero`: the terms of that sum at
  the inner corners of the staircases cancel in pairs, between the two shuffles that differ by
  exchanging the two steps at the corner. Tau Ceti's boundary formula for `SSet.shuffleChain`
  obtains the same cancellation by an induction over cones; the proof here pairs the shuffles
  directly.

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

/-! ### Faces at the corners -/

/-- The corners of a `(p, q)`-shuffle `c` with `q ≥ 1` are the vertices `i.succ.castSucc` after
the positions `i : Fin (p + q)` such that exactly one of `i.castSucc` and `i.succ` is in `c`. -/
private lemma filter_corner_eq_map {p q : ℕ} (c : Finset (Fin (p + (q + 1)))) :
    ({k : Fin (p + (q + 1) + 1) | ∃ l l' : Fin (p + (q + 1)), l.val + 1 = k.val ∧
        l'.val = k.val ∧ (l ∈ c ↔ l' ∉ c)} : Finset _) =
      ({i : Fin (p + q) | i.castSucc ∈ c ↔ i.succ ∉ c} : Finset _).map
        ⟨fun i ↦ i.succ.castSucc, (Fin.castSucc_injective _).comp (Fin.succ_injective _)⟩ := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨l, l', hl, hl', h⟩
    refine ⟨⟨l, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
    rwa [show (⟨l, _⟩ : Fin (p + q)).castSucc = l from Fin.ext rfl,
      show (⟨l, _⟩ : Fin (p + q)).succ = l' from Fin.ext (by simp; omega)]
  · rintro ⟨i, h, rfl⟩
    exact ⟨i.castSucc, i.succ, by simp, by simp, h⟩

/-- The faces of staircase flags at an inner corner cancel in pairs. Call `k : Fin (p + q + 1)` a
corner of the `(p, q)`-shuffle `c` when the positions `k - 1` and `k` both lie in `Fin (p + q)`
and exactly one of them is in `c`. Summed over the shuffles `c` and their corners `k`, the faces
of the expansion `flagFaceSum_staircaseSum` vanish: the face at `k` along `c` is the face at `k`
along the shuffle that exchanges the positions `k - 1` and `k` (`erase_staircaseFlag_map_swap`),
which has the opposite sign (`Finset.sign_shufflePerm_map_swap`). -/
theorem sum_sum_corner_staircaseFlag_erase_eq_zero {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} {p q : ℕ} (hσ : #σ = p + 1) (hτ : #τ = q + 1) :
    ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ∑ k ∈ {k : Fin (p + q + 1) | ∃ l l' : Fin (p + q), l.val + 1 = k.val ∧ l'.val = k.val ∧
          (l ∈ c.val ↔ l' ∉ c.val)},
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
          ((-1 : ℤ) ^ (k : ℕ) • Finsupp.single (M := ℤ)
            ((staircaseFlag hσ hτ c.property).erase (staircaseVertex hσ hτ c.property k)) 1) =
      0 := by
  rcases q with _ | q
  · -- With no steps in the second factor, every position is in `c`: there is no corner.
    refine sum_eq_zero fun c _ ↦ sum_eq_zero fun k hk ↦ ?_
    have hc : c.val = univ := (card_eq_iff_eq_univ _).1 (by simpa using c.property)
    obtain ⟨l, l', -, -, h⟩ := (mem_filter.1 hk).2
    simp [hc] at h
  simp_rw [filter_corner_eq_map, sum_map, Function.Embedding.coeFn_mk, sum_filter]
  rw [← Fintype.sum_prod_type', ← sum_filter]
  -- Pair `(c, i)` with the shuffle that exchanges the positions `i.castSucc` and `i.succ`.
  refine sum_involution (fun x _ ↦ (⟨x.1.val.map (Equiv.swap x.2.castSucc x.2.succ).toEmbedding,
      (card_map _).trans x.1.property⟩, x.2)) (fun x hx ↦ ?_) (fun x hx _ h ↦ ?_) (fun x hx ↦ ?_)
    (fun x _ ↦ ?_)
  · rw [erase_staircaseFlag_map_swap hσ hτ x.1.property x.2,
      Finset.sign_shufflePerm_map_swap _ (mem_filter.1 hx).2]
    simp only [Units.val_neg, neg_smul, add_neg_cancel]
  · have h' := congrArg (fun y ↦ x.2.castSucc ∈ y.1.val) h
    have hx' := (mem_filter.1 hx).2
    simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left, eq_iff_iff] at h'
    tauto
  · have hx' := (mem_filter.1 hx).2
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    tauto
  · ext1
    · refine Subtype.ext (ext fun a ↦ ?_)
      simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]
    · rfl

end IntervalDiagram

end TauCeti
