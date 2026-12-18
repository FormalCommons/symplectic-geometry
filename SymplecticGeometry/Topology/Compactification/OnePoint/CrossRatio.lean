/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic

/-!
# Double transpositions and the cross ratio

The three double transpositions of four points, which with the identity form the Klein four-group,
leave the cross ratio `OnePoint.crossRatio` of four pairwise distinct points unchanged:
`crossRatio b a d c = crossRatio a b c d` (`OnePoint.crossRatio_swap_swap_of_ne`) and
`crossRatio c d a b = crossRatio a b c d` (`OnePoint.crossRatio_swap_pairs_of_ne`). Each follows by
composing two of Tau Ceti's transposition laws (`OnePoint.crossRatio_swap_first_second` with
`OnePoint.crossRatio_swap_third_fourth`, and `OnePoint.crossRatio_swap_first_third` with
`OnePoint.crossRatio_swap_second_fourth`), whose actions `t ↦ 1 - t` and `t ↦ t⁻¹` are
involutions. The hypothesis of distinctness cannot be dropped: `crossRatio a b c a = 0`, while
`crossRatio b a a c = ∞` by convention. Both use that the cross ratio of four pairwise distinct
points is a finite point other than `0` and `1` (`OnePoint.exists_crossRatio_eq_coe_of_ne`).

## References

* Lars Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Chapter 3, §3.2 (the cross
  ratio).
-/

public section

namespace OnePoint

variable {K : Type*} [Field K] [DecidableEq K]

/-- The cross ratio of four pairwise distinct points is a finite point other than `0` and `1`. -/
theorem exists_crossRatio_eq_coe_of_ne {a b c d : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ t : K, crossRatio a b c d = t ∧ t ≠ 0 ∧ t ≠ 1 := by
  induction h : crossRatio a b c d using OnePoint.rec with
  | infty => simp [crossRatio_eq_infty_iff, hab, hac, hbc, hcd.symm] at h
  | coe t =>
    refine ⟨t, rfl, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · subst h0
      exact had (crossRatio_eq_zero_iff.1 h).2.symm
    · subst h1
      exact hbd (crossRatio_eq_one_iff.1 h).2.symm

/-- **Exchanging the first two points and the last two points leaves the cross ratio of four
pairwise distinct points unchanged.** -/
theorem crossRatio_swap_swap_of_ne {a b c d : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatio b a d c = crossRatio a b c d := by
  obtain ⟨t, ht, h0, h1⟩ := exists_crossRatio_eq_coe_of_ne hab hac had hbc hbd hcd
  have h := crossRatio_swap_first_second ht
  rw [crossRatio_swap_third_fourth h (sub_ne_zero.2 (Ne.symm h1)) (by simpa using h0), ht]
  simp

/-- **Exchanging the first pair of points with the second pair leaves the cross ratio of four
pairwise distinct points unchanged.** -/
theorem crossRatio_swap_pairs_of_ne {a b c d : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatio c d a b = crossRatio a b c d := by
  obtain ⟨t, ht, h0, -⟩ := exists_crossRatio_eq_coe_of_ne hab hac had hbc hbd hcd
  have h := crossRatio_swap_first_third ht h0
  rw [crossRatio_swap_second_fourth h (inv_ne_zero h0), ht]
  simp

end OnePoint

end
