/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Hausdorff

/-!
# Two markings of one sequence of Floer trajectories

Two classes of marked trajectories with the same trajectory, one with `r` and one with `s` extra
marks, are both obtained from a single class with `k` extra marks by keeping some of its marks,
along embeddings `e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover `Fin k`
(`SymplecticGeometry.Floer.markedModuli.exists_restrictMarks_eq_and_eq`). This file does the same
for two sequences `c ν` and `c' ν` of such classes with the same trajectories: along a subsequence,
the merged classes can be chosen with one `k`, `e` and `e'` for every `ν`. The covering condition
bounds `k` by `r + s`, so there are finitely many such patterns, and one of them occurs for
infinitely many `ν`.

## Main results

* `SymplecticGeometry.Floer.markedModuli.exists_strictMono_restrictMarks_eq_and_eq`: two
  sequences of classes of marked trajectories with the same trajectories merge, along a
  subsequence, into one sequence of classes with a fixed pattern of kept marks.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the
  idea of its proof of putting the added marks of two markings of one domain together, here for
  a sequence of domains, after passing to a subsequence along which the pattern is fixed.
-/

public section

open Filter TauCeti

namespace SymplecticGeometry

namespace Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

namespace markedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r s : ℕ}

/-- **Two markings of one sequence of trajectories merge along a subsequence.** Let `c ν` and
`c' ν` be classes of marked trajectories with `r` and `s` extra marks and the same trajectory for
every `ν`. There are a strictly monotone `φ : ℕ → ℕ`, a number `k ≤ r + s`, embeddings
`e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover `Fin k`, and classes `d ν` with
`k` extra marks, such that keeping the marks of `d ν` along `e` gives `c (φ ν)` and keeping them
along `e'` gives `c' (φ ν)`, for every `ν`. -/
theorem exists_strictMono_restrictMarks_eq_and_eq (c : ℕ → markedModuli σ p q r)
    (c' : ℕ → markedModuli σ p q s) (h : ∀ ν, forgetMarks r (c ν) = forgetMarks s (c' ν)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k)
      (d : ℕ → markedModuli σ p q k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
      (hd' : ∀ ν, d ν ∈ restrictMarksSet e'),
      StrictMono φ ∧ k ≤ r + s ∧ (∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t) ∧
        ∀ ν, restrictMarks ⟨d ν, hd ν⟩ = c (φ ν) ∧ restrictMarks ⟨d ν, hd' ν⟩ = c' (φ ν) := by
  -- The patterns: a number `k ≤ r + s` and two embeddings into `Fin k`.
  let T := Σ k : Fin (r + s + 1), (Fin r ↪ Fin k) × (Fin s ↪ Fin k)
  -- The pattern `t` merges `c ν` and `c' ν`.
  let P : ℕ → T → Prop := fun ν t ↦ ∃ (d : markedModuli σ p q t.1)
    (hd : d ∈ restrictMarksSet t.2.1) (hd' : d ∈ restrictMarksSet t.2.2),
    restrictMarks ⟨d, hd⟩ = c ν ∧ restrictMarks ⟨d, hd'⟩ = c' ν
  have hP : ∀ ν, ∃ t : T, P ν t ∧ ∀ u, (∃ i, t.2.1 i = u) ∨ ∃ j, t.2.2 j = u := by
    intro ν
    obtain ⟨k, e, e', d, hd, hd', hdc, hdc', he⟩ := exists_restrictMarks_eq_and_eq _ _ (h ν)
    have hk : k ≤ r + s := by
      have hsurj : Function.Surjective (Sum.elim e e') := fun u ↦ by
        rcases he u with ⟨i, hi⟩ | ⟨j, hj⟩
        exacts [⟨.inl i, hi⟩, ⟨.inr j, hj⟩]
      simpa using Fintype.card_le_of_surjective _ hsurj
    exact ⟨⟨⟨k, by omega⟩, e, e'⟩, ⟨d, hd, hd', hdc, hdc'⟩, he⟩
  choose F hF hFcov using hP
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber F
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop (P := fun ν ↦ F ν = t)
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht))
  have hPt : ∀ ν, P (φ ν) t := fun ν ↦ hφt ν ▸ hF (φ ν)
  choose d hd hd' hdc hdc' using hPt
  refine ⟨φ, t.1, t.2.1, t.2.2, d, hd, hd', hφ, Nat.lt_succ_iff.1 t.1.isLt,
    hφt 0 ▸ hFcov (φ 0), fun ν ↦ ⟨hdc ν, hdc' ν⟩⟩

end markedModuli

end Floer

end SymplecticGeometry

end
