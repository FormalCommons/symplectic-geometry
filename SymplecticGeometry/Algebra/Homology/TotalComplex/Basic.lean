/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Data.Int.Interval

/-!
# Vanishing terms of total complexes

* `HomologicalComplex₂.isZero_total_X`: the term of degree `n` of a total complex vanishes when
  every term on the antidiagonal of `n` does.
* `HomologicalComplex₂.finite_antidiagonals_of_isZero_X`: the antidiagonals of a double complex
  indexed by `ℤ × ℤ` whose columns vanish outside `[a, b]` have finitely many nonzero terms, as
  Tau Ceti's `HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals` asks.

These lemmas need only Mathlib's total complexes, so that files using them do not have to import
the heavier `SymplecticGeometry.Algebra.Homology.TotalComplex.Concentrated`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex₂

/-- The term of degree `n` of the total complex of `L` vanishes when every term `(i₁, i₂)` of
`L` with `i₁ + i₂ = n` does. -/
lemma isZero_total_X {C : Type*} [Category* C] [Preadditive C] {I₁ I₂ I₁₂ : Type*}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] (L : HomologicalComplex₂ C c₁ c₂)
    [L.HasTotal c₁₂] (n : I₁₂)
    (hL : ∀ i₁ i₂, ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n → IsZero ((L.X i₁).X i₂)) :
    IsZero ((L.total c₁₂).X n) :=
  (IsZero.iff_id_eq_zero _).2 (total.hom_ext _ fun i₁ i₂ h ↦ (hL i₁ i₂ h).eq_of_src _ _)

/-- If the columns of a double complex indexed by `ℤ × ℤ` vanish outside `[a, b]`, each of its
antidiagonals has finitely many nonzero terms. -/
lemma finite_antidiagonals_of_isZero_X {C : Type*} [Category* C] [HasZeroMorphisms C]
    {L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)} {a b : ℤ}
    (hL : ∀ p, p < a ∨ b < p → IsZero (L.X p)) (n : ℤ) :
    {p : ℤ | ¬ IsZero ((L.X p).X (n - p))}.Finite :=
  (Set.finite_Icc a b).subset fun p hp ↦ by
    by_contra h
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    exact hp ((HomologicalComplex.eval _ _ (n - p)).map_isZero (hL p h))

end HomologicalComplex₂

end
