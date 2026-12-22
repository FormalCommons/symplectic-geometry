/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Side

/-!
# Sides of an affine subspace

Complements to Mathlib's `Mathlib/Analysis/Convex/Side.lean`.

## Main results

* `AffineSubspace.sSameSide_or_sOppSide_of_mem_affineSpan_insert`: a point off a nonempty affine
  subspace `A` that lies in the affine span of `A` and a point `a` lies strictly on the side of
  `a` or strictly on the opposite side.
-/

public section

namespace AffineSubspace

variable {R V P : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup V]
  [Module R V] [AddTorsor V P]

/-- A point `b` off a nonempty affine subspace `A`, in the affine span of `A` and a point `a`,
lies strictly on the same side of `A` as `a` or strictly on the opposite side. -/
theorem sSameSide_or_sOppSide_of_mem_affineSpan_insert {A : AffineSubspace R P} {a b : P}
    (hA : (A : Set P).Nonempty) (hb : b ∉ A) (hbA : b ∈ affineSpan R (insert a (A : Set P))) :
    A.SSameSide b a ∨ A.SOppSide b a := by
  have ha : a ∉ A := fun ha => hb (by rwa [Set.insert_eq_of_mem ha, affineSpan_coe] at hbA)
  obtain ⟨p, hp⟩ := hA
  obtain ⟨r, p₀, hp₀, rfl⟩ := (mem_affineSpan_insert_iff hp a b).1 hbA
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact Or.inr (sOppSide_smul_vsub_vadd_left ha hp hp₀ hr)
  · exact (hb (by simpa using hp₀)).elim
  · exact Or.inl (sSameSide_smul_vsub_vadd_left ha hp hp₀ hr)

end AffineSubspace

end
