/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.Convex.Join

/-!
# Sides of an affine subspace

Complements to Mathlib's `Mathlib/Analysis/Convex/Side.lean`.

## Main results

* `AffineSubspace.sSameSide_or_sOppSide_of_mem_affineSpan_insert`: a point off a nonempty affine
  subspace `A` that lies in the affine span of `A` and a point `a` lies strictly on the side of
  `a` or strictly on the opposite side.
* `AffineSubspace.WSameSide.mem_affineSpan_insert`: a point weakly on the same side of `s` as a
  point `x` off `s` lies in the affine span of `s` and `x`.
* `AffineSubspace.SSameSide.affineSpan_insert_eq`: two points strictly on the same side of `s`
  span, each together with `s`, the same affine subspace.
* `AffineSubspace.WOppSide.mem_affineSpan_insert`: a point weakly on the opposite side of `s` from
  a point `x` off `s` lies in the affine span of `s` and `x`.
* `AffineSubspace.SOppSide.affineSpan_insert_eq`: two points strictly on opposite sides of `s`
  span, each together with `s`, the same affine subspace.
* `AffineSubspace.sSameSide_of_mem_convexHull_insert`: a point off `s` in the convex hull of a
  point `a` and a nonempty subset of `s` lies strictly on the side of `a`.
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

/-- A point `y` weakly on the same side of an affine subspace `s` as a point `x` not in `s` lies
in the affine span of `s` and `x`. -/
theorem WSameSide.mem_affineSpan_insert {s : AffineSubspace R P} {x y : P} (h : s.WSameSide x y)
    (hx : x ∉ s) : y ∈ affineSpan R (insert x (s : Set P)) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hxy⟩ := h
  obtain ⟨r, -, hr⟩ := hxy.exists_nonneg_left (vsub_ne_zero.2 fun e => hx (e ▸ hp₁))
  exact (mem_affineSpan_insert_iff hp₁ x y).2 ⟨r, p₂, hp₂, by rw [hr, vsub_vadd]⟩

/-- If `x` and `y` lie strictly on the same side of an affine subspace `s`, then `s` and `x` span
the same affine subspace as `s` and `y`. -/
theorem SSameSide.affineSpan_insert_eq {s : AffineSubspace R P} {x y : P} (h : s.SSameSide x y) :
    affineSpan R (insert x (s : Set P)) = affineSpan R (insert y (s : Set P)) := by
  have key : ∀ {x y : P}, s.SSameSide x y →
      affineSpan R (insert y (s : Set P)) ≤ affineSpan R (insert x (s : Set P)) := fun h =>
    affineSpan_le.2 (Set.insert_subset (h.wSameSide.mem_affineSpan_insert h.left_notMem)
      ((Set.subset_insert _ _).trans (subset_affineSpan R _)))
  exact le_antisymm (key h.symm) (key h)

/-- A point `y` weakly on the opposite side of an affine subspace `s` from a point `x` not in `s`
lies in the affine span of `s` and `x`. -/
theorem WOppSide.mem_affineSpan_insert {s : AffineSubspace R P} {x y : P} (h : s.WOppSide x y)
    (hx : x ∉ s) : y ∈ affineSpan R (insert x (s : Set P)) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hxy⟩ := h
  obtain ⟨r, -, hr⟩ := hxy.exists_nonneg_left (vsub_ne_zero.2 fun e => hx (e ▸ hp₁))
  refine (mem_affineSpan_insert_iff hp₁ x y).2 ⟨-r, p₂, hp₂, ?_⟩
  rw [neg_smul, hr, neg_vsub_eq_vsub_rev, vsub_vadd]

/-- If `x` and `y` lie strictly on opposite sides of an affine subspace `s`, then `s` and `x` span
the same affine subspace as `s` and `y`. -/
theorem SOppSide.affineSpan_insert_eq {s : AffineSubspace R P} {x y : P} (h : s.SOppSide x y) :
    affineSpan R (insert x (s : Set P)) = affineSpan R (insert y (s : Set P)) := by
  have key : ∀ {x y : P}, s.SOppSide x y →
      affineSpan R (insert y (s : Set P)) ≤ affineSpan R (insert x (s : Set P)) := fun h =>
    affineSpan_le.2 (Set.insert_subset (h.wOppSide.mem_affineSpan_insert h.left_notMem)
      ((Set.subset_insert _ _).trans (subset_affineSpan R _)))
  exact le_antisymm (key h.symm) (key h)

section Convex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- Let `T` be a nonempty subset of an affine subspace `s`. A point `y` of the convex hull of
`insert a T` that does not lie in `s` lies strictly on the same side of `s` as `a`. -/
theorem sSameSide_of_mem_convexHull_insert {s : AffineSubspace 𝕜 E} {T : Set E} {a y : E}
    (hTs : T ⊆ s) (hT : T.Nonempty) (hy : y ∈ convexHull 𝕜 (insert a T)) (hys : y ∉ s) :
    s.SSameSide y a := by
  rw [convexHull_insert hT] at hy
  obtain ⟨b, hb, p, hp, hyseg⟩ := mem_convexJoin.1 hy
  rw [Set.mem_singleton_iff] at hb
  subst hb
  have hps : p ∈ s := convexHull_min hTs s.convex hp
  rw [segment_symm, segment_eq_image_lineMap] at hyseg
  obtain ⟨θ, hθ, rfl⟩ := hyseg
  have ha : b ∉ s := fun ha => hys (AffineMap.lineMap_mem θ hps ha)
  refine sSameSide_lineMap_left hps ha (hθ.1.lt_of_ne fun h => hys ?_)
  rwa [← h, AffineMap.lineMap_apply_zero]

end Convex

end AffineSubspace

end
