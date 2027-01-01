/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Orientation

/-!
# Orientations of an empty index type, and of a field over itself

For an empty index type `ι`, every module has the orientation `positiveOrientation`, given by the
constant alternating map `1`. Mathlib shows that a linear equivalence carries it to the positive
orientation of the target (`Orientation.map_positiveOrientation_of_isEmpty`). This file adds the
same for a change of the empty index type (`Orientation.reindex_positiveOrientation`), and the
resulting characterizations of the orientations that these maps carry to the positive one
(`Orientation.map_eq_positiveOrientation_iff`, `Orientation.reindex_eq_positiveOrientation_iff`).

For a linearly ordered field `K`, seen as a one-dimensional space over itself, multiplication by a
negative scalar reverses every orientation indexed by `Fin 1`
(`Orientation.map_smulOfNeZero_of_neg`), and so does negation
(`Orientation.map_linearEquiv_neg_self`). Tau Ceti proves the latter inline in
`TauCeti/LinearAlgebra/Orientation/Exact/Pair.lean`, from the general
`Orientation.map_linearEquiv_neg`.
-/

public section

namespace Orientation

variable {R M N : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {ι ι' : Type*}

/-- A change of the empty index type carries the positive orientation to the positive
orientation. -/
@[simp]
theorem reindex_positiveOrientation [IsEmpty ι] [IsEmpty ι'] (e : ι ≃ ι') :
    reindex R M e positiveOrientation = positiveOrientation :=
  (reindex_apply R M e (AlternatingMap.constLinearEquivOfIsEmpty (1 : R))
    (AlternatingMap.constLinearEquivOfIsEmpty.injective.ne one_ne_zero)).trans (by congr 1)

/-- For empty index types, a reindexed orientation is positive if and only if the orientation
is. -/
@[simp]
theorem reindex_eq_positiveOrientation_iff [IsEmpty ι] [IsEmpty ι'] (e : ι ≃ ι')
    (o : Orientation R M ι) :
    reindex R M e o = positiveOrientation ↔ o = positiveOrientation := by
  rw [← reindex_positiveOrientation (M := M) e, (reindex R M e).injective.eq_iff]

/-- For an empty index type, the image of an orientation under a linear equivalence is positive
if and only if the orientation is. -/
@[simp]
theorem map_eq_positiveOrientation_iff [IsEmpty ι] (f : M ≃ₗ[R] N) (o : Orientation R M ι) :
    map ι f o = positiveOrientation ↔ o = positiveOrientation := by
  rw [← map_positiveOrientation_of_isEmpty (ι := ι) f, (map ι f).injective.eq_iff]

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- On a linearly ordered field `K`, seen as a space over itself, multiplication by a negative
scalar `c` reverses every orientation indexed by `Fin 1`. -/
theorem map_smulOfNeZero_of_neg (x : Orientation K K (Fin 1)) {c : K} (hc : c < 0) :
    map (Fin 1) (LinearEquiv.smulOfNeZero K K c hc.ne) x = -x :=
  (map_eq_neg_iff_det_neg x _ (by simp)).2 (by simpa using hc)

/-- On a linearly ordered field `K`, seen as a space over itself, negation reverses every
orientation indexed by `Fin 1`. -/
theorem map_linearEquiv_neg_self (x : Orientation K K (Fin 1)) :
    map (Fin 1) (LinearEquiv.neg K) x = -x :=
  (map_eq_neg_iff_det_neg x _ (by simp)).2 (by simp)

end Field

end Orientation

end
