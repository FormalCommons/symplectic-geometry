/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Abel

/-!
# A covector that vanishes on the image of a kernel under a complex structure

Let `J` be a linear endomorphism of `V` with `J² = -1`, `n : V → W` a linear map, and `α` a linear
map on `V` that vanishes on `J (ker n)`. Then `α w` only depends on `n (J w)`: if `n X = n (J w)`,
then `J w - X` lies in `ker n` and `w + J X = -J (J w - X)`, so `α w = α (-J X)`.

Applied to the normal map `n` of a totally real immersion, whose kernel is the tangent space of
the image, this writes the defect covector of Cieliebak–Eliashberg's proof of Lemma 8.7 as a
covector on the normal space.

## Main results

* `LinearMap.apply_eq_apply_neg_of_map_eq`: the statement above.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Lemma 8.7.
-/

public section

namespace LinearMap

variable {R V W S : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup S] [Module R S]

/-- Let `J` be an endomorphism with `J² = -1`, and `α` a linear map that vanishes on `J (ker n)`
for a linear map `n`. If `n X = n (J w)`, then `α w = α (-J X)`. -/
theorem apply_eq_apply_neg_of_map_eq {J : V →ₗ[R] V} (hJ : ∀ a, J (J a) = -a) {n : V →ₗ[R] W}
    {α : V →ₗ[R] S} (hα : ∀ k, n k = 0 → α (J k) = 0) {w X : V} (hX : n X = n (J w)) :
    α w = α (-J X) := by
  have hk : α (J (J w - X)) = 0 := hα _ (by rw [map_sub, hX, sub_self])
  rw [map_sub, hJ] at hk
  rw [← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg, ← hk]
  congr 1
  abel

end LinearMap

end
