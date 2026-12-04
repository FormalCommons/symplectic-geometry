/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel

/-!
# Covectors vanishing on the image of a kernel under a complex structure

Let `J` be a linear endomorphism of `V` with `J ∘ J = -1`, let `n : V → W` be linear, and let
`α` be a linear map on `V` that vanishes on `J (ker n)`. Then `α w` depends on `w` only through
`n (J w)`: if `n X = n (J w)`, then `J w - X` lies in `ker n` and `w + J X = -J (J w - X)`, so
`α w = α (-J X)`.

For instance, when `n` is the normal part of a tangent vector along a submanifold, this lets a
covector that vanishes on `J` of the tangent space be read on the normal space, as in
Cieliebak–Eliashberg's proof of Lemma 8.7.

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

/-- Let `J ∘ J = -1`, and let `α` be a linear map that vanishes on `J (ker n)` for a linear map
`n`. If `n X = n (J w)`, then `α w = α (-J X)`. -/
theorem apply_eq_apply_neg_of_map_eq {J : V →ₗ[R] V} (hJ : J ∘ₗ J = -LinearMap.id)
    {n : V →ₗ[R] W} {α : V →ₗ[R] S} (hα : ∀ k, n k = 0 → α (J k) = 0) {w X : V}
    (hX : n X = n (J w)) : α w = α (-J X) := by
  have hJJ (a : V) : J (J a) = -a := by simpa using congr($hJ a)
  have hk : α (J (J w - X)) = 0 := hα _ (by rw [map_sub, hX, sub_self])
  rw [map_sub, hJJ] at hk
  rw [← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg, ← hk]
  congr 1
  abel

end LinearMap

end
