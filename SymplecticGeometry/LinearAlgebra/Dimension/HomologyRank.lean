/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero

/-!
# The rank of the homology of a square-zero endomorphism

For a module `F` over a ring `R` and an endomorphism `d` of `F` with `d ∘ₗ d = 0`, the homology
`ker d ⧸ im d` (Tau Ceti's `LinearMap.homology`) is a quotient of a submodule of `F`, so its rank
is at most that of `F`.

## Main results

* `LinearMap.rank_homology_le`: the rank of the homology of `d` is at most that of `F`, over any
  ring.
* `LinearMap.finrank_homology_le`: the same for `Module.finrank`, when `F` is finitely generated
  over a ring with the strong rank condition.

The argument is that of Tau Ceti's `CategoryTheory.ShortComplex.finrank_homology_le_finrank_X₂`,
stated for the concrete homology of a square-zero endomorphism rather than for a short complex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemmas 10.8.1 and 10.8.2
-/

public section

namespace LinearMap

variable {R F : Type*} [Ring R] [AddCommGroup F] [Module R F]

/-- The homology `ker d ⧸ im d` of a square-zero endomorphism `d` of `F` has rank at most that
of `F`.

This generalizes Pardon's Lemma 10.8.1 [Pardon2016], which asks for a commutative ring, `F`
free and the homology free: here the ring, `F` and the homology are arbitrary. -/
theorem rank_homology_le (d : F →ₗ[R] F) (hd : d ∘ₗ d = 0) :
    Module.rank R (d.homology hd) ≤ Module.rank R F :=
  (rank_quotient_le _).trans (Submodule.rank_le _)

/-- Over a ring with the strong rank condition, for instance a nontrivial commutative ring, the
homology `ker d ⧸ im d` of a square-zero endomorphism `d` of a finitely generated module `F` has
`Module.finrank` at most that of `F`.

This is Pardon's Lemma 10.8.1 [Pardon2016] for `F` finitely generated, with weaker hypotheses
than that lemma: `F` need not be free and the homology need not be free; Pardon's lemma allows
`F` free of infinite rank, which `LinearMap.rank_homology_le` covers. Pardon's Lemma 10.8.2, that
an injective linear map between free modules bounds the rank of its source by that of its target,
is Mathlib's `le_of_fin_injective` for maps `R^a → R^b` (the first statement of the milestone
below), and `LinearMap.lift_rank_le_of_injective` with `rank_finsupp_self` for index sets of any
cardinality.

Milestone: *Rank of the homology of a free module with a differential* (`V8GAY`, `T3M1K@1`),
the second statement. -/
theorem finrank_homology_le [StrongRankCondition R] [Module.Finite R F] (d : F →ₗ[R] F)
    (hd : d ∘ₗ d = 0) : Module.finrank R (d.homology hd) ≤ Module.finrank R F :=
  Cardinal.toNat_le_toNat (d.rank_homology_le hd) (Module.rank_lt_aleph0 R F)

end LinearMap

end
