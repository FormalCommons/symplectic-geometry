/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Category.TopPair

/-!
# The steps of a filtration indexed by `ℤ`

For an increasing family `X : ℤ → Set Y` of subsets of a space, the step of the filtration in
degree `m` is the pair `(X m, X (m - 1))`. In degree `n + 1`, for `n : ℕ`, this pair is
`(X (n + 1), X n)`, which is how it appears as the outer pair of the triple
`(X (n + 1), X n, X (n - 1))`: the target of the triple's connecting map in cohomology, and its
source in homology. The equality of the two pairs (`TauCeti.filteredSpace_ofInclusion_succ`) is
shared by the chain complex `TauCeti.filteredSpaceChainComplex` and the cochain complex
`TauCeti.filteredSpaceCochainComplex` of the filtration, whose differentials are these
connecting maps. It is an instance of Tau Ceti's `TopPair.ofInclusion_congr`.
-/

public section

universe w

namespace TauCeti

variable {Y : TopCat.{w}} {X : ℤ → Set Y} (hX : Monotone X)

/-- The pair `(X (n + 1), X n)` of consecutive stages of a filtration indexed by `ℤ` is the step
`(X (n + 1), X ((n + 1) - 1))` of the filtration in degree `n + 1`. -/
lemma filteredSpace_ofInclusion_succ (n : ℕ) :
    TopPair.ofInclusion (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ))) =
      TopPair.ofInclusion (hX (by lia : ((n + 1 : ℕ) : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ))) :=
  TopPair.ofInclusion_congr _ _ (congrArg X (by lia)) rfl

end TauCeti

end
