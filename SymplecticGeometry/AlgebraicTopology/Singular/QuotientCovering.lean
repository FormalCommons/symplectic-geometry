/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.GroupCohomology
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic

/-!
# Homology of the quotient of a contractible space by a group of invertible order

Let `p : E ⟶ B` be the quotient covering map of an action of a group `G` on a contractible space
`E` (`IsQuotientCoveringMap p G`), and let `k` be a commutative ring in which `Nat.card G` is a
unit. Then the singular homology `Hₙ₊₁(B; k)`
(`IsQuotientCoveringMap.subsingleton_singularHomology_succ_of_isUnit_natCard`) and the singular
cohomology `Hⁿ⁺¹(B; M)` with coefficients in any `k`-module `M`
(`IsQuotientCoveringMap.subsingleton_singularCohomology_succ_of_isUnit_natCard`) vanish.

Tau Ceti identifies these groups with the group homology `Hₙ₊₁(G, k)` and the group cohomology
`Hⁿ⁺¹(G, M)` of trivial representations
(`IsQuotientCoveringMap.singularHomologyIsoGroupHomology`,
`IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology`), which vanish in positive degree
when the order of `G` is invertible (`groupHomology.subsingleton_of_isUnit_natCard`,
`groupCohomology.subsingleton_of_isUnit_natCard`). Tau Ceti states the homology statement for
Milnor's classifying space
(`TauCeti.subsingleton_classifyingSpace_singularHomology_of_isUnit_natCard`); here the base is the
quotient of any contractible space by a covering action.

`G` need not be finite: for an infinite group `Nat.card G = 0`, and the hypothesis makes `k` the
zero ring, over which every module vanishes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Lemma 8.1.3][Pardon2016]
* [K. S. Brown, *Cohomology of Groups*][Brown1982], Chapter III, Section 10.
-/

public section

open CategoryTheory TauCeti

universe u

namespace IsQuotientCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) [ContractibleSpace E] (k : Type u) [CommRing k]
include hG

/-- **The quotient of a contractible space by a group of invertible order has no positive-degree
homology**: if `p : E ⟶ B` is the quotient covering map of an action of a group `G` on a
contractible space `E`, and `Nat.card G` is a unit of `k`, then `Hₙ₊₁(B; k) = 0`. -/
theorem subsingleton_singularHomology_succ_of_isUnit_natCard
    (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    Subsingleton (((singularChains k).obj B).homology (n + 1)) := by
  cases finite_or_infinite G
  · have := groupHomology.subsingleton_of_isUnit_natCard (Rep.trivial k G k) h n
    exact (hG.singularHomologyIsoGroupHomology k (n + 1)).toLinearEquiv.toEquiv.subsingleton
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isUnit_zero_iff] at h
    have := subsingleton_of_zero_eq_one h
    exact Module.subsingleton k _

/-- **The quotient of a contractible space by a group of invertible order has no positive-degree
cohomology**: if `p : E ⟶ B` is the quotient covering map of an action of a group `G` on a
contractible space `E`, and `Nat.card G` is a unit of `k`, then `Hⁿ⁺¹(B; M) = 0` for every
`k`-module `M`. -/
theorem subsingleton_singularCohomology_succ_of_isUnit_natCard
    (M : Type u) [AddCommGroup M] [Module k M] (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    Subsingleton (B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) (n + 1)) :=
  have := groupCohomology.subsingleton_of_isUnit_natCard (Rep.trivial k G M) h n
  (hG.singularCohomologyIsoGroupCohomology k M (n + 1)).toLinearEquiv.toEquiv.subsingleton

end IsQuotientCoveringMap

end
