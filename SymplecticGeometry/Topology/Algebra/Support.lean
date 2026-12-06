/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Algebra.Support

/-!
# The topological support of a function restricted to a set

Complements to Mathlib's `Mathlib/Topology/Algebra/Support.lean`.

* `mulTSupport_mulIndicator_subset_of_eqOn`, `tsupport_indicator_subset_of_eqOn`: if a function
  `f` is trivial on `U` outside a closed set `K`, then the topological support of `f` restricted
  to `U` and extended by `1` (respectively `0`) lies in `K`. This is Tau Ceti's
  `IsClosed.mulTSupport_subset_iff` (respectively `IsClosed.tsupport_subset_iff`) applied to the
  restricted function.
* `mulTSupport_finset_prod_subset`, `tsupport_finset_sum_subset`: the topological support of a
  finite product (respectively sum) of functions lies in the union of their topological supports.
-/

public section

namespace SymplecticGeometry

open Set Function

variable {X α : Type*} [TopologicalSpace X] [One α]

/-- If `f` equals `1` on `U \ K` and `K` is closed, then the topological support of
`U.mulIndicator f` lies in `K`. -/
@[to_additive /-- If `f` equals `0` on `U \ K` and `K` is closed, then the topological support of
`U.indicator f` lies in `K`. -/]
theorem mulTSupport_mulIndicator_subset_of_eqOn {f : X → α} {U K : Set X} (hK : IsClosed K)
    (hf : EqOn f 1 (U \ K)) : mulTSupport (U.mulIndicator f) ⊆ K :=
  hK.mulTSupport_subset_iff.2 fun _ hx ↦ mulIndicator_apply_eq_one.2 fun hxU ↦ hf ⟨hxU, hx⟩

/-- The topological support of a finite product of functions lies in the union of their
topological supports. -/
@[to_additive /-- The topological support of a finite sum of functions lies in the union of their
topological supports. -/]
theorem mulTSupport_finset_prod_subset {ι β : Type*} [CommMonoid β] (s : Finset ι)
    (f : ι → X → β) : mulTSupport (∏ i ∈ s, f i) ⊆ ⋃ i ∈ s, mulTSupport (f i) := by
  rw [Finset.prod_fn]
  exact closure_minimal ((Finset.mulSupport_prod s f).trans
      (iUnion₂_mono fun i _ ↦ subset_mulTSupport _))
    (isClosed_biUnion_finset fun i _ ↦ isClosed_mulTSupport _)

end SymplecticGeometry

end
