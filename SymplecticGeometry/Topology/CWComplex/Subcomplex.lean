/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Map
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Skeleta relative to a subcomplex

Let `(C, D)` be a relative CW complex and `E` a subcomplex of it. Tau Ceti makes `C` a CW complex
relative to `E` (`Topology.RelCWComplex.Subcomplex.relCWComplex`). This file shows that each
skeleton of `C` relative to `D` lies in the skeleton of the same index relative to `E`, so that
the identity of `C` is a cellular map from the first structure to the second.

## Main results

* `Topology.RelCWComplex.Subcomplex.skeletonLT_subset_skeletonLT_relCWComplex`: the skeleta
  relative to `D` lie in those relative to `E`.
* `Topology.RelCWComplex.Subcomplex.isCellular_id_relCWComplex`: the identity of `C` is cellular
  from `(C, D)` to `(C, E)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, cellular homology
  of a CW pair.
-/

public section

open CategoryTheory TauCeti

universe w

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  (E : Subcomplex C)

/-- Each skeleton of `C` relative to `D` lies in the skeleton of the same index of `C` relative to
a subcomplex `E`. -/
theorem skeletonLT_subset_skeletonLT_relCWComplex (n : ℕ∞) :
    (skeletonLT C n : Set X) ⊆ @skeletonLT X _ _ C E E.relCWComplex n := by
  intro x hx
  rw [SetLike.mem_coe, mem_skeletonLT_iff] at hx
  rw [SetLike.mem_coe, @mem_skeletonLT_iff X _ C E _ E.relCWComplex]
  obtain hxD | ⟨m, hm, j, hxj⟩ := hx
  · exact Or.inl (E.base_subset hxD)
  · by_cases hj : j ∈ E.I m
    · exact Or.inl (E.openCell_subset_of_mem hj hxj)
    · refine Or.inr ⟨m, hm, (E.relCWComplexCellEquiv m).symm ⟨j, hj⟩, ?_⟩
      rwa [openCell_relCWComplex, Equiv.apply_symm_apply]

/-- The identity of `C` is cellular from the CW structure relative to `D` to the CW structure
relative to a subcomplex `E`. -/
theorem isCellular_id_relCWComplex :
    @IsCellular X X _ _ _ _ D E C _ C E.relCWComplex (𝟙 (TopCat.of C)) :=
  fun n _ hx ↦ skeletonLT_subset_skeletonLT_relCWComplex E n hx

end Topology.RelCWComplex.Subcomplex

end
