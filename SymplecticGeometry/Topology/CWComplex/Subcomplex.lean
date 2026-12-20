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
the identity of `C` is a cellular map from the first structure to the second. Conversely each
skeleton relative to `E` is `E` together with the skeleton of the same index relative to `D`, so a
cellular map that carries a subcomplex into a subcomplex is cellular for the structures relative
to them.

## Main results

* `Topology.RelCWComplex.Subcomplex.skeletonLT_subset_skeletonLT_relCWComplex`: the skeleta
  relative to `D` lie in those relative to `E`.
* `Topology.RelCWComplex.Subcomplex.isCellular_id_relCWComplex`: the identity of `C` is cellular
  from `(C, D)` to `(C, E)`.
* `Topology.RelCWComplex.Subcomplex.coe_skeletonLT_relCWComplex`: the skeleta relative to `E`
  are the unions of `E` with those relative to `D`.
* `Topology.RelCWComplex.Subcomplex.isCellular_relCWComplex`: a cellular map that carries `E`
  into a subcomplex `E'` of the target is cellular for the structures relative to `E` and `E'`.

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

/-- Each skeleton of `C` relative to a subcomplex `E` is the union of `E` with the skeleton of the
same index of `C` relative to `D`. -/
theorem coe_skeletonLT_relCWComplex (n : ℕ∞) :
    (@skeletonLT X _ _ C E E.relCWComplex n : Set X) = (E : Set X) ∪ skeletonLT C n := by
  refine subset_antisymm (fun x hx ↦ ?_) (Set.union_subset (fun x hx ↦ ?_)
    (skeletonLT_subset_skeletonLT_relCWComplex E n))
  · rw [SetLike.mem_coe, @mem_skeletonLT_iff X _ C E _ E.relCWComplex] at hx
    obtain hxE | ⟨m, hm, j, hxj⟩ := hx
    · exact Or.inl hxE
    · rw [openCell_relCWComplex] at hxj
      exact Or.inr (mem_skeletonLT_iff.2 (Or.inr ⟨m, hm, _, hxj⟩))
  · rw [SetLike.mem_coe, @mem_skeletonLT_iff X _ C E _ E.relCWComplex]
    exact Or.inl hx

/-- A cellular map `f` from `C` to a relative CW complex `C'` that carries a subcomplex `E` of `C`
into a subcomplex `E'` of `C'` is cellular from the CW structure on `C` relative to `E` to the CW
structure on `C'` relative to `E'`. -/
theorem isCellular_relCWComplex {Y : Type w} [TopologicalSpace Y] [T2Space Y] {C' D' : Set Y}
    [RelCWComplex C' D'] (E' : Subcomplex C') {f : TopCat.of C ⟶ TopCat.of C'}
    (hf : IsCellular C C' f) (hE : ∀ x : C, x.val ∈ E → (f x).val ∈ E') :
    @IsCellular X Y _ _ _ _ E E' C E.relCWComplex C' E'.relCWComplex f := by
  intro n x hx
  have hx' : x.val ∈ (E : Set X) ∪ skeletonLT C n :=
    (coe_skeletonLT_relCWComplex E n).subset hx
  rw [Set.mem_ofPred_eq, ← SetLike.mem_coe, coe_skeletonLT_relCWComplex]
  obtain hxE | hx' := hx'
  · exact Or.inl (hE x hxE)
  · exact Or.inr (hf n hx')

end Topology.RelCWComplex.Subcomplex

end
