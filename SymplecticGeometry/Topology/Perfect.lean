/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Constructions

/-!
# Perfect spaces: finite sets and disjoint unions

In a T1 space without isolated points, the complement of a finite set is dense
(`Set.Finite.dense_compl`), a special case of Mathlib's `Dense.sdiff_finite`. Hence such a space,
if nonempty, is infinite (`PerfectSpace.infinite`).

A disjoint union `Σ i, X i` of spaces without isolated points has no isolated points
(`Sigma.perfectSpace`): each summand is embedded in it as an open set, so a punctured
neighbourhood filter of a point of the union is the image of the punctured neighbourhood filter
of that point in its summand.
-/

public section

open Topology

/-- In a T1 space without isolated points, the complement of a finite set is dense. -/
theorem Set.Finite.dense_compl {X : Type*} [TopologicalSpace X] [T1Space X] [PerfectSpace X]
    {s : Set X} (hs : s.Finite) : Dense sᶜ := by
  simpa only [Set.compl_eq_univ_sdiff] using dense_univ.sdiff_finite hs

/-- A nonempty T1 space without isolated points is infinite: in a finite one, the complement of
the whole space would be dense. -/
theorem PerfectSpace.infinite {X : Type*} [TopologicalSpace X] [T1Space X] [PerfectSpace X]
    [Nonempty X] : Infinite X :=
  not_finite_iff_infinite.mp fun _ ↦ by
    simpa using (Set.toFinite (Set.univ : Set X)).dense_compl.nonempty

/-- A disjoint union of perfect spaces is a perfect space. -/
instance Sigma.perfectSpace {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, PerfectSpace (X i)] : PerfectSpace (Σ i, X i) := by
  refine perfectSpace_iff_forall_not_isolated.2 fun ⟨i, y⟩ ↦ ?_
  refine ((PerfectSpace.not_isolated y).map (Sigma.mk i)).mono ?_
  rw [IsEmbedding.sigmaMk.isInducing.map_nhdsWithin_eq]
  exact nhdsWithin_mono _ (by simp)

end
