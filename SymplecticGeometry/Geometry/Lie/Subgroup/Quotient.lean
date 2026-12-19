/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient

/-!
# The dimension of the homogeneous space of a closed subgroup

Let `G` be a real Lie group modelled on a finite-dimensional space `E`, and `K` a subgroup of `G`.
Tau Ceti's model space `Subgroup.QuotientModelSpace I K` of the homogeneous space `G ⧸ K` is
`EuclideanSpace ℝ (Fin d)`, where `d = dim E - dim 𝔨` and `𝔨` is the Lie algebra of `K`
(`TauCeti.Lie.lieSubalgebraOfSubgroup`). This file names that number, `Subgroup.quotientDim I K`,
with exactly the body that Tau Ceti's model space unfolds to, so that
`EuclideanSpace ℝ (Fin (Subgroup.quotientDim I K))` is Tau Ceti's model space by definition.

Once elaborated for a concrete group, the dimension `d` contains the construction of both Lie
algebras, and stating results with Tau Ceti's model space makes their types very large. Files
about a concrete homogeneous space therefore give it a short name of their own, an exposed
abbreviation of `Subgroup.quotientDim` equal to it by `rfl`, and state their results with that
name.

## Main definitions and results

* `Subgroup.quotientDim`: the dimension `dim G - dim K` of `G ⧸ K`.
* `Subgroup.quotientDim_add_finrank_lieSubalgebraOfSubgroup`: for a closed subgroup, it adds up
  with the dimension of the Lie algebra of `K` to that of `E`; this is Tau Ceti's
  `Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup`, with the dimension
  written as `Subgroup.quotientDim`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer, 2013, Theorem 21.17.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace Subgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (K : Subgroup G)

/-- The dimension `dim G - dim K` of the homogeneous space `G ⧸ K`: the dimension of the model
space `E` of the Lie group `G`, minus that of the Lie algebra of `K`. Tau Ceti's model space
`Subgroup.QuotientModelSpace I K` of `G ⧸ K` unfolds to
`EuclideanSpace ℝ (Fin (Subgroup.quotientDim I K))`. -/
-- Exposed, so that other files can identify Tau Ceti's model space with this one by unfolding.
@[expose] def quotientDim : ℕ :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  finrank ℝ E - finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule

theorem quotientDim_def :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    quotientDim I K =
      finrank ℝ E - finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  (rfl)

variable {K} in
/-- For a closed subgroup `K`, the dimensions of `G ⧸ K` and of the Lie algebra of `K` add up to
the dimension of the model space of `G`. -/
theorem quotientDim_add_finrank_lieSubalgebraOfSubgroup [I.Boundaryless]
    (hK : IsClosed (K : Set G)) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    quotientDim I K + finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule =
      finrank ℝ E := by
  have h := finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I K hK
  rw [quotientDim_def]
  rwa [finrank_euclideanSpace_fin] at h

end Subgroup

end
