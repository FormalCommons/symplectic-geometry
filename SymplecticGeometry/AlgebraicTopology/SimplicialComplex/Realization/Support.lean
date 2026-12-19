/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

/-!
# Points of a realization with a given support

For a face `σ` of an abstract simplicial complex `K`, the points of the realization of `K` whose
barycentric coordinates have support exactly `σ` form the open simplex of `σ`, and those whose
support lies in `σ` form its closed simplex, the range of the face inclusion of `σ`. This file
shows that the closed simplex is the closure of the open one.

## Main results

* `AbstractSimplicialComplex.closure_setOf_support_eq`: the closure of the set of points with
  support `σ` is the set of points with support in `σ`.

The proof is that of `Convexity.StdSimplex.closure_setOfPred_support_eq`, in the standard
simplex, carried over to realizations: a point with support in `σ` is the endpoint of the
segment from the barycenter of `σ`, whose other points have support `σ`.
-/

public section

open Set

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- In the realization of `K`, the closure of the set of points whose barycentric coordinates
have support exactly the face `σ` is the set of points whose support lies in `σ`. -/
theorem closure_setOf_support_eq {K : AbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ K) :
    closure {y : Realization K | y.val.support = σ} = {y | y.val.support ⊆ σ} := by
  have hrange : {y : Realization K | y.val.support ⊆ σ} = range (faceInclusion K ⟨σ, hσ⟩) :=
    ext fun y => (mem_range_faceInclusion_iff K ⟨σ, hσ⟩ y).symm
  refine subset_antisymm (closure_minimal (fun y (hy : y.val.support = σ) => hy.le) ?_) ?_
  · rw [hrange]
    exact (isClosedEmbedding_faceInclusion K _).isClosed_range
  rw [hrange]
  rintro _ ⟨x, rfl⟩
  -- The segment from the barycenter `b` of `σ` to `x`.
  let b : StandardSimplex σ := ⟨faceBarycenter K ⟨σ, hσ⟩, faceBarycenter_mem K ⟨σ, hσ⟩⟩
  let γ : unitInterval → Realization K := fun t =>
    faceInclusion K ⟨σ, hσ⟩ (StandardSimplex.lineMap b x t)
  have hγ : Continuous γ :=
    (continuous_faceInclusion K _).comp (StandardSimplex.continuous_lineMap b x)
  have hmaps : MapsTo γ {t | t ≠ 1} {y : Realization K | y.val.support = σ} := by
    intro t ht
    have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun h => ht (Subtype.ext h)
    ext w
    simp only [γ, faceInclusion_val, Finsupp.mem_support_iff,
      StandardSimplex.lineMap_apply, b, faceBarycenter_apply]
    have hx0 : 0 ≤ x.val w := StandardSimplex.nonneg x w
    have ht0 : (0 : ℝ) ≤ t := t.property.1
    by_cases hw : w ∈ σ
    · have hc : (0 : ℝ) < (σ.card : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hw⟩))
      simp only [hw, ite_true, iff_true]
      nlinarith [mul_nonneg ht0 hx0, mul_pos (sub_pos.mpr ht) hc]
    · have hxw : x.val w = 0 :=
        Finsupp.notMem_support_iff.mp fun h => hw (StandardSimplex.support_subset x h)
      simp [hw, hxw]
  have h1 : γ 1 = faceInclusion K ⟨σ, hσ⟩ x := by
    simp only [γ, StandardSimplex.lineMap_one]
  rw [← h1]
  exact map_mem_closure hγ (closure_compl_singleton (1 : unitInterval) ▸ mem_univ _) hmaps

end AbstractSimplicialComplex

end
