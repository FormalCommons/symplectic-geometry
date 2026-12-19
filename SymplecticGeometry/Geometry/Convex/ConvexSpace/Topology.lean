/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Faces of the standard simplex

The points of Mathlib's standard simplex `Convexity.StdSimplex ℝ ι` whose weights are supported
in a set `s` form a closed set, the closed face spanned by `s`. For a nonempty finite set `V`,
the points whose support is exactly `V`, the open face of `V`, are dense in the closed face of `V`:
the segment from a point of the closed face to the barycenter of `V` lies in the open face except
at its starting point.

## Main results

* `Convexity.StdSimplex.isClosed_setOf_support_subset`: closed faces are closed.
* `Convexity.StdSimplex.closure_setOf_support_eq`: the closure of the open face of `V` is the
  closed face of `V`.
-/

public section

open Set

namespace Convexity.StdSimplex

variable {ι : Type*}

/-- The points of the standard simplex whose weights are supported in `s` form a closed set. -/
theorem isClosed_setOf_support_subset (s : Set ι) :
    IsClosed {x : StdSimplex ℝ ι | ↑x.weights.support ⊆ s} := by
  have h : {x : StdSimplex ℝ ι | ↑x.weights.support ⊆ s} =
      ⋂ i ∈ sᶜ, (fun x : StdSimplex ℝ ι => x.weights i) ⁻¹' {0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff, mem_compl_iff]
    refine ⟨fun h i hi => Finsupp.notMem_support_iff.mp fun h' => hi (h h'), fun h i hi => ?_⟩
    by_contra hs
    exact Finsupp.mem_support_iff.mp hi (h i hs)
  rw [h]
  exact isClosed_biInter fun i _ =>
    isClosed_singleton.preimage (continuous_weights_apply ℝ i)

/-- The closure of the set of points of the standard simplex whose weights have support exactly
`V`, a nonempty finite set, is the set of points whose weights are supported in `V`. -/
theorem closure_setOf_support_eq {V : Finset ι} (hV : V.Nonempty) :
    closure {x : StdSimplex ℝ ι | x.weights.support = V} =
      {x : StdSimplex ℝ ι | x.weights.support ⊆ V} := by
  refine subset_antisymm ?_ ?_
  · refine closure_minimal (fun _ hx => le_of_eq hx) ?_
    exact_mod_cast isClosed_setOf_support_subset (V : Set ι)
  intro x (hx : x.weights.support ⊆ V)
  classical
  -- The segment from `x` to the barycenter `b` of `V`.
  set b : StdSimplex ℝ ι := subBarycenter V hV
  let γ : unitInterval → StdSimplex ℝ ι := fun t => convexCombPair (R := ℝ)
    (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x b
  have hγ : Continuous γ := continuous_convexCombPair x b
  have hb : ∀ i, b.weights i ≠ 0 ↔ i ∈ V := fun i => by
    refine ⟨fun h => by_contra fun hi => h (subBarycenter_weights_apply_eq_zero V hV i hi),
      fun hi => ?_⟩
    simp [b, weights_subBarycenter, Finsupp.single_apply, hi, hV.ne_empty]
  have hmaps : MapsTo γ {t | t ≠ 0} {x : StdSimplex ℝ ι | x.weights.support = V} := by
    intro t ht
    have ht : (0 : ℝ) < t := lt_of_le_of_ne (unitInterval.nonneg t)
      fun h => ht (Subtype.ext h.symm)
    ext i
    simp only [γ, Finsupp.mem_support_iff, weights_convexCombPair, add_apply,
      smul_apply, smul_eq_mul, ← hb i]
    have hx0 : 0 ≤ x.weights i := x.weights_nonneg i
    have hb0 : 0 ≤ b.weights i := b.weights_nonneg i
    have hs : (0 : ℝ) ≤ unitInterval.symm t := unitInterval.nonneg _
    by_cases hbi : b.weights i = 0
    · have hxi : x.weights i = 0 := Finsupp.notMem_support_iff.mp fun h =>
        (hb i).mpr (hx h) hbi
      simp [hxi, hbi]
    · have : 0 < (t : ℝ) * b.weights i := mul_pos ht (lt_of_le_of_ne hb0 (Ne.symm hbi))
      simp only [ne_eq, hbi, not_false_eq_true, iff_true]
      nlinarith [mul_nonneg hs hx0]
  have h0 : γ 0 = x := by
    ext i
    simp [γ]
  rw [← h0]
  exact map_mem_closure hγ
    ((dense_compl_singleton (0 : unitInterval)).closure_eq.symm ▸ mem_univ _) hmaps

end Convexity.StdSimplex
