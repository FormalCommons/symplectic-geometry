/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Faces of the standard simplex

The points of Mathlib's standard simplex `Convexity.StdSimplex R ι` whose weights are supported
in a set `s` form a closed set, the closed face spanned by `s`. For a finite set `V`, the points
of `Convexity.StdSimplex ℝ ι` whose support is exactly `V`, the open face of `V`, are dense in the
closed face of `V`: when `V` is nonempty, the segment from a point of the closed face to the
barycenter of `V` lies in the open face except at its starting point, and when `V` is empty both
faces are empty.

## Main results

* `Convexity.StdSimplex.support_weights_subBarycenter`: the barycenter of `S` has support `S`.
* `Convexity.StdSimplex.isClosed_setOfPred_support_subset`: closed faces are closed.
* `Convexity.StdSimplex.closure_setOfPred_support_eq`: the closure of the open face of `V` is the
  closed face of `V`.
* `Convexity.StdSimplex.support_weights_subset_singleton_zero_iff` and its companions: the faces
  of the standard `1`-simplex in terms of its two weights.
-/

public section

open Set

namespace Convexity.StdSimplex

variable {ι : Type*}

/-- The barycenter of a nonempty finite set `S` has weights with support exactly `S`. -/
@[simp]
theorem support_weights_subBarycenter {K M : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (S : Finset M) (hS : S.Nonempty) :
    (subBarycenter (K := K) S hS).weights.support = S := by
  classical
  ext i
  by_cases hi : i ∈ S <;> simp [weights_subBarycenter, Finsupp.single_apply, hi, hS.ne_empty]

/-- The points of the standard simplex whose weights are supported in `s` form a closed set. -/
theorem isClosed_setOfPred_support_subset {R : Type*} [PartialOrder R] [Ring R] [TopologicalSpace R]
    [IsStrictOrderedRing R] [IsTopologicalRing R] [T1Space R] (s : Set ι) :
    IsClosed {x : StdSimplex R ι | ↑x.weights.support ⊆ s} := by
  simp only [Finsupp.support_subset_iff, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_weights_apply R i)

/-- The closure of the set of points of the standard simplex whose weights have support exactly
`V`, a finite set, is the set of points whose weights are supported in `V`. -/
theorem closure_setOfPred_support_eq (V : Finset ι) :
    closure {x : StdSimplex ℝ ι | x.weights.support = V} =
      {x : StdSimplex ℝ ι | x.weights.support ⊆ V} := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · -- Both sides are empty, since the weights of a point have nonempty support.
    simp [Finset.subset_empty, fun x : StdSimplex ℝ ι => x.support_weights_nonempty.ne_empty]
  refine subset_antisymm ?_ ?_
  · refine closure_minimal (fun _ hx => le_of_eq hx) ?_
    exact_mod_cast isClosed_setOfPred_support_subset (V : Set ι)
  intro x (hx : x.weights.support ⊆ V)
  classical
  -- The segment from `x` to the barycenter `b` of `V`.
  set b : StdSimplex ℝ ι := subBarycenter V hV
  let γ : unitInterval → StdSimplex ℝ ι := fun t => convexCombPair (R := ℝ)
    (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x b
  have hγ : Continuous γ := continuous_convexCombPair x b
  have hb : ∀ i, b.weights i ≠ 0 ↔ i ∈ V := fun i => by
    rw [← Finsupp.mem_support_iff]
    exact Finset.ext_iff.mp (support_weights_subBarycenter V hV) i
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

/-! ### The standard `1`-simplex

The faces of `Convexity.StdSimplex R (Fin 2)` in terms of its two weights. Nothing here uses a
topology on `R`. -/

section FinTwo

variable {R : Type*} [PartialOrder R] [Semiring R]

/-- A point of the standard `1`-simplex has its weights supported in `{0}` exactly when its
weight at `1` vanishes. -/
theorem support_weights_subset_singleton_zero_iff
    (t : StdSimplex R (Fin 2)) : t.weights.support ⊆ {0} ↔ t.weights 1 = 0 := by
  simp only [Finset.subset_iff, Finsupp.mem_support_iff, Finset.mem_singleton, Fin.forall_fin_two]
  simp

/-- A point of the standard `1`-simplex has its weights supported in `{1}` exactly when its
weight at `0` vanishes. -/
theorem support_weights_subset_singleton_one_iff
    (t : StdSimplex R (Fin 2)) : t.weights.support ⊆ {1} ↔ t.weights 0 = 0 := by
  simp only [Finset.subset_iff, Finsupp.mem_support_iff, Finset.mem_singleton, Fin.forall_fin_two]
  simp

/-- A point of the standard `1`-simplex has all its weights nonzero exactly when its weights at
`0` and at `1` are nonzero. -/
theorem support_weights_eq_univ_iff
    (t : StdSimplex R (Fin 2)) :
    t.weights.support = Finset.univ ↔ t.weights 0 ≠ 0 ∧ t.weights 1 ≠ 0 := by
  simp [Finset.eq_univ_iff_forall, Fin.forall_fin_two]

variable [Nontrivial R]

/-- The two weights of a point of the standard `1`-simplex do not both vanish. -/
theorem weights_zero_ne_zero_or_weights_one_ne_zero
    (t : StdSimplex R (Fin 2)) : t.weights 0 ≠ 0 ∨ t.weights 1 ≠ 0 := by
  obtain ⟨i, hi⟩ := t.support_weights_nonempty
  exact (Fin.forall_fin_two (p := fun i => t.weights i ≠ 0 → _)).mpr ⟨Or.inl, Or.inr⟩ i
    (Finsupp.mem_support_iff.mp hi)

/-- A point of the standard `1`-simplex has its weights supported exactly in `{0}` if and only
if its weight at `1` vanishes. -/
theorem support_weights_eq_singleton_zero_iff
    (t : StdSimplex R (Fin 2)) : t.weights.support = {0} ↔ t.weights 1 = 0 :=
  t.support_weights_nonempty.subset_singleton_iff.symm.trans
    t.support_weights_subset_singleton_zero_iff

/-- A point of the standard `1`-simplex has its weights supported exactly in `{1}` if and only
if its weight at `0` vanishes. -/
theorem support_weights_eq_singleton_one_iff
    (t : StdSimplex R (Fin 2)) : t.weights.support = {1} ↔ t.weights 0 = 0 :=
  t.support_weights_nonempty.subset_singleton_iff.symm.trans
    t.support_weights_subset_singleton_one_iff

end FinTwo

end Convexity.StdSimplex
