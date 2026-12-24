/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Linear extensions over a realization and convex sets

The linear extension `K.linearExtension p` of vertex data `p : ι → E` sends a point of the
realization of `K` to a convex combination of the values of `p` at the vertices of its carrier.
So it takes that point into every convex set that contains those values, and a map that is affine
on the convex hull of the values at the vertices of each face commutes with it.

## Main results

* `AbstractSimplicialComplex.linearExtension_mem_of_convex`: the linear extension at a point lies
  in every convex set that contains the vertex data at the vertices of its carrier.
* `AbstractSimplicialComplex.apply_linearExtension`: a map that agrees with an affine map on the
  convex hull of the vertex data of each face takes the linear extension of the vertex data to the
  linear extension of their images.
-/

public section

namespace AbstractSimplicialComplex

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {K : AbstractSimplicialComplex ι}

/-- The linear extension of vertex data `p` at a point `x` of the realization lies in every convex
set that contains `p i` for each vertex `i` in the barycentric support of `x`. -/
theorem linearExtension_mem_of_convex {s : Set E} (hs : Convex ℝ s) (p : ι → E)
    (x : Realization K) (hp : ∀ i ∈ x.val.support, p i ∈ s) : K.linearExtension p x ∈ s := by
  rw [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  refine hs.sum_mem (fun i _ => Realization.nonneg K x i) ?_ hp
  simpa [Finsupp.sum] using Realization.sum_eq_one K x

/-- If `f` agrees with an affine map on the convex hull of `p '' σ` for each face `σ` of `K`, then
`f` takes the linear extension of `p` to the linear extension of `f ∘ p`. -/
theorem apply_linearExtension {F : Type*} [AddCommGroup F] [Module ℝ F] {p : ι → E} {f : E → F}
    (haff : ∀ σ ∈ K, ∃ g : E →ᵃ[ℝ] F, Set.EqOn f g (convexHull ℝ (p '' σ)))
    (x : Realization K) : f (K.linearExtension p x) = K.linearExtension (f ∘ p) x := by
  classical
  set S := x.val.support
  obtain ⟨g, hg⟩ := haff S (support_mem K x)
  have hw : ∑ i ∈ S, x.val i = 1 := Realization.sum_eq_one_of_support_subset K x subset_rfl
  have hp (i : ι) (hi : i ∈ S) : p i ∈ convexHull ℝ (p '' S) :=
    subset_convexHull ℝ _ (Set.mem_image_of_mem p hi)
  rw [hg (linearExtension_mem_of_convex (convex_convexHull ℝ _) p x hp), linearExtension_apply,
    linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.linearCombination_apply, Finsupp.sum,
    ← S.affineCombination_eq_linear_combination _ _ hw,
    S.map_affineCombination _ _ hw, S.affineCombination_eq_linear_combination _ _ hw]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Function.comp_apply, Function.comp_apply, hg (hp i hi)]

end AbstractSimplicialComplex

end
