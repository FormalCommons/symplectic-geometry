/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import Mathlib.Analysis.Normed.Module.Convex
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Local homology along closed half-balls

Let `φ : M → H` be a chart of a Hausdorff space `M` to the closed half-space
`H = {x : E | 0 ≤ f x}` of a nonzero continuous linear functional `f` on a real normed space `E`.
For a compact set `K` in the target of `φ` that is star-convex in `E` about a point of the
hyperplane `f = 0`, the local homology `Hₖ(M, M ∖ φ.symm '' K)` vanishes in every degree: by
excision it is `Hₖ(H, H ∖ K)` (`OpenPartialHomeomorph.isZero_localHomology_symm_image_iff`), which
Tau Ceti's `TauCeti.isZero_localHomology_halfSpace_of_starConvex` computes. Closed balls of `H`
about a point of the hyperplane, the closed half-balls, are such sets when `E` is finite
dimensional.

This is the boundary case of the proof of Tau Ceti's
`TauCeti.isZero_localHomology_symm_image_halfSpace`, which only needs vanishing above the
dimension and so also allows convex sets off the boundary.

## Main results

* `SymplecticGeometry.isZero_localHomology_symm_image_halfSpace_of_starConvex`: the local
  homology of `M` along the preimage of a compact set star-convex about a boundary point vanishes.
* `SymplecticGeometry.isZero_localHomology_symm_image_closedBall_halfSpace`: the same for a closed
  half-ball.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3: local homology, computed by
  excision in a neighbourhood.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set TauCeti

universe w v u

namespace SymplecticGeometry

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : StrongDual ℝ E}
  {M : Type w} [TopologicalSpace M] [T2Space M] (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x})

/-- **Local homology along a boundary piece of a half-space chart vanishes.** Let
`φ : M → {x | 0 ≤ f x}` be a chart of a Hausdorff space, with `f ≠ 0`, and let `K` be a compact
set in its target that is star-convex in `E` about a point `p ∈ K` of the hyperplane `f = 0`.
Then `Hₖ(M, M ∖ φ.symm '' K)` vanishes in every degree `k`. -/
theorem isZero_localHomology_symm_image_halfSpace_of_starConvex (hf : f ≠ 0)
    {K : Set {x : E | 0 ≤ f x}} (hKc : IsCompact K) (hKφ : K ⊆ φ.target) {p : E}
    (hK : StarConvex ℝ p (Subtype.val '' K)) (hp : p ∈ Subtype.val '' K) (hfp : f p = 0)
    (k : ℕ) : IsZero (localHomology R (φ.symm '' K) k) :=
  (φ.isZero_localHomology_symm_image_iff R hKc hKφ k).2
    (TauCeti.isZero_localHomology_halfSpace_of_starConvex R hf hK hp hfp
      (hKc.image continuous_subtypeVal).isBounded k)

/-- **Local homology along a closed half-ball vanishes.** Let `φ : M → {x | 0 ≤ f x}` be a chart
of a Hausdorff space, with `f ≠ 0` and `E` finite dimensional, and let `c` be a point of the
half-space on the hyperplane `f = 0`. For `r ≥ 0` with `closedBall c r` in the target of `φ`,
`Hₖ(M, M ∖ φ.symm '' closedBall c r)` vanishes in every degree `k`. -/
theorem isZero_localHomology_symm_image_closedBall_halfSpace [FiniteDimensional ℝ E]
    (hf : f ≠ 0) {c : {x : E | 0 ≤ f x}} (hc : f c = 0) {r : ℝ} (hr : 0 ≤ r)
    (hcφ : closedBall c r ⊆ φ.target) (k : ℕ) :
    IsZero (localHomology R (φ.symm '' closedBall c r) k) := by
  have hH : IsClosed {x : E | 0 ≤ f x} := isClosed_le continuous_const f.continuous
  refine isZero_localHomology_symm_image_halfSpace_of_starConvex R φ hf ?_ hcφ ?_
    ⟨c, mem_closedBall_self hr, rfl⟩ hc k
  · rw [← Subtype.preimage_closedBall]
    exact hH.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  · rw [Subtype.image_closedBall]
    exact ((convex_closedBall _ _).inter (convex_halfSpace_ge f.toLinearMap.isLinear 0)).starConvex
      ⟨mem_closedBall_self hr, c.property⟩

end SymplecticGeometry

end
