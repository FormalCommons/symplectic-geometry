/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Geometry.Manifold.IsManifold.HalfBall
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.HalfSpace

/-!
# Local homology along closed half-balls

Let `φ : M → H` be a chart of a Hausdorff space `M` to the closed half-space
`H = {x : E | 0 ≤ f x}` of a nonzero continuous linear functional `f` on a real normed space `E`.
For a compact set `K` in the target of `φ` that is star-convex in `E` about a point of the
hyperplane `f = 0`, the local homology `Hₖ(M, M ∖ φ.symm '' K)` vanishes in every degree: by
excision it is `Hₖ(H, H ∖ K)` (`OpenPartialHomeomorph.isZero_localHomology_symm_image_iff`), which
Tau Ceti's `TauCeti.isZero_localHomology_halfSpace_of_starConvex` computes. Closed balls of `H`
about a point of the hyperplane, the closed half-balls, are such sets when `E` is proper, such as
a finite-dimensional space (`ContinuousLinearMap.properSpace_setOfPred_nonneg`).

This is the boundary case of the proof of Tau Ceti's
`TauCeti.isZero_localHomology_symm_image_halfSpace`, which only needs vanishing above the
dimension and so also allows convex sets off the boundary.

## Main results

* `SymplecticGeometry.isZero_localHomology_symm_image_halfSpace_of_starConvex`: the local
  homology of `M` along the preimage of a compact set star-convex about a boundary point vanishes.
* `SymplecticGeometry.isZero_localHomology_symm_image_closedBall_halfSpace`: the same for a closed
  half-ball.
* `SymplecticGeometry.isIso_localHomologyRestriction_subtype_symm_image_closedBall_halfSpace`: for
  a set `N` whose points in a half-ball about `q ∈ N` are those that `φ` sends to the hyperplane,
  the restriction `Hₖ(N, N ∖ (N ∩ B)) ⟶ Hₖ(N, N ∖ {q})` is an isomorphism for a smaller closed
  half-ball `B` about `q`: in the chart of `N` to `ker f` that `φ` restricts to, `N ∩ B` is a
  closed ball, along which Tau Ceti's `TauCeti.isIso_localHomologyRestriction_symm_image` applies.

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
of a Hausdorff space, with `f ≠ 0` and `E` proper, and let `c` be a point of the
half-space on the hyperplane `f = 0`. For `r ≥ 0` with `closedBall c r` in the target of `φ`,
`Hₖ(M, M ∖ φ.symm '' closedBall c r)` vanishes in every degree `k`. -/
theorem isZero_localHomology_symm_image_closedBall_halfSpace [ProperSpace E]
    (hf : f ≠ 0) {c : {x : E | 0 ≤ f x}} (hc : f c = 0) {r : ℝ} (hr : 0 ≤ r)
    (hcφ : closedBall c r ⊆ φ.target) (k : ℕ) :
    IsZero (localHomology R (φ.symm '' closedBall c r) k) := by
  refine isZero_localHomology_symm_image_halfSpace_of_starConvex R φ hf
    (isCompact_closedBall c r) hcφ ?_ ⟨c, mem_closedBall_self hr, rfl⟩ hc k
  rw [Subtype.image_closedBall]
  exact ((convex_closedBall _ _).inter (convex_halfSpace_ge f.toLinearMap.isLinear 0)).starConvex
    ⟨mem_closedBall_self hr, c.property⟩

/-- **Local homology of the boundary trace along a closed half-ball.** Let
`φ : M → {x | 0 ≤ f x}` be a chart of a Hausdorff space, with `f ≠ 0` and `E` finite-dimensional,
and let `N ⊆ M` and `q ∈ N` with `φ q` on the hyperplane `f = 0`, such that `ball (φ q) r` lies in
the target of `φ` and the points of `N` in the half-ball `φ.source ∩ φ ⁻¹' ball (φ q) r` are those
that `φ` sends to the hyperplane. For `0 ≤ s < r`, the restriction
`Hₖ(N, N ∖ (N ∩ B)) ⟶ Hₖ(N, N ∖ {q})`, with `B = φ.symm '' closedBall (φ q) s`, is an isomorphism
in every degree `k`: `N ∩ B` is a closed ball of `ker f` in the chart of `N` that `φ` restricts to
(`OpenPartialHomeomorph.exists_openPartialHomeomorph_ker_halfSpace`). -/
theorem isIso_localHomologyRestriction_subtype_symm_image_closedBall_halfSpace
    [FiniteDimensional ℝ E] (hf : f ≠ 0) {N : Set M} {q : N} (hq : (q : M) ∈ φ.source)
    (hq0 : f (φ q) = 0) {r : ℝ} (hqφ : ball (φ q) r ⊆ φ.target)
    (hN : ∀ y ∈ φ.source ∩ φ ⁻¹' ball (φ q) r, y ∈ N ↔ f (φ y) = 0) {s : ℝ} (hs : 0 ≤ s)
    (hsr : s < r) (k : ℕ) :
    IsIso (localHomologyRestriction R
      (singleton_subset_iff.2 ⟨φ q, mem_closedBall_self hs, φ.left_inv hq⟩ :
        {q} ⊆ Subtype.val ⁻¹' (φ.symm '' closedBall (φ q) s)) k) := by
  obtain ⟨ψ, hsrc, htgt, hψ⟩ :=
    φ.exists_openPartialHomeomorph_ker_halfSpace hf hq0 (hs.trans_lt hsr) hqφ hN
  have hqψ : q ∈ ψ.source := hsrc ▸ ⟨hq, mem_ball_self (hs.trans_lt hsr)⟩
  have hdist {y : N} (hy : y ∈ ψ.source) (z : LinearMap.ker (f : E →ₗ[ℝ] ℝ)) :
      dist (ψ y) z = dist (φ y : E) z := by
    rw [Subtype.dist_eq, hψ y hy]
  have hKt : closedBall (ψ q) s ⊆ ψ.target := fun z hz ↦ by
    rw [htgt, mem_preimage, mem_ball, dist_comm, ← hdist hqψ, dist_comm]
    exact (mem_closedBall.1 hz).trans_lt hsr
  have hK : ψ.symm '' closedBall (ψ q) s = Subtype.val ⁻¹' (φ.symm '' closedBall (φ q) s) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hy := ψ.map_target (hKt hz)
      refine ⟨φ (ψ.symm z), ?_, φ.left_inv (hsrc ▸ hy).1⟩
      rw [mem_closedBall, Subtype.dist_eq, ← hψ _ hy, ← hψ _ hqψ, ← Subtype.dist_eq,
        ψ.right_inv (hKt hz)]
      exact hz
    · rintro ⟨x, hx, hxy⟩
      have hxt : x ∈ φ.target := hqφ (closedBall_subset_ball hsr hx)
      have hy : y ∈ ψ.source := by
        rw [hsrc, mem_preimage, ← hxy]
        refine ⟨φ.map_target hxt, ?_⟩
        rw [mem_preimage, φ.right_inv hxt]
        exact closedBall_subset_ball hsr hx
      refine ⟨ψ y, ?_, ψ.left_inv hy⟩
      rw [mem_closedBall, Subtype.dist_eq, hψ _ hy, hψ _ hqψ, ← Subtype.dist_eq, ← hxy,
        φ.right_inv hxt]
      exact hx
  have key : ∀ {S T : Set N} (h : S ⊆ T), S = {q} → T = ψ.symm '' closedBall (ψ q) s →
      IsIso (localHomologyRestriction R h k) := by
    rintro S T h rfl rfl
    exact isIso_localHomologyRestriction_symm_image R ψ
      ((convex_closedBall _ _).starConvex (mem_closedBall_self hs)) (isCompact_closedBall _ _)
      hKt hqψ (mem_closedBall_self hs) k
  exact key _ rfl hK.symm

end SymplecticGeometry

end
