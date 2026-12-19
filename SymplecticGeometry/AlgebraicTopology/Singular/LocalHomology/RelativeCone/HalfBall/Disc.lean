/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.HalfBall
import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The relative cone from a closed half-ball to a star-convex set over its centre

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and
`relativeConeHomologyZeroKSheaf S hN` the K-sheaf of the cohomology in degree `0` of the relative
cone of `N ⊆ M`. Take a chart `φ` of `M` to a half-space `{x | 0 ≤ f x}` of a finite-dimensional
space, centred at a point `p` with `φ p` on the hyperplane `f = 0`, whose half-ball of radius `r`
lies in `M° ∪ int N`, as `SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens`
gives. This file shows that the K-sheaf does not change from the closed half-ball
`B = φ.symm '' closedBall (φ p) s`, `s < r`, to a compact set `σ ⊆ B` that `φ` reads as a set
star-convex about `φ p` and meeting the hyperplane only at `φ p`, such as the segment above
`φ p` in a direction pointing into the half-space.

The local homology of `M` vanishes along `B` and along `σ`
(`SymplecticGeometry.isZero_localHomology_symm_image_closedBall_halfSpace`,
`SymplecticGeometry.isZero_localHomology_symm_image_halfSpace_of_starConvex`), so the connecting
morphism `SymplecticGeometry.relativeConeHomologyZeroδ` identifies the two values of the K-sheaf
with `H_n(N, N ∖ (N ∩ B))` and `H_n(N, N ∖ (N ∩ σ))`
(`SymplecticGeometry.isIso_relativeConeHomologyZeroδ_app`). Here `N ∩ σ = {p}`, and `N ∩ B` is a
closed ball in the chart of `N` to `ker f` that `φ` restricts to, so the restriction between them
is an isomorphism
(`SymplecticGeometry.isIso_localHomologyRestriction_subtype_symm_image_closedBall_halfSpace`).

## Main results

* `SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_halfBall`: the restriction of
  `relativeConeHomologyZeroKSheaf S hN` from `B` to `σ` is an isomorphism.
* `SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_halfBall_segment`: its case where
  `σ` is read by `φ` as the segment from `φ p` to `φ p + t • v`, for `f v > 0` and
  `t * ‖v‖ ≤ s`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Metric TopologicalSpace TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {M : Type w} [TopologicalSpace M] [T2Space M] {n : ℕ}
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ) {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f : StrongDual ℝ E}

/-- **The relative cone from a closed half-ball to a star-convex set over its centre.** Let `M`
be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset, and
`φ : M → {x | 0 ≤ f x}` a chart to a half-space of a finite-dimensional space, `f ≠ 0`, with
`p ∈ φ.source`, `φ p` on the hyperplane `f = 0`, `closedBall (φ p) r` in the target of `φ`, the
interior points of `M` in the source of `φ` being those that `φ` sends to `f > 0`, and the
half-ball `φ.chartBall p r` inside `M° ∪ int N`. Let `0 ≤ s < r`,
`B = φ.symm '' closedBall (φ p) s`,
and `σ = φ.symm '' K ⊆ B` for a compact set `K` in the target of `φ` that contains `φ p`, is
star-convex about it in `E`, and meets the hyperplane only at `φ p`. Then the restriction of
`relativeConeHomologyZeroKSheaf S hN` from `B` to `σ` is an isomorphism. -/
theorem isIso_relativeConeHomologyZeroKSheaf_map_halfBall (hN : IsTameBoundarySubset n N)
    (hf : f ≠ 0) (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x}) {p : M} {r : ℝ}
    (hp : p ∈ φ.source) (hp0 : f (φ p) = 0) (hpr : closedBall (φ p) r ⊆ φ.target)
    (hint : ∀ y ∈ φ.source, y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < f (φ y))
    (hW : φ.chartBall p r ⊆ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    {s : ℝ} (hs : 0 ≤ s) (hsr : s < r) {K : Set {x : E | 0 ≤ f x}} (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) (hK : StarConvex ℝ (φ p : E) (Subtype.val '' K)) (hpK : φ p ∈ K)
    (hK0 : ∀ x ∈ K, f x = 0 → x = φ p) {B σ : Compacts M}
    (hB : (B : Set M) = φ.symm '' closedBall (φ p) s) (hσ : (σ : Set M) = φ.symm '' K)
    (hσB : σ ≤ B) :
    IsIso ((relativeConeHomologyZeroKSheaf S hN).obj.map (homOfLE hσB).op) := by
  -- on the half-ball, the points of `N` are those that `φ` sends to the hyperplane
  have hbd {y : M} (hy : y ∈ φ.source) (hyN : y ∈ N) : f (φ y) = 0 := by
    refine ((φ y).property.eq_or_lt.resolve_right fun h ↦ ?_).symm
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (n + 1))).le_bot
      ⟨(hint y hy).2 h, hN.subset_boundary hyN⟩
  have hNφ : ∀ y ∈ φ.source ∩ φ ⁻¹' ball (φ p) r, y ∈ N ↔ f (φ y) = 0 := by
    refine fun y hy ↦ ⟨hbd hy.1, fun h0 ↦ ?_⟩
    refine (𝓡∂ (n + 1)).interiorUnionInteriorOpens_inter_boundary_subset N
      ⟨hW (φ.mem_chartBall.2 hy), ?_⟩
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, hint y hy.1, h0]
    exact lt_irrefl 0
  have hpN : p ∈ N := (hNφ p ⟨hp, mem_ball_self (hs.trans_lt hsr)⟩).2 hp0
  have hsφ : closedBall (φ p) s ⊆ φ.target :=
    (closedBall_subset_closedBall hsr.le).trans hpr
  -- the supports of the cone on `N`
  have hσN : relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) σ = {⟨p, hpN⟩} := by
    ext y
    rw [relativeConeSupportOf_apply, mem_preimage, Compacts.coeOrderHom_apply, hσ,
      mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hys : (y : M) ∈ φ.source := hxy ▸ φ.map_target (hKφ hx)
      have hφy : φ y = x := by rw [← hxy, φ.right_inv (hKφ hx)]
      rw [← hxy, hK0 x hx (hφy ▸ hbd hys y.property), φ.left_inv hp]
    · intro hy
      exact ⟨φ p, hpK, by rw [hy, φ.left_inv hp]⟩
  have hBN : relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) B =
      Subtype.val ⁻¹' (φ.symm '' closedBall (φ p) s) := by
    rw [relativeConeSupportOf_apply, Compacts.coeOrderHom_apply, hB]
  -- the connecting morphism of the cone is an isomorphism at `B` and at `σ`
  have hZB (k : ℕ) : IsZero (localHomology S
      ((Compacts.coeOrderHom (TopCat.of M)) (unop (op B))) k) := by
    rw [unop_op, Compacts.coeOrderHom_apply, hB]
    exact isZero_localHomology_symm_image_closedBall_halfSpace S φ hf hp0 hs hsφ k
  have hZσ (k : ℕ) : IsZero (localHomology S
      ((Compacts.coeOrderHom (TopCat.of M)) (unop (op σ))) k) := by
    rw [unop_op, Compacts.coeOrderHom_apply, hσ]
    exact isZero_localHomology_symm_image_halfSpace_of_starConvex S φ hf hKc hKφ hK
      ⟨φ p, hpK, rfl⟩ hp0 k
  have hδB := isIso_relativeConeHomologyZeroδ_app S N _ n (hZB _) (hZB _)
  have hδσ := isIso_relativeConeHomologyZeroδ_app S N _ n (hZσ _) (hZσ _)
  -- the restriction of the local homology of `N` from `N ∩ B` to `N ∩ σ = {p}`
  have hres : ∀ {T U : Set N} (h : T ⊆ U), T = {⟨p, hpN⟩} →
      U = Subtype.val ⁻¹' (φ.symm '' closedBall (φ p) s) →
      IsIso (localHomologyRestriction S h n) := by
    rintro T U h rfl rfl
    exact isIso_localHomologyRestriction_subtype_symm_image_closedBall_halfSpace S φ hf
      (q := ⟨p, hpN⟩) hp hp0 (ball_subset_closedBall.trans hpr) hNφ hs hsr n
  have hG := hres ((relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))).monotone
    hσB) hσN hBN
  rw [relativeConeHomologyZeroKSheaf_obj]
  refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hδσ ?_
    ((relativeConeHomologyZeroδ S N (Compacts.coeOrderHom (TopCat.of M)) n).naturality
      (homOfLE hσB).op)
  exact IsIso.comp_isIso' hδB hG


/-- **The relative cone from a closed half-ball to the segment above its centre.** Under the
hypotheses of `isIso_relativeConeHomologyZeroKSheaf_map_halfBall` on `N`, `φ`, `p` and `r`, let
`s < r`, `v` a vector with `f v > 0`, and `t ≥ 0` with `t * ‖v‖ ≤ s`. For
`B = φ.symm '' closedBall (φ p) s` and `σ ⊆ B` the preimage under `φ` of the segment from `φ p` to
`φ p + t • v`, the restriction of `relativeConeHomologyZeroKSheaf S hN` from `B` to `σ` is an
isomorphism. -/
theorem isIso_relativeConeHomologyZeroKSheaf_map_halfBall_segment
    (hN : IsTameBoundarySubset n N) (hf : f ≠ 0) (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x})
    {p : M} {r : ℝ} (hp : p ∈ φ.source) (hp0 : f (φ p) = 0)
    (hpr : closedBall (φ p) r ⊆ φ.target)
    (hint : ∀ y ∈ φ.source, y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < f (φ y))
    (hW : φ.chartBall p r ⊆ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    {s : ℝ} (hsr : s < r) {v : E} (hv : 0 < f v) {t : ℝ} (ht : 0 ≤ t) (hts : t * ‖v‖ ≤ s)
    {B σ : Compacts M} (hB : (B : Set M) = φ.symm '' closedBall (φ p) s)
    (hσ : (σ : Set M) = φ.symm '' (Subtype.val ⁻¹' segment ℝ (φ p : E) (φ p + t • v)))
    (hσB : σ ≤ B) :
    IsIso ((relativeConeHomologyZeroKSheaf S hN).obj.map (homOfLE hσB).op) := by
  set I := segment ℝ (φ p : E) (φ p + t • v)
  have hs : 0 ≤ s := (mul_nonneg ht (norm_nonneg v)).trans hts
  have hIc : IsCompact I := by
    rw [show I = _ from segment_eq_image' ℝ _ _]
    exact isCompact_Icc.image (by fun_prop)
  have hIs : I ⊆ closedBall (φ p : E) s := (convex_closedBall _ _).segment_subset
    (mem_closedBall_self hs) (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
      exact hts)
  have hIH : I ⊆ {x : E | 0 ≤ f x} := (convex_halfSpace_ge f.toLinearMap.isLinear 0).segment_subset
    (φ p).property (by
      rw [mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      exact add_nonneg (φ p).property (mul_nonneg ht hv.le))
  have hKφ : Subtype.val ⁻¹' I ⊆ φ.target := fun x hx ↦
    hpr (closedBall_subset_closedBall hsr.le (by
      rw [mem_closedBall, Subtype.dist_eq]
      exact hIs hx))
  refine isIso_relativeConeHomologyZeroKSheaf_map_halfBall S hN hf φ hp hp0 hpr hint hW hs hsr
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hIc
      (by rwa [Subtype.range_coe])) hKφ ?_ (left_mem_segment ℝ _ _) ?_ hB hσ hσB
  · rw [Subtype.image_preimage_coe]
    exact ((convex_halfSpace_ge f.toLinearMap.isLinear 0).inter (convex_segment _ _)).starConvex
      ⟨(φ p).property, left_mem_segment ℝ _ _⟩
  · intro x hx hx0
    obtain ⟨θ, -, hθx⟩ := (segment_eq_image' ℝ _ _).subset hx
    rw [add_sub_cancel_left] at hθx
    have h0 : θ * t = 0 := by
      have := congrArg f hθx
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp0, hx0, zero_add] at this
      exact (mul_eq_zero.1 (by rw [← mul_assoc] at this; exact this)).resolve_right hv.ne'
    ext1
    simp only at hθx
    rw [← hθx, smul_smul, h0, zero_smul, add_zero]

end SymplecticGeometry

end
