/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.HalfBall.Disc
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.HalfBall.Segment
import TauCeti.Analysis.Convex.Topology

/-!
# The relative cone from a closed half-ball to a point above its centre

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and
`φ` a chart of `M` to the half-space `{x | 0 ≤ x₀}` of `ULift (EuclideanSpace ℝ (Fin (n + 1)))`,
centred at a point `p` with `φ p` on the hyperplane `x₀ = 0`, in the form that
`SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens` gives it. For `s < r`, the
closed half-ball `B = φ⁻¹ (closedBall (φ p) s)` and the point `q` that `φ` reads as
`φ p + t e`, `e` the first unit vector and `0 < t ≤ s / 2`, this file shows that the restriction
of the K-sheaf `relativeConeHomologyZeroKSheaf S hN` from `B` to `{q}` is an isomorphism.

It factors through the vertical segment `σ` from `p` to `q`: the restriction from `B` to `σ` is
`SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_halfBall_segment`, and the one from
`σ` to `{q}` is `SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_symm_image_segment`.

## Main results

* `SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_halfBall_point`: the restriction
  of `relativeConeHomologyZeroKSheaf S hN` from the closed half-ball `B` to the point `q` is an
  isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4).
-/

public section

open CategoryTheory Opposite Set Metric TopologicalSpace TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ)

/-- **The relative cone from a closed half-ball to a point above its centre.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset, and `φ` a chart of `M` to
the half-space `{x | 0 ≤ x₀}` of `ULift (EuclideanSpace ℝ (Fin (n + 1)))` with `p` in its source,
`φ p` on the hyperplane `x₀ = 0`, the closed ball of radius `r` about `φ p` in its target, a point
of its source interior to `M` exactly when `φ` reads it with `x₀ > 0`, and the half-ball
`φ.chartBall p r` inside `M° ∪ int N`, as
`SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens` gives it. Let `s < r`,
`e` the first unit vector, `0 < t ≤ s / 2`, and `q` the point with `φ q = φ p + t e`. If `B` is
the closed half-ball `φ⁻¹ (closedBall (φ p) s)` and `L = {q}`, then the restriction of
`relativeConeHomologyZeroKSheaf S hN` from `B` to `L` is an isomorphism. -/
theorem isIso_relativeConeHomologyZeroKSheaf_map_halfBall_point
    (hN : IsTameBoundarySubset n N) {p : M}
    (φ : OpenPartialHomeomorph M {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) |
      0 ≤ euclideanHalfSpaceFunctional (n + 1) x}) {r : ℝ}
    (hp : p ∈ φ.source) (hp0 : euclideanHalfSpaceFunctional (n + 1) (φ p) = 0)
    (hr : closedBall (φ p) r ⊆ φ.target)
    (hint : ∀ y ∈ φ.source,
      y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < euclideanHalfSpaceFunctional (n + 1) (φ y))
    (hW : φ.chartBall p r ⊆ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    {s : ℝ} (hsr : s < r) {t : ℝ} (ht : 0 < t) (hts : t ≤ s / 2) {q : M} (hq : q ∈ φ.source)
    (hφq : (φ q : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) =
      φ p + t • ULift.up (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))
    {B L : Compacts M} (hLB : L ≤ B) (hB : (B : Set M) = φ.symm '' closedBall (φ p) s)
    (hL : (L : Set M) = {q}) :
    IsIso ((relativeConeHomologyZeroKSheaf S hN).obj.map (homOfLE hLB).op) := by
  set e : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) :=
    ULift.up (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
  have hFe : euclideanHalfSpaceFunctional (n + 1) e = 1 := by simp [e]
  have he : ‖e‖ = 1 := by simp [e]
  have hf : euclideanHalfSpaceFunctional (n + 1) ≠ 0 := fun h ↦ by rw [h] at hFe; simp at hFe
  -- the segment from `φ p` to `φ p + t e` lies in the closed ball of radius `s`
  set I := segment ℝ (φ p : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) (φ p + t • e)
  have hIs : I ⊆ closedBall (φ p : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) s :=
    (segment_subset_closedBall_left _ _).trans (closedBall_subset_closedBall (by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, he, mul_one,
        Real.norm_of_nonneg ht.le]
      linarith))
  have hIT : Subtype.val ⁻¹' I ⊆ φ.target := fun x hx ↦
    hr (closedBall_subset_closedBall hsr.le (by
      rw [mem_closedBall, Subtype.dist_eq]
      exact hIs hx))
  have hIc : IsCompact (φ.symm '' (Subtype.val ⁻¹' I)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_segment ℝ _ _)
      (by
        rw [Subtype.range_coe]
        exact (convex_halfSpace_ge (euclideanHalfSpaceFunctional (n + 1)).toLinearMap.isLinear
          0).segment_subset (φ p).property
          (StrongDual.nonneg_apply_add_smul hFe (φ p).property ht.le))).image_of_continuousOn
      (φ.continuousOn_symm.mono hIT)
  let σ : Compacts M := ⟨φ.symm '' (Subtype.val ⁻¹' I), hIc⟩
  have hσB : σ ≤ B := by
    rw [← SetLike.coe_subset_coe, Compacts.coe_mk _ hIc, hB]
    exact image_mono fun x hx ↦ by
      rw [mem_closedBall, Subtype.dist_eq]
      exact hIs hx
  have hLσ : L ≤ σ := by
    rw [← SetLike.coe_subset_coe, Compacts.coe_mk _ hIc, hL, singleton_subset_iff]
    exact ⟨φ q, by rw [mem_preimage, hφq]; exact right_mem_segment ℝ _ _, φ.left_inv hq⟩
  have h₁ := isIso_relativeConeHomologyZeroKSheaf_map_halfBall_segment S hN hf φ hp hp0 hr hint
    hW hsr (v := e) (by rw [hFe]; exact one_pos) ht.le (by rw [he, mul_one]; linarith) hB rfl hσB
  have h₂ := isIso_relativeConeHomologyZeroKSheaf_map_symm_image_segment S hN φ hp hp0 hr hint
    hW ht (by linarith) hq hφq hLσ rfl hL
  rw [← homOfLE_comp hLσ hσB, op_comp, Functor.map_comp]
  infer_instance

end SymplecticGeometry

end
