/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.HalfBall.Disc
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.HalfBall.Segment
import SymplecticGeometry.Analysis.Convex.Topology
import SymplecticGeometry.Analysis.Normed.Module.Convex
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Compact

/-!
# The relative cone from a closed half-ball to a point above its centre

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and
`φ` a chart of `M` to a half-space `{x | 0 ≤ f x}` of a finite-dimensional real normed space,
centred at a point `p` with `φ p` on the hyperplane `f = 0`, in the form that
`SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens` gives it. For `s < r`, the
closed half-ball `B = φ⁻¹ (closedBall (φ p) s)` and the point `q` that `φ` reads as
`φ p + t v`, with `f v = 1`, `t > 0`, `t ‖v‖ ≤ s` and `2 t ‖v‖ < r`, this file shows that the
restriction of the K-sheaf `relativeConeHomologyZeroKSheaf S hN` from `B` to `{q}` is an
isomorphism.

It factors through the segment `σ` from `p` to `q`: the restriction from `B` to `σ` is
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
  (S : ModuleCat.{w} Λ) {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f : StrongDual ℝ E}

/-- **The relative cone from a closed half-ball to a point above its centre.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset, and
`φ : M → {x | 0 ≤ f x}` a chart to a half-space of a finite-dimensional real normed space with
`p` in its source, `φ p` on the hyperplane `f = 0`, the closed ball of radius `r` about `φ p` in
its target, a point of its source interior to `M` exactly when `φ` sends it to `f > 0`, and the
half-ball `φ.chartBall p r` inside `M° ∪ int N`, as
`SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens` gives it. Let `s < r`, `v`
a vector with `f v = 1`, `t > 0` with `t ‖v‖ ≤ s` and `2 t ‖v‖ < r`, and `q` the point with
`φ q = φ p + t v`. If `B` is the closed half-ball `φ⁻¹ (closedBall (φ p) s)` and `L = {q}`, then
the restriction of `relativeConeHomologyZeroKSheaf S hN` from `B` to `L` is an isomorphism. -/
theorem isIso_relativeConeHomologyZeroKSheaf_map_halfBall_point
    (hN : IsTameBoundarySubset n N) {p : M} (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x})
    {r : ℝ} (hp : p ∈ φ.source) (hp0 : f (φ p) = 0) (hr : closedBall (φ p) r ⊆ φ.target)
    (hint : ∀ y ∈ φ.source, y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < f (φ y))
    (hW : φ.chartBall p r ⊆ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    {s : ℝ} (hsr : s < r) {v : E} (hv : f v = 1) {t : ℝ} (ht : 0 < t) (hts : t * ‖v‖ ≤ s)
    (htr : 2 * t * ‖v‖ < r) {q : M} (hq : q ∈ φ.source) (hφq : (φ q : E) = φ p + t • v)
    {B L : Compacts M} (hLB : L ≤ B) (hB : (B : Set M) = φ.symm '' closedBall (φ p) s)
    (hL : (L : Set M) = {q}) :
    IsIso ((relativeConeHomologyZeroKSheaf S hN).obj.map (homOfLE hLB).op) := by
  have hf : f ≠ 0 := fun h ↦ by rw [h] at hv; simp at hv
  -- the segment from `φ p` to `φ p + t v` lies in the closed ball of radius `s`
  set I := segment ℝ (φ p : E) (φ p + t • v)
  have hIs : I ⊆ closedBall (φ p : E) s := segment_add_smul_subset_closedBall ht.le hts
  have hIT : Subtype.val ⁻¹' I ⊆ φ.target := fun x hx ↦
    hr (closedBall_subset_closedBall hsr.le (by
      rw [mem_closedBall, Subtype.dist_eq]
      exact hIs hx))
  have hIc : IsCompact (φ.symm '' (Subtype.val ⁻¹' I)) :=
    φ.symm.isCompact_image_of_subset_source
      ((convex_halfSpace_ge f.toLinearMap.isLinear 0).isCompact_preimage_subtypeVal_segment _
        ⟨_, StrongDual.nonneg_apply_add_smul hv (φ p).property ht.le⟩) hIT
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
    hW hsr (by rw [hv]; exact one_pos) ht.le hts hB rfl hσB
  have h₂ := isIso_relativeConeHomologyZeroKSheaf_map_symm_image_segment S hN φ hp hp0 hr hint
    hW hv ht htr hq hφq hLσ rfl hL
  rw [← homOfLE_comp hLσ hσB, op_comp, Functor.map_comp]
  infer_instance

end SymplecticGeometry

end
