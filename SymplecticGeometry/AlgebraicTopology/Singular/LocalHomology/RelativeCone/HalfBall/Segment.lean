/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Chart
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The relative cone along a vertical segment of a half-ball

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and
`φ` a chart of `M` to the half-space `{x | 0 ≤ x₀}` of `ULift (EuclideanSpace ℝ (Fin (n + 1)))`,
centred at a point `p` with `φ p` on the hyperplane `x₀ = 0`, in the form that
`SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens` gives it. Let `e` be the
first unit vector, `t > 0` small, `σ` the vertical segment from `p` to `q`, read through `φ` as the
segment from `φ p` to `φ p + t e`. This file shows that the restriction of the K-sheaf
`relativeConeHomologyZeroKSheaf S hN` from `σ` to its top point `q` is an isomorphism.

The segment is the segment `IsCollar.collarSegment` of the straight collar
`(m, τ) ↦ φ⁻¹ (φ m + 2 t τ e)` of a small disc of the hyperplane about `p`
(`OpenPartialHomeomorph.isCollar_symm_image_halfSpace_add_smul`), so this is
`SymplecticGeometry.isIso_homologyMap_relativeConeKPresheafOf_map_collarSegment`.

## Main results

* `OpenPartialHomeomorph.collarSegment_halfSpace_add_smul`: the segment of the straight collar
  `(m, τ) ↦ φ⁻¹ (φ m + δ τ v)` above a point `z` is read by `φ` as the segment from `φ z` to
  `φ z + (δ / 2) v`.
* `SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_symm_image_segment`: the
  restriction of `relativeConeHomologyZeroKSheaf S hN` from the vertical segment `σ` above `p` to
  its top point is an isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4).
-/

public section

open CategoryTheory Opposite Set Metric TopologicalSpace TauCeti Topology
open scoped Manifold

universe w

/-- **The segment of a straight collar.** Let `φ : X → {x | 0 ≤ f x}` be a chart, `v` a vector
with `f v = 1`, `δ > 0` and `D` a set of `X`. The segment `IsCollar.collarSegment` above
`z ∈ D` of the map `(m, τ) ↦ φ⁻¹ (φ m + δ τ v)` is the image under `φ⁻¹` of the segment from
`φ z` to `φ z + (δ / 2) v`. -/
theorem OpenPartialHomeomorph.collarSegment_halfSpace_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} {v : E} {X : Type*} [TopologicalSpace X]
    (φ : OpenPartialHomeomorph X {x : E | 0 ≤ f x}) (hv : f v = 1) {δ : ℝ} (hδ : 0 < δ)
    {D : Set X} (z : D) :
    IsCollar.collarSegment (fun q : D × Ico (0 : ℝ) 1 ↦ φ.symm ⟨(φ q.1 : E) + (δ * q.2) • v,
        StrongDual.nonneg_apply_add_smul hv (φ q.1).property (mul_nonneg hδ.le q.2.property.1)⟩)
        z =
      φ.symm '' (Subtype.val ⁻¹' segment ℝ (φ z : E) (φ z + (δ / 2) • v)) := by
  ext y
  rw [IsCollar.mem_collarSegment_iff, segment_eq_image']
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨_, ⟨2 * τ, ⟨by linarith [τ.property.1], by linarith⟩, ?_⟩, rfl⟩
    rw [add_sub_cancel_left]
    simp only [smul_smul]
    congr 2
    ring
  · rintro ⟨x, ⟨θ, ⟨hθ0, hθ1⟩, hx⟩, rfl⟩
    refine ⟨⟨θ / 2, by positivity, by linarith⟩, by simp only; linarith, ?_⟩
    refine congrArg φ.symm (Subtype.ext ?_)
    rw [← hx, add_sub_cancel_left]
    simp only [smul_smul]
    congr 2
    ring

namespace SymplecticGeometry

variable {n : ℕ} {M : Type w} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ)

/-- In a chart `φ` of `M` to the half-space `{x | 0 ≤ x₀}` that reads the interior of `M` as
`x₀ > 0`, a point of the source of `φ` is a boundary point exactly when `φ` reads it on the
hyperplane `x₀ = 0`. -/
private lemma mem_boundary_iff_of_mem_source
    (φ : OpenPartialHomeomorph M {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) |
      0 ≤ euclideanHalfSpaceFunctional (n + 1) x})
    (hint : ∀ y ∈ φ.source,
      y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < euclideanHalfSpaceFunctional (n + 1) (φ y))
    {y : M} (hy : y ∈ φ.source) :
    y ∈ (𝓡∂ (n + 1)).boundary M ↔ euclideanHalfSpaceFunctional (n + 1) (φ y) = 0 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, hint y hy, not_lt]
  exact ⟨fun h ↦ le_antisymm h (φ y).property, fun h ↦ h.le⟩

/-- In a chart `φ` as `exists_halfBall_subset_interiorUnionInteriorOpens` gives it, the points
that `φ` reads on the hyperplane `x₀ = 0` within distance `ρ ≤ r` of `φ p` lie in `N` and form
a neighbourhood of `p` in `N`. -/
private lemma symm_image_hyperplane_inter_ball (hN : IsTameBoundarySubset n N) {p : M}
    (φ : OpenPartialHomeomorph M {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) |
      0 ≤ euclideanHalfSpaceFunctional (n + 1) x}) {r : ℝ}
    (hp : p ∈ φ.source) (hr : closedBall (φ p) r ⊆ φ.target)
    (hint : ∀ y ∈ φ.source,
      y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < euclideanHalfSpaceFunctional (n + 1) (φ y))
    (hW : φ.chartBall p r ⊆ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) {ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ρ ≤ r) :
    φ.symm '' {x | euclideanHalfSpaceFunctional (n + 1) x = 0 ∧
        (x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) ∈
          ball (φ p : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) ρ} ⊆ N ∧
      φ.symm '' {x | euclideanHalfSpaceFunctional (n + 1) x = 0 ∧
        (x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) ∈
          ball (φ p : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) ρ} ∈ 𝓝[N] p := by
  have hb (y) (hy : y ∈ φ.source) := mem_boundary_iff_of_mem_source φ hint hy
  refine ⟨?_, mem_nhdsWithin.2 ⟨φ.chartBall p ρ, φ.isOpen_chartBall _ _,
    φ.mem_chartBall_self hp hρ, ?_⟩⟩
  · rintro _ ⟨x, ⟨hx0, hxρ⟩, rfl⟩
    have hxr : dist x (φ p) < r := (mem_ball.1 hxρ).trans_le hρr
    have hxT : x ∈ φ.target := hr (mem_closedBall.2 hxr.le)
    refine ModelWithCorners.interiorUnionInteriorOpens_inter_boundary_subset N ⟨hW ?_, ?_⟩
    · refine φ.mem_chartBall.2 ⟨φ.map_target hxT, ?_⟩
      rwa [mem_ball, φ.right_inv hxT]
    · rw [hb _ (φ.map_target hxT), φ.right_inv hxT]
      exact hx0
  · rintro y ⟨hyB, hyN⟩
    rw [φ.mem_chartBall] at hyB
    exact ⟨φ y, ⟨(hb y hyB.1).1 (hN.subset_boundary hyN), hyB.2⟩, φ.left_inv hyB.1⟩

/-- **The relative cone from a vertical segment to its top point.** Let `M` be a Hausdorff
`(n + 1)`-manifold with boundary, `N` a tame boundary subset, and `φ` a chart of `M` to the
half-space `{x | 0 ≤ x₀}` of `ULift (EuclideanSpace ℝ (Fin (n + 1)))` with `p` in its source,
`φ p` on the hyperplane `x₀ = 0`, the closed ball of radius `r` about `φ p` in its target, a point
of its source interior to `M` exactly when `φ` reads it with `x₀ > 0`, and the half-ball
`φ.chartBall p r` inside `M° ∪ int N`, as
`SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens` gives it. Let `e` be the
first unit vector and `0 < 2 t < r`. If `K` is the segment `φ⁻¹ [φ p, φ p + t e]` and `L` is the
point `q` with `φ q = φ p + t e`, then the restriction of `relativeConeHomologyZeroKSheaf S hN`
from `K` to `L` is an isomorphism. -/
theorem isIso_relativeConeHomologyZeroKSheaf_map_symm_image_segment [T2Space M]
    (hN : IsTameBoundarySubset n N) {p : M}
    (φ : OpenPartialHomeomorph M {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) |
      0 ≤ euclideanHalfSpaceFunctional (n + 1) x}) {r : ℝ}
    (hp : p ∈ φ.source) (hp0 : euclideanHalfSpaceFunctional (n + 1) (φ p) = 0)
    (hr : closedBall (φ p) r ⊆ φ.target)
    (hint : ∀ y ∈ φ.source,
      y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < euclideanHalfSpaceFunctional (n + 1) (φ y))
    (hW : φ.chartBall p r ⊆ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    {t : ℝ} (ht : 0 < t) (htr : 2 * t < r) {q : M} (hq : q ∈ φ.source)
    (hφq : (φ q : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) =
      φ p + t • ULift.up (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))
    {K L : Compacts M} (hLK : L ≤ K)
    (hK : (K : Set M) = φ.symm '' (Subtype.val ⁻¹'
      segment ℝ (φ p : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))))
        (φ p + t • ULift.up (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))))
    (hL : (L : Set M) = {q}) :
    IsIso ((relativeConeHomologyZeroKSheaf S hN).obj.map (homOfLE hLK).op) := by
  set e : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) :=
    ULift.up (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
  have hFe : euclideanHalfSpaceFunctional (n + 1) e = 1 := by simp [e]
  have he : ‖e‖ = 1 := by simp [e]
  have hδ : 0 < 2 * t := by positivity
  have hρ : 0 < r - 2 * t := by linarith
  have hc := φ.isCollar_symm_image_halfSpace_add_smul hFe hδ
    (ball_subset_closedBall.trans hr) (ρ := r - 2 * t) (R := r) (by rw [he]; linarith)
  set D := φ.symm '' {x | euclideanHalfSpaceFunctional (n + 1) x = 0 ∧
    (x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) ∈
    ball (φ p : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) (r - 2 * t)}
  have hpD : p ∈ D := ⟨φ p, ⟨hp0, mem_ball_self hρ⟩, φ.left_inv hp⟩
  set z : D := ⟨p, hpD⟩
  set c := fun q : D × Ico (0 : ℝ) 1 ↦ φ.symm ⟨(φ q.1 : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))))
    + (2 * t * q.2) • e, StrongDual.nonneg_apply_add_smul hFe (φ q.1).property
      (mul_nonneg hδ.le q.2.property.1)⟩
  have hb (y) (hy : y ∈ φ.source) := mem_boundary_iff_of_mem_source φ hint hy
  obtain ⟨hDN, hDnhds⟩ := symm_image_hyperplane_inter_ball hN φ hp hr hint hW hρ
    (by linarith : r - 2 * t ≤ r)
  -- The collar above `p` at depth `τ` is `φ⁻¹ (φ p + 2 t τ e)`, with `φ p + 2 t τ e` in the target.
  have hcT (τ : Ico (0 : ℝ) 1) : ∃ x ∈ φ.target, c (z, τ) = φ.symm x ∧
      (x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) = φ p + (2 * t * τ) • e := by
    refine ⟨_, hr ?_, rfl, rfl⟩
    rw [mem_closedBall, Subtype.dist_eq]
    -- the base point of the collar is `z = p`
    change dist ((φ p : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) + (2 * t * τ) • e) (φ p) ≤ r
    rw [dist_self_add_left, norm_smul, he, mul_one, Real.norm_of_nonneg
      (mul_nonneg hδ.le τ.property.1)]
    nlinarith [τ.property.1, τ.property.2]
  have hNσ : N ∩ IsCollar.collarSegment c z ⊆ {(z : M)} := by
    rintro y ⟨hyN, hy⟩
    obtain ⟨τ, -, rfl⟩ := (IsCollar.mem_collarSegment_iff c z).1 hy
    obtain ⟨x, hxT, hcx, hx⟩ := hcT τ
    rw [hcx] at hyN ⊢
    have h0 := (hb _ (φ.map_target hxT)).1 (hN.subset_boundary hyN)
    rw [φ.right_inv hxT, hx, map_add, map_smul, hp0, hFe, smul_eq_mul, mul_one, zero_add] at h0
    have hτ0 : (τ : ℝ) = 0 := (mul_eq_zero.1 h0).resolve_left hδ.ne'
    have hxp : x = φ p := Subtype.ext (by rw [hx, hτ0, mul_zero, zero_smul, add_zero])
    rw [hxp, φ.left_inv hp]
    exact mem_singleton p
  have hσ := φ.collarSegment_halfSpace_add_smul hFe hδ z
  rw [show 2 * t / 2 = t by ring] at hσ
  have hqc : q = c (z, CollarModel.half) := by
    obtain ⟨x, -, hcx, hx⟩ := hcT CollarModel.half
    rw [hcx, ← φ.left_inv hq]
    refine congrArg φ.symm (Subtype.ext ?_)
    rw [hφq, hx, CollarModel.coe_half]
    congr 2
    ring
  obtain rfl : K = ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩ :=
    Compacts.ext (hK.trans hσ.symm)
  obtain rfl : L = {c (z, CollarModel.half)} :=
    Compacts.ext (by rw [hL, hqc, Compacts.coe_singleton])
  have := isIso_homologyMap_relativeConeKPresheafOf_map_collarSegment S n hc z hDN hNσ hDnhds
  rw [Functor.congr_hom (relativeConeHomologyZeroKSheaf_obj S hN) (homOfLE _).op, Functor.comp_map,
    HomologicalComplex.homologyFunctor_map]
  infer_instance

end SymplecticGeometry

end
