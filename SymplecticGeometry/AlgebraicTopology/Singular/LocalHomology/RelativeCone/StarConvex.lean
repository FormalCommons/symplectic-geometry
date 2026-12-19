/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System

/-!
# The relative cone along a star-convex set in a chart

Let `N` be a subset of a Hausdorff space `M`, and consider the relative cone on `M`,
`relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) (k + 1)`. On a compact set `L`
that misses `N`, its cohomology in degree `0` is the local homology `H_(k+1)(M, M ∖ L)`
(`SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint`), compatibly with restrictions
(`SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint_hom_naturality`). Local homology does
not change from a compact star-convex set in a chart to its centre
(`TauCeti.isIso_localHomologyRestriction_symm_image`), so neither does the cohomology of the cone.

## Main results

* `SymplecticGeometry.isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_chart`: for an
  open partial homeomorphism `φ` from `M` to a real normed space, `q ∈ φ.source` and a compact set
  `K ⊆ φ.target` star-convex about `φ q` with `φ.symm '' K` disjoint from `N`, the restriction of
  the cohomology in degree `0` of the cone from `φ.symm '' K` to `{q}` is an isomorphism.
* `SymplecticGeometry.isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_halfSpaceChart`:
  the same for `φ` with values in a half-space `{x | 0 ≤ f x}` of a real normed space, where `q`
  and `K` lie in the open part `0 < f`, and `K` is star-convex in the ambient space.
* `SymplecticGeometry.isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_boundary`: the
  case of a chart of a manifold with boundary to such a half-space, in which the points of the
  open part are the interior points of `M`, and `N` lies in the boundary.

## Implementation notes

A chart to the half-space is turned into one to the ambient space by composing it with the
inclusion of the open part `0 < f`, an open partial homeomorphism from the half-space to the
ambient space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.6.2 and Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] [T2Space M] {N : Set M}
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The relative cone along a star-convex set in a chart.** Let `φ` be an open partial
homeomorphism from a Hausdorff space `M` to a real normed space, `q ∈ φ.source`, and
`K ⊆ φ.target` compact and star-convex about `φ q`, with `φ q ∈ K`. If the compact set
`L = φ.symm '' K` does not meet `N`, the restriction of the cohomology in degree `0` of the
relative cone on `M` from `L` to `{q}` is an isomorphism. -/
theorem isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_chart
    (φ : OpenPartialHomeomorph M E) {q : M} (hq : q ∈ φ.source) {K : Set E} (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) (hK : StarConvex ℝ (φ q) K) (hqK : φ q ∈ K) {L : Compacts M}
    (hL : (L : Set M) = φ.symm '' K) (hN : Disjoint N L) (k : ℕ) :
    IsIso (homologyMap ((relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M))
      (k + 1)).map (homOfLE (Compacts.singleton_le_iff.2
        (by rw [← SetLike.mem_coe, hL]; exact ⟨φ q, hqK, φ.left_inv hq⟩) :
          {q} ≤ L)).op) 0) := by
  rw [isIso_homologyMap_relativeConeKPresheafOf_map_iff R k _
    (by rwa [Compacts.coeOrderHom_apply])]
  obtain ⟨L, hL'⟩ := L
  -- the carrier of `⟨L, hL'⟩` is `L` by definition; the restriction of local homology that the
  -- cone gives is then Tau Ceti's, once `Compacts.coeOrderHom` is unfolded
  change L = φ.symm '' K at hL
  subst hL
  exact isIso_localHomologyRestriction_symm_image R φ hK hKc hKφ hq hqK (k + 1)

/-- **The relative cone along a star-convex set in a chart to a half-space.** Let `φ` be an open
partial homeomorphism from a Hausdorff space `M` to the half-space `{x | 0 ≤ f x}` of a real
normed space, for a continuous `f`; let `q ∈ φ.source` with `0 < f (φ q)`, and let `K ⊆ φ.target`
be compact, with `0 < f` on `K` and `φ q ∈ K`, whose image in the ambient space is star-convex
about `φ q`. If the compact set `L = φ.symm '' K` does not meet `N`, the restriction of the
cohomology in degree `0` of the relative cone on `M` from `L` to `{q}` is an isomorphism. -/
theorem isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_halfSpaceChart {f : E → ℝ}
    (hf : Continuous f) (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x}) {q : M}
    (hq : q ∈ φ.source) (hfq : 0 < f (φ q)) {K : Set {x : E | 0 ≤ f x}} (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) (hfK : ∀ x ∈ K, 0 < f x) (hqK : φ q ∈ K)
    (hK : StarConvex ℝ (φ q : E) (Subtype.val '' K)) {L : Compacts M}
    (hL : (L : Set M) = φ.symm '' K) (hN : Disjoint N L) (k : ℕ) :
    IsIso (homologyMap ((relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M))
      (k + 1)).map (homOfLE (Compacts.singleton_le_iff.2
        (by rw [← SetLike.mem_coe, hL]; exact ⟨φ q, hqK, φ.left_inv hq⟩) :
          {q} ≤ L)).op) 0) := by
  -- the inclusion of the open part `0 < f` of the half-space into `E`, with its inverse there
  let ψ : OpenPartialHomeomorph {x : E | 0 ≤ f x} E :=
    { toFun := Subtype.val
      invFun x := if h : 0 ≤ f x then ⟨x, h⟩ else φ q
      source := {y | 0 < f y}
      target := {x | 0 < f x}
      map_source' _ hy := hy
      map_target' x hx := by
        have hx' : 0 < f x := hx
        simpa [hx'.le] using hx'
      left_inv' y _ := by simp [not_lt.2 (show 0 ≤ f y from y.property)]
      right_inv' x hx := by
        have hx' : 0 < f x := hx
        simp [hx'.le]
      open_source := (isOpen_lt continuous_const hf).preimage continuous_subtypeVal
      open_target := isOpen_lt continuous_const hf
      continuousOn_toFun := continuous_subtypeVal.continuousOn
      continuousOn_invFun := by
        refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 (continuousOn_id.congr ?_)
        intro x hx
        have hx' : 0 < f x := hx
        simp [hx'.le] }
  -- `ψ` is the inclusion on the open part `0 < f`, and its inverse there
  have hψ (y : {x : E | 0 ≤ f x}) : ψ y = y := rfl
  have hψs (y : {x : E | 0 ≤ f x}) (hy : 0 < f y) : ψ.symm y = y := ψ.left_inv hy
  have hψt : ψ.target = {x | 0 < f x} := rfl
  have hψsrc : ψ.source = {y : {x : E | 0 ≤ f x} | 0 < f y} := rfl
  let χ := φ.trans ψ
  have hχq : χ q = φ q := hψ _
  have hχ : χ.symm '' (Subtype.val '' K) = φ.symm '' K := by
    rw [image_image, OpenPartialHomeomorph.coe_trans_symm]
    exact image_congr fun y hy ↦ congrArg φ.symm (hψs y (hfK y hy))
  have hq' : q ∈ χ.source := by
    rw [OpenPartialHomeomorph.trans_source, hψsrc]
    exact ⟨hq, hfq⟩
  have hKχ : Subtype.val '' K ⊆ χ.target := by
    rintro _ ⟨y, hy, rfl⟩
    rw [OpenPartialHomeomorph.trans_target, hψt]
    exact ⟨hfK y hy, by rw [mem_preimage, hψs y (hfK y hy)]; exact hKφ hy⟩
  exact isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_chart R χ hq'
    (hKc.image continuous_subtypeVal) hKχ (hχq ▸ hK) (hχq ▸ mem_image_of_mem _ hqK)
    (hL.trans hχ.symm) hN k

open scoped Manifold in
/-- **The relative cone along a star-convex set in an interior part of a boundary chart.** Let
`M` be a Hausdorff manifold with boundary modelled on `EuclideanHalfSpace (n + 1)`, `N` a subset
of its boundary, and `φ` an open partial homeomorphism from `M` to a half-space
`{x | 0 ≤ f x}` of a real normed space, for a continuous `f`, such that a point `y ∈ φ.source` is
an interior point of `M` exactly when `0 < f (φ y)`. Let `q ∈ φ.source` with `0 < f (φ q)`, and
`K ⊆ φ.target` compact, with `0 < f` on `K` and `φ q ∈ K`, whose image in the ambient space is
star-convex about `φ q`. Then the restriction of the cohomology in degree `0` of the relative cone
on `M` from `φ.symm '' K` to `{q}` is an isomorphism. -/
theorem isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_boundary {n : ℕ}
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (hNb : N ⊆ (𝓡∂ (n + 1)).boundary M)
    {f : E → ℝ} (hf : Continuous f) (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x})
    (hφ : ∀ y ∈ φ.source, y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < f (φ y)) {q : M}
    (hq : q ∈ φ.source) (hfq : 0 < f (φ q)) {K : Set {x : E | 0 ≤ f x}} (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) (hfK : ∀ x ∈ K, 0 < f x) (hqK : φ q ∈ K)
    (hK : StarConvex ℝ (φ q : E) (Subtype.val '' K)) {L : Compacts M}
    (hL : (L : Set M) = φ.symm '' K) (k : ℕ) :
    IsIso (homologyMap ((relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M))
      (k + 1)).map (homOfLE (Compacts.singleton_le_iff.2
        (by rw [← SetLike.mem_coe, hL]; exact ⟨φ q, hqK, φ.left_inv hq⟩) :
          {q} ≤ L)).op) 0) := by
  refine isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_halfSpaceChart R hf φ hq hfq
    hKc hKφ hfK hqK hK hL ?_ k
  rw [hL]
  refine (disjoint_of_subset_left hNb (𝓡∂ (n + 1)).disjoint_interior_boundary.symm).mono_right ?_
  rintro _ ⟨y, hy, rfl⟩
  have hys : φ.symm y ∈ φ.source := φ.map_target (hKφ hy)
  exact (hφ _ hys).2 (by rw [φ.right_inv (hKφ hy)]; exact hfK y hy)

end SymplecticGeometry

end
