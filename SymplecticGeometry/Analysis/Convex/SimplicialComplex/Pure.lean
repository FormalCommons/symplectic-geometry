/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Purity of subdivisions of geometric simplicial complexes

A geometric simplicial complex `K` is pure of dimension `k` when its faces, as an abstract
complex, are (`K.toPreAbstractSimplicialComplex.IsPure k`, written `K.IsPure k`): every face
lies in a face with `k + 1` vertices. This file shows that a locally finite subdivision `L` of
such a `K`, in particular a finite one, is pure of the same dimension.

The bound on the number of vertices needs no finiteness: a face of `L` lies in the convex hull of
a face of `K`, hence in its affine span, and its vertices are affinely independent. For the
existence of the `k`-simplices, let `u` be a maximal face of `L`, inside a `k`-simplex `t` of `K`.
The centroid `x` of `u` lies in no face of `L` other than `u`. By local finiteness the faces of `L`
that miss `x` have closed union, so the points of the convex hull of `t` near `x` lie in the
convex hull of `u`. Moving from `x` towards each vertex of `t` then shows that `t` lies in the
affine span of `u`, so `u` has at least `k + 1` vertices.

Local finiteness cannot be dropped, even when `K` is finite: the segment `[0, 1]` is subdivided by
the point `0` together with the segments `[1 / (n + 1), 1 / n]`, and the vertex `0` of this
subdivision lies in no edge.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.card_le`: a face of a subdivision of a pure
  `k`-dimensional complex has at most `k + 1` vertices.
* `Geometry.SimplicialComplex.IsSubdivision.card_le_card_of_maximal`: a maximal face of a locally
  finite subdivision has at least as many vertices as any face of the subdivided complex
  containing it.
* `Geometry.SimplicialComplex.IsSubdivision.isPure`: a locally finite subdivision of a pure
  `k`-dimensional complex is pure of dimension `k`.
* `Geometry.SimplicialComplex.IsSubdivision.exists_mem_faces_card_eq`: it has a face with `k + 1`
  vertices if the subdivided complex has a face.
* `Geometry.SimplicialComplex.isPure_vertexScheme_iff`,
  `Geometry.SimplicialComplex.exists_mem_vertexScheme_card_eq_iff`: purity and faces of a given
  size read on the vertex scheme.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions of simplicial complexes).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7 (subdivisions of cells, in the proof of
  Lemma 8.7.4).
-/

public section

open Set Filter Topology

namespace Geometry.SimplicialComplex

section VertexScheme

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E} {n : ℕ}

/-- The vertex scheme of a geometric complex is pure of dimension `n` exactly when the complex
is. -/
theorem isPure_vertexScheme_iff :
    K.vertexScheme.IsPure n ↔ K.IsPure n := by
  classical
  rw [vertexScheme_toPreAbstractSimplicialComplex,
    ← PreAbstractSimplicialComplex.isPure_map_iff Subtype.val Subtype.val_injective,
    PreAbstractSimplicialComplex.map_val_restrict fun _ hτ _ hx => mem_vertices_of_mem_faces hτ hx]

/-- The vertex scheme of a geometric complex has a face with `n` vertices exactly when the
complex has. -/
theorem exists_mem_vertexScheme_card_eq_iff :
    (∃ σ ∈ K.vertexScheme, σ.card = n) ↔ ∃ s ∈ K.faces, s.card = n := by
  simp_rw [mem_faces_iff_exists_mem_vertexScheme]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, Finset.card_map _⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, (Finset.card_map _).symm⟩

end VertexScheme

section Field

variable {𝕜 E : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K L : SimplicialComplex 𝕜 E} {s : Finset E} {k : ℕ}

/-- A face of a subdivision of a pure `k`-dimensional complex has at most `k + 1` vertices. -/
theorem IsSubdivision.card_le (h : L.IsSubdivision K)
    (hK : K.IsPure k) (hs : s ∈ L.faces) : s.card ≤ k + 1 := by
  obtain ⟨t, ht, hst⟩ := h.exists_convexHull_subset hs
  exact ((L.indep hs).card_le_card_of_subset_affineSpan <|
    (subset_convexHull 𝕜 _).trans (hst.trans (convexHull_subset_affineSpan _))).trans
    (hK.card_le ht)

end Field

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {s t : Finset E} {k : ℕ}

/-- In a locally finite subdivision `L` of `K`, a maximal face `s` of `L` has at least as many
vertices as any face `t` of `K` whose convex hull contains that of `s`. -/
theorem IsSubdivision.card_le_card_of_maximal (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (hs : Maximal (· ∈ L.faces) s) (ht : t ∈ K.faces)
    (hst : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) : t.card ≤ s.card := by
  have := (L.nonempty_of_mem_faces hs.prop).coe_sort
  set x := Finset.univ.centroid ℝ ((↑) : s → E)
  have hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    have h0 := (L.indep hs.prop).centroid_mem_intrinsicInterior_convexHull
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h0
  have hxs : x ∈ convexHull ℝ (s : Set E) := intrinsicInterior_subset hx
  -- The faces of `L` that miss `x` have closed union `C`.
  set C := ⋃ f : {f : L.faces // x ∉ convexHull ℝ (f : Set E)}, convexHull ℝ (f : Set E)
  have hC : IsClosed C := (hL.comp_injective Subtype.val_injective).isClosed_iUnion
    fun f => f.val.val.finite_toSet.isClosed_convexHull ℝ
  have hxC : x ∉ C := by
    simp only [C, mem_iUnion, not_exists]
    exact fun f => f.property
  -- A point of the hull of `t` outside `C` lies in a face of `L` through `x`, which is `s`.
  have hout : ∀ y ∈ convexHull ℝ (t : Set E), y ∉ C → y ∈ convexHull ℝ (s : Set E) := by
    intro y hy hyC
    have hyL : y ∈ L.space := h.space_eq ▸ mem_iUnion₂.2 ⟨t, ht, hy⟩
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 hyL
    by_cases hxf : x ∈ convexHull ℝ (f : Set E)
    · have hsf := subset_of_mem_intrinsicInterior_of_mem_convexHull hs.prop hf hx hxf
      rwa [(hs.2 hf hsf).antisymm hsf] at hyf
    · exact absurd (mem_iUnion.2 ⟨⟨⟨f, hf⟩, hxf⟩, hyf⟩) hyC
  -- Every vertex of `t` lies in the affine span of `s`.
  refine (K.indep ht).card_le_card_of_subset_affineSpan fun v hv => ?_
  have hcont : Continuous fun ε : ℝ => x + ε • (v - x) := by fun_prop
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • (v - x) ∉ C ∧ ε ≤ 1 := by
    refine (Filter.Eventually.and ?_ (eventually_le_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds
    have h0 : Tendsto (fun ε : ℝ => x + ε • (v - x)) (𝓝 0) (𝓝 x) := by
      simpa using hcont.tendsto 0
    exact h0.eventually (hC.isOpen_compl.mem_nhds hxC)
  obtain ⟨ε, ⟨hεC, hε1⟩, hε0⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hy : x + ε • (v - x) ∈ convexHull ℝ (s : Set E) :=
    hout _ ((convex_convexHull ℝ _).add_smul_sub_mem (hst hxs)
      (subset_convexHull ℝ _ hv) ⟨hε0.le, hε1⟩) hεC
  set A := affineSpan ℝ (s : Set E)
  have hxA : x ∈ A := convexHull_subset_affineSpan _ hxs
  have hd : ε • (v - x) ∈ A.direction := by
    simpa using A.vsub_mem_direction (convexHull_subset_affineSpan _ hy) hxA
  have hd' : v - x ∈ A.direction := by
    simpa [smul_smul, inv_mul_cancel₀ hε0.ne'] using A.direction.smul_mem ε⁻¹ hd
  simpa using A.vadd_mem_of_mem_direction hd' hxA

/-- **A locally finite subdivision of a pure complex is pure of the same dimension.** If every
face of `K` lies in a face with `k + 1` vertices, and `L` is a locally finite subdivision of `K`,
for instance one with finitely many faces, then every face of `L` lies in a face of `L` with
`k + 1` vertices. -/
theorem IsSubdivision.isPure (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (hK : K.IsPure k) :
    L.IsPure k := by
  -- Every face of `L` lies in a maximal one, since the numbers of vertices are bounded.
  have hmax : ∀ n, ∀ s ∈ L.faces, k + 1 - s.card = n →
      ∃ u, s ⊆ u ∧ Maximal (· ∈ L.faces) u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hn
      by_cases hm : Maximal (· ∈ L.faces) s
      · exact ⟨s, subset_rfl, hm⟩
      · obtain ⟨f, hf, hsf, hfs⟩ : ∃ f ∈ L.faces, s ⊆ f ∧ ¬f ⊆ s := by
          simpa [Maximal, hs] using hm
        have hlt := Finset.card_lt_card ⟨hsf, hfs⟩
        obtain ⟨u, hfu, hu⟩ := ih _ (by have := h.card_le hK hf; omega) f hf rfl
        exact ⟨u, hsf.trans hfu, hu⟩
  refine PreAbstractSimplicialComplex.isPure_iff.2 fun s hs => ?_
  obtain ⟨u, hsu, hu⟩ := hmax _ s hs rfl
  obtain ⟨t, ht, hut⟩ := h.exists_convexHull_subset hu.prop
  obtain ⟨t', ht', htt', hcard⟩ := hK.exists_coface ht
  have hle := h.card_le_card_of_maximal hL hu ht' (hut.trans (convexHull_mono htt'))
  exact ⟨u, hu.prop, hsu, le_antisymm (h.card_le hK hu.prop) (hcard ▸ hle)⟩

/-- A locally finite subdivision of a nonempty pure `k`-dimensional complex has a face with
`k + 1` vertices. -/
theorem IsSubdivision.exists_mem_faces_card_eq (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E))
    (hK : K.IsPure k) (ht : t ∈ K.faces) :
    ∃ s ∈ L.faces, s.card = k + 1 := by
  obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces ht
  have hxL : x ∈ L.space := h.space_eq ▸ mem_iUnion₂.2 ⟨t, ht, subset_convexHull ℝ _ hx⟩
  obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 hxL
  obtain ⟨u, hu, -, hcard⟩ := (h.isPure hL hK).exists_coface hs
  exact ⟨u, hu, hcard⟩

end Real

end Geometry.SimplicialComplex

end
