/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Connected
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure

/-!
# Coherent orientations descend from a finite subdivision

Let `L` be a finite subdivision of a geometric simplicial complex `K` that is pure of dimension
`n + 1`, both with linear orders on their vertices. A coherent orientation of the vertex scheme of
`K` induces one of `L`, `Geometry.SimplicialComplex.subdivisionChain K L hL c`
(`Geometry.SimplicialComplex.isCoherentOrientation_subdivisionChain`). This file proves the
converse: every coherent orientation `d` of the vertex scheme of `L` is induced in this way by a
coherent orientation `c` of the vertex scheme of `K`.

Fix an `(n + 1)`-simplex `σ` of `K`. For two `(n + 1)`-simplices `s`, `s'` of `L` inside the convex
hull of `σ` that share an `n`-simplex `τ`, the products `d s * simplexSign ℝ s σ` and
`d s' * simplexSign ℝ s' σ` agree. Either `s = s'`, or `τ` lies in no `n`-simplex of `K`: an
`n`-simplex `ρ` of `K` containing `τ` would be a face of `σ`, and then only one cofacet of `τ`
lies inside `σ`
(`Geometry.SimplicialComplex.IsSubdivision.existsUnique_mem_cofacets_convexHull_subset`).
In the second case `τ` has two cofacets, so it is not on the boundary of `L` and the boundary of
`d` vanishes at `τ`; together with
`Geometry.SimplicialComplex.simplexSign_mul_boundaryCell_add_eq_zero` this gives the equality.
The `(n + 1)`-simplices of `L` inside `σ` are connected through such adjacencies
(`Geometry.SimplicialComplex.IsSubdivision.reflTransGen_facetAdj_and_convexHull_subset`), so the
product is the same for all of them, and `c σ` is defined as that common value. Then
`subdivisionChain K L hL c = d`, and the boundary of `c` at an `n`-simplex `ρ` of `K` is read off
the boundary of `d` at an `n`-simplex `τ` of `L` inside `ρ`
(`Geometry.SimplicialComplex.boundary_subdivisionChain_apply_of_convexHull_subset`): where it is
nonzero, `τ` has one cofacet, so `ρ` has one too
(`Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_of_convexHull_subset`), and `ρ` lies
on the boundary of `K`.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.exists_realizationCell_convexHull_subset`: each cell of
  the vertex scheme of `K` contains, in its convex hull, a cell of that of `L` of the same size.
* `Geometry.SimplicialComplex.IsSubdivision.exists_isCoherentOrientation_subdivisionChain_eq`:
  every coherent orientation of the vertex scheme of `L` is `subdivisionChain K L hL c` for a
  coherent orientation `c` of the vertex scheme of `K`.
* `Geometry.SimplicialComplex.IsSubdivision.exists_isCoherentOrientation_iff`: the vertex scheme of
  `K` has a coherent orientation exactly when that of `L` has one.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions).
-/

public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex SymplecticGeometry
open TauCeti.OrderedSimplicialChain

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] [LinearOrder L.vertices] {n : ℕ}

omit [LinearOrder K.vertices] [LinearOrder L.vertices] in
/-- Every `k`-cell of the vertex scheme of `K` contains, in its convex hull, a `k`-cell of the
vertex scheme of a locally finite subdivision `L`. -/
theorem IsSubdivision.exists_realizationCell_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) {k : ℕ}
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      k) :
    ∃ t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k,
      convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
  have hσ := map_subtype_mem_faces_of_realizationCell σ
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hσ
  obtain ⟨t, ⟨ht, htk, htσ⟩, -⟩ := Set.mem_iUnion₂.1 (h.convexHull_subset_biUnion_card_eq hL hσ
    (by rw [Finset.card_map, σ.property]) (subset_convexHull ℝ _ hv))
  obtain ⟨t', rfl⟩ := exists_realizationCell_map_subtype_eq ht htk
  exact ⟨t', htσ⟩

/-- Two `(n + 1)`-simplices `s`, `s'` of `L` inside an `(n + 1)`-simplex `σ` of `K` and sharing an
`n`-simplex `τ` have the same coefficient in a coherent orientation `d` of `L`, once each is
multiplied by its sign against `σ`. -/
private theorem mul_simplexSign_eq_of_subset (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    {d : TauCeti.OrderedSimplicialChain
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    (hd : L.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n d)
    {σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)}
    {s s' : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1)}
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    (hτs : τ.val.val ⊆ s.val.val) (hτs' : τ.val.val ⊆ s'.val.val)
    (hs : convexHull ℝ (s.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    (hs' : convexHull ℝ (s'.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    d s * simplexSign ℝ (fun i => (s.vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E)) =
      d s' * simplexSign ℝ (fun i => (s'.vertexEmbedding i : E))
        (fun i => (σ.vertexEmbedding i : E)) := by
  obtain rfl | hss := eq_or_ne s s'
  · rfl
  have hLf := locallyFinite_convexHull_of_finite hL
  have hτL := map_subtype_mem_faces_of_realizationCell τ
  have hτk : (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))).card = n + 1 := by
    rw [Finset.card_map, τ.property]
  -- `τ` lies in no `n`-simplex of `K`, since two of its cofacets lie inside `σ`.
  have hρ : ∀ ρ ∈ K.faces, ρ.card = n + 1 →
      ¬convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (ρ : Set E) := fun ρ hρK hρk hτρ => by
    have hσK := map_subtype_mem_faces_of_realizationCell σ
    have hx := L.centroid_mem_intrinsicInterior_convexHull hτL
    have hρσ := subset_of_mem_intrinsicInterior_of_convexHull_subset hτL hρK hσK
      (hτk.trans hρk.symm) hτρ hx (hs (convexHull_mono
        (Finset.coe_subset.2 (Finset.map_subset_map.2 hτs)) (intrinsicInterior_subset hx)))
    have hu := h.existsUnique_mem_cofacets_convexHull_subset hLf hK hτL hτk hρk hτρ
      (mem_cofacets.2 ⟨hσK, by rw [Finset.card_map, σ.property], hρσ⟩)
    exact hss (RealizationCell.ext (Finset.map_injective _
      (hu.unique ⟨map_subtype_mem_cofacets_of_realizationCell hτs, hs⟩
        ⟨map_subtype_mem_cofacets_of_realizationCell hτs', hs'⟩)))
  have h2 := (ncard_cofacets_vertexScheme L (n + 1) τ.val.val).trans
    (h.ncard_cofacets_eq_two hLf hK hτL hτk hρ)
  -- So `τ` has two cofacets, is not on the boundary of `L`, and the boundary of `d` vanishes there.
  have hb : boundary ℤ n d τ = 0 := by
    by_contra hne
    obtain ⟨-, τ', -, hτ'k, h1, hττ'⟩ := mem_pseudomanifoldBoundary.1
      ((isCoherentOrientation_iff.1 hd).2 τ (Finsupp.mem_support_iff.2 hne))
    rw [← Finset.eq_of_subset_of_card_le hττ' (by rw [hτ'k, τ.property]), h2] at h1
    exact absurd h1 (by decide)
  rw [boundary_apply_eq_add_of_ncard_cofacets_eq_two d hss hτs hτs' h2] at hb
  have hsum := simplexSign_mul_boundaryCell_add_eq_zero h hK hρ hss hτs hτs' hs
  obtain ⟨i, rfl⟩ := (s.exists_face_eq_iff_subset τ).2 hτs
  obtain ⟨i', hi'⟩ := (s'.exists_face_eq_iff_subset (s.face i)).2 hτs'
  rw [boundaryCell_apply_face, ← hi', boundaryCell_apply_face] at hb hsum
  have hp : ((-1 : ℤ) ^ (i : ℕ)) ^ 2 = 1 := by
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with he | he <;> rw [he] <;> norm_num
  have hq : ((-1 : ℤ) ^ (i' : ℕ)) ^ 2 = 1 := by
    rcases neg_one_pow_eq_or ℤ (i' : ℕ) with he | he <;> rw [he] <;> norm_num
  linear_combination
    (-(d s * (simplexSign ℝ (fun i => (s.vertexEmbedding i : E))
      (fun i => (σ.vertexEmbedding i : E)) : ℤ))) * hp +
    d s' * (simplexSign ℝ (fun i => (s'.vertexEmbedding i : E))
      (fun i => (σ.vertexEmbedding i : E)) : ℤ) * hq +
    d s * (-1 : ℤ) ^ (i : ℕ) * hsum -
    (simplexSign ℝ (fun i => (s'.vertexEmbedding i : E))
      (fun i => (σ.vertexEmbedding i : E)) : ℤ) * (-1 : ℤ) ^ (i' : ℕ) * hb

/-- All `(n + 1)`-simplices of `L` inside an `(n + 1)`-simplex `σ` of `K` have the same coefficient
in a coherent orientation `d` of `L`, once each is multiplied by its sign against `σ`. -/
private theorem mul_simplexSign_eq (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    {d : TauCeti.OrderedSimplicialChain
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    (hd : L.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n d)
    {σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)}
    {s s' : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1)}
    (hs : convexHull ℝ (s.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    (hs' : convexHull ℝ (s'.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    d s * simplexSign ℝ (fun i => (s.vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E)) =
      d s' * simplexSign ℝ (fun i => (s'.vertexEmbedding i : E))
        (fun i => (σ.vertexEmbedding i : E)) := by
  have hchain := h.reflTransGen_facetAdj_and_convexHull_subset
    (locallyFinite_convexHull_of_finite hL) (map_subtype_mem_faces_of_realizationCell σ)
    (by rw [Finset.card_map, σ.property]) (map_subtype_mem_faces_of_realizationCell s)
    (by rw [Finset.card_map, s.property]) hs (map_subtype_mem_faces_of_realizationCell s')
    (by rw [Finset.card_map, s'.property]) hs'
  suffices H : ∀ b, Relation.ReflTransGen (fun t t' => L.FacetAdj (n + 1) t t' ∧
      convexHull ℝ (t : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) ∧
      convexHull ℝ (t' : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
      (s.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) b →
      ∀ u : RealizationCell
        (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      u.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) = b →
      d s * simplexSign ℝ (fun i => (s.vertexEmbedding i : E))
        (fun i => (σ.vertexEmbedding i : E)) =
      d u * simplexSign ℝ (fun i => (u.vertexEmbedding i : E))
        (fun i => (σ.vertexEmbedding i : E)) from H _ hchain s' rfl
  intro b hb
  induction hb with
  | refl => intro u hu; rw [RealizationCell.ext (Finset.map_injective _ hu)]
  | tail _ hbc ih =>
    intro u hu
    obtain ⟨hbc, hbσ, hcσ⟩ := hbc
    obtain ⟨ρ, hρ, hρk, hbρ, hcρ⟩ := facetAdj_iff.1 hbc
    obtain ⟨hbL, hbk, hρb⟩ := mem_cofacets.1 hbρ
    obtain ⟨-, -, hρc⟩ := mem_cofacets.1 hcρ
    obtain ⟨w, rfl⟩ := exists_realizationCell_map_subtype_eq hbL hbk
    obtain ⟨τ, rfl⟩ := exists_realizationCell_map_subtype_eq hρ hρk
    subst hu
    rw [ih w rfl]
    exact mul_simplexSign_eq_of_subset h hK hL hd (Finset.map_subset_map.1 hρb)
      (Finset.map_subset_map.1 hρc) hbσ hcσ

/-- **A coherent orientation of a subdivision is induced by one of the complex.** Let `L` be a
finite subdivision of a geometric complex `K` that is pure of dimension `n + 1`. Every coherent
orientation `d` of the vertex scheme of `L` is `subdivisionChain K L hL c` for a coherent
orientation `c` of the vertex scheme of `K`. -/
theorem IsSubdivision.exists_isCoherentOrientation_subdivisionChain_eq (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1)) (hL : L.faces.Finite)
    {d : TauCeti.OrderedSimplicialChain
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    (hd : L.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n d) :
    ∃ c, K.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n c ∧
      subdivisionChain K L hL c = d := by
  have hLf := locallyFinite_convexHull_of_finite hL
  have : Finite L.vertices := (finite_vertices hL).to_subtype
  choose f hf using fun σ : RealizationCell
    (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1) =>
    h.exists_realizationCell_convexHull_subset hLf σ
  -- Each `(n + 1)`-simplex of `K` contains its own `(n + 1)`-simplex of `L`, so there are finitely
  -- many.
  have : Finite (RealizationCell
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1)) :=
    Finite.of_injective f fun σ σ' he =>
      realizationCell_eq_of_convexHull_subset (f σ) (hf σ) (he ▸ hf σ')
  let c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1) :=
    Finsupp.equivFunOnFinite.symm fun σ => d (f σ) *
      simplexSign ℝ (fun i => ((f σ).vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E))
  have hc : ∀ σ, c σ = d (f σ) *
      simplexSign ℝ (fun i => ((f σ).vertexEmbedding i : E))
        (fun i => (σ.vertexEmbedding i : E)) := fun σ =>
    congrFun (Finsupp.coe_equivFunOnFinite_symm _) σ
  have hsub : subdivisionChain K L hL c = d := by
    ext t
    obtain ⟨σ, hσ, hσk, htσ⟩ :=
      h.exists_convexHull_subset_card_eq hK (map_subtype_mem_faces_of_realizationCell t)
    obtain ⟨σ', rfl⟩ := exists_realizationCell_map_subtype_eq hσ hσk
    rw [subdivisionChain_apply_of_convexHull_subset hL c t σ' htσ, hc,
      mul_simplexSign_eq h hK hL hd (hf σ') htσ, mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, mul_one]
  refine ⟨c, isCoherentOrientation_iff.2 ⟨fun σ => ?_, fun ρ hρ => ?_⟩, hsub⟩
  · rw [hc]
    exact ((isCoherentOrientation_iff.1 hd).1 _).mul (Units.isUnit _)
  -- The boundary of `c` at `ρ` is read off that of `d` at an `n`-simplex `τ` of `L` inside `ρ`.
  have hρK := map_subtype_mem_faces_of_realizationCell ρ
  have hρk : (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices))).card = n + 1 := by
    rw [Finset.card_map, ρ.property]
  obtain ⟨τ', hτρ⟩ := h.exists_realizationCell_convexHull_subset hLf ρ
  have hτ := map_subtype_mem_faces_of_realizationCell τ'
  have hτk : (τ'.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))).card = n + 1 := by
    rw [Finset.card_map, τ'.property]
  have hb := boundary_subdivisionChain_apply_of_convexHull_subset h hK hL c τ' ρ hτρ
  rw [hsub] at hb
  have hτ0 : boundary ℤ n d τ' ≠ 0 := by
    rw [hb]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hρ) (Units.ne_zero _)
  -- `τ` has one cofacet, hence so has `ρ`.
  obtain ⟨-, τ'', -, hτ''k, h1, hττ''⟩ := mem_pseudomanifoldBoundary.1
    ((isCoherentOrientation_iff.1 hd).2 τ' (Finsupp.mem_support_iff.2 hτ0))
  rw [← Finset.eq_of_subset_of_card_le hττ'' (by rw [hτ''k, τ'.property]),
    ncard_cofacets_vertexScheme,
    h.ncard_cofacets_eq_of_convexHull_subset hLf hK hτ hτk hρK hρk hτρ,
    ← ncard_cofacets_vertexScheme] at h1
  exact mem_pseudomanifoldBoundary.2 ⟨Finset.card_pos.1 (by rw [ρ.property]; omega), ρ.val.val,
    addSingletons_le_iff.2 le_rfl ρ.val.property, ρ.property, h1, subset_rfl⟩

/-- **A complex is coherently orientable exactly when a finite subdivision is.** Let `L` be a
finite subdivision of a geometric complex `K` that is pure of dimension `n + 1`. The vertex scheme
of `K` has a coherent orientation if and only if the vertex scheme of `L` has one. -/
theorem IsSubdivision.exists_isCoherentOrientation_iff (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1)) (hL : L.faces.Finite) :
    (∃ c, K.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n c) ↔
      ∃ d, L.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n d :=
  ⟨h.exists_isCoherentOrientation hK hL, fun ⟨_, hd⟩ =>
    let ⟨c, hc, _⟩ := h.exists_isCoherentOrientation_subdivisionChain_eq hK hL hd
    ⟨c, hc⟩⟩

end Geometry.SimplicialComplex

end
